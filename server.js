'use strict';

// Mundo do Saber web server: local gameplay, protected AI voice, and shared classrooms.
// Keeps the Gemini API key on the server (never in index.html or browser JS).
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');

const ROOT = __dirname;
let HOST;
let PORT;
let DATA_DIR;
let CLASSROOM_FILE;
const MODEL = 'gemini-3.8-flash-tts';

function loadDotEnv() {
  const filename = path.join(ROOT, '.env');
  if (!fs.existsSync(filename)) return;
  for (const rawLine of fs.readFileSync(filename, 'utf8').split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.startsWith('#')) continue;
    const idx = line.indexOf('=');
    if (idx < 1) continue;
    const key = line.slice(0, idx).trim();
    let value = line.slice(idx + 1).trim();
    if ((value.startsWith('"') && value.endsWith('"')) || (value.startsWith("'") && value.endsWith("'"))) value = value.slice(1, -1);
    if (key && process.env[key] === undefined) process.env[key] = value;
  }
}
loadDotEnv();
HOST = process.env.HOST || '127.0.0.1';
PORT = Number(process.env.PORT || 4173);
DATA_DIR = process.env.DATA_DIR || path.join(ROOT, 'data');
CLASSROOM_FILE = path.join(DATA_DIR, 'classrooms.json');

const API_KEY = (process.env.GEMINI_API_KEY || '').trim();
const VOICES = {
  guide: { voice: 'Sadaltager', style: 'Speak in warm, calm Brazilian Portuguese as a wise and kind forest guide speaking directly to a child. Natural human conversational rhythm, gentle smile in the voice, clear articulation, short thoughtful pauses. Never sound like a formal announcement.' },
  math: { voice: 'Zephyr', style: 'Speak in bright, cheerful Brazilian Portuguese as an encouraging mathematics teacher. Lively and playful, celebrate curiosity, pronounce numbers clearly, natural varied intonation, not rushed.' },
  portuguese: { voice: 'Puck', style: 'Speak in friendly, expressive Brazilian Portuguese as a warm storyteller and librarian. Animated but gentle, use natural pauses and clear pronunciation, inviting children into books and words.' },
  science: { voice: 'Kore', style: 'Speak in curious, warm Brazilian Portuguese as an enthusiastic scientist. Sound fascinated by discoveries, clear and reassuring, conversational cadence, never robotic.' },
  history: { voice: 'Aoede', style: 'Speak in gentle, engaging Brazilian Portuguese as a storyteller who brings the past to life. Warm narrative delivery, varied pitch, thoughtful pauses, child-friendly.' },
  geography: { voice: 'Fenrir', style: 'Speak in adventurous, upbeat Brazilian Portuguese as an explorer and map-maker. Energetic but easy to understand, natural conversational rhythm, curious and encouraging.' },
  english: { voice: 'Leda', style: 'Speak in youthful, patient Brazilian Portuguese as a friendly language teacher. Pronounce English words carefully when they appear, explain calmly, warm and playful delivery with natural intonation.' },
  boss: { voice: 'Charon', style: 'Speak in confident, noble but kind Brazilian Portuguese as a friendly guardian of knowledge. A little deeper and majestic, yet welcoming to children, natural pauses and expressive phrasing.' },
  narrator: { voice: 'Callirrhoe', style: 'Speak in calm, easy-going Brazilian Portuguese as a friendly adventure narrator. Warm, natural, clear and expressive, with gentle pauses and varied intonation.' }
};

const mimeTypes = {
  '.html': 'text/html; charset=utf-8',
  '.webp': 'image/webp',
  '.png': 'image/png',
  '.svg': 'image/svg+xml',
  '.ico': 'image/x-icon',
  '.txt': 'text/plain; charset=utf-8'
};
const audioCache = new Map();
const rateLimits = new Map();
const MAX_CACHE = 100;
const MAX_REQUESTS_PER_MINUTE = 12;
const MAX_TTS_REQUESTS_PER_HOUR = 240;
let ttsHourStartedAt = Date.now();
let ttsHourCount = 0;
const classroomRateLimits = new Map();
const MAX_CLASSROOM_REQUESTS_PER_MINUTE = 3000;
const ROOM_TTL_MS = 12 * 60 * 60 * 1000;
const MAX_STUDENTS_PER_ROOM = 45;
const ALLOWED_AGES = new Set(['5-6', '7-9', '10-12']);
const ALLOWED_SUBJECTS = new Set(['math', 'portuguese', 'science', 'history', 'geography', 'english', 'final']);
const ROOM_CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
let classrooms = loadClassrooms();

function loadClassrooms() {
  try {
    if (!fs.existsSync(CLASSROOM_FILE)) return {};
    const parsed = JSON.parse(fs.readFileSync(CLASSROOM_FILE, 'utf8'));
    return parsed && typeof parsed === 'object' && !Array.isArray(parsed) ? parsed : {};
  } catch (error) {
    console.error('[salas] Não foi possível ler o arquivo de salas:', error.message);
    return {};
  }
}

function persistClassrooms() {
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    const tempFile = CLASSROOM_FILE + '.tmp';
    fs.writeFileSync(tempFile, JSON.stringify(classrooms), { mode: 0o600 });
    fs.renameSync(tempFile, CLASSROOM_FILE);
    return true;
  } catch (error) {
    console.error('[salas] Não foi possível salvar as salas:', error.message);
    return false;
  }
}

function safeText(value, maxLength = 120) {
  return String(value ?? '').replace(/[<>\u0000-\u001f\u007f]/g, '').replace(/\s+/g, ' ').trim().slice(0, maxLength);
}

function randomToken(bytes = 32) {
  return crypto.randomBytes(bytes).toString('base64url');
}

function createRoomCode() {
  for (let attempt = 0; attempt < 100; attempt++) {
    let code = '';
    for (let i = 0; i < 6; i++) code += ROOM_CODE_CHARS[crypto.randomInt(0, ROOM_CODE_CHARS.length)];
    if (!classrooms[code]) return code;
  }
  throw new Error('Não foi possível gerar um código de sala. Tente novamente.');
}

function roomIsExpired(room) {
  return !room || room.status === 'expired' || (Date.now() - Date.parse(room.createdAt || 0) > ROOM_TTL_MS);
}

function cleanExpiredRooms() {
  let changed = false;
  for (const [code, room] of Object.entries(classrooms)) {
    if (roomIsExpired(room)) {
      delete classrooms[code];
      changed = true;
    }
  }
  if (changed) persistClassrooms();
}

function classroomRateLimited(req) {
  const ip = req.socket.remoteAddress || 'unknown';
  const now = Date.now();
  const item = classroomRateLimits.get(ip) || { start: now, count: 0 };
  if (now - item.start > 60_000) { item.start = now; item.count = 0; }
  item.count += 1;
  classroomRateLimits.set(ip, item);
  return item.count > MAX_CLASSROOM_REQUESTS_PER_MINUTE;
}

function requestOriginAllowed(req) {
  const origin = req.headers.origin;
  if (!origin) return true;
  try {
    const parsed = new URL(origin);
    const host = String(req.headers.host || '').split(':')[0].toLowerCase();
    return parsed.hostname.toLowerCase() === host || ['127.0.0.1', 'localhost'].includes(parsed.hostname);
  } catch {
    return false;
  }
}

function getRoom(code) {
  const room = classrooms[String(code || '').toUpperCase()];
  if (!room || roomIsExpired(room)) return null;
  return room;
}

function tokenMatches(expected, received) {
  if (typeof expected !== 'string' || typeof received !== 'string') return false;
  const left = Buffer.from(expected);
  const right = Buffer.from(received);
  return left.length === right.length && crypto.timingSafeEqual(left, right);
}

function teacherForRequest(room, req, body = {}) {
  const token = req.headers['x-room-token'] || body.teacherToken || body.token;
  return tokenMatches(room.teacherToken, String(token || ''));
}

function findStudentForRequest(room, req, body = {}) {
  const studentId = safeText(req.headers['x-student-id'] || body.studentId, 80);
  const student = room.students?.[studentId];
  const token = req.headers['x-room-token'] || body.studentToken || body.token;
  if (!student || !tokenMatches(student.token, String(token || ''))) return null;
  student.lastSeen = new Date().toISOString();
  return student;
}

function normalizeRoomQuestion(question) {
  if (!question || typeof question !== 'object') return null;
  const text = safeText(question.question, 260);
  const options = Array.isArray(question.options) ? question.options.map(x => safeText(x, 100)).filter(Boolean).slice(0, 4) : [];
  const answer = safeText(question.answer, 100);
  if (!text || options.length < 2 || !options.includes(answer)) return null;
  return {
    question: text,
    context: safeText(question.context, 420),
    options,
    answer,
    explanation: safeText(question.explanation, 600),
    visual: safeText(question.visual, 60)
  };
}

function roomSubjectQuestion(activity, age) {
  const list = activity?.questionsByAge?.[age] || activity?.questionsByAge?.['7-9'] || [];
  return list[activity.questionIndex] || null;
}

function buildStudentRoomState(room, student) {
  const activity = room.activity;
  if (!activity) return { code: room.code, teacherName: room.teacherName, roomStatus: room.status, activity: null };
  const question = roomSubjectQuestion(activity, student.age);
  const ownAnswer = student.answers?.[String(activity.questionIndex)] || null;
  const response = {
    code: room.code,
    teacherName: room.teacherName,
    roomStatus: room.status,
    activity: {
      subject: activity.subject,
      status: activity.status,
      questionIndex: activity.questionIndex,
      total: (activity.questionsByAge?.[student.age] || []).length,
      revealed: Boolean(activity.revealed),
      question: question ? { question: question.question, context: question.context, options: question.options, visual: question.visual } : null,
      ownAnswer: ownAnswer ? { selected: ownAnswer.selected, correct: activity.revealed ? ownAnswer.correct : null } : null,
      correctAnswer: activity.revealed ? question?.answer || null : null,
      explanation: activity.revealed ? question?.explanation || '' : ''
    }
  };
  return response;
}

function buildTeacherRoomState(room) {
  const activity = room.activity;
  const roster = Object.values(room.students || {}).map(student => {
    const answer = activity ? (student.answers?.[String(activity.questionIndex)] || null) : null;
    return {
      id: student.id,
      name: student.name,
      age: student.age,
      online: Date.now() - Date.parse(student.lastSeen || student.joinedAt) < 25_000,
      answered: Boolean(answer),
      selected: answer?.selected || null,
      correct: activity?.revealed && answer ? Boolean(answer.correct) : null,
      answeredAt: answer?.answeredAt || null,
      totalAnswered: Object.keys(student.answers || {}).length,
      history: Object.entries(student.answers || {}).map(([index, item]) => { const q = room.activity?.questionsByAge?.[student.age]?.[Number(index)]; return { index: Number(index), question: q?.question || '', correctAnswer: q?.answer || '', selected: item.selected, correct: item.correct, answeredAt: item.answeredAt }; })
    };
  });
  const currentByAge = {};
  if (activity) {
    for (const age of ['5-6', '7-9', '10-12']) {
      const q = roomSubjectQuestion(activity, age);
      if (q) currentByAge[age] = { question: q.question, options: q.options, answer: activity.revealed ? q.answer : undefined, explanation: activity.revealed ? q.explanation : undefined };
    }
  }
  const currentIndex = activity?.questionIndex ?? -1;
  const responses = roster.filter(s => s.answered);
  return {
    code: room.code,
    teacherName: room.teacherName,
    roomStatus: room.status,
    createdAt: room.createdAt,
    activity: activity ? {
      subject: activity.subject,
      status: activity.status,
      questionIndex: activity.questionIndex,
      total: Math.max(...Object.values(activity.questionsByAge || {}).map(x => x.length), 0),
      revealed: Boolean(activity.revealed),
      questionsByAge: currentByAge,
      answeredCount: responses.length,
      studentCount: roster.length,
      responses: responses.map(s => ({ studentId: s.id, name: s.name, age: s.age, selected: s.selected, correct: s.correct, answeredAt: s.answeredAt }))
    } : null,
    students: roster
  };
}

function handleClassroomApi(req, res, url) {
  if (!requestOriginAllowed(req)) return sendJson(res, 403, { error: 'Origem não permitida.' });
  if (classroomRateLimited(req)) return sendJson(res, 429, { error: 'Muitas solicitações. Aguarde um pouco.' });
  cleanExpiredRooms();

  if (req.method === 'POST' && url.pathname === '/api/classrooms') {
    return readJson(req, 10_000).then(body => {
      const teacherName = safeText(body.teacherName, 35) || 'Professor(a)';
      const code = createRoomCode();
      const room = {
        code,
        teacherName,
        teacherToken: randomToken(),
        status: 'open',
        createdAt: new Date().toISOString(),
        students: {},
        activity: null
      };
      classrooms[code] = room;
      const oldCodes = Object.values(classrooms).sort((a, b) => Date.parse(a.createdAt) - Date.parse(b.createdAt));
      while (oldCodes.length > 100) { const old = oldCodes.shift(); delete classrooms[old.code]; }
      persistClassrooms();
      return sendJson(res, 201, { code, teacherName, teacherToken: room.teacherToken, publicBaseUrl: process.env.PUBLIC_BASE_URL || null, expiresInHours: 12 });
    }).catch(error => sendJson(res, error.status || 400, { error: error.message || 'Não foi possível criar a sala.' }));
  }

  if (req.method === 'POST' && url.pathname === '/api/classrooms/join') {
    return readJson(req, 10_000).then(body => {
      const code = safeText(body.code, 12).toUpperCase();
      const room = getRoom(code);
      if (!room || room.status !== 'open') return sendJson(res, 404, { error: 'Sala não encontrada ou já encerrada. Confira o código com o professor.' });
      const name = safeText(body.name, 24);
      const age = String(body.age || '7-9');
      if (!name) return sendJson(res, 400, { error: 'Digite seu nome ou apelido.' });
      if (!ALLOWED_AGES.has(age)) return sendJson(res, 400, { error: 'Faixa etária inválida.' });
      if (Object.keys(room.students || {}).length >= MAX_STUDENTS_PER_ROOM) return sendJson(res, 409, { error: 'Esta sala já atingiu o limite de 45 alunos.' });
      const id = 's_' + randomToken(9);
      const studentToken = randomToken();
      room.students[id] = { id, token: studentToken, name, age, joinedAt: new Date().toISOString(), lastSeen: new Date().toISOString(), answers: {} };
      persistClassrooms();
      return sendJson(res, 201, { code, studentId: id, studentToken, name, age, teacherName: room.teacherName });
    }).catch(error => sendJson(res, error.status || 400, { error: error.message || 'Não foi possível entrar na sala.' }));
  }

  if (req.method === 'GET' && url.pathname === '/api/classrooms/state') {
    const code = safeText(url.searchParams.get('code'), 12).toUpperCase();
    const room = getRoom(code);
    if (!room) return sendJson(res, 404, { error: 'Sala não encontrada ou expirada.' });
    const role = url.searchParams.get('role');
    if (role === 'teacher') {
      if (!teacherForRequest(room, req)) return sendJson(res, 403, { error: 'Acesso do professor inválido.' });
      return sendJson(res, 200, buildTeacherRoomState(room));
    }
    if (role === 'student') {
      const student = findStudentForRequest(room, req);
      if (!student) return sendJson(res, 403, { error: 'Acesso do aluno inválido. Entre novamente pelo link da sala.' });
      return sendJson(res, 200, buildStudentRoomState(room, student));
    }
    return sendJson(res, 400, { error: 'Perfil da sala inválido.' });
  }

  if (req.method === 'POST' && url.pathname === '/api/classrooms/activity/start') {
    return readJson(req, 120_000).then(body => {
      const room = getRoom(safeText(body.code, 12).toUpperCase());
      if (!room) return sendJson(res, 404, { error: 'Sala não encontrada ou expirada.' });
      if (!teacherForRequest(room, req, body)) return sendJson(res, 403, { error: 'Somente o professor desta sala pode iniciar uma atividade.' });
      const subject = ALLOWED_SUBJECTS.has(body.subject) ? body.subject : null;
      if (!subject) return sendJson(res, 400, { error: 'Matéria inválida.' });
      const questionsByAge = {};
      for (const age of ALLOWED_AGES) {
        const raw = Array.isArray(body.questionsByAge?.[age]) ? body.questionsByAge[age].slice(0, 8) : [];
        questionsByAge[age] = raw.map(normalizeRoomQuestion).filter(Boolean);
      }
      if (!['5-6', '7-9', '10-12'].every(age => questionsByAge[age].length > 0)) return sendJson(res, 400, { error: 'Não foi possível preparar perguntas para todas as faixas etárias.' });
      for (const student of Object.values(room.students)) student.answers = {};
      room.activity = { id: randomToken(10), subject, questionsByAge, questionIndex: 0, status: 'active', revealed: false, startedAt: new Date().toISOString() };
      persistClassrooms();
      return sendJson(res, 200, { ok: true, subject, total: questionsByAge['7-9'].length });
    }).catch(error => sendJson(res, error.status || 400, { error: error.message || 'Não foi possível iniciar a atividade.' }));
  }

  if (req.method === 'POST' && url.pathname === '/api/classrooms/control') {
    return readJson(req, 10_000).then(body => {
      const room = getRoom(safeText(body.code, 12).toUpperCase());
      if (!room) return sendJson(res, 404, { error: 'Sala não encontrada ou expirada.' });
      if (!teacherForRequest(room, req, body)) return sendJson(res, 403, { error: 'Somente o professor pode controlar esta atividade.' });
      const activity = room.activity;
      if (body.action === 'close') {
        room.status = 'closed';
        if (activity) activity.status = 'finished';
        persistClassrooms();
        return sendJson(res, 200, { ok: true, status: 'closed' });
      }
      if (!activity) return sendJson(res, 409, { error: 'Ainda não existe uma atividade iniciada.' });
      if (body.action === 'pause' && activity.status === 'active') activity.status = 'paused';
      else if (body.action === 'resume' && activity.status === 'paused') activity.status = 'active';
      else if (body.action === 'reveal' && activity.status !== 'finished') activity.revealed = true;
      else if (body.action === 'next' && activity.revealed && activity.status !== 'finished') {
        const total = Math.max(...Object.values(activity.questionsByAge).map(x => x.length));
        if (activity.questionIndex + 1 >= total) activity.status = 'finished';
        else { activity.questionIndex += 1; activity.revealed = false; }
      } else if (body.action === 'finish') activity.status = 'finished';
      else return sendJson(res, 409, { error: 'Ação não permitida neste momento. Revele a resposta antes de avançar.' });
      activity.updatedAt = new Date().toISOString();
      persistClassrooms();
      return sendJson(res, 200, { ok: true, status: activity.status, revealed: activity.revealed, questionIndex: activity.questionIndex });
    }).catch(error => sendJson(res, error.status || 400, { error: error.message || 'Não foi possível controlar a atividade.' }));
  }

  if (req.method === 'POST' && url.pathname === '/api/classrooms/answer') {
    return readJson(req, 10_000).then(body => {
      const room = getRoom(safeText(body.code, 12).toUpperCase());
      if (!room || room.status !== 'open') return sendJson(res, 404, { error: 'Sala não encontrada ou encerrada.' });
      const student = findStudentForRequest(room, req, body);
      if (!student) return sendJson(res, 403, { error: 'Acesso do aluno inválido.' });
      const activity = room.activity;
      if (!activity || activity.status !== 'active') return sendJson(res, 409, { error: 'A atividade não está recebendo respostas neste momento.' });
      if (activity.revealed) return sendJson(res, 409, { error: 'O professor já revelou a resposta desta pergunta.' });
      const question = roomSubjectQuestion(activity, student.age);
      if (!question) return sendJson(res, 409, { error: 'Não existe pergunta para a sua faixa etária.' });
      const index = String(activity.questionIndex);
      if (student.answers[index]) return sendJson(res, 409, { error: 'Sua resposta já foi registrada. Aguarde o professor.' });
      const selected = safeText(body.selected, 100);
      if (!question.options.includes(selected)) return sendJson(res, 400, { error: 'Escolha uma das alternativas apresentadas.' });
      student.answers[index] = { selected, correct: selected === question.answer, answeredAt: new Date().toISOString() };
      persistClassrooms();
      return sendJson(res, 201, { ok: true, recorded: true });
    }).catch(error => sendJson(res, error.status || 400, { error: error.message || 'Não foi possível registrar a resposta.' }));
  }

  return sendJson(res, 404, { error: 'Rota de sala não encontrada.' });
}

function sendJson(res, status, data) {
  const body = JSON.stringify(data);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Content-Length': Buffer.byteLength(body),
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(body);
}

function allowedOrigin(req) {
  const origin = req.headers.origin;
  if (!origin) return true; // command-line health checks
  return requestOriginAllowed(req);
}

function isRateLimited(req) {
  const ip = req.socket.remoteAddress || 'local';
  const now = Date.now();
  const previous = rateLimits.get(ip) || { start: now, count: 0 };
  if (now - previous.start >= 60_000) {
    previous.start = now;
    previous.count = 0;
  }
  previous.count += 1;
  rateLimits.set(ip, previous);
  return previous.count > MAX_REQUESTS_PER_MINUTE;
}

function isGlobalTtsRateLimited() {
  const now = Date.now();
  if (now - ttsHourStartedAt >= 60 * 60 * 1000) {
    ttsHourStartedAt = now;
    ttsHourCount = 0;
  }
  ttsHourCount += 1;
  return ttsHourCount > MAX_TTS_REQUESTS_PER_HOUR;
}

function readJson(req, limit = 12_000) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', chunk => {
      size += chunk.length;
      if (size > limit) {
        reject(Object.assign(new Error('Texto muito grande.'), { status: 413 }));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => {
      try { resolve(JSON.parse(Buffer.concat(chunks).toString('utf8'))); }
      catch { reject(Object.assign(new Error('Pedido inválido.'), { status: 400 })); }
    });
    req.on('error', reject);
  });
}

function extractAudio(payload) {
  if (typeof payload?.output_audio?.data === 'string') return payload.output_audio.data;
  let result = '';
  for (const step of (Array.isArray(payload?.steps) ? payload.steps : [])) {
    if (step?.type !== 'model_output' || !Array.isArray(step.content)) continue;
    for (const part of step.content) {
      if ((part?.type === 'audio' || part?.type === 'inline_data') && typeof part.data === 'string') result = part.data;
    }
  }
  return result;
}

async function createSpeech(text, character) {
  const profile = VOICES[character] || VOICES.narrator;
  const payload = {
    model: MODEL,
    input: [{
      type: 'user_input',
      content: [{
        type: 'text',
        text,
        annotations: [{ type: 'speech_metadata', style: profile.style }]
      }]
    }],
    response_format: { type: 'audio' },
    generation_config: { speech_config: [{ voice: profile.voice }] }
  };

  const response = await fetch('https://generativelanguage.googleapis.com/v1beta/interactions', {
    method: 'POST',
    headers: {
      'x-goog-api-key': API_KEY,
      'Content-Type': 'application/json'
    },
    body: JSON.stringify(payload),
    signal: AbortSignal.timeout(50_000)
  });

  const data = await response.json().catch(() => ({}));
  if (!response.ok) {
    const googleMessage = data?.error?.message || '';
    const error = new Error(response.status === 429
      ? 'O limite de uso da voz IA foi atingido. Tente novamente mais tarde.'
      : response.status === 400
        ? 'A solicitação de voz foi recusada. Confira se a chave e o acesso ao modelo estão corretos.'
        : 'O serviço de voz IA não respondeu corretamente.');
    error.upstreamStatus = response.status;
    error.debugMessage = googleMessage.slice(0, 500);
    throw error;
  }

  const audioBase64 = extractAudio(data);
  if (!audioBase64) throw new Error('A IA não retornou um áudio válido.');
  const audio = Buffer.from(audioBase64, 'base64');
  if (!audio.length || audio.length > 15 * 1024 * 1024) throw new Error('O arquivo de voz retornado não é válido.');
  return audio;
}

async function handleTts(req, res) {
  if (!allowedOrigin(req)) return sendJson(res, 403, { error: 'Origem não permitida.' });
  if (!API_KEY) return sendJson(res, 503, { error: 'Voz IA ainda não configurada. Adicione sua chave Gemini ao arquivo .env.' });
  if (isRateLimited(req) || isGlobalTtsRateLimited()) return sendJson(res, 429, { error: 'Limite de uso da voz IA atingido. Tente novamente mais tarde.' });

  let body;
  try { body = await readJson(req); }
  catch (error) { return sendJson(res, error.status || 400, { error: error.message }); }

  const text = typeof body.text === 'string' ? body.text.replace(/\s+/g, ' ').trim() : '';
  const character = typeof body.character === 'string' && VOICES[body.character] ? body.character : 'narrator';
  if (!text) return sendJson(res, 400, { error: 'Não há texto para narrar.' });
  if (text.length > 1100) return sendJson(res, 413, { error: 'A fala é longa demais. Divida o texto em partes menores.' });

  const cacheKey = crypto.createHash('sha256').update(character + '\0' + text).digest('hex');
  const cached = audioCache.get(cacheKey);
  if (cached) {
    res.writeHead(200, { 'Content-Type': 'audio/wav', 'Content-Length': cached.length, 'Cache-Control': 'private, max-age=0', 'X-Content-Type-Options': 'nosniff', 'X-TTS-Cache': 'HIT' });
    return res.end(cached);
  }

  try {
    const audio = await createSpeech(text, character);
    audioCache.set(cacheKey, audio);
    if (audioCache.size > MAX_CACHE) audioCache.delete(audioCache.keys().next().value);
    res.writeHead(200, { 'Content-Type': 'audio/wav', 'Content-Length': audio.length, 'Cache-Control': 'private, max-age=0', 'X-Content-Type-Options': 'nosniff', 'X-TTS-Cache': 'MISS' });
    res.end(audio);
  } catch (error) {
    console.error('[voz IA]', error.upstreamStatus || '', error.message, error.debugMessage || '');
    sendJson(res, error.upstreamStatus === 429 ? 429 : 502, { error: error.message || 'Falha ao gerar áudio.' });
  }
}

function serveStatic(req, res, pathname) {
  let decoded;
  try { decoded = decodeURIComponent(pathname); }
  catch { return sendJson(res, 400, { error: 'Caminho inválido.' }); }

  if (decoded === '/' || decoded === '/index.html') decoded = '/index.html';
  // Only the game page and its local images are public. .env and server files are never served.
  if (!(decoded === '/index.html' || decoded.startsWith('/assets/'))) return sendJson(res, 404, { error: 'Arquivo não encontrado.' });
  if (decoded.includes('..') || decoded.includes('\\') || decoded.startsWith('/assets/.')) return sendJson(res, 400, { error: 'Caminho inválido.' });

  const filename = path.resolve(ROOT, '.' + decoded);
  if (!filename.startsWith(path.resolve(ROOT) + path.sep) && filename !== path.join(ROOT, 'index.html')) return sendJson(res, 403, { error: 'Acesso negado.' });
  fs.readFile(filename, (error, data) => {
    if (error) return sendJson(res, 404, { error: 'Arquivo não encontrado.' });
    const type = mimeTypes[path.extname(filename).toLowerCase()] || 'application/octet-stream';
    res.writeHead(200, { 'Content-Type': type, 'Content-Length': data.length, 'X-Content-Type-Options': 'nosniff', 'Cache-Control': 'no-cache' });
    res.end(data);
  });
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, `http://${req.headers.host || HOST + ':' + PORT}`);
  if (req.method === 'GET' && url.pathname === '/api/status') {
    return sendJson(res, 200, { aiVoiceEnabled: Boolean(API_KEY), model: MODEL, classroomEnabled: true, publicBaseUrl: process.env.PUBLIC_BASE_URL || null, storagePathConfigured: Boolean(process.env.DATA_DIR) });
  }
  if (url.pathname.startsWith('/api/classrooms')) return handleClassroomApi(req, res, url);
  if (req.method === 'POST' && url.pathname === '/api/tts') return handleTts(req, res);
  if (req.method === 'GET' && !url.pathname.startsWith('/api/')) return serveStatic(req, res, url.pathname);
  sendJson(res, 404, { error: 'Rota não encontrada.' });
});

server.listen(PORT, HOST, () => {
  console.log(`Mundo do Saber disponível na porta ${PORT} (host ${HOST}).`);
  console.log(API_KEY ? `Voz IA ativada (${MODEL}).` : 'Voz IA ainda não configurada. O jogo usará a voz do aparelho.');
  console.log('Salas online habilitadas. Use a URL pública do serviço para compartilhar com alunos pela internet.');
  console.log('Mantenha esta janela aberta enquanto jogar. Ctrl+C encerra o servidor.');
});

server.on('error', error => {
  console.error('Não foi possível iniciar o servidor local:', error.message);
  process.exitCode = 1;
});