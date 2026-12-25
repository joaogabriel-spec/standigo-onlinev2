// Servidor do multiplayer do Standigo e do Swordigo Online.
// Nao precisa instalar nada alem do Node (18 ou mais novo):  node server.js
// Ele repassa mensagens entre os jogadores de uma sala. As salas somem quando esvaziam.
// Contas e progresso ficam num banco Redis da Upstash. Sem ele configurado, tudo funciona, menos as contas.
'use strict';
const http = require('http');
const crypto = require('crypto');
const zlib = require('zlib');

const PORT = process.env.PORT || 8080;
const GAMES = [2, 102, 3];    // versoes aceitas. Uma nao ve as salas da outra. 3 = Swordigo Online com a casa dos portais
const PORTALS = 3;            // a partir desta, cada um entra e sai das partidas quando quer: lugar 0 = vila, 1 a 3 = modo de jogo
// Dono do servidor: entra no jogo com e-mail e senha.
// Aqui fica so a impressao do e-mail. A senha fica fora do codigo: no Render, em Environment, crie SENHA_DONO.
const sha = (t) => crypto.createHash('sha256').update(t).digest('hex');
const OWNER_EMAIL = 'd8e3fd5ff7b82c30a541d9e158e12bbe67fd03d64ac4c961693a9a6092ca1b97';
const OWNER_PASSWORD = (process.env.SENHA_DONO || '').trim();
// Mais donos: no Render, crie DONOS com os outros e-mails, separados por virgula. Todos usam a mesma SENHA_DONO.
const OWNERS = new Map([OWNER_EMAIL, ...(process.env.DONOS || '').split(/[\s,;]+/).filter((e) => e.includes('@')).map((e) => sha(e.toLowerCase()))]
  .map((e) => [e, OWNER_PASSWORD ? sha(e + ':' + OWNER_PASSWORD) : '']));      // e-mail (impressao) -> chave
const isOwnerKey = (key) => !!OWNER_PASSWORD && [...OWNERS.values()].some((k) => crypto.timingSafeEqual(Buffer.from(sha(k)), Buffer.from(sha(key))));
// Banco das contas. No Render, em Environment: UPSTASH_REDIS_REST_URL e UPSTASH_REDIS_REST_TOKEN
const DB_URL = (process.env.UPSTASH_REDIS_REST_URL || '').trim().replace(/\/+$/, '');
const DB_TOKEN = (process.env.UPSTASH_REDIS_REST_TOKEN || '').trim();
const HAS_DB = /^https?:\/\//.test(DB_URL) && !!DB_TOKEN;
const MAX_SAVE = 120000;      // tamanho maximo do progresso de um jogador, em bytes
async function db(...command) {
  const answer = await fetch(DB_URL, { method: 'POST', headers: { Authorization: 'Bearer ' + DB_TOKEN }, body: JSON.stringify(command), signal: AbortSignal.timeout(9000) });
  const body = await answer.json();
  if (!answer.ok || body.error) throw new Error('banco: ' + (body.error || answer.status));
  return body.result;
}
const MAX_PLAYERS = 8;        // por sala (o dono da sala escolhe de 2 a 8)
const MAX_MESSAGE = 400;      // bytes
const MAX_RATE = 150;         // mensagens por segundo, por jogador
const MAX_PER_IP = 16;
const MAX_CLIENTS = 400;
const LETTERS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';   // sem I, O, 0 e 1, que confundem

const rooms = new Map();      // codigo -> sala
const perIp = new Map();
let clients = 0;

function newCode() {
  for (;;) {
    let code = '';
    for (let i = 0; i < 5; i++) code += LETTERS[crypto.randomInt(LETTERS.length)];
    if (!rooms.has(code)) return code;
  }
}

// texto curto que vem do jogo: tira o que nao aparece na tela
function text(b, max) { return Buffer.from(b.filter((x) => x >= 32)).subarray(0, max).toString('latin1'); }

function newRoom(game, isPublic, name, max, password) {
  const room = { game, code: newCode(), isPublic, name, max, password, mode: 0, started: false, host: -1, slots: new Array(MAX_PLAYERS).fill(null) };
  rooms.set(room.code, room);
  return room;
}

function count(room) { return room.slots.filter(Boolean).length; }

function frame(op, data) {
  const n = data.length;
  const head = n < 126 ? Buffer.from([0x80 | op, n]) : Buffer.from([0x80 | op, 126, n >> 8, n & 255]);
  return Buffer.concat([head, data]);
}

function send(c, data) {
  if (c.closed) return;
  // quem esta com a conexao entupida perde quadros em vez de acumular atraso
  if (c.socket.writableLength > 64 * 1024) { if (c.socket.writableLength > 512 * 1024) drop(c); return; }
  c.socket.write(frame(2, data));
}

function sendRoom(room) {
  const list = [];
  room.slots.forEach((c, id) => { if (c) { const name = Buffer.from(c.name, 'latin1'); list.push(Buffer.from([id, c.character, name.length]), name); } });
  const people = Buffer.concat(list);
  const owner = room.slots.findIndex((c) => c && c.owner);
  const places = Buffer.from(room.slots.filter(Boolean).map((c) => c.place));
  room.slots.forEach((c, id) => {
    if (!c) return;
    // sala sem lider: jogos antigos nao conhecem isso, entao recebem o primeiro da lista
    const host = room.host >= 0 ? room.host : c.modern ? 255 : room.slots.findIndex(Boolean);
    const head = Buffer.from([2, id, host, room.mode, room.started ? 1 : 0, room.isPublic ? 1 : 0]);
    const title = Buffer.from(room.name, 'latin1');
    const tail = Buffer.from([room.max, room.password ? 1 : 0, title.length]);
    send(c, Buffer.concat([head, Buffer.from(room.code, 'latin1'), Buffer.from([count(room)]), people, tail, title, Buffer.from([c.owner ? id : owner < 0 ? 255 : owner]), room.game >= PORTALS ? places : Buffer.alloc(0)]));
  });
}

function leave(c) {
  const room = c.room;
  if (!room) return;
  room.slots[c.id] = null;
  c.room = null;
  if (count(room) === 0) {
    if (room.fixed) { room.host = -1; room.started = false; room.mode = 0; } else rooms.delete(room.code);
    return;
  }
  if (room.host === c.id) room.host = -1;                                  // o lider saiu: a sala fica livre
  sendRoom(room);
}

// lista das salas publicas, as que tem lugar primeiro
function sendList(c) {
  const list = [...rooms.values()].filter((r) => r.isPublic && r.game === c.game);
  list.sort((a, b) => (b.fixed ? 1 : 0) - (a.fixed ? 1 : 0) || (count(a) >= a.max) - (count(b) >= b.max) || count(b) - count(a));
  const parts = [Buffer.from([10, Math.min(list.length, 12)])];
  for (const r of list.slice(0, 12)) {
    const title = Buffer.from(r.name, 'latin1');
    parts.push(Buffer.from(r.code, 'latin1'), Buffer.from([count(r), r.max, r.mode, r.password ? 1 : 0, r.started ? 1 : 0, title.length]), title);
  }
  send(c, Buffer.concat(parts));
}

// pedido de entrada: tipo 0 = qualquer sala aberta, 1 = criar(privada, limite, nome, senha), 2 = codigo(codigo, senha)
function join(c, m) {
  const kind = m[1];
  leave(c);
  let room = null;
  if (kind === 1) {
    if (m.length < 6) return;
    const n = m[4];
    const p = m[5 + n] || 0;
    const max = Math.min(MAX_PLAYERS, Math.max(2, m[3]));
    room = newRoom(c.game, !m[2], text(m.subarray(5, 5 + n), 16) || c.name || '-', max, text(m.subarray(6 + n, 6 + n + p), 12));
  } else if (kind === 2) {
    room = rooms.get(m.subarray(2, 7).toString('latin1').toUpperCase()) || null;
    if (!room || room.game !== c.game) return send(c, Buffer.from([3, 2]));                        // nao existe
    if (count(room) >= room.max) return send(c, Buffer.from([3, 1]));      // cheia
    if (room.password) {
      const given = text(m.subarray(8, 8 + (m[7] || 0)), 12);
      if (given !== room.password) {
        if (given && ++c.tries > 10) return drop(c);                       // tentando adivinhar
        return send(c, Buffer.from([3, 4]));                               // senha errada
      }
    }
  } else {
    // sala livre mais cheia que ainda tem lugar, para juntar as pessoas
    for (const r of rooms.values()) {
      if (r.game === c.game && r.isPublic && !r.password && count(r) < r.max && (!room || count(r) > count(room))) room = r;
    }
    if (!room) room = newRoom(c.game, true, c.name || '-', MAX_PLAYERS, '');
  }
  c.id = room.slots.indexOf(null);
  c.place = 0;
  c.room = room;
  room.slots[c.id] = c;
  if (kind === 1) room.host = c.id;                                        // lidera quem criou a sala; na livre, ninguem
  sendRoom(room);
}

// quem pode escolher o modo e comecar: o dono do servidor, o lider da sala, ou qualquer um se ela nao tem lider
function leads(c, room) { return c.owner || room.host === c.id || room.host < 0; }
// parar a partida e tirar gente mexe com os outros: so o dono ou o lider
function rules(c, room) { return c.owner || room.host === c.id; }

function relay(c, body, target) {
  const room = c.room;
  const data = Buffer.concat([Buffer.from([7, c.id]), body]);
  if (target === undefined) room.slots.forEach((o) => { if (o && o !== c && o.place === c.place) send(o, data); });
  else if (room.slots[target] && room.slots[target] !== c && room.slots[target].place === c.place) send(room.slots[target], data);
}

// ---------- contas. O jogo manda so impressoes: sha256(e-mail) e sha256(impressao do e-mail : senha). Nunca o e-mail nem a senha.
// 16 entrar(1 criar, 2 entrar; e-mail 64; chave 64) -> [16, resposta, tem banco, versao u32, tamanho u32, e o dono]
// respostas: 1 entrou, 2 criou, 3 errado, 4 ja existe, 5 sem banco, 6 dono sem senha no Render, 7 muitas tentativas ou banco fora do ar, 8 abriu em outro celular
const sessions = new Map();   // e-mail -> conexao que esta usando a conta
const attempts = new Map();   // endereco -> [hora, erros, contas criadas]
function tries(ip) {
  const hour = Math.floor(Date.now() / 3600000);
  let t = attempts.get(ip);
  if (!t || t[0] !== hour) { if (attempts.size > 5000) attempts.clear(); attempts.set(ip, t = [hour, 0, 0]); }
  return t;
}
const scrypt = (key, salt) => new Promise((ok, no) => crypto.scrypt(key, salt, 32, (e, r) => (e ? no(e) : ok(r))));
function u32(n) { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0); return b; }
function answer(c, code) {
  const s = c.save;
  send(c, Buffer.concat([Buffer.from([16, code, HAS_DB ? 1 : 0]), u32(s ? s.rev : 0), u32(s ? s.data.length : 0), Buffer.from([c.owner ? 1 : 0])]));
}
async function account(c, m) {
  if (c.busy || m.length !== 130) return;
  const kind = m[1];
  const email = m.subarray(2, 66).toString('latin1');
  const key = m.subarray(66, 130).toString('latin1');
  if (!/^[0-9a-f]{64}$/.test(email) || !/^[0-9a-f]{64}$/.test(key)) return;
  const t = tries(c.ip);
  if (t[1] >= 20) return answer(c, 7);
  c.busy = true;
  try {
    const boss = OWNERS.has(email);
    let code = 1;
    if (boss) {
      if (!OWNER_PASSWORD) return answer(c, 6);
      if (!crypto.timingSafeEqual(Buffer.from(key), Buffer.from(OWNERS.get(email)))) { t[1]++; return answer(c, 3); }
    } else {
      if (!HAS_DB) return answer(c, 5);
      const saved = JSON.parse((await db('GET', 'conta:' + email)) || 'null');
      if (kind === 1) {
        if (saved) return answer(c, 4);
        if (t[2] >= 10) return answer(c, 7);
        const salt = crypto.randomBytes(16);
        const hash = await scrypt(key, salt);
        if (!(await db('SET', 'conta:' + email, JSON.stringify({ sal: salt.toString('base64'), chave: hash.toString('base64'), criada: new Date().toISOString().slice(0, 10) }), 'NX'))) return answer(c, 4);
        t[2]++;
        code = 2;
      } else {
        const good = saved && crypto.timingSafeEqual(await scrypt(key, Buffer.from(saved.sal, 'base64')), Buffer.from(saved.chave, 'base64'));
        if (!good) { t[1]++; return answer(c, 3); }
      }
    }
    let save = null;
    if (HAS_DB && code === 1) {
      const s = JSON.parse((await db('GET', 'jogo:' + email)) || 'null');
      if (s) save = { rev: s.v, data: zlib.gunzipSync(Buffer.from(s.d, 'base64'), { maxOutputLength: MAX_SAVE }) };
    }
    if (c.closed) return;
    signOut(c);
    const other = sessions.get(email);
    if (other && other !== c) { signOut(other); answer(other, 8); if (other.room) sendRoom(other.room); }
    c.email = email;
    c.save = save;
    c.owner = boss;
    sessions.set(email, c);
    answer(c, code);
    if (c.room) sendRoom(c.room);
  } catch (e) {
    console.log('conta:', e.message);
    answer(c, 7);
  } finally { c.busy = false; }
}
function signOut(c) {
  if (c.email && sessions.get(c.email) === c) sessions.delete(c.email);
  c.email = null; c.save = null; c.upload = null; c.owner = false;
}
// 17 guardar o progresso, em pedacos: [17, posicao u32, total u32, dados] -> [17, deu certo, versao u32]
async function keep(c, m) {
  const no = () => { c.upload = null; send(c, Buffer.concat([Buffer.from([17, 0]), u32(0)])); };
  if (m.length < 10) return;
  if (!c.email || !HAS_DB || c.saving) return no();
  const at = m.readUInt32LE(1);
  const total = m.readUInt32LE(5);
  if (total < 1 || total > MAX_SAVE) return no();
  if (at === 0) c.upload = { total, parts: [], n: 0 };
  const u = c.upload;
  if (!u) return;
  const part = Buffer.from(m.subarray(9));
  if (u.total !== total || u.n !== at || at + part.length > total) return no();
  u.parts.push(part);
  u.n += part.length;
  if (u.n < total) return;
  c.upload = null;
  const data = Buffer.concat(u.parts);
  const email = c.email;
  const rev = (c.save ? c.save.rev : 0) + 1;
  c.saving = true;
  try {
    await db('SET', 'jogo:' + email, JSON.stringify({ v: rev, d: zlib.gzipSync(data).toString('base64') }));
    if (c.email === email) c.save = { rev, data };
    send(c, Buffer.concat([Buffer.from([17, 1]), u32(rev)]));
  } catch (e) {
    console.log('progresso:', e.message);
    no();
  } finally { c.saving = false; }
}
// 18 buscar o progresso a partir de uma posicao -> varios [18, posicao u32, dados]; o jogo pede o resto quando estes chegarem
function give(c, m) {
  if (m.length < 5 || !c.save) return;
  let at = m.readUInt32LE(1);
  for (let i = 0; i < 24 && at < c.save.data.length; i++, at += 380) send(c, Buffer.concat([Buffer.from([18]), u32(at), c.save.data.subarray(at, at + 380)]));
}

function message(c, m) {
  if (m.length === 0) return;
  const type = m[0];
  if (type === 1 && m.length >= 3) {
    if (!GAMES.includes(m[1])) return send(c, Buffer.from([3, 3]));
    if (c.room && c.game !== m[1]) return;
    c.game = m[1];
    c.character = m[2] % 3;
    c.name = text(m.subarray(3), 12);
    c.hello = true;
    return send(c, Buffer.from([1, c.game]));
  }
  if (!c.hello) return;
  if (type === 13) {                                                       // jogo novo; pode trazer a chave do dono
    c.modern = true;
    const given = m.subarray(2, 2 + (m[1] || 0)).toString('latin1');
    if (!given) return;
    if (tries(c.ip)[1] >= 20) return drop(c);
    if (!OWNER_PASSWORD) return send(c, Buffer.from([13, 2]));                  // ainda sem senha no Render
    c.owner = given.length === 64 && isOwnerKey(given);
    if (!c.owner) { tries(c.ip)[1]++; if (++c.tries > 5) return drop(c); }
    send(c, Buffer.from([13, c.owner ? 1 : 0]));
    if (c.room) sendRoom(c.room);
    return;
  }
  if (type === 16) return account(c, m);
  if (type === 17) return keep(c, m);
  if (type === 18) return give(c, m);
  if (type === 2 && m.length >= 2) return join(c, m);
  if (type === 10) return sendList(c);
  const room = c.room;
  if (type === 9) return send(c, m);
  if (!room) return;
  if (type === 3 && m.length > 1) { c.character = m[1] % 3; sendRoom(room); }
  else if (type === 15 && m.length > 1 && room.game >= PORTALS) {           // passou por um portal, ou voltou para a vila
    if (m[1] > 3 || m[1] === c.place) return;
    c.place = m[1];
    sendRoom(room);
  }
  else if (type === 7 && m.length > 1) relay(c, m.subarray(1));
  else if (type === 8 && m.length > 2) relay(c, m.subarray(2), m[1]);
  else if (type === 4 && m.length > 1 && room.game < PORTALS && leads(c, room) && !room.started) { room.mode = m[1] % 3; sendRoom(room); }
  else if (type === 5 && room.game < PORTALS && leads(c, room) && !room.started) {
    room.started = true;
    sendRoom(room);
    room.slots.forEach((o) => { if (o) send(o, Buffer.from([4, room.mode])); });
  }
  else if (type === 12 && (rules(c, room) || count(room) === 1) && room.started) { room.started = false; sendRoom(room); }   // todos de volta a vila
  else if (type === 6) leave(c);
  else if (type === 11 && m.length > 1 && rules(c, room) && m[1] !== c.id && room.slots[m[1]] && !room.slots[m[1]].owner) {
    const out = room.slots[m[1]];
    leave(out);
    send(out, Buffer.from([3, 5]));                                        // o dono tirou da sala
  }
}

function drop(c) {
  if (c.closed) return;
  c.closed = true;
  clients--;
  const left = (perIp.get(c.ip) || 1) - 1;
  if (left > 0) perIp.set(c.ip, left); else perIp.delete(c.ip);
  leave(c);
  signOut(c);
  c.socket.destroy();
}

function data(c, chunk) {
  c.buffer = c.buffer.length ? Buffer.concat([c.buffer, chunk]) : chunk;
  while (!c.closed && c.buffer.length >= 2) {
    const b = c.buffer;
    const op = b[0] & 15;
    let n = b[1] & 127;
    let at = 2;
    if (!(b[0] & 128) || !(b[1] & 128) || n === 127) return drop(c);
    if (n === 126) { if (b.length < 4) return; n = b.readUInt16BE(2); at = 4; }
    if (n > MAX_MESSAGE) return drop(c);
    if (b.length < at + 4 + n) return;
    const mask = b.subarray(at, at + 4);
    const body = Buffer.from(b.subarray(at + 4, at + 4 + n));
    for (let i = 0; i < n; i++) body[i] ^= mask[i & 3];
    c.buffer = b.subarray(at + 4 + n);
    c.seen = Date.now();
    if (op === 8) return drop(c);
    if (op === 9) { c.socket.write(frame(10, body)); continue; }
    if (op !== 2) continue;
    const second = Math.floor(c.seen / 1000);
    if (second !== c.second) { c.second = second; c.rate = 0; }
    if (++c.rate > MAX_RATE) { if (c.rate > MAX_RATE * 4) return drop(c); continue; }
    message(c, body);
  }
}

const server = http.createServer((req, res) => {
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end(`Servidor do Standigo e do Swordigo Online no ar. Jogadores: ${clients}. Salas: ${rooms.size}.\n`
    + `Contas: ${HAS_DB ? 'ligadas' : 'desligadas (falta o banco no Render)'}. E-mails de dono: ${OWNERS.size}. Dono: ${OWNER_PASSWORD ? 'pronto' : 'falta a SENHA_DONO no Render'}.\n`);
});

server.on('upgrade', (req, socket, head) => {
  const key = req.headers['sec-websocket-key'];
  // atras de um site de hospedagem, o ultimo endereco da lista e o que o proprio site viu
  const list = String(req.headers['x-forwarded-for'] || '').split(',');
  const ip = list[list.length - 1].trim() || socket.remoteAddress || '?';
  if (!key || clients >= MAX_CLIENTS || (perIp.get(ip) || 0) >= MAX_PER_IP) return socket.destroy();
  const accept = crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  socket.setNoDelay(true);
  clients++;
  perIp.set(ip, (perIp.get(ip) || 0) + 1);
  const c = { socket, ip, buffer: Buffer.alloc(0), name: '', character: 0, hello: false, room: null, id: -1, place: 0, closed: false, seen: Date.now(), second: 0, rate: 0, tries: 0 };
  all.add(c);
  socket.on('data', (chunk) => data(c, chunk));
  socket.on('end', () => drop(c));
  socket.on('error', () => drop(c));
  socket.on('close', () => { drop(c); all.delete(c); });
  if (head.length) data(c, head);
});

// sala fixa: sempre aberta, sem senha e sem dono certo. O botao "Jogar agora" cai nela
GAMES.forEach((game, i) => {
  const free = newRoom(game, true, 'SALA LIVRE', MAX_PLAYERS, '');
  rooms.delete(free.code);
  free.code = ['LIVRE', 'LIVR2', 'VILA1'][i];
  free.fixed = true;
  rooms.set(free.code, free);
});

const all = new Set();
setInterval(() => {
  const now = Date.now();
  for (const c of all) {
    if (c.closed) all.delete(c);
    else if (now - c.seen > 30000) drop(c);
    else c.socket.write(frame(9, Buffer.from('p')));
  }
}, 10000).unref();

server.listen(PORT, () => console.log('Servidor do Standigo e do Swordigo Online na porta ' + server.address().port));
