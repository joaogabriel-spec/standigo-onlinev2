// Servidor do multiplayer do Standigo.
// Nao precisa instalar nada alem do Node (18 ou mais novo):  node server.js
// Ele so repassa mensagens entre os jogadores de uma sala. Nao guarda dados: tudo some quando a sala esvazia.
'use strict';
const http = require('http');
const crypto = require('crypto');

const PORT = process.env.PORT || 8080;
const VERSION = 2;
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

function newRoom(isPublic, name, max, password) {
  const room = { code: newCode(), isPublic, name, max, password, mode: 0, started: false, host: -1, slots: new Array(MAX_PLAYERS).fill(null) };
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
  room.slots.forEach((c, id) => {
    if (!c) return;
    const head = Buffer.from([2, id, room.host, room.mode, room.started ? 1 : 0, room.isPublic ? 1 : 0]);
    const title = Buffer.from(room.name, 'latin1');
    const tail = Buffer.from([room.max, room.password ? 1 : 0, title.length]);
    send(c, Buffer.concat([head, Buffer.from(room.code, 'latin1'), Buffer.from([count(room)]), people, tail, title]));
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
  if (room.host === c.id) room.host = room.slots.findIndex(Boolean);
  sendRoom(room);
}

// lista das salas publicas, as que tem lugar primeiro
function sendList(c) {
  const list = [...rooms.values()].filter((r) => r.isPublic);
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
    room = newRoom(!m[2], text(m.subarray(5, 5 + n), 16) || c.name || '-', max, text(m.subarray(6 + n, 6 + n + p), 12));
  } else if (kind === 2) {
    room = rooms.get(m.subarray(2, 7).toString('latin1').toUpperCase()) || null;
    if (!room) return send(c, Buffer.from([3, 2]));                        // nao existe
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
      if (r.isPublic && !r.password && count(r) < r.max && (!room || count(r) > count(room))) room = r;
    }
    if (!room) room = newRoom(true, c.name || '-', MAX_PLAYERS, '');
  }
  c.id = room.slots.indexOf(null);
  c.room = room;
  room.slots[c.id] = c;
  if (room.host < 0) room.host = c.id;
  sendRoom(room);
}

function relay(c, body, target) {
  const room = c.room;
  const data = Buffer.concat([Buffer.from([7, c.id]), body]);
  if (target === undefined) room.slots.forEach((o) => { if (o && o !== c) send(o, data); });
  else if (room.slots[target] && room.slots[target] !== c) send(room.slots[target], data);
}

function message(c, m) {
  if (m.length === 0) return;
  const type = m[0];
  if (type === 1 && m.length >= 3) {
    if (m[1] !== VERSION) return send(c, Buffer.from([3, 3]));
    c.character = m[2] % 3;
    c.name = text(m.subarray(3), 12);
    c.hello = true;
    return send(c, Buffer.from([1, VERSION]));
  }
  if (!c.hello) return;
  if (type === 2 && m.length >= 2) return join(c, m);
  if (type === 10) return sendList(c);
  const room = c.room;
  if (type === 9) return send(c, m);
  if (!room) return;
  if (type === 3 && m.length > 1) { c.character = m[1] % 3; sendRoom(room); }
  else if (type === 4 && m.length > 1 && room.host === c.id && !room.started) { room.mode = m[1] % 3; sendRoom(room); }
  else if (type === 5 && room.host === c.id) {
    room.started = true;
    sendRoom(room);
    room.slots.forEach((o) => { if (o) send(o, Buffer.from([4, room.mode])); });
  }
  else if (type === 12 && room.host === c.id && room.started) { room.started = false; sendRoom(room); }   // todos de volta a vila
  else if (type === 6) leave(c);
  else if (type === 11 && m.length > 1 && room.host === c.id && m[1] !== c.id && room.slots[m[1]]) {
    const out = room.slots[m[1]];
    leave(out);
    send(out, Buffer.from([3, 5]));                                        // o dono tirou da sala
  }
  else if (type === 7 && m.length > 1) relay(c, m.subarray(1));
  else if (type === 8 && m.length > 2) relay(c, m.subarray(2), m[1]);
}

function drop(c) {
  if (c.closed) return;
  c.closed = true;
  clients--;
  const left = (perIp.get(c.ip) || 1) - 1;
  if (left > 0) perIp.set(c.ip, left); else perIp.delete(c.ip);
  leave(c);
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
  res.end(`Servidor do Standigo no ar. Jogadores: ${clients}. Salas: ${rooms.size}.\n`);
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
  const c = { socket, ip, buffer: Buffer.alloc(0), name: '', character: 0, hello: false, room: null, id: -1, closed: false, seen: Date.now(), second: 0, rate: 0, tries: 0 };
  all.add(c);
  socket.on('data', (chunk) => data(c, chunk));
  socket.on('end', () => drop(c));
  socket.on('error', () => drop(c));
  socket.on('close', () => { drop(c); all.delete(c); });
  if (head.length) data(c, head);
});

// sala fixa: sempre aberta, sem senha e sem dono certo. O botao "Jogar agora" cai nela
const free = newRoom(true, 'SALA LIVRE', MAX_PLAYERS, '');
rooms.delete(free.code);
free.code = 'LIVRE';
free.fixed = true;
rooms.set(free.code, free);

const all = new Set();
setInterval(() => {
  const now = Date.now();
  for (const c of all) {
    if (c.closed) all.delete(c);
    else if (now - c.seen > 30000) drop(c);
    else c.socket.write(frame(9, Buffer.from('p')));
  }
}, 10000).unref();

server.listen(PORT, () => console.log('Servidor do Standigo na porta ' + server.address().port));
