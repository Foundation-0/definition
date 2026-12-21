#!/usr/bin/env node
// Forge a season of relics.
//
//   node hunt/tools/forge-relics.mjs hunt/.secrets/season1.json
//
// Reads a SECRET spec (gate answers, lore, codeword stems: never commit it) and writes
// the PUBLIC docs/data/relics.json, which contains only:
//   - hints and point values,
//   - the lore + codeword, AES-GCM encrypted under the gate answer,
//   - a P-256 signing key, AES-GCM encrypted under the codeword,
//   - the matching public key, so anyone can verify claims.
// The page never knows the answers. It only knows when you are right.
//
// Codewords get three random digits appended on first forge and are written back into
// the secret spec. Re-forging generates NEW keys, which invalidates every existing claim:
// only do it to start a new season.

import { readFileSync, writeFileSync } from 'node:fs';
import { randomInt } from 'node:crypto';
import { resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { sealBox, normalizeCodeword, utf8, b64url } from '../../docs/js/crypto.js';

const here = dirname(fileURLToPath(import.meta.url));
const specPath = process.argv[2];
if (!specPath) {
  console.error('usage: node hunt/tools/forge-relics.mjs <secret-spec.json>');
  process.exit(2);
}
const spec = JSON.parse(readFileSync(specPath, 'utf8'));
const outPath = resolve(here, '../../docs/data/relics.json');
const subtle = globalThis.crypto.subtle;

function codewordFor(r) {
  if (!r.codeword) r.codeword = `${r.word} ${String(randomInt(100, 1000))}`;
  return r.codeword;
}

async function forgeOne(r, gatePass) {
  const codeword = codewordFor(r);
  const payload = { id: r.id, title: r.title, lore: r.lore, codeword };
  const gate = await sealBox(gatePass, utf8(JSON.stringify(payload)), spec.kdf.gateIterations);
  const pair = await subtle.generateKey({ name: 'ECDSA', namedCurve: 'P-256' }, true, ['sign', 'verify']);
  const pkcs8 = new Uint8Array(await subtle.exportKey('pkcs8', pair.privateKey));
  const key = await sealBox(normalizeCodeword(codeword), pkcs8, spec.kdf.keyIterations);
  const { kty, crv, x, y } = await subtle.exportKey('jwk', pair.publicKey);
  return { id: r.id, hint: r.hint, points: r.points, gate, key, pub: { kty, crv, x, y } };
}

const relics = [];
for (const r of spec.relics) relics.push(await forgeOne(r, r.gate));
// Omega opens only with all seven codewords, in order.
const omegaGate = spec.relics.map((r) => normalizeCodeword(r.codeword)).join('|');
const omega = await forgeOne(spec.omega, omegaGate);

const out = {
  v: 1,
  season: spec.season,
  title: spec.title,
  forgedAt: new Date().toISOString(),
  kdf: { hash: 'SHA-256', ...spec.kdf },
  fingerprint: b64url(new Uint8Array(await subtle.digest('SHA-256', utf8(JSON.stringify(relics.map((r) => r.pub)))))).slice(0, 16),
  relics,
  omega,
};
writeFileSync(outPath, JSON.stringify(out, null, 2) + '\n');
writeFileSync(specPath, JSON.stringify(spec, null, 2) + '\n');
console.log(`forged ${relics.length} relics + omega -> ${outPath}`);
console.log(`codewords written back to ${specPath} (keep it secret)`);
