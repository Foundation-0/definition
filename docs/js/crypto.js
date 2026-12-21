// Shared by the browser and by the CI verifiers in hunt/tools/.
// Uses only WebCrypto (globalThis.crypto.subtle), available in browsers and Node >= 19.

const subtle = globalThis.crypto.subtle;
const enc = new TextEncoder();
const dec = new TextDecoder();

export const SEASON = 'S1';

export function b64url(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  let s = '';
  for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

export function unb64url(str) {
  const s = String(str).replace(/-/g, '+').replace(/_/g, '/');
  const pad = s.length % 4 ? '='.repeat(4 - (s.length % 4)) : '';
  const bin = atob(s + pad);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export const utf8 = (s) => enc.encode(s);
export const fromUtf8 = (b) => dec.decode(b);

/** What a human typed after reading the static: case, spaces and punctuation don't matter. */
export function normalizeCodeword(s) {
  return String(s || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
}

/** GitHub login rules: 1-39 chars, alphanumeric or single hyphens, no leading/trailing hyphen. */
export function normalizeHandle(h) {
  const s = String(h || '').trim().replace(/^@/, '').toLowerCase();
  return /^[a-z0-9](?:[a-z0-9]|-(?=[a-z0-9])){0,38}$/.test(s) ? s : null;
}

async function aesKey(pass, salt, iterations) {
  const base = await subtle.importKey('raw', enc.encode(pass), 'PBKDF2', false, ['deriveKey']);
  return subtle.deriveKey(
    { name: 'PBKDF2', salt, iterations, hash: 'SHA-256' },
    base,
    { name: 'AES-GCM', length: 256 },
    false,
    ['encrypt', 'decrypt'],
  );
}

/** Encrypt bytes under a passphrase. Used only by the forge script. */
export async function sealBox(pass, bytes, iterations) {
  const salt = globalThis.crypto.getRandomValues(new Uint8Array(16));
  const iv = globalThis.crypto.getRandomValues(new Uint8Array(12));
  const key = await aesKey(pass, salt, iterations);
  const ct = new Uint8Array(await subtle.encrypt({ name: 'AES-GCM', iv }, key, bytes));
  return { salt: b64url(salt), iv: b64url(iv), ct: b64url(ct) };
}

/** Try a passphrase. Returns the plaintext bytes, or null if the passphrase is wrong. */
export async function openBox(pass, box, iterations) {
  try {
    const key = await aesKey(pass, unb64url(box.salt), iterations);
    const pt = await subtle.decrypt({ name: 'AES-GCM', iv: unb64url(box.iv) }, key, unb64url(box.ct));
    return new Uint8Array(pt);
  } catch {
    return null;
  }
}

export function claimMessage(relicId, handle) {
  return `DEFHUNT/${SEASON}/${relicId}/${String(handle).toLowerCase()}`;
}

const ECDSA = { name: 'ECDSA', namedCurve: 'P-256' };
const SIGN = { name: 'ECDSA', hash: 'SHA-256' };

export async function signClaim(pkcs8Bytes, relicId, handle) {
  const key = await subtle.importKey('pkcs8', pkcs8Bytes, ECDSA, false, ['sign']);
  const sig = await subtle.sign(SIGN, key, enc.encode(claimMessage(relicId, handle)));
  return b64url(new Uint8Array(sig));
}

export async function verifyClaim(publicJwk, relicId, handle, sigB64) {
  try {
    const key = await subtle.importKey('jwk', publicJwk, ECDSA, false, ['verify']);
    return await subtle.verify(SIGN, key, unb64url(sigB64), enc.encode(claimMessage(relicId, handle)));
  } catch {
    return false;
  }
}

/** 32-bit FNV-1a. Seeds a Sieve run from (handle, nonce) so replays can't be re-signed by someone else. */
export function fnv1a(str) {
  let h = 0x811c9dc5;
  const bytes = enc.encode(str);
  for (let i = 0; i < bytes.length; i++) {
    h ^= bytes[i];
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return h >>> 0;
}
