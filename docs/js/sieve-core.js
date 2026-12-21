// THE SIEVE: deterministic game core.
//
// The same file runs in the browser (live play) and in CI (replay verification), so
// every rule here is integer arithmetic on a seeded PRNG. Never read the clock, the
// DOM, or Math.sin/cos in this file: a submitted score only counts if CI can replay
// the exact same game from (seed, inputs) and land on the exact same number.

export const VERSION = 1;
export const HZ = 60;
export const MAX_TICKS = HZ * 60 * 15; // the sieve closes after fifteen minutes
export const DIST = 100000; // spawn distance from the core, in integer units
export const KEYS = ['2', '3', '5', '7', 'BANISH'];
export const PRIMES = [2, 3, 5, 7];
const BIG = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
// They look prime. They are not. Each one has a factor of 3 or 7.
export const TRAPS = [49, 51, 57, 69, 77, 87, 91, 93, 111, 119, 133, 141, 161, 203, 217, 231, 259, 301, 1001];
const STUN = 24; // ticks of lockout after a wrong move
const START_INTEGRITY = 3;

/** Smallest prime factor among {2,3,5,7}, or 0 if none divides n. */
export function smallFactor(n) {
  for (const p of PRIMES) if (n % p === 0) return p;
  return 0;
}

/** Factorization as a string like "7 · 13", for post-mortems. */
export function factorString(n) {
  const out = [];
  let m = n;
  for (let p = 2; p * p <= m; p++) while (m % p === 0) { out.push(p); m /= p; }
  if (m > 1) out.push(m);
  return out.join(' · ');
}

export function isPrime(n) {
  if (n < 2) return false;
  for (let p = 2; p * p <= n; p++) if (n % p === 0) return false;
  return true;
}

function rand(g) {
  // mulberry32
  g.s = (g.s + 0x6d2b79f5) | 0;
  let t = g.s;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
const ri = (g, n) => Math.floor(rand(g) * n);

export function newGame(seed, { fx = false } = {}) {
  return {
    v: VERSION,
    seed: seed >>> 0,
    s: seed >>> 0,
    tick: 0,
    score: 0,
    combo: 0,
    maxCombo: 0,
    integrity: START_INTEGRITY,
    cleared: 0,
    over: false,
    foes: [],
    nextId: 1,
    spawnIn: 45,
    stunUntil: 0,
    targetId: 0,
    targetSince: 0,
    stats: { divisions: 0, shatters: 0, banished: 0, mistakes: 0, leaks: 0 },
    lastMistake: null,
    fxOn: fx,
    fx: [],
  };
}

export const level = (g) => Math.floor(g.tick / (HZ * 20));
export const multiplier = (g) => 1 + Math.min(7, Math.floor(g.combo / 6));

function emit(g, type, data) {
  if (g.fxOn) g.fx.push({ type, tick: g.tick, ...data });
}

function makeValue(g, L) {
  const r = rand(g);
  if (r < 0.1) return BIG[ri(g, Math.min(BIG.length, 5 + L * 2))];
  if (r < 0.1 + Math.min(0.05 + L * 0.015, 0.14)) return TRAPS[ri(g, Math.min(TRAPS.length, 8 + L * 2))];
  let v = 1;
  const k = 1 + ri(g, Math.min(2 + L, 5));
  for (let i = 0; i < k && v < 1500; i++) {
    const q = rand(g);
    v *= q < 0.38 ? 2 : q < 0.68 ? 3 : q < 0.87 ? 5 : 7;
  }
  if (rand(g) < Math.min(0.12 + L * 0.05, 0.5)) {
    const b = BIG[ri(g, Math.min(BIG.length, 4 + L * 2))];
    if (v * b <= 9999) v *= b;
  }
  return v;
}

function spawn(g) {
  const L = level(g);
  const value = makeValue(g, L);
  const travel = Math.max(170, 700 - L * 45); // ticks to reach the core
  const jitter = 85 + ri(g, 31); // percent
  const speed = Math.max(1, Math.floor((DIST * 100) / (travel * jitter)));
  g.foes.push({ id: g.nextId++, value, orig: value, dist: DIST, speed, lane: ri(g, 360), born: g.tick });
  g.spawnIn = Math.max(16, 105 - L * 7) + ri(g, 40 - Math.min(L, 20));
  emit(g, 'spawn', { value });
}

function retarget(g) {
  let best = null;
  for (const f of g.foes) if (!best || f.dist < best.dist || (f.dist === best.dist && f.id < best.id)) best = f;
  const id = best ? best.id : 0;
  if (id !== g.targetId) {
    g.targetId = id;
    g.targetSince = g.tick;
  }
}

export function target(g) {
  return g.foes.find((f) => f.id === g.targetId) || null;
}

/** Advance one tick (1/60 s of game time). */
export function step(g) {
  if (g.over) return;
  g.tick++;
  if (--g.spawnIn <= 0) spawn(g);
  for (const f of g.foes) f.dist -= f.speed;
  for (let i = g.foes.length - 1; i >= 0; i--) {
    const f = g.foes[i];
    if (f.dist <= 0) {
      g.foes.splice(i, 1);
      g.integrity--;
      g.combo = 0;
      g.stats.leaks++;
      emit(g, 'leak', { value: f.value, lane: f.lane });
    }
  }
  if (g.integrity <= 0 || g.tick >= MAX_TICKS) {
    g.over = true;
    emit(g, 'over', {});
  }
  retarget(g);
}

function remove(g, f) {
  g.foes.splice(g.foes.indexOf(f), 1);
  g.cleared++;
  if (g.cleared % 25 === 0 && g.integrity < START_INTEGRITY) {
    g.integrity++;
    emit(g, 'heal', {});
  }
}

function mistake(g, f, key) {
  g.combo = 0;
  g.stats.mistakes++;
  g.stunUntil = g.tick + STUN;
  g.lastMistake = { value: f.value, key: KEYS[key] };
  emit(g, 'mistake', { value: f.value, key: KEYS[key], lane: f.lane, dist: f.dist });
}

/**
 * Apply one keypress (0-3 = divide by 2/3/5/7, 4 = banish) to the current target.
 * Always acts on the foe closest to the core.
 */
export function input(g, key) {
  if (g.over || g.tick < g.stunUntil) return false;
  const f = target(g);
  if (!f) return false;
  const bonus = Math.floor(f.dist / 2500);
  if (key >= 0 && key < 4) {
    const p = PRIMES[key];
    if (f.value % p !== 0) {
      mistake(g, f, key);
      return false;
    }
    f.value /= p;
    g.combo++;
    g.stats.divisions++;
    g.score += 10 * multiplier(g);
    emit(g, 'split', { p, value: f.value, lane: f.lane, dist: f.dist });
    if (f.value === 1) {
      g.stats.shatters++;
      g.score += (40 + bonus) * multiplier(g);
      emit(g, 'shatter', { orig: f.orig, lane: f.lane, dist: f.dist });
      remove(g, f);
    }
  } else if (key === 4) {
    if (f.value <= 1 || smallFactor(f.value) !== 0) {
      mistake(g, f, key);
      return false;
    }
    g.combo++;
    g.stats.banished++;
    g.score += (25 + (f.value > 50 ? 15 : 0) + bonus) * multiplier(g);
    emit(g, 'banish', { value: f.value, orig: f.orig, lane: f.lane, dist: f.dist });
    remove(g, f);
  } else {
    return false;
  }
  if (g.combo > g.maxCombo) g.maxCombo = g.combo;
  retarget(g);
  return true;
}

// ---------- replays ----------
// A replay is the list of [tick, key] presses. Encoded as LEB128 varints of
// (deltaTick * 5 + key), then base64url, so a whole run fits inside a URL.

export function encodeReplay(events) {
  const bytes = [];
  let prev = 0;
  for (const [tick, key] of events) {
    let v = (tick - prev) * 5 + key;
    prev = tick;
    do {
      let b = v & 0x7f;
      v = Math.floor(v / 128);
      if (v > 0) b |= 0x80;
      bytes.push(b);
    } while (v > 0);
  }
  let s = '';
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

export function decodeReplay(str) {
  const s = String(str).replace(/-/g, '+').replace(/_/g, '/');
  const bin = atob(s + (s.length % 4 ? '='.repeat(4 - (s.length % 4)) : ''));
  const events = [];
  let tick = 0;
  let v = 0;
  let mul = 1;
  for (let i = 0; i < bin.length; i++) {
    const b = bin.charCodeAt(i);
    v += (b & 0x7f) * mul;
    if (b & 0x80) {
      mul *= 128;
      if (mul > 2 ** 35) throw new Error('varint overflow');
    } else {
      tick += Math.floor(v / 5);
      events.push([tick, v % 5]);
      v = 0;
      mul = 1;
    }
  }
  if (mul !== 1) throw new Error('truncated replay');
  return events;
}

/**
 * Re-run a game from its seed and inputs. Returns the final state plus timing
 * statistics the verifier uses to spot inhuman play.
 */
export function simulate(seed, events) {
  const g = newGame(seed);
  let i = 0;
  const firstReactions = [];
  const gaps = [];
  let lastInputTick = -1;
  let reactedTo = 0;
  while (!g.over && g.tick < MAX_TICKS) {
    while (i < events.length && events[i][0] === g.tick) {
      const [tick, key] = events[i];
      if (lastInputTick >= 0) gaps.push(tick - lastInputTick);
      lastInputTick = tick;
      if (g.targetId && g.targetId !== reactedTo && g.tick >= g.stunUntil) {
        firstReactions.push(g.tick - g.targetSince);
        reactedTo = g.targetId;
      }
      input(g, key);
      i++;
    }
    if (i < events.length && events[i][0] < g.tick) break; // out of order: invalid
    step(g);
  }
  const median = (a) => {
    if (!a.length) return null;
    const s = [...a].sort((x, y) => x - y);
    return s[Math.floor(s.length / 2)];
  };
  return {
    game: g,
    consumed: i,
    total: events.length,
    medianReaction: median(firstReactions),
    fastGapShare: gaps.length ? gaps.filter((d) => d < 3).length / gaps.length : 0,
  };
}

/** The rules CI applies to every submitted run. Returns { ok, reason, score, ... }. */
export function judge(seed, replay, claimedScore) {
  let events;
  try {
    events = decodeReplay(replay);
  } catch (e) {
    return { ok: false, reason: `replay does not decode (${e.message})` };
  }
  const r = simulate(seed, events);
  const g = r.game;
  if (!g.over) return { ok: false, reason: 'replay ends before the game does' };
  if (r.consumed !== r.total) return { ok: false, reason: 'inputs recorded after game over, or out of order' };
  if (g.score !== claimedScore) return { ok: false, reason: `score mismatch: replay gives ${g.score}, file claims ${claimedScore}` };
  if (r.total >= 30 && r.medianReaction !== null && r.medianReaction < 6)
    return { ok: false, reason: `median first reaction ${Math.round((r.medianReaction * 1000) / HZ)} ms: too fast for a human` };
  if (r.total >= 30 && r.fastGapShare > 0.15)
    return { ok: false, reason: 'too many presses under 50 ms apart: looks automated' };
  return {
    ok: true,
    score: g.score,
    ticks: g.tick,
    maxCombo: g.maxCombo,
    stats: g.stats,
    medianReactionMs: r.medianReaction === null ? null : Math.round((r.medianReaction * 1000) / HZ),
  };
}
