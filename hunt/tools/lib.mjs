// Shared validation for hunt submissions. Used by build-scoreboard.mjs (on main, the
// source of truth) and verify-pr.mjs (a courtesy check on pull requests).

import { readFileSync, readdirSync, existsSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { resolve, dirname, basename, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { verifyClaim, normalizeHandle, fnv1a } from '../../docs/js/crypto.js';
import { judge } from '../../docs/js/sieve-core.js';

export const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
export const DIRS = { claims: 'hunt/claims', sieve: 'hunt/sieve', reports: 'hunt/reports' };

export function loadJSON(rel) {
  return JSON.parse(readFileSync(join(ROOT, rel), 'utf8'));
}

export function loadRelics() {
  const data = loadJSON('docs/data/relics.json');
  const all = [...data.relics, data.omega];
  return { data, all, byId: Object.fromEntries(all.map((r) => [r.id, r])) };
}

export function listFiles(dir, ext) {
  const abs = join(ROOT, dir);
  if (!existsSync(abs)) return [];
  return readdirSync(abs)
    .filter((f) => f.endsWith(ext) && !f.startsWith('.') && f !== 'TEMPLATE.md' && f !== 'README.md')
    .map((f) => `${dir}/${f}`)
    .sort();
}

const fail = (reason, extra = {}) => ({ ok: false, reason, ...extra });

// ---------- relic claims: hunt/claims/<RELIC>--<handle>.json ----------
export async function checkClaim(path, text, relics) {
  const m = basename(path).match(/^([A-Z]+)--([a-z0-9-]+)\.json$/);
  if (!m) return fail('filename must be <RELIC>--<github-handle>.json, handle in lowercase');
  const [, fileRelic, fileHandle] = m;
  let c;
  try {
    c = JSON.parse(text);
  } catch {
    return fail('not valid JSON');
  }
  const handle = normalizeHandle(c.handle);
  if (c.v !== 1) return fail('unsupported claim version');
  if (!relics.byId[c.relic]) return fail(`unknown relic "${c.relic}"`);
  if (!handle) return fail('handle is not a valid GitHub login');
  if (c.relic !== fileRelic || handle !== fileHandle) return fail('relic/handle inside the file do not match the filename');
  if (typeof c.sig !== 'string') return fail('missing signature');
  const ok = await verifyClaim(relics.byId[c.relic].pub, c.relic, handle, c.sig);
  if (!ok) return fail('signature does not verify: this claim was not sealed by the relic for this handle');
  return { ok: true, relic: c.relic, handle, foundAt: c.found_at || null };
}

// ---------- sieve runs: hunt/sieve/<handle>--<nonce>.json ----------
export function checkSieve(path, text) {
  const m = basename(path).match(/^([a-z0-9-]+)--([0-9a-f]{8})\.json$/);
  if (!m) return fail('filename must be <github-handle>--<nonce>.json');
  let r;
  try {
    r = JSON.parse(text);
  } catch {
    return fail('not valid JSON');
  }
  const handle = normalizeHandle(r.handle);
  if (r.v !== 1) return fail('unsupported run version');
  if (!handle || handle !== m[1] || r.nonce !== m[2]) return fail('handle/nonce inside the file do not match the filename');
  if (!Number.isInteger(r.score) || typeof r.replay !== 'string') return fail('missing score or replay');
  if (r.replay.length > 40000) return fail('replay too large');
  const seed = fnv1a(`${handle}:${r.nonce}`);
  const verdict = judge(seed, r.replay, r.score);
  if (!verdict.ok) return fail(verdict.reason);
  return { ok: true, handle, nonce: r.nonce, at: r.at || null, ...verdict };
}

// ---------- agent field reports: hunt/reports/*.md ----------
export function parseFrontMatter(text) {
  const m = text.match(/^---\r?\n([\s\S]*?)\r?\n---/);
  if (!m) return null;
  const out = {};
  for (const line of m[1].split(/\r?\n/)) {
    const kv = line.match(/^([A-Za-z_][\w-]*):\s*(.*?)\s*$/);
    if (kv) out[kv[1]] = kv[2].replace(/^["']|["']$/g, '');
  }
  return out;
}

const OUTCOMES = new Set(['sighting', 'kill', 'partial']);

export function checkReport(path, text, leads) {
  const fm = parseFrontMatter(text);
  if (!fm) return fail('missing --- front matter --- block (copy hunt/reports/TEMPLATE.md)');
  const lead = leads.find((l) => l.id === fm.lead);
  if (!lead && fm.lead !== 'L-00') return fail(`unknown lead "${fm.lead}" (use L-00 for unlisted work)`);
  if (!fm.agent || fm.agent.length > 60) return fail('agent name missing or too long');
  const operator = normalizeHandle(fm.operator);
  if (!operator) return fail('operator must be the GitHub handle of the human running the agent');
  if (!OUTCOMES.has(fm.outcome)) return fail('outcome must be one of: sighting, kill, partial');
  const asked = Number.parseInt(fm.points, 10);
  if (!Number.isInteger(asked) || asked < 0) return fail('points must be a non-negative integer');
  const cap = lead ? lead.bounty : 2;
  return {
    ok: true,
    lead: fm.lead,
    agent: fm.agent,
    operator,
    outcome: fm.outcome,
    title: (fm.title || '').slice(0, 140),
    points: Math.min(asked, cap),
    capped: asked > cap,
  };
}

/**
 * Commits on the current branch's first-parent history that added a hunt file, oldest first.
 * Each entry is { at: committer date, files: [paths added relative to the first parent] }.
 * For a merge commit, git compares against the first parent only, so a file shows up in the
 * commit that merged it. This is merge order, and it needs no date comparison.
 */
function gitAddCommits() {
  try {
    const log = execFileSync(
      'git',
      ['log', '--first-parent', '--diff-filter=A', '--name-only', '--format=@@%cI', '--', ...Object.values(DIRS)],
      { cwd: ROOT, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 },
    );
    const commits = [];
    let cur = null;
    for (const line of log.split('\n')) {
      if (line.startsWith('@@')) {
        cur = { at: line.slice(2).trim(), files: [] };
        commits.push(cur);
      } else if (line.trim() && cur) cur.files.push(line.trim());
    }
    return commits.reverse(); // git prints newest first
  } catch {
    return []; // not a git checkout: callers fall back to file order
  }
}

/** First-parent position of each file's first appearance (lower = merged earlier). */
export function gitAddOrder() {
  const order = new Map();
  gitAddCommits().forEach((c, i) => {
    for (const f of c.files) if (!order.has(f)) order.set(f, i);
  });
  return order;
}

/** When each file first landed on the current branch's first-parent history (merge order). */
export function gitAddTimes() {
  const times = new Map();
  for (const c of gitAddCommits()) for (const f of c.files) if (!times.has(f)) times.set(f, c.at);
  return times;
}
