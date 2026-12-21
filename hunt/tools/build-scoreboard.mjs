#!/usr/bin/env node
// Rebuild docs/data/scoreboard.json from what is merged on this branch.
// Runs in the Pages workflow on every push to main. Every claim, run and report is
// re-verified here, so whatever a pull request's own checks said, an invalid entry
// never reaches the boards.

import { readFileSync, writeFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { ROOT, DIRS, loadJSON, loadRelics, listFiles, checkClaim, checkSieve, checkReport, gitAddTimes, gitAddOrder } from './lib.mjs';

const relics = loadRelics();
const leads = loadJSON('docs/data/leads.json').leads;
const added = gitAddTimes();
const orderIdx = gitAddOrder();
const when = (p) => added.get(p) || null;
const order = (a, b) => (orderIdx.has(a.path) ? orderIdx.get(a.path) : 1e9) - (orderIdx.has(b.path) ? orderIdx.get(b.path) : 1e9) || a.path.localeCompare(b.path);
// Committer dates keep their UTC offset ("+10:00" against "Z"), so compare them as instants, never as strings.
const instant = (s) => {
  const t = Date.parse(s);
  return Number.isFinite(t) ? t : 0;
};
const read = (p) => readFileSync(join(ROOT, p), 'utf8');
const rejected = { claims: [], sieve: [], reports: [] };

// ---- relic claims ----
const claims = [];
for (const path of listFiles(DIRS.claims, '.json')) {
  const r = await checkClaim(path, read(path), relics);
  if (r.ok) claims.push({ path, ...r });
  else rejected.claims.push({ path, reason: r.reason });
}
claims.sort(order);

const relicBoard = {};
const people = new Map();
const person = (h) => {
  if (!people.has(h)) people.set(h, { handle: h, points: 0, relics: [], firstBloods: 0, since: null });
  return people.get(h);
};
for (const r of relics.all) relicBoard[r.id] = { firstBlood: null, sightings: 0, witnesses: [] };
for (const c of claims) {
  const slot = relicBoard[c.relic];
  const def = relics.byId[c.relic];
  const first = !slot.firstBlood;
  const at = when(c.path) || c.foundAt;
  if (first) slot.firstBlood = { handle: c.handle, at };
  slot.sightings++;
  slot.witnesses.push(c.handle);
  const p = person(c.handle);
  p.points += first ? def.points.first : def.points.sighting;
  p.relics.push(c.relic);
  if (first) p.firstBloods++;
  p.since = p.since || at;
}
const canon = relics.all.map((r) => r.id);
for (const p of people.values()) p.relics.sort((a, b) => canon.indexOf(a) - canon.indexOf(b));
const witnesses = [...people.values()].sort(
  (a, b) => b.points - a.points || b.firstBloods - a.firstBloods || instant(a.since) - instant(b.since),
);

// ---- sieve runs ----
const best = new Map();
for (const path of listFiles(DIRS.sieve, '.json')) {
  const r = checkSieve(path, read(path));
  if (!r.ok) {
    rejected.sieve.push({ path, reason: r.reason });
    continue;
  }
  const prev = best.get(r.handle);
  if (!prev || r.score > prev.score) {
    best.set(r.handle, {
      handle: r.handle,
      score: r.score,
      seconds: Math.round(r.ticks / 60),
      maxCombo: r.maxCombo,
      stats: r.stats,
      at: when(path) || r.at,
    });
  }
}
const sieve = [...best.values()].sort((a, b) => b.score - a.score || instant(a.at) - instant(b.at)).slice(0, 100);

// ---- agent field reports ----
// An agent scores once per lead, for its highest-scoring report on that lead.
const agents = new Map();
const reports = [];
for (const path of listFiles(DIRS.reports, '.md')) {
  const r = checkReport(path, read(path), leads);
  if (!r.ok) {
    rejected.reports.push({ path, reason: r.reason });
    continue;
  }
  const key = `${r.agent.toLowerCase()}|${r.operator}`;
  if (!agents.has(key)) agents.set(key, { agent: r.agent, operator: r.operator, points: 0, reports: 0, kills: 0, leads: [], best: new Map() });
  const a = agents.get(key);
  const report = { path, at: when(path), lead: r.lead, agent: r.agent, operator: r.operator, outcome: r.outcome, title: r.title, points: r.points, scored: false };
  reports.push(report);
  a.reports++;
  if (r.outcome === 'kill') a.kills++;
  if (!a.leads.includes(r.lead)) a.leads.push(r.lead);
  // A tie keeps the report that comes first by filename.
  if (r.points > (a.best.get(r.lead)?.points ?? -1)) a.best.set(r.lead, report);
}
for (const a of agents.values()) {
  for (const report of a.best.values()) {
    report.scored = true;
    a.points += report.points;
  }
}
reports.sort((a, b) => instant(b.at) - instant(a.at));

// ---- evidence locker: live stats from the Lean tree ----
function walk(dir) {
  const out = [];
  for (const e of readdirSync(join(ROOT, dir), { withFileTypes: true })) {
    if (e.isDirectory()) out.push(...walk(`${dir}/${e.name}`));
    else if (e.name.endsWith('.lean')) out.push(`${dir}/${e.name}`);
  }
  return out;
}
const DECL = /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:theorem|lemma|def|structure|instance|abbrev|inductive|class)\b/;
const modules = [];
let declarations = 0;
let sorries = 0;
let leanFiles = [];
try { leanFiles = walk('lean/Definition'); } catch {}
for (const f of leanFiles) {
  const lines = read(f).split('\n');
  const n = lines.filter((l) => DECL.test(l)).length;
  sorries += lines.filter((l) => /(^|[\s(])sorry\b/.test(l.replace(/--.*$/, '')) && !/zero\s+`?sorry/.test(l)).length;
  declarations += n;
  modules.push({ path: f, name: f.replace(/^lean\//, '').replace(/\.lean$/, '').replace(/\//g, '.'), declarations: n });
}
modules.sort((a, b) => b.declarations - a.declarations);
let audited = 0;
try {
  audited = (read('lean/Check.lean').match(/#print axioms/g) || []).length;
} catch {}

const out = {
  v: 1,
  generatedAt: new Date().toISOString(),
  season: relics.data.season,
  stats: { declarations, modules: modules.length, audited, sorry: sorries, axioms: ['propext', 'Classical.choice', 'Quot.sound'] },
  modules,
  relics: relicBoard,
  witnesses,
  sieve,
  agents: [...agents.values()].map(({ best, ...rest }) => rest).sort((a, b) => b.points - a.points || b.reports - a.reports),
  reports: reports.slice(0, 50),
  rejected,
};
writeFileSync(join(ROOT, 'docs/data/scoreboard.json'), JSON.stringify(out, null, 2) + '\n');
const n = (o) => Object.values(o).reduce((s, a) => s + a.length, 0);
console.log(`claims ${claims.length} · runs ${best.size} handles · reports ${reports.length} · rejected ${n(rejected)}`);
for (const [k, list] of Object.entries(rejected)) for (const r of list) console.log(`  rejected ${k}: ${r.path}: ${r.reason}`);
