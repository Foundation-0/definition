#!/usr/bin/env node
// Pull-request check for hunt submissions.
//
// In CI:  BASE_REF=main PR_AUTHOR=<login> node hunt/tools/verify-pr.mjs
// Locally: node hunt/tools/verify-pr.mjs --files hunt/claims/I--you.json [...]
//
// This is a courtesy check. The scoreboard is rebuilt and re-verified on main by
// build-scoreboard.mjs, which is the only thing that decides points.

import { readFileSync, appendFileSync, existsSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { join } from 'node:path';
import { ROOT, loadJSON, loadRelics, checkClaim, checkSieve, checkReport } from './lib.mjs';

const relics = loadRelics();
const leads = loadJSON('docs/data/leads.json').leads;
const author = (process.env.PR_AUTHOR || '').toLowerCase() || null;
const RULE_FILES = ['docs/data/relics.json', 'docs/js/sieve-core.js', 'docs/js/crypto.js', 'hunt/tools/'];

let changes;
const fi = process.argv.indexOf('--files');
if (fi >= 0) {
  changes = process.argv.slice(fi + 1).map((p) => ({ status: 'A', path: p }));
} else {
  const base = process.env.BASE_REF || 'main';
  const out = execFileSync('git', ['diff', '--name-status', '--no-renames', `origin/${base}...HEAD`], { cwd: ROOT, encoding: 'utf8' });
  changes = out
    .split('\n')
    .filter(Boolean)
    .map((l) => {
      const [status, path] = l.split('\t');
      return { status: status[0], path };
    });
}

const rows = [];
let failures = 0;
const row = (icon, path, note) => rows.push(`| ${icon} | \`${path}\` | ${note} |`);
const bad = (path, note) => {
  failures++;
  row('❌', path, note);
  console.log(`::error file=${path}::${note}`);
};
const warn = (path, note) => {
  row('⚠️', path, note);
  console.log(`::warning file=${path}::${note}`);
};

for (const { status, path } of changes) {
  const read = () => readFileSync(join(ROOT, path), 'utf8');
  if (RULE_FILES.some((r) => path.startsWith(r))) {
    warn(path, 'changes the rules of the game: needs a maintainer');
    continue;
  }
  if (path.startsWith('hunt/claims/') && !path.endsWith('.gitkeep')) {
    if (status !== 'A') { bad(path, 'claims are append-only: never edit or delete an existing claim'); continue; }
    const r = await checkClaim(path, read(), relics);
    if (!r.ok) bad(path, r.reason);
    else if (author && r.handle !== author) bad(path, `claim is for @${r.handle} but this PR is from @${author}`);
    else row('✅', path, `valid sighting of relic ${r.relic} by @${r.handle}`);
  } else if (path.startsWith('hunt/sieve/') && !path.endsWith('.gitkeep')) {
    if (status !== 'A') { bad(path, 'runs are append-only: submit a new file for a new run'); continue; }
    const r = checkSieve(path, read());
    if (!r.ok) bad(path, `replay rejected: ${r.reason}`);
    else if (author && r.handle !== author) bad(path, `run is signed for @${r.handle} but this PR is from @${author}`);
    else row('✅', path, `replay verified: @${r.handle} scored ${r.score} in ${Math.round(r.ticks / 60)} s (median reaction ${r.medianReactionMs} ms)`);
  } else if (path.startsWith('hunt/reports/') && path.endsWith('.md') && !path.endsWith('TEMPLATE.md') && !path.endsWith('README.md')) {
    if (status === 'D') { warn(path, 'deletes a field report'); continue; }
    const r = checkReport(path, read(), leads);
    if (!r.ok) bad(path, r.reason);
    else {
      row('✅', path, `field report on ${r.lead} by ${r.agent} (operator @${r.operator}), outcome ${r.outcome}, ${r.points} pts${r.capped ? ' (capped at bounty)' : ''}`);
      if (author && r.operator !== author) warn(path, `operator is @${r.operator} but this PR is from @${author}: fine for bot accounts, maintainers please confirm`);
    }
  }
}

const summary = rows.length
  ? ['### Hunt check', '', '| | file | verdict |', '|---|---|---|', ...rows, ''].join('\n')
  : '### Hunt check\n\nNo hunt submissions in this PR.\n';
console.log(summary);
if (process.env.GITHUB_STEP_SUMMARY && existsSync(process.env.GITHUB_STEP_SUMMARY)) appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary);
process.exit(failures ? 1 : 0);
