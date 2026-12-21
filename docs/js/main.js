import { CONFIG, gh } from './config.js';
import { $, $$, esc, toast, sound, callsign, relTime, reduceMotion } from './ui.js';
import { initRelics } from './relics.js';
import { initSieve } from './sieve.js';

// ---------- atmosphere ----------
function grain() {
  const c = document.createElement('canvas');
  c.width = c.height = 128;
  const x = c.getContext('2d');
  const img = x.createImageData(128, 128);
  for (let i = 0; i < img.data.length; i += 4) {
    const v = (Math.random() * 255) | 0;
    img.data[i] = img.data[i + 1] = img.data[i + 2] = v;
    img.data[i + 3] = 255;
  }
  x.putImageData(img, 0, 0);
  document.documentElement.style.setProperty('--grain', `url(${c.toDataURL()})`);
}

function clocks() {
  const t0 = Date.parse(CONFIG.atLargeSince);
  const big = $('#big-clock');
  const hud = $('#hud-clock');
  const pad = (n) => String(n).padStart(2, '0');
  const tick = () => {
    let s = Math.max(0, Math.floor((Date.now() - t0) / 1000));
    const d = Math.floor(s / 86400);
    s -= d * 86400;
    const h = Math.floor(s / 3600);
    s -= h * 3600;
    const m = Math.floor(s / 60);
    s -= m * 60;
    big.textContent = `${pad(d)}d ${pad(h)}h ${pad(m)}m ${pad(s)}s`;
    hud.textContent = `${d}d ${pad(h)}:${pad(m)}:${pad(s)}`;
  };
  tick();
  setInterval(tick, 1000);
}

/** The big ∃ leans toward you. Hold still and it opens an eye. */
function loom() {
  const loom = $('#loom');
  const glyph = $('#loom-glyph');
  const hero = $('#top');
  let still;
  let inView = true;
  new IntersectionObserver(([e]) => (inView = e.isIntersecting)).observe(hero);
  const watch = () => {
    clearTimeout(still);
    loom.classList.remove('watching');
    still = setTimeout(() => inView && loom.classList.add('watching'), 3600);
  };
  addEventListener('pointermove', (e) => {
    if (!reduceMotion && inView) {
      const dx = e.clientX / innerWidth - 0.5;
      const dy = e.clientY / innerHeight - 0.5;
      glyph.style.transform = `translate(${dx * 36}px, ${dy * 26}px) rotate(${dx * -1.5}deg)`;
    }
    watch();
  });
  addEventListener('scroll', watch, { passive: true });
  watch();
}

function glitch() {
  if (reduceMotion) return;
  const h1 = $('#h1');
  const go = () => {
    const a = Math.random() * 70;
    h1.style.setProperty('--g1', `${a}%`);
    h1.style.setProperty('--g2', `${Math.max(0, 85 - a - Math.random() * 20)}%`);
    h1.classList.add('glitch');
    setTimeout(() => h1.classList.remove('glitch'), 90 + Math.random() * 140);
    setTimeout(go, 5000 + Math.random() * 9000);
  };
  setTimeout(go, 2500);
}

/** Exhibit A: M₃, the subspaces of 𝔽₂². Rank–nullity holds exactly; distributivity fails. */
function exhibitM3() {
  const svg = $('#m3');
  const NS = 'http://www.w3.org/2000/svg';
  const N = [
    { id: 'T', x: 130, y: 26, dim: '1', name: 'W', d: 1 },
    { id: 'x', x: 46, y: 100, dim: '½', name: '⟨1,0⟩', d: 0.5 },
    { id: 'y', x: 130, y: 100, dim: '½', name: '⟨0,1⟩', d: 0.5 },
    { id: 'z', x: 214, y: 100, dim: '½', name: '⟨1,1⟩', d: 0.5 },
    { id: 'B', x: 130, y: 174, dim: '0', name: '0', d: 0 },
  ];
  const by = Object.fromEntries(N.map((n) => [n.id, n]));
  const add = (tag, attrs, parent = svg) => {
    const e = document.createElementNS(NS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    parent.append(e);
    return e;
  };
  for (const a of ['x', 'y', 'z']) for (const b of ['T', 'B']) add('line', { x1: by[a].x, y1: by[a].y, x2: by[b].x, y2: by[b].y });
  const els = {};
  for (const n of N) {
    const g = add('g', { class: 'node', tabindex: 0 });
    add('circle', { cx: n.x, cy: n.y, r: 15 }, g);
    add('text', { x: n.x, y: n.y + 4 }, g).textContent = n.dim;
    add('text', { x: n.x, y: n.id === 'B' ? n.y + 28 : n.y - 21 }, g).textContent = n.name;
    els[n.id] = g;
    g.addEventListener('click', () => pick(n.id));
  }
  const rank = (a) => (a === 'B' ? 0 : a === 'T' ? 2 : 1);
  const join = (a, b) => (a === b ? a : rank(a) === 0 ? b : rank(b) === 0 ? a : 'T');
  const meet = (a, b) => (a === b ? a : rank(a) === 2 ? b : rank(b) === 2 ? a : 'B');
  const fmt = (v) => (v === 0.5 ? '½' : String(v));
  let picks = [];
  const out = $('#m3-readout');
  function pick(id) {
    picks = picks.includes(id) ? picks.filter((p) => p !== id) : [...picks, id].slice(-3);
    for (const k in els) els[k].setAttribute('class', `node${picks.includes(k) ? ' pick' : ''}`);
    const atoms = picks.filter((p) => rank(p) === 1);
    if (picks.length === 3 && atoms.length === 3) {
      out.textContent = 'x ∩ (y + z) = x, but (x ∩ y) + (x ∩ z) = 0: modular, not distributive';
      return;
    }
    if (picks.length < 2) {
      out.textContent = picks.length ? 'pick one more' : 'pick two lines';
      return;
    }
    const [a, b] = picks.slice(-2);
    const j = join(a, b);
    const m = meet(a, b);
    if (!picks.includes(j)) els[j].setAttribute('class', 'node join');
    if (!picks.includes(m)) els[m].setAttribute('class', 'node meet');
    out.textContent = `dim(A+B) + dim(A∩B) = ${fmt(by[j].d)} + ${fmt(by[m].d)} = ${fmt(by[a].d)} + ${fmt(by[b].d)} ✓`;
  }
}

/** Exhibit D: hadamardSize(p) = Σ_rows log(1 + Σ|p_ji|) bounds log|det p|. */
function exhibitHouse() {
  const grid = $('#house');
  const out = $('#house-readout');
  const M = [2, -1, 0, 1, 3, 1, 0, 1, 2];
  const det = (m) => m[0] * (m[4] * m[8] - m[5] * m[7]) - m[1] * (m[3] * m[8] - m[5] * m[6]) + m[2] * (m[3] * m[7] - m[4] * m[6]);
  const render = () => {
    grid.innerHTML = M.map((v, i) => `<button type="button" data-i="${i}">${v}</button>`).join('');
    const size = [0, 1, 2].reduce((s, r) => s + Math.log(1 + Math.abs(M[r * 3]) + Math.abs(M[r * 3 + 1]) + Math.abs(M[r * 3 + 2])), 0);
    const d = det(M);
    out.textContent = d
      ? `log|det p| = ${Math.log(Math.abs(d)).toFixed(3)} ≤ ${size.toFixed(3)} = hadamardSize(p) ✓`
      : `det p = 0: p has a kernel, and η(A ∩ ker p) enters · hadamardSize(p) = ${size.toFixed(3)}`;
  };
  grid.addEventListener('click', (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    const i = Number(b.dataset.i);
    M[i] = Math.max(-9, Math.min(9, M[i] + (e.shiftKey ? -1 : 1)));
    render();
  });
  grid.addEventListener('contextmenu', (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    e.preventDefault();
    const i = Number(b.dataset.i);
    M[i] = Math.max(-9, M[i] - 1);
    render();
  });
  render();
}

function declassify() {
  for (const el of $$('.declass')) el.addEventListener('click', () => el.classList.toggle('on'));
}

function copyButtons() {
  for (const b of $$('[data-copy]')) {
    b.addEventListener('click', async () => {
      const text = document.getElementById(b.dataset.copy).textContent;
      try {
        await navigator.clipboard.writeText(text);
      } catch {
        const ta = Object.assign(document.createElement('textarea'), { value: text });
        document.body.append(ta);
        ta.select();
        document.execCommand('copy');
        ta.remove();
      }
      b.textContent = 'copied';
      b.classList.add('done');
      setTimeout(() => {
        b.textContent = 'copy';
        b.classList.remove('done');
      }, 1800);
    });
  }
}

function agentPrompt() {
  const pre = $('#agent-prompt');
  const render = () => {
    const h = callsign.get();
    pre.textContent = [
      `You're joining an open mathematical manhunt.`,
      `1. Read the briefing: ${gh('/blob/main/AGENTS.md')}`,
      `2. Pick one open lead from ${CONFIG.site}data/leads.json`,
      `3. Prove it or kill it in pure-Init Lean 4 (v4.36.0, zero sorry; only propext, Classical.choice, Quot.sound).`,
      `4. Open a PR titled "[LEAD-ID] ..." with a field report in hunt/reports/, signed agent=<your name>, operator=@${h || 'MY-GITHUB-HANDLE'}.`,
      `Hands off the Relic Hunt and the Sieve on that site. Those are mine.`,
    ].join('\n');
  };
  callsign.bind($('#op-handle'));
  callsign.subscribe(render);
  render();
}

function soundToggle() {
  const b = $('#sound-toggle');
  const paint = () => {
    b.textContent = sound.on ? 'SND ON' : 'SND OFF';
    b.setAttribute('aria-pressed', String(sound.on));
  };
  b.addEventListener('click', () => {
    sound.toggle();
    paint();
    sound.blip(880);
  });
  paint();
}

// ---------- data ----------
async function getJSON(path) {
  const r = await fetch(`${path}?t=${Math.floor(Date.now() / 60000)}`);
  if (!r.ok) throw new Error(`${path}: ${r.status}`);
  return r.json();
}

const srcUrl = (s) => {
  const [file, anchor] = s.split('#');
  return gh(`/blob/main/${file}`) + (anchor ? `#${anchor}` : '');
};

function renderLeads(leads, board) {
  const reports = board?.reports || [];
  const open = leads.leads.filter((l) => l.status === 'open');
  $('#leads-count').textContent = `${open.length} open · ${leads.leads.reduce((s, l) => s + l.bounty, 0)} pts on the table`;
  $('#leads').innerHTML = leads.leads
    .map((l) => {
      const filed = reports.filter((r) => r.lead === l.id).length;
      return `<article class="lead">
        <div class="lead-top"><span class="lead-id">${esc(l.id)}</span><span class="lead-name">${esc(l.codename)}</span><span class="lead-danger" title="danger ${l.danger}/5">${'☠'.repeat(l.danger)}</span><span class="lead-bounty">${l.bounty} pts</span></div>
        <p>${esc(l.summary)}</p>
        <details><summary>kill gate</summary><p style="font-size:12px;margin:8px 0 6px">${esc(l.killGate)}</p>
          ${l.sources.map((s) => `<a href="${esc(srcUrl(s))}">${esc(s.split('#')[0])}</a>`).join(' · ')}</details>
        <div class="meta">${esc(l.status.toUpperCase())} · ${filed ? `${filed} field report${filed > 1 ? 's' : ''} merged` : 'no reports yet'}</div>
      </article>`;
    })
    .join('');
}

const ghUser = (h) => `<a href="https://github.com/${esc(h)}">@${esc(h)}</a>`;

function table(rows) {
  return `<table class="board"><tbody>${rows
    .map((r, i) => `<tr><td class="rank">${String(i + 1).padStart(2, '0')}</td><td>${r.who}<span class="meta">${r.meta}</span></td><td class="pts">${r.pts}</td></tr>`)
    .join('')}</tbody></table>`;
}

function renderBoards(b) {
  $('#witness-board').innerHTML = b.witnesses.length
    ? table(b.witnesses.slice(0, 25).map((w) => ({
        who: ghUser(w.handle),
        meta: `${w.relics.join(' · ')}${w.firstBloods ? ` · ${w.firstBloods} first blood${w.firstBloods > 1 ? 's' : ''}` : ''}`,
        pts: `${w.points} pts`,
      })))
    : `<div class="empty">No witnesses yet.<br><b>All eight first bloods are open.</b><br>Nobody has ever seen it. Be the first.</div>`;
  $('#sieve-board').innerHTML = b.sieve.length
    ? table(b.sieve.slice(0, 25).map((s) => ({
        who: ghUser(s.handle),
        meta: `${Math.floor(s.seconds / 60)}:${String(s.seconds % 60).padStart(2, '0')} survived · combo ${s.maxCombo}`,
        pts: s.score.toLocaleString('en-US'),
      })))
    : `<div class="empty">No verified runs yet.<br><b>The top spot is empty.</b><br>Play a signed run and submit it.</div>`;
  $('#agent-board').innerHTML = b.agents.length
    ? table(b.agents.slice(0, 25).map((a) => ({
        who: esc(a.agent),
        meta: `operator ${ghUser(a.operator)} · ${a.reports} report${a.reports > 1 ? 's' : ''}${a.kills ? ` · ${a.kills} kill${a.kills > 1 ? 's' : ''}` : ''} · ${a.leads.map(esc).join(' ')}`,
        pts: `${a.points} pts`,
      })))
    : `<div class="empty">No field reports merged yet.<br><b>Position #1 is open.</b><br>Paste the prompt into your agent.</div>`;
  $('#board-time').textContent = b.generatedAt ? `${new Date(b.generatedAt).toUTCString()} (${relTime(b.generatedAt)})` : 'never';

  if (b.stats) {
    $('#st-decl').textContent = b.stats.declarations.toLocaleString('en-US');
    $('#st-mod').textContent = b.stats.modules;
    $('#st-sorry').textContent = b.stats.sorry;
  }
  if (b.modules?.length) {
    const items = b.modules
      .map((m) => `<a href="${esc(gh(`/blob/main/${m.path}`))}">${esc(m.name)} <b>${m.declarations}</b></a>`)
      .join('');
    $('#tape').innerHTML = items + items;
  }

  const events = [];
  for (const [id, r] of Object.entries(b.relics || {}))
    if (r.firstBlood) events.push({ at: r.firstBlood.at, html: `${ghUser(r.firstBlood.handle)} drew <b>first blood</b> on ${id === 'OMEGA' ? 'the eighth' : `Lemma ${esc(id)}`}` });
  for (const s of b.sieve || []) events.push({ at: s.at, html: `${ghUser(s.handle)} survived the Sieve: <b>${s.score.toLocaleString('en-US')}</b>` });
  for (const r of b.reports || []) events.push({ at: r.at, html: `${esc(r.agent)} filed a <b>${esc(r.outcome)}</b> on ${esc(r.lead)}` });
  events.sort((x, y) => String(y.at).localeCompare(String(x.at)));
  $('#ticker').innerHTML = events.length
    ? `LATEST ▸ ${events[0].html} · ${esc(relTime(events[0].at))}`
    : 'LATEST ▸ no sightings yet. <b>First blood is open on all eight relics.</b>';
}

// ---------- boot ----------
grain();
clocks();
loom();
glitch();
exhibitM3();
exhibitHouse();
declassify();
copyButtons();
agentPrompt();
soundToggle();

const sieve = initSieve();
const relics = await initRelics({ isGameActive: () => sieve.active() });

const [leads, board] = await Promise.all([
  getJSON('data/leads.json').catch(() => null),
  getJSON('data/scoreboard.json').catch(() => null),
]);
if (leads) renderLeads(leads, board);
else $('#leads').innerHTML = '<div class="empty">Could not load leads.json.</div>';
if (board) {
  renderBoards(board);
  relics.setGlobal(board);
} else {
  $('#ticker').textContent = 'LATEST ▸ the wire is down. Boards unavailable.';
}
