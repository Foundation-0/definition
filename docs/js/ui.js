// Small shared helpers: DOM, toast, flash, sound, callsign.
import { normalizeHandle } from './crypto.js';

export const $ = (s, r = document) => r.querySelector(s);
export const $$ = (s, r = document) => [...r.querySelectorAll(s)];
export const reduceMotion = matchMedia('(prefers-reduced-motion: reduce)').matches;

export function esc(s) {
  return String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]);
}

export function relTime(iso) {
  if (!iso) return '';
  const s = Math.max(0, (Date.now() - Date.parse(iso)) / 1000);
  if (s < 90) return 'just now';
  if (s < 3600) return `${Math.round(s / 60)} min ago`;
  if (s < 86400) return `${Math.round(s / 3600)} h ago`;
  return `${Math.round(s / 86400)} d ago`;
}

let toastTimer;
export function toast(msg, hot = false, ms = 2600) {
  const t = $('#toast');
  t.textContent = msg;
  t.classList.toggle('hot', hot);
  t.classList.add('on');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => t.classList.remove('on'), ms);
}

export function flash() {
  const f = $('#flash');
  f.classList.remove('go');
  void f.offsetWidth;
  f.classList.add('go');
}

// ---------- callsign (GitHub handle), shared by relics, sieve and the agent prompt ----------
const HANDLE_KEY = 'defhunt.handle';
const listeners = new Set();
export const callsign = {
  get() {
    return normalizeHandle(localStorage.getItem(HANDLE_KEY));
  },
  set(raw) {
    const h = normalizeHandle(raw);
    if (h) localStorage.setItem(HANDLE_KEY, h);
    else if (!String(raw || '').trim()) localStorage.removeItem(HANDLE_KEY);
    listeners.forEach((fn) => fn(h));
    return h;
  },
  subscribe(fn) {
    listeners.add(fn);
  },
  /** Keep an <input> in sync with the stored callsign. */
  bind(input) {
    input.value = this.get() || '';
    input.addEventListener('change', () => {
      const h = this.set(input.value);
      input.value = h || '';
      if (!h && input.value.trim()) toast('That is not a valid GitHub handle.', true);
    });
    input.addEventListener('input', () => {
      input.style.borderColor = !input.value.trim() || normalizeHandle(input.value) ? '' : 'var(--human)';
    });
    this.subscribe((h) => {
      if (document.activeElement !== input) input.value = h || '';
    });
  },
};

// ---------- sound: tiny synth, only ever triggered by something you did ----------
const SOUND_KEY = 'defhunt.sound';
let ctx = null;
function ac() {
  if (!ctx) {
    const C = window.AudioContext || window.webkitAudioContext;
    if (!C) return null;
    ctx = new C();
  }
  if (ctx.state === 'suspended') ctx.resume();
  return ctx;
}
function env(g, t, a, peak, d) {
  g.gain.setValueAtTime(0.0001, t);
  g.gain.exponentialRampToValueAtTime(peak, t + a);
  g.gain.exponentialRampToValueAtTime(0.0001, t + a + d);
}
export const sound = {
  on: localStorage.getItem(SOUND_KEY) !== 'off',
  toggle() {
    this.on = !this.on;
    localStorage.setItem(SOUND_KEY, this.on ? 'on' : 'off');
    return this.on;
  },
  blip(freq = 660, dur = 0.06, type = 'square', vol = 0.05) {
    if (!this.on) return;
    const c = ac();
    if (!c) return;
    const t = c.currentTime;
    const o = c.createOscillator();
    const g = c.createGain();
    o.type = type;
    o.frequency.setValueAtTime(freq, t);
    env(g, t, 0.004, vol, dur);
    o.connect(g).connect(c.destination);
    o.start(t);
    o.stop(t + dur + 0.05);
  },
  thud() {
    if (!this.on) return;
    const c = ac();
    if (!c) return;
    const t = c.currentTime;
    const o = c.createOscillator();
    const g = c.createGain();
    o.type = 'sine';
    o.frequency.setValueAtTime(120, t);
    o.frequency.exponentialRampToValueAtTime(40, t + 0.25);
    env(g, t, 0.005, 0.25, 0.3);
    o.connect(g).connect(c.destination);
    o.start(t);
    o.stop(t + 0.4);
  },
  /** The sting: something was seen. */
  sting() {
    if (!this.on) return;
    const c = ac();
    if (!c) return;
    const t = c.currentTime;
    const out = c.createGain();
    out.gain.value = 0.22;
    const lp = c.createBiquadFilter();
    lp.type = 'lowpass';
    lp.frequency.setValueAtTime(2400, t);
    lp.frequency.exponentialRampToValueAtTime(200, t + 1.6);
    lp.connect(out).connect(c.destination);
    for (const [f, d] of [[110, 0], [164.8, 3], [233.1, -4]]) {
      const o = c.createOscillator();
      const g = c.createGain();
      o.type = 'sawtooth';
      o.frequency.setValueAtTime(f * 2, t);
      o.frequency.exponentialRampToValueAtTime(f / 2, t + 1.8);
      o.detune.value = d * 7;
      env(g, t, 0.01, 0.3, 1.8);
      o.connect(g).connect(lp);
      o.start(t);
      o.stop(t + 2);
    }
    const n = c.createBufferSource();
    const buf = c.createBuffer(1, c.sampleRate * 0.4, c.sampleRate);
    const data = buf.getChannelData(0);
    for (let i = 0; i < data.length; i++) data[i] = (Math.random() * 2 - 1) * (1 - i / data.length);
    n.buffer = buf;
    const ng = c.createGain();
    ng.gain.value = 0.35;
    n.connect(ng).connect(out);
    n.start(t);
  },
};
