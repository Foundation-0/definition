// Change these if you fork the hunt.
export const CONFIG = {
  repo: 'ahrazzle/definiton',
  branch: 'main',
  site: 'https://ahrazzle.github.io/definiton/',
  atLargeSince: '2026-12-18T00:00:00Z', // lsernau/abc-lean@6b1a33c
};

export const gh = (path = '') => `https://github.com/${CONFIG.repo}${path}`;

/** A pre-filled "create new file" page. For non-collaborators GitHub forks and opens a PR. */
export function newFileUrl(dir, filename, value, message) {
  const q = new URLSearchParams({ filename, value, message });
  return `https://github.com/${CONFIG.repo}/new/${CONFIG.branch}/${dir}?${q.toString()}`;
}
