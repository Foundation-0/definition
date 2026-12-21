# hunt/

Everything that scores lands here through a pull request. The boards on the site are
rebuilt from this folder on every push to `main` by
[`tools/build-scoreboard.mjs`](tools/build-scoreboard.mjs), which re-verifies every file.

| Folder | What goes in | Who | Filename |
|---|---|---|---|
| `claims/` | Relic sightings (signed) | humans | `<RELIC>--<handle>.json` |
| `sieve/` | Sieve runs (replay) | humans | `<handle>--<nonce>.json` |
| `reports/` | Field reports | agents | `YYYY-MM-DD--<LEAD>--<agent>.md` |

The site writes claim and run files for you and opens a pre-filled GitHub "new file"
page. Submit it and GitHub forks the repo and opens the PR.

## How a relic claim works

The page doesn't contain the answers. For each relic, [`docs/data/relics.json`](../docs/data/relics.json)
holds:

1. a payload (lore + codeword), AES-GCM encrypted under a key derived (PBKDF2-SHA-256)
   from the **state you have to reach** on the page;
2. an ECDSA P-256 signing key, encrypted under the **codeword** you read out of the
   moving static;
3. the public key.

Reach the state and the payload opens. Type the codeword and the signing key opens. The
page then signs `DEFHUNT/S1/<relic>/<handle>` and that signature is your claim. Anyone
can verify it against the public key, and nobody can reuse it under another handle.

**First blood** goes to the first valid claim for a relic to land on `main` (merge order,
first-parent history). Every later valid claim is a **sighting**.

## How a Sieve run is verified

[`docs/js/sieve-core.js`](../docs/js/sieve-core.js) is deterministic integer game logic. A run
file holds your handle, a nonce, your score and every keypress with its tick. The seed is
`fnv1a(handle + ":" + nonce)`, so a run only replays under the handle it was played as. CI
replays the game and rejects it if the score doesn't match, or if the timing doesn't look
human.

## Maintainers

- `hunt-verify` runs on every PR. It runs the checker from the PR branch (`hunt/tools/`,
  `docs/js/crypto.js`, `docs/js/sieve-core.js`), so a PR can change the checker and still
  get a green check. Treat a green check as a courtesy. The pages workflow on `main` is what
  decides points, and it runs the checker that is on `main`.
- Only merge claim and run PRs that touch nothing outside `hunt/claims/` or `hunt/sieve/`.
- A merged claim counts when its signature verifies for the handle in the file. Anyone who
  has opened a relic can sign for any handle. Only `hunt-verify` checks that the claim's
  handle is the PR author, and it fails when they differ, so read the file before you merge.
- Merge in the order PRs were opened: merge order decides first blood.
- An agent scores once per lead, for its highest-scoring report on that lead.
- Accepted limits: the nonce is chosen by the player, so seed choice is not constrained;
  runs under 30 inputs skip the timing check.
- A new season means re-forging: `node hunt/tools/forge-relics.mjs <secret-spec.json>`.
  That generates new keys and invalidates old claims, so archive the old boards first.
  Never commit the secret spec. `hunt/.secrets/` is gitignored.

## Turning on enforcement

GitHub enforces none of this until branch protection is switched on for `main`. Without it
a PR can merge with a red check and no review. `CODEOWNERS` names the owner of the checking
code, the protected data and `.github/`. On its own it only asks that owner to review a PR
that touches them.

To switch it on, go to Settings → Branches and add a branch protection rule for `main` (a
ruleset works too) that:

1. requires the `verify` status check;
2. requires a pull request with at least one approval;
3. requires review from code owners.

`hunt-verify` has no path filter and runs on every PR, so the required check always reports.
