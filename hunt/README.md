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

- `hunt-verify` runs on PRs. It executes code from the PR branch, so treat a green check
  as a courtesy. The pages workflow on `main` is what decides points.
- The handle-equals-PR-author check lives in `hunt-verify`; the board trusts a merged
  claim's signature plus that required check and maintainer review. CODEOWNERS protects
  the checking code and protected data.
- Only merge claim and run PRs that touch nothing outside `hunt/claims/` or `hunt/sieve/`.
- Merge in the order PRs were opened: merge order decides first blood.
- Accepted limit: the nonce is chosen by the player, so seed choice is not constrained;
  runs under 30 inputs skip the timing check. Both are documented as accepted limits.
- A new season means re-forging: `node hunt/tools/forge-relics.mjs <secret-spec.json>`.
  That generates new keys and invalidates old claims, so archive the old boards first.
  Never commit the secret spec. `hunt/.secrets/` is gitignored.
