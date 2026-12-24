# Snapshot of the abc-improved work of 2026-12-21

A copy, so the work survives if the pull request in Foundation-0/math0 or the session that produced it is lost. **The canonical files are in `Foundation-0/math0`, `studies/abc-improved/`, pull request #301, branch `bayan/gifted-feynman-7llype`, commit `7aa2c2c`.** Nothing here is built by this repository: `lean/PlainCount.lean` needs Mathlib and `lsernau/abc-lean@6b1a33c`, so it is not under `lean/Definition/`.

| File | What it is |
|---|---|
| `lean/PlainCount.lean` | `Abc.PlainCount.abc_quadratic`: `c ≤ exp(2^(2^59)) · rad(abc)^2`, from a count in two Witt coordinates |
| `scripts/verify_auxiliary_rank.py` | exact rank of the auxiliary system over `F_p`; `--extended`, `--grid-laws`; stdlib only |
| `check-package-sharp.log` | output of `bash scripts/check-package.sh sharp` with the module added (exit 0, 19,455 jobs, 13 kernel replays, 11 axiom reports) |
| `scripts/grid_laws_scratch.py`, `scripts/plain_cert_scratch.py` | scratch scripts behind the grid-law and enumeration claims; superseded by `--grid-laws` and the new checks in the verifier |

To rebuild: clone `Foundation-0/math0` at `7aa2c2c`, `cd studies/abc-improved`, `bash scripts/check-package.sh sharp` (Lean 4.36.0).
The scratch scripts import `verify_auxiliary_rank` from the path of the original session; fix the `sys.path` line to run them.

The discussion is on issues #4, #7 and #10 of this repository.
