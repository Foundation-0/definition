# Non-normal stability certificates and Curve 389 adelic bridges

This study checks exact finite models for two questions: when damping a non-normal transport can amplify a signal, and when finite lattice calculations can support adelic lifting claims. It is for readers who want reproducible arithmetic and clear limits on what the calculations prove.

## Files

| File | Purpose |
|---|---|
| `README.md` | Scope, contents and reproduction commands |
| `DEF_CERT_STABILITY_STUDY.md` | Stability certificates, worked counterexamples and proof obligations |
| `cert_non_normal_stability.py` | 67,988 exact checks with 64 matched null controls and 0 failures |
| `CURVE389_ADELIC_DEFINITION_STUDY.md` | Finite-ring and lattice comparisons for Curve 389 |
| `verify_curve389_adelic_bridges.py` | 1,132 exact checks with 0 failures |
| `SHA256SUMS.txt` | SHA-256 digests for the five files above |

The two verifiers cover 69,120 exact checks in total. The 64 null controls are included in the 67,988 stability checks.

## Reproduce

Run from this directory. The scripts use only the Python standard library.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B cert_non_normal_stability.py
python3 -I -O -B cert_non_normal_stability.py
python3 -I -B -W error cert_non_normal_stability.py
python3 -I -B verify_curve389_adelic_bridges.py
python3 -I -O -B verify_curve389_adelic_bridges.py
python3 -I -B -W error verify_curve389_adelic_bridges.py
```

Each script returns exit code 0 in all three modes. Stdout is byte-identical across modes, stderr is 0 B, and no bytecode caches are created.

## Scope and open obligations

The stability results are finite-dimensional exact matrix and feedback identities over `Q`. They do not prove PDE blowup, cosmic censorship, confinement or fullness. The spectral and single-pass certificates are proved as stated in the study. The two-pass norm sufficiency claim is certified on an exact rational grid and has exact corner attainment. Its analytic sufficiency proof remains open.

The Curve 389 comparisons are structural analogies and finite-ring checks, not formal implications from the analytic theory. The profinite wall is limit-only. Finite truncations have nonzero functionals, while the wall appears only in the profinite limit. No finite computation captures that limit.
