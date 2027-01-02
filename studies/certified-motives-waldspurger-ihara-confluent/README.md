# Certified four-pillar audit: Motives, Gross-Waldspurger, Ihara-Bass, Confluent-Hankel

This study packages an independently audited, proof-certified four-pillar cluster:
a standalone exact-arithmetic verifier plus the full proof and audit report.
All four pillars are repaired and certified. The verifier uses only the Python
standard library (`fractions`, `itertools`, exact integer functions from `math`),
with zero floating-point constants, zero bare `assert` statements, and zero
hardcoded Brandt matrices: every Brandt entry is recomputed from ideal-class
maps, and central values are rechecked by an independent modular-symbol system.

## Four-pillar verdict

| Pillar | Verdict | Controlling finding |
| --- | --- | --- |
| 1. Brandt modules and CM periods | Repaired | All four class sets (p = 11, 23, 37, 43) pass. All three even-sign zeros of `37b1` survive at D = -23, -31, -59, each confirmed by two independent proofs (Gross divisor and modular symbols), giving ord_{s=1} L(37b1^(D), s) >= 2. |
| 2. Catalan and Toeplitz | Repaired | The Catalan quartet is exact in every degree. The constant 1440 belongs to the shifted (lag 2) Sato-Tate trace; the squared (lag 1) trace gives 360 at unit background mass. |
| 3. Ihara and Hankel | Repaired | 12/12 strict cuspidal factorizations across all 12 Brandt graphs; 1/12 ordinary undirected adjacency matrices. All 12 admit the corrected indexed-edge (dart) Ihara-Bass determinant. Both quoted barbell numbers are correct for the quotient pair. |
| 4. Confluent and divisibility laws | Repaired | The confluent Hankel determinant is exactly (-1)^R prod m_r^2 lambda_r^2 prod_{i<j} (lambda_i - lambda_j)^8 at size 2R, with nonvanishing hypotheses. The rational divisor weights must be removed (conjugation over Q) before reducing modulo 2. |

## Headline theorems and repairs

- **Rank >= 2 census at level 37.** For D = -23, -31, -59 the true Gross divisor
  (1,1,1) is purely Eisenstein with zero projection on the `37b1` eigenline;
  division by the nonzero untwisted value plus evenness of the completed twist
  proves ord_{s=1} L(37b1^(D), s) >= 2. An independent modular-symbol
  computation (no embeddings, no quaternion eigenvectors) confirms the same
  three central zeros.
- **Unit-weight / signed-pairing normalization repair.** Row-matrix Brandt
  operators satisfy W^{-1}B = B^T W^{-1} with half-unit weights, not WB = B^T W;
  the signed genus cycles require orientation transport by field conjugation,
  and the raw value 8 is correct only for the doubled cycle (factor 1/4 in the
  Waldspurger formula).
- **All-index Catalan quartet and the 1440 vs 360 resolution.**
  det H_d(C) = det H_d(xC) = 1, det H_d(RC) = 2d+3, det H_d(BC) = d+2 for every
  degree; the N^5 threshold constant is 1440 for the shifted law (lag 2) and 360
  for the squared law (lag 1).
- **Indexed-edge multigraph Ihara-Bass correction.** With darts carrying
  reversal involution and positive integer indices, det(I - uH) =
  (1-u^2)^{M-h} (1+u)^F det(I - uA + q u^2 I); verified on all 12 Brandt
  graphs both with synthetic dart indexings and with the actual unit-orbit data.
- **Exact (-1)^R confluent-Hankel identity and pre-mod-2 divisor conjugation.**
  Proved for all sizes R over any commutative ring; Kálmár parity
  f(n) == mu(n) (mod 2) follows only after conjugating D^{-1}SD over Q and
  reducing the integral inverses modulo 2.

## Files

- `verify_motives_hankel_certified.py` - standalone exact verifier (stdlib only).
- `PROOF_AND_AUDIT_REPORT.md` - full proof and audit report for all four pillars.
- `SHA256SUMS.txt` - cryptographic manifest for the study files.

## Verification

Run the three-mode exact parity check from this directory:

```bash
python3 -I -B verify_motives_hankel_certified.py
python3 -I -O -B verify_motives_hankel_certified.py
python3 -I -B -W error verify_motives_hankel_certified.py
sha256sum -c SHA256SUMS.txt
```

Receipts (CPython, this packaging): all three modes exit 0 with 0 bytes on
stderr and byte-identical stdout.

| Flags | Exit | stderr | stdout | stdout SHA-256 |
| --- | --- | --- | --- | --- |
| `-I -B` | 0 | 0 B | 3336 B | `92a7fed81ccee810d7b24900470723d3ac198128e47093971255e143dfc684d6` |
| `-I -O -B` | 0 | 0 B | 3336 B | `92a7fed81ccee810d7b24900470723d3ac198128e47093971255e143dfc684d6` |
| `-I -B -W error` | 0 | 0 B | 3336 B | `92a7fed81ccee810d7b24900470723d3ac198128e47093971255e143dfc684d6` |

Verifier SHA-256: `40b0b586ff395e36c998ca14bcfec2f53857d53f4252d9b68d146645fde52146`.
Final stdout line: `PASS | all four repaired statements, finite witnesses and negative controls`.
