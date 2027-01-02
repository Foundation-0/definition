# Brandt-Eichler-Atkin-Lehner Motives: B_{23,inf} Golden-Ratio J_0(23) and B_{37,inf} Rank-1 37a1 vs Rank-0 37b1

This folder contains a standalone exact-arithmetic verifier (pure Python standard
library, `int` and `Fraction` only) that certifies eight finite algebraic checks
(`C01` to `C08`) and fires eight adversarial traps (`T01` to `T08`) covering
from-scratch supersingular quaternion maximal orders, Brandt-Hecke matrices for
`B_{37,inf}` and `B_{23,inf}`, the Atkin-Lehner `T_2(Pi_-)` Gross-Waldspurger
zero-forcing, two-sided Hasse-Weil Hankel bounds, Mestre-Nagao rank bias, and
Stepanov Hasse-derivative auxiliary polynomials.

Zero hardcoded Brandt matrices: every ideal class, unit count, Brandt matrix,
and Atkin-Lehner permutation is derived from scratch via exact quaternion
lattice HNF, rational LLL reduction, and `LDL^T` quadratic-form enumeration.

Everything below is proved by exact computation inside the script. Nothing here
claims any open global conjecture; the proved-vs-conjectural boundary is stated
explicitly at the end.

## Files

| File | What it is |
|---|---|
| `verify_brandt_eichler_b23_golden_b37_rank1.py` | Standalone verifier, stdlib only, zero asserts, zero floats |
| `results.json` | Fresh machine-generated results payload from a clean run |
| `README.md` | This document |
| `SHA256SUMS.txt` | SHA-256 digests of all files in this folder |

## Reproduce the verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_brandt_eichler_b23_golden_b37_rank1.py
python3 -I -O -B verify_brandt_eichler_b23_golden_b37_rank1.py
python3 -I -B -W error verify_brandt_eichler_b23_golden_b37_rank1.py
```

All three modes must return exit code 0, write 0 bytes to stderr, and produce
byte-identical stdout. Reference stdout SHA-256:

```text
fd586a6e5d19b4b5c6dcb5db01373657a81741aa98a4ced2be6e9398bd87d668
```

Expected summary line:

```text
CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA256_12: 4545c63a8f09
```

## Verify file integrity

```sh
sha256sum -c SHA256SUMS.txt
```

## Exact contents

### C01 and C02: B_{37,inf} Brandt system, Rank-1 37a1 vs Rank-0 37b1, and Gross-Waldspurger zero-forcing

Maximal order `O_0 = <1, i, (1+j+k)/2, (i+2j+k)/4>` in the definite quaternion
algebra `B_{37,inf} = (-2, -37 / Q)`, certified closed under multiplication with
exact reduced discriminant `det(G_Trd) = 1369 = 37^2`. Exact ideal-class
enumeration yields:

- class number `h(37) = 3`,
- unit counts `[2, 2, 2]`,
- Eichler mass `sum 1/w_i = 3/2 = (37-1)/24`.

From-scratch symmetric integer `3x3` Brandt matrices `B(ell)` for all 11 primes
`ell = 2..31` plus the Atkin-Lehner matrix

```text
B(37) = [[1,0,0],[0,0,1],[0,1,0]]  (an involution: B(37)^2 = I_3)
```

The canonical orthogonal eigenbasis built purely from `B(37)` is
`v_eis = (1,1,1)` (Eisenstein eigenvalue `ell+1`), `v_37a1` with `B(37) = -1`,
and `v_37b1` with `B(37) = +1`. All 11 Brandt matrices are symmetric, commute
pairwise, and their eigenvalues match live `F_ell` point counts of BOTH curves
on all 11/11 primes:

| ell | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `a_ell(37a1)` rank 1, `y^2+y = x^3-x` | -2 | -3 | -2 | -1 | -5 | -2 | 0 | 0 | 2 | 6 | -4 |
| `a_ell(37b1)` rank 0, `y^2+y = x^3+x^2-23x-50` | 0 | 1 | 0 | -1 | 3 | -4 | 6 | 2 | 6 | -6 | -4 |

C02 proves the exact Cayley-circle projector identity

```text
B(37) = I_3 - 2 Pi_-,   Pi_- = v_37a1 v_37a1^T / <v_37a1, v_37a1>
```

with `Pi_-` an exact symmetric idempotent rank-1 projector, so `T_2(Pi_-) =
I - 2 Pi_-` is an involution equal to `B(37)`. Since the `F_37`-rational
supersingular basepoint `e_0` is fixed by `B(37)` and `B(37)` is self-adjoint,

```text
<e_0, v_37a1> = <B(37) e_0, v_37a1> = <e_0, B(37) v_37a1> = -<e_0, v_37a1> = 0
```

forcing the Gross-Waldspurger algebraic central-value period
`|<e_0, v_f>|^2 / <v_f, v_f>` to vanish identically on Rank-1 `37a1` (period
`0`, so `L(37a1, 1) = 0`) versus the nonzero value `2/3` on Rank-0 `37b1`.

### C03 and C06: B_{23,inf} Golden-Ratio modular abelian surface J_0(23)

Maximal order `O_0 = <1, i, (1+j)/2, (i+k)/2>` in `B_{23,inf} = (-1, -23 / Q)`,
certified closed with `det(G_Trd) = 529 = 23^2`. Exact enumeration yields:

- class number `h(23) = 3`,
- unit counts `[4, 2, 6]`,
- Eichler mass `11/12 = 22/24`,
- self-adjointness weight `W = diag(3, 6, 2)` (all `B(ell)` are `W`-self-adjoint
  and commute pairwise),
- `B(23) = I_3` (all three supersingular j-invariants at `p = 23` lie in `F_23`).

The cuspidal characteristic polynomial of

```text
B(2) = [[1,2,0],[1,1,1],[0,3,0]]
```

is identically `x^2 + x - 1 = 0` (discriminant 5), so the cuspidal Hecke field
is the Golden-Ratio ring `Z[(1+sqrt(5))/2]`. Exact Hecke relations:

```text
B(5) = 2 B(2),   B(7) = 2 B(2) + 2 I_3
```

All 6 primes `ell = 2..13` have cuspidal discriminant `5 k^2` (strictly inside
`Q(sqrt(5))`) and satisfy exact rational Ramanujan-Petersson for both Galois
conjugates. C06 verifies exact Cayley-Hamilton
`(B(2) - 3 I)(B(2)^2 + B(2) - I) = 0` and the cuspidal power traces

```text
tr(B(2)^k) - 3^k = (-1)^k L_k = [2, -1, 3, -4, 7, -11, 18, -29]   (k = 0..7)
```

the signed Lucas sequence, linking `J_0(23)` to the `SL(2, Z)` hyperbolic Arnold
Cat map `M_phi^2 = [[2,1],[1,1]]` where `M_phi = [[1,1],[1,0]]`.

### C04 and C05: two-sided Hasse-Weil Hankel, Mestre-Nagao bias, Stepanov on 37a1

Exact-`Q` two-sided Hasse-Weil Hankel positivity: with empirical moments
`u_ell = a_ell^2 / ell` in `[0, 4]` and `B(mu)_k = 4 mu_{k+1} - mu_{k+2}`, the
determinants `det H_d(B mu) > 0` for `d = 0..4` on `37a1`, `37b1`, and (via
exact Newton power sums on the 12 Galois-conjugate values) on `J_0(23)`. The
Catalan Sato-Tate benchmark `det H_d(B C) = d + 2` (`d = 0..6`) also holds
exactly.

Exact Mestre-Nagao trace bias `sum_{ell<=31} a_ell / ell` separates the ranks:

```text
37a1 (rank 1): -309060604/103488385   (about -2.986)
37b1 (rank 0): +10803316057/20056049013 (about +0.539)
separation > 7/2
```

C05 builds from-scratch Stepanov Hasse divided-power auxiliary polynomials
directly on `37a1` at its supersingular primes, with Hasse order 3:

| p | points | deg Phi | bound on S_+ | actual S_+ |
|---|---|---|---|---|
| 17 | 18 = p+1 | 45 | 15 < 17 | 8 |
| 19 | 20 = p+1 | 50 | 16 < 19 | 9 |

Both bounds are nontrivial (`< p`), certifying supersingularity from the
explicit auxiliary polynomial rather than from point counting alone.

### C07 and C08: RNS split and unified registry

Both `B_{23,inf}` and `B_{37,inf}` split as `M_2(F_13)`: the mod-13 trace form
has rank 4 and all 16/16 basis products match the explicit `2x2` matrix
representation. C08 aggregates the seven pillars into a single registry verdict.

## Adversarial trap table

| Trap | Statement | Fired |
|---|---|---|
| T01 | Non-maximal closed suborder in `B_{37,inf}` inflates `det(G_Trd)` 4x: `5476 != 1369 = 37^2` | yes |
| T02 | Non-fixed `F_{37^2}` basepoint `e_1` breaks Gross-Waldspurger zero-forcing (`<e_1, v_37a1> = 1 != 0`) | yes |
| T03 | Raw unweighted `B_{23,inf}` Brandt asymmetry (`2 != 1`, `1 != 3`) without `W = diag(3,6,2)` | yes |
| T04 | Ramification radical `I_p^2 = 0` (rank 4 drops to 2) at `p = 23` and `p = 37` | yes |
| T05 | Perturbing `a_2(37a1): -2 -> 3` (Ramanujan violation `u_2 = 9/2 > 4`) flips `det H_d(B mu) < 0` at `d = 1` while unshifted `H_d(mu) > 0` | yes |
| T06 | Galois-conjugate RP violation on `J_0(23)` (`s1 = 4, s2 = -1`, disc 20 yet `8 - P1 < 0`) caught in exact `Q` | yes |
| T07 | Single-prime Mestre-Nagao inversion at `ell = 29` (`+6` rank-1 vs `-6` rank-0) | yes |
| T08 | Ordinary derivative collapse on `x^17 - 1` at `p = 17` (`g' = 0`) vs Hasse `D^{(17)} = 1` | yes |

## Proved vs conjectural boundary

Proved here, by exact computation: the maximal-order certificates, class
numbers, unit counts, masses, every Brandt matrix entry, the 11/11 live point
count matches, the `B(37) = I - 2 Pi_-` involution identity, the vanishing
period `0` vs `2/3` on the two eigenvector lines, the Golden-Ratio characteristic
polynomial and Hecke relations, the Lucas trace identity, the exact-`Q` Hankel
positivity on the stated finite prime sets, the Mestre-Nagao separation on
`ell <= 31`, the Stepanov auxiliary polynomial bounds at `p = 17, 19`, and the
`M_2(F_13)` splits.

Not claimed here: any statement about all primes, any analytic continuation, or
any unproved global conjecture (for example the full Birch and Swinnerton-Dyer
conjecture or the general Gross-Waldspurger formula). The rank labels "rank 1"
and "rank 0" refer to the known analytic ranks of `37a1` and `37b1`; this script
certifies the finite algebraic shadow of that data, not the analytic ranks
themselves.
