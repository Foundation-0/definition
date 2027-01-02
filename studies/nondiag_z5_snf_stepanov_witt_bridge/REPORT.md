# Exact arithmetic report

All mathematical values below come from the accompanying pure-standard-library verifier; repository check results are listed separately at the end. Computations use integers and `Fraction` only. Finite enumerations are reported as finite evidence, not as unrestricted formal proofs or global geometric conclusions.

## 1. Non-diagonal `Z_5^2` lattice indices

For a nonsingular `2 × 2` integer matrix `M`, let `e_1` be the minimum `5`-adic valuation of its entries and let `e_2 = v_5(det M) - e_1`. Exhaustive kernel counts over `(Z/5^n Z)^2` for `n = 1, 2, 3` match the Smith-normal-form law

```text
I_n(M) = min(e_1, n) + min(e_2, n).
```

| Matrix | `det M` | `I_1, I_2, I_3` |
|---|---:|---|
| `[[5,0],[0,5]]` | `25` | `[2,2,2]` |
| `[[3,-4],[4,3]]` | `25` | `[1,2,2]` |
| `[[5,1],[0,5]]` | `25` | `[1,2,2]` |
| `[[7,1],[3,4]]` | `25` | `[1,2,2]` |
| `[[6,2],[3,1]]` | `0` | `[1,2,3]` |

Every tested matrix also satisfies `0 <= I_(n+1) - I_n <= 2`. For the four-way comparison, the two non-diagonal depth-1 outputs have index sum `1 + 1`, while the two diagonal inputs have sum `2 + 2`, giving gap `-2`. At depth 2 all four indices saturate at `2`, so the gap becomes `2 + 2 - 2 - 2 = 0`. The singular rank-one row is a separate brute-force witness and remains unsaturated through depth 3 with `[1,2,3]`; the finite sentinel used for its zero determinant in the code is not an SNF exponent.

These computations execute the finite lattice part of the **Next experiment** in `PEELING_AND_FRONTIERS.md`. They do not construct actual Rees pairings or prove the requested global nonnegative local sum.

## 2. Hasse-Schmidt Stepanov engine and the Wronskian bifurcation

For `E: y^2 = x^3 + x` over `F_7`, `F_11`, and `F_13`, the verifier constructs nonzero auxiliary polynomials by exact finite-field Gaussian elimination. It checks Hasse-Schmidt vanishing of order `3` on the selected quadratic-residue points, Lucas constancy `D^(k)(X^p) = 0` for `1 <= k < p`, and the Hasse bound `a_p^2 <= 4p`. The resulting explicit upper bounds are `4`, `7`, and `11`, respectively, against observed set sizes `3`, `5`, and `8`.

An adversarial check distinguishes ordinary derivatives from Hasse-Schmidt derivatives: the ordinary fifth derivative kills both `X^5` and `X - 1` modulo `5`, while `D^(5)(X^5) = 1`.

In characteristic `0`, the polynomial triple built from `(t-1)^2(t+2)`, `-(t+1)^2(t-2)`, and their sum `4` attains the sharp Mason-Stothers equality with nonzero Wronskian `12(1 - t^2)`. In characteristic `p`, Frobenius-power triples for `p = 3, 5, 7` have identically zero Wronskians and violate the naive degree bound by a factor `p`; the trap at `p = 7` gives a factor `p^2 = 49`. The common operator explanation is

```text
ker(d/dt) = F_p[t^p].
```

## 3. Dwork integrality and the Witt-carry obstruction

For the same curve at `p = 5, 7, 13`, the verifier checks through degree `10` that the zeta series has integral coefficients, that `Z(t)^p / Z(t^p)` satisfies the Dwork congruence `1 + p t Z_(p)[[t]]`, and that the ghost logarithmic derivative agrees with exact point counts.

The Witt carry

```text
C_p(1,1) = (2^p - 2)/p
```

is exactly `1, 2, 6, 18` for `p = 2, 3, 5, 7`, and is nonzero modulo `p` in each case. A separate non-Witt perturbation `1 + t/5` immediately fails the Dwork congruence. These witnesses isolate an obstruction to a naive integral Frobenius descent; they do not prove that every possible lift is impossible.

## 4. Lambert-W recurrence and solenoid stage invariance

Exact polynomial induction for the derivative recurrence

```text
p_1(w) = 1,
p_(n+1)(w) = -(n w + 3n - 1) p_n(w) + (1 + w) p_n'(w),
```

gives

```text
p_n(0) = (-n)^(n-1),
```

with values `[1,-2,9,-64,625,-7776,117649,-2097152]` for `n = 1..8`. Dividing by `n!` gives the Taylor coefficient instead; the derivative-versus-coefficient discrepancy is exactly the factor `n!`. The companion recurrence

```text
q_1(w) = w,
q_(n+1)(w) = -(2n - 1) w q_n(w) + (w + w^2) q_n'(w)
```

reproduces the signed second-order Eulerian rows through `n = 6`.

For `p = 2, 3, 5` and stages `1..4`, twelve exact rational checks confirm invariance of `tau_E(1) = m + beta r`, normalized curvature, and normalized action under the stage scaling, with `beta = 3/7`. This is algebraic cancellation, not a derivation of a physical law.

## 5. Harmonic Best-of-K inversion and branched ANOVA

For uniform linear gold scores and one top-ranked poisoned candidate, exact subset enumeration gives negative harmonic Best-of-K objectives at `D = 6, 7, 8` and positive objectives at `D = 9, 10`. Thus the first certified inversion threshold is `D* = 9`, while the deployment Best-of-K score remains `-1` at every tested `D`. A separate six-item spike witness also has positive harmonic objective and deployment score `-11/49`.

The all-`D` strict inequality is not proved by this finite script; `D* = 9` is the exact threshold within the certified range and the sharp witness supplied here.

For two rubrics and three judgments, exhaustive expectation over all `256` equiprobable worlds confirms

```text
Var(R_bar)             = 31/6,
E[judge advantage^2]  = 8/3,
E[rubric advantage^2] = 31/6.
```

These values match `sigma_R^2/m + sigma_J^2/(mn)`, `((n-1)/n)sigma_J^2`, and `((m-1)/m)(sigma_R^2 + sigma_J^2/n)` with `sigma_R^2 = 9` and `sigma_J^2 = 4`.

## 6. Preliminary even-`m` plurality-veto census

The exact bitmask decision procedure exhaustively checks every composition for each even `m` through `16`:

| `m` | Compositions | Certified universal threshold |
|---:|---:|---:|
| `4` | `8` | `3` |
| `6` | `32` | `6` |
| `8` | `128` | `15` |
| `10` | `512` | `21` |
| `12` | `2,048` | `35` |
| `14` | `8,192` | `45` |
| `16` | `32,768` | `63` |

The total is `43,688` compositions. At each tabulated threshold every composition passes and at least one fails one unit below. The checks also cover the separate three-or-more-part thresholds and the two-part least-common-multiple identity for `q = 2..30`. This is a preliminary finite census, not an all-`q` formal proof.

## 7. Verification

The following commands were run against the shipped verifier:

```sh
python3 -I -B verify_nondiag_z5_snf_stepanov_witt_bridge.py
python3 -I -O -B verify_nondiag_z5_snf_stepanov_witt_bridge.py
python3 -I -B -W error verify_nondiag_z5_snf_stepanov_witt_bridge.py
```

All three exited with status `0`, produced `0` bytes of stderr, reported `CORE=8/8` and `TRAPS=7/7`, and produced byte-identical stdout. Their common stdout SHA-256 is:

```text
8e2b3a72531e4716e71b5c70b866752058b404f53ad7ccfbb63bafb5eedd9bfe
```

The repository core checks also passed. The build tail and checker results were:

```text
Build completed successfully (21 jobs).
lake env leanchecker --fresh Definition: exit 0, empty output
lake env leanchecker --fresh Check: exit 0, empty output
```
