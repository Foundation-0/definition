# LiftedConeDefect, Candidate Universal Transpose Rigidity, and the PR #12 General-F Lifting Refutations

Scope: exact-arithmetic evidence only (integers and `Fraction`, F_2/F_3/F_5/F_p arithmetic, zero floats in any check). Honest status: **0 of 6** open target conjectures are proved here. What follows are verified sharp boundaries, two refutations, and one rescue hypothesis.

## Reproduce

From the repository root:

```
python3 -I -B studies/lifted-cone-defect-and-pr12-lifting/verify_cubic_cone_killgate.py
python3 -I -B studies/lifted-cone-defect-and-pr12-lifting/verify_lifted_cone_and_lifting.py
```

| Script | Final line | stdout SHA-256 (`-I -B` replay of corrected scripts with current helper) |
|---|---|---|
| `verify_cubic_cone_killgate.py` | `CHECKS=295 FAILURES=0` | `1578aee6fcec3582dd33fb095fc0b1728d961a177adb4a1386c96824c3b6c397` |
| `verify_lifted_cone_and_lifting.py` | `CHECKS=5936 FAILURES=0` | `2d32055162da41f863b3324f67c766f9d66afbb32ea652c0ad038913883499c0` |

Both corrected scripts exited 0 with empty stderr in the in-memory replay; other modes on this revision remain to be rerun and use no bare `assert`. The first script embeds the 13 exact `Z^3` witnesses it replays, so it needs nothing outside this folder. The second imports `explorations/scripts/verify_witt_obstruction.py` from this repository and embeds the one witness it needs. Lean side: `explorations/lean/Explorations/S6Parent/PluckerTransposeRigidity.lean` at commit `0d19826a` (8 pure-`Init` theorems, `leanchecker --fresh` rc=0, no `sorry`, no `Classical.choice`).

## 1. LiftedConeDefect

A `LiftedConeDefect` is a 5-tuple `(C, C_fact, Sym^2, W, mu_3)`:

1. `(C, +, o)` is a commutative ordered semiring (entrywise product `o`) with a factorizable subsemiring `C_fact`.
2. `Sym^2 : x -> x o x` is the degree-2 Hadamard lift.
3. `W` is a dual pricing functional with `W(C_fact) >= 0` and a witness `x` with `W(x) >= 0 > W(Sym^2 x)`.
4. `mu_3(S) = (E, F) = (e_2(S), e_3(S))` on trace-one rank-3 Gram states `S`, with discriminant `D_3(S) = det(3S - I) = 27F - 9E + 2` and four-point curvature gap `Delta_4(S) = 2(s_2 - s_3)`.

### Cubic envelope and axial duality (verified)

With `r` the axial parameter, the moment envelope is `max(0, 1 - 3r^2 - 2r^3) <= 27F <= 1 - 3r^2 + 2r^3`.

- **Upper boundary (`tau = +1`).** All 5 of 5 sharp `n >= 10` spectral-Turan integer-vector witnesses have `D_3 > 0` and `tau^2` between 0.952 and 0.999996 (11 of 13 witnesses lie in `D_3 > 0`). The heptagon cone point `S = diag(1/4, 1/4, 1/2)` gives `(E, F) = (5/16, 1/32)`, `H = 1/32`, exactly on this arc.
- **Lower boundary (`tau = -1`).** The iterated square incentre fractal has `tau^2 = 1` at every level, `D_3 -> -1/256`, `Delta_4 -> 1/4`, with limit `s = (3/8, 1/4, 3/8)`.
- **Interior.** The rectangle family `Q_rect(a)` lies strictly in `D_3 > 0`, with `Delta_4(a) = 2(a^2 - 1)/(a^4 + 4a^2 + 1)`. The star `K_{1,4}` is the apex (`D_3 = 0`, `Delta_4 = 0`).

So the same cubic envelope carries two polar objects: acute-cone witnesses concentrate on one dominant axis, while non-tree 4-terminal Schur resistances depress a single crossing eigenvalue.

### Hadamard polarity (verified, two-sided)

- On the 9-vertex `K_4`-free witness `w3_n9_nonobtuse_sharp`, the Motzkin-Straus copositive matrix `W = 2J - 3A` satisfies `<W, G> = +669790 > 0` but `<W, G o G> = -261387886 < 0`. The sign pattern over `k = 1..5` is `[+, -, +, +, +]`: blind at degree 1, exposed at degree 2, healed at higher degree.
- The opposite direction also occurs. For the 52-orbit `5 x 5` rank-3 block `G_B` in `DNN_5 \ CP_5`, the Horn pairing is `<J - 2A(C_5), G_B> = -1 < 0`, yet `G_B o G_B` has an exact nonnegative CP decomposition and pairs to `+9`.

The two examples show opposite sign behavior under Hadamard squaring. The 9-vertex witness is doubly nonnegative, and its square is certified outside CP; its original CP membership is not established. The Clebsch block alone is certified DNN outside CP before squaring. The other twelve spectral-Turan witnesses need not be DNN. The Clebsch 16-vertex mixture shows the degree-1-blind, degree-2-exposed signature too: mean `mono_deg = 3/2`, variance `3/4 > 0`.

### Honest kills

- Rescaling by `kappa > 0` leaves `S = G / tr(G)` unchanged, so a base-`pi` rescaling cannot be detected inside the algebraic cone.
- The Witt `Q_3` Gram matrix has `det(S) = 0`, which restates one linear dependence and proves no general-F lifting bound.

## 2. Universal Transpose Rigidity

**Candidate bound** (`char K != 2`; finite evidence and a proved multiplicity inequality, but no established general reduction for singular or non-diagonalizable matrices). For every `M >= 1` and all `P, Q` in `Mat_{M x M}(K)`: `rank(SWAP_M - P (x) Q^T) >= M(M-1)/2`, with equality at `P = Q = I`.

Setup: `A_m = EPR_02 (x) EPR_13` is the crossing tensor and `B_m = (EPR_01 (x) EPR_23) (+) (EPR_03 (x) EPR_12)` is the planar direct sum, each with bond dimension `m`.

- **`m = 2`.** `A_2 <= B_2` holds over `Z` by the Plucker identity `delta_02 delta_13 = eps_01 eps_23 + delta_03 delta_12` (`dim Alt^2(K^2) = 1`).
- **`m = 3`.** `dim Alt^2(K^3) = 3`, and all 167 non-identity `M` in `GL_3(F_2)` give `rank(M (x) M - I_9) >= 4`.
- **Squares.** A restriction `A_m^{(x)2} <= B_m^{(x)2}` needs `C(m^2, 2) <= 2m^2 + 1`, i.e. `m^4 - 5m^2 - 2 <= 0`. At `m = 3` this reads `36 > 19`. For all `m >= 3`, `m^4 - 5m^2 - 2 = (m^2-9)^2 + 13(m^2-9) + 34 >= 34 > 0`. The arithmetic violates this proposed necessary condition for every `m >= 3`; the general tensor obstruction remains conditional on the universal rank bound.
- **Evidence.** The eigenvalue-partition bound `<= d(d+1)/2` was checked on 5004 splits (`d = 1..9`), and `min rank(SWAP_3 - P (x) Q^T) = 3` on 49 structured pairs over `F_3` and `F_5`.

**Open boundary.** For `N >= 3` copies, the multi-Kronecker bound `min rank(SWAP_M - sum_a P_a (x) Q_a^T)` for more than one term is not proved. A single `M = 3` probe has rank 5.

## 3. PR #12: general-F lifting bound

The question in PR #12 was whether `e_eff(F) >= e_eff(A) + m q` holds for arbitrary homogeneous `F`, with `A = [x_m^b] F` and `q = p^m`. The exact computations (`F_p`, `p = 5, 7`) support two proposed refutations and one rescue. The verifier samples units (including all 0 < |k| < p); the displayed maxima are for tested arms, not an exhaustive assertion over arbitrary integers.

**Refutation 1: `m = 4`, `b = 1`.**

| `p` | `L_eff(A)/q` | `L_eff(F)/q` | Consequence |
|---|---|---|---|
| 5 | 12 | 14 | `e_eff(F) = e_eff(A) + 3q < e_eff(A) + 4q` |
| 7 | 20 | 22 | `e_eff(F) = e_eff(A) + 3q < e_eff(A) + 4q` |

**Refutation 2: `m = 3`, `b = p` (Frobenius saturation).**

| `p` | `L_eff(A)/q` | `L_eff(F)/q` | Consequence |
|---|---|---|---|
| 5 | 36 | 45 | `e_eff(F) = e_eff(A) + 14q < e_eff(A) + 15q` |
| 7 | 80 | 93 | `e_eff(F) = e_eff(A) + 20q < e_eff(A) + 21q` |

Both use a residue-conditioning selector followed by a degree-2 lift. The first bound is false from `m = 4`, and the weaker `3bq` bound fails at `b = p`.

**Rescue for `1 <= b < p`.**

- **`m = 3` (`p = 5, 7, 11`).** The invariant `k_0 * slope_t[z_0^{2p^2}] - [z_0^{p^2} z_1^p]` equals `k_0/2`, nonzero for every `k_0` in `F_p^x`. This includes the exceptional zero-slope point `k_0 = 1/2`, so the shift-`2q` coefficient cannot be cancelled along any unit residue class.
- **`m = 4` (`p = 5, 7`).** `[z_0^{2p^3}] u_4(k_0 + t p^2)` is non-constant in `t` for every `k_0` in `F_p^x`.
- **Induction balance.** `4bq + 2(3bq) = 10bq`, so the `m`-free floor `e_eff(F) >= e_eff(A) + 3bq` is exactly what the `5(v_0 + v_1) <= 4d + 2e` induction needs. This is proved in Lean as Theorem 7 of `PluckerTransposeRigidity.lean`.
- **Large primes.** For `p > M >= b`, saturation `b >= p` cannot occur, so `1 <= b < p` is the relevant regime.

**Open.** A complete proof of `e_eff(F) >= e_eff(A) + 3bq` for arbitrary multi-term `F` with `1 <= b < p` is not established. The discussion is in PR #12 of this repository (comment 7954526682, `#issuecomment-7954526682`).

## 4. Lean inventory (`PluckerTransposeRigidity.lean`)

1. Plucker crossing identity on `{0,1}^4` (`propext`).
2. Eigenvalue-partition bound `m1(m1+1) + mm1(mm1-1) + pairProd2Sum <= d(d+1)`.
3. `m = 2` versus `m >= 3` phase transition at `N = 1` and `N = 2`.
4. Walsh-Hadamard four-point curvature `p3 - p2 = 2(s2 - s3)`.
5. Lower cubic boundary and `Q_rect` interior, with polar endpoints `(3/8, 1/4, 3/8)` and `(1/4, 1/4, 1/2)`.
6. Two-sided Hadamard polarity witness (`propext`).
7. General-F refutation inequalities and the `m`-free preservation `5(v0 + v1) <= 4d + 2e` under `e' + 3bq <= e`.
8. Unified audit (`propext`).

Axioms: 5 of 8 theorems use none, 3 of 8 use only `propext`; no `Classical.choice`, no `Quot.sound`, no `sorry`.

## Note on verifier output

The G1 label identifies spectral-Turan witnesses rather than asserting cone membership.
