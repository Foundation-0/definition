# Superadditive Witt-Level Stability and Exact Three-Coordinate Witt Pole Dimensions

This study classifies digit-level vectors preserved by mod-`p` Witt sums and products, and gives an exact dimension formula for one-centre 3-coordinate Witt pole kernels over `F_p`. It resolves `PEELING_AND_FRONTIERS.md` and explains cancellations like `441` vs `431` at `(5, 2, 3)`. Pure-Init Lean 4.36.0 proves abstract stability and slice results. Exact Python checks ghost inversion and Laurent separation.

## Theorem A: Universal Superadditive Witt-Stability Classification

Fix a prime `p`, depth `m >= 0`, and natural-valued levels `ell_0, ..., ell_m in N`. Extend `ell` additively to monomials in `x_0..x_m, y_0..y_m`, and set `q_j = ell_j / p^j`. Every monomial occurring mod `p` in Witt sums `S_k` and products `P_k` (`0 <= k <= m`) has level at most `ell_k` if and only if `q_i + q_j <= q_(i+j)` for all `i + j <= m` (`p^j ell_i + p^i ell_j <= ell_(i+j)`, forcing `ell_0 = 0`).

Necessity uses `V^i[a] * V^j[b] = V^(i+j)[a^(p^j) b^(p^i)]` in char `p`, isolating `x_i^(p^j) y_j^(p^i)` in `P_(i+j)`. Sufficiency uses `q_i <= q_j` to bound `S_k` by `p^k` and product sums by `ell_k`. `Superadditive.lean` proves this for the abstract predicates `SumShape` and `ProdShape`. The universal Witt support and necessity bridge is external and checked by ghost inversion in Python.

Upper-half charging `q_j = 1_(2j > m)` is Witt-stable for every `(p, m)` because two charged indices cannot sum below `m + 1`. Stability alone does not bound low-coordinate poles: at `(p, m, D, M) = (5, 2, 2, 3)`, the level-0 monomial `x_1^15` (weight `75 <= 3 Q`) has cleared `u_0` exponent `125 - 150 = -25` at `k = -1`.

## Theorem B: Exact One-Centre Three-Coordinate Witt Pole Dimension

Let `p` be an odd prime, `m = 2`, `Q = p^2`, and `D, M >= 0` (the proof does not require `D <= M`). Let `K_0(p, D, M)` be the `F_p`-vector space of polynomials `P(x_0, x_1, x_2)` of `(1, p, Q)`-weighted degree at most `M Q` such that `u_0^(A_k Q) P(u^k w)` is polynomial in `u_0..u_2, w_0..w_2` for all `0 < |k| < p`, where `A_k = (1 - k) D` for `k > 0` and `A_k = D - k M` for `k < 0`.

For `0 <= N <= M Q`, `0 <= H <= floor(2 N / p)`, and `1 <= s <= p - 1`, set `B_s = min(s N + (1 - s) D Q, (s - p) N + (D + (p - s) M) Q)` and `r_s = max(0, ceil((p H - B_s) / Q))`. Then:

```text
dim_{F_p} K_0(p, D, M) = sum_{N=0}^{M Q} sum_{H=0}^{floor(2 N / p)} max(0, 1 + floor(H / (2 p)) - sum_{s=1}^{p-1} r_s)
```

Symbolic Laurent Teichmuller scaling `[t] w` separates weighted degrees `N`, and localizing at `w_0` reduces generic two-vector `(u, w)` polynomiality to the slice `w = 1`. On `U = (1, z_1, z_2)`, exact `W_3` powering for every integer `k` gives `(1, k z_1, k z_2 + C(k, 2) z_1^(2p) + gamma_k z_1^p)` with integer carry `gamma_k = (k - k^p) / p` (`gamma_(s-p) = gamma_s - 1 mod p`).

Applying the `(p, p^2)`-filtration shear `sigma_(-gamma_k/k) : (z_1, z_2) -> (z_1, z_2 - (gamma_k / k) z_1^p)` to `F_k = f(U^k)` removes the carry. The resulting carry-free substitution preserves `H = a + 2 p b`. Writing each block as `z_1^H g(Y)` (`Y = z_2 / z_1^(2p)`), pole bounds become divisibility by `(Y - c_s)^(r_s)` at `p - 1` distinct points `c_s = (s - 1) / (2 s)` in `F_p`.

In `PoleDimension.lean`, `one_centre_witt_pole_dim_exact` proves `Nonempty (FpLinEquiv p (K0 p D M) (Fin (predictedDim p D M) -> Fp p))` for the family of weight-`N` slice filtration spaces (`deg 0 = -infinity`, valid at negative bounds). `slice_equiv_generic_w` proves generic `W` vs `W = 1` via `B^k = W`. Symbolic Laurent `t^N` separation and combined-weight two-vector elimination are external and checked in Python.

## Exact Witnesses and Independent Ghost-Algebra Census

At `(p, D, M) = (5, 2, 3)` and `(N, H) = (65, 13)`, only `r_4 = 1` (`c_4 = 1`) is nonzero, giving `P = x_0^25 x_1^3 x_2 - x_1^13`. Both monomials individually have cleared order `-5` at `k = -1`, while their difference jumps to `+20` and has cleared orders `(0, 15, 30, 70, 20, 5, 15, 25)` across `k = 1, 2, 3, 4, -1, -2, -3, -4` (`dim K_0 = 441` vs `431` admissible monomials).

| Parameter Triple `(p, D, M)` | Formula `dim K_0` | Ghost Slice Elim | Generic `(u, w)` Elim | Monomial Dim | Cancellation Gain |
| --- | ---: | ---: | ---: | ---: | ---: |
| `(3, 0, 1)` | `14` | `14` | `14` | `14` | `0` |
| `(3, 3, 2)` | `13` | `13` | `13` | `12` | `1` |
| `(3, 2, 3)` | `122` | `122` | `122` | `120` | `2` |
| `(3, 3, 5)` | `449` | `449` | `slice` | `396` | `53` |
| `(5, 2, 3)` | `441` | `441` | `slice` | `431` | `10` |
| `(7, 1, 2)` | `496` | `496` | `slice` | `496` | `0` |

Across all `36` census triples (`p in {3, 5, 7}`, including `D = 0`, `D = M`, and `D > M`), the closed-form formula matches ghost-derived slice elimination `36/36`, generic two-vector `(u, w)` elimination `14/14`, and unseparated combined-weight Laurent elimination `6/6`.

Across all `24` level-vector audits (`(p, m)` in `{(2,2),(2,3),(2,4),(3,2),(5,2),(7,2)}`), ghost-inverted mod-`p` `S_k, P_k` agree `24/24` with superadditivity (including `constant_q1_fails_prod` passing `S_k` and failing `P_k`). Across all `24` `W_3` power-carry checks, `-gamma_k / k` cancels `18/18` nonzero carries while the wrong sign `+gamma_k / k` cancels `0/18`.

## Pure-Init Lean 4.36.0 Formalization and Counterfactual Verification

The Pure-Init Lean `4.36.0` library (`WittPoleSpectrum.lean` + 4 submodules, `5,614` lines) builds with `-DwarningAsError=true` and zero Mathlib, `sorry`, `native_decide`, `Classical.choice`, or floats. `Check` and `CheckSignatures` give `6,695` lines (`7,117` with `KernelAudit.lean`). `FieldPoly.lean` defines `cring`. `PoleDimension.lean` (3) and `Superadditive.lean` (1) set `maxRecDepth 100000`.

`Check.lean` prints axioms for `1005` unique constants (`470 []`, `104 [propext]`, `431 [propext, Quot.sound]`), and `lake env leanchecker --fresh` passes on `WittPoleSpectrum`, `Check`, and `CheckSignatures`.

`KernelAudit.lean` checks all `1,669` library constants (`1,643` replay-eligible, `1` `ctorIdx._impl`, `25` `_unsafe_rec`, with `717 []`, `123 [propext]`, `2 [Quot.sound]`, `827 [propext, Quot.sound]`), `44` core definitions (including `K0`), `13` `rfl` locks, `5` structures, and `12` exact theorem signatures.

The read-only zero-float verifier checks all `84` ordered frames, independently recomputes all 4 equivariance arms and both decoy arms, and cross-checks `data/f0d2_counterfactual_verdict.json` against the vendored MIT `counterfactual_harness` (`12` files, `13/13` self-test). `decoy_collapse` verifies `36/36` real vs `0/36` cyclic-shift and `0/18` wrong-sign shear decoys, with `max_drop = 0` on `equivariance`.

`positive_control` checks `12` controls (6 triples, `x_0^25 x_1^3 x_2 - x_1^13`, `x_1^15` `-25`, `constant_q1_fails_prod`, `18/18` `-gamma_k/k`, distinct `c_s`, and `D = 0` vs `D > 0`). `frame_parity` checks `84/84` frames, and `--fault-test` runs `61` file faults plus `5` gate checks (`66` total). At `eps = 1/20`, `final_score = 1.000000000000` (`all_gates_passed = True`, `smoothed_product = 194481/160000`).

## Prior Art, Licensing and Scope Boundaries

Ramification filtrations on Witt vectors with constant normalized weight (`Fil^m + Fil^m <= Fil^m`, `Fil^m * Fil^n <= Fil^(m+n)`) are classical: J.-L. Brylinski (Ann. Inst. Fourier 33(3):23-38, 1983), K. Kato (1989), S. Matsuda (1997), L. Thomas, J. Borger, and C. Davis and K. S. Kedlaya. Explicit three-coordinate Witt formulas for canonical liftings were studied by L. R. A. Finotti.

The pole system and `m = 1` carry-depth baselines originate in `lsernau/abc-lean` (`Vojta/AuxiliaryPolynomial/Poles.lean`) and `Foundation-0/definition` (`#9`, `#12`, `#13`, `#18`, `PEELING_AND_FRONTIERS.md`). Theorem A gives the universal `iff` stability law, and Theorem B gives the exact one-centre `m = 2` dimension. Two-centre intersection and `abc` tower collapse remain open.

The vendored grading package under `vendor/counterfactual_harness/` is distributed under the MIT License (`vendor/counterfactual_harness/LICENSE`).

## Reproducing All Checks

```sh
# Cold offline verification: Stage-1 34/35 tree pin, 3-mode Python -I parity, vendored harness CLI, 66 fault tests, Lean 4.36.0 KernelAudit & leanchecker --fresh
./r4.sh
```
