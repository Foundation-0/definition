# Equidistant Rigidity and Congruence Enclosure Proofs

This standalone Lean 4.36.0 package proves finite-dimensional rational rigidity results for `BareCatZeroCone` and exact matrix-congruence enclosure bounds for certified sparse cluster pruning. Both Lean modules use only Lean's built-in `Init` library, with zero Mathlib imports, zero `sorry`, zero `native_decide`, and zero custom axioms.

## Files

| File | Purpose | Verification |
|---|---|---|
| `DefinitionMasterTheorem.lean` | 51 theorems on `BareCatZeroCone` gram-defect telescoping, Woodbury-Schur renormalization, metallic-mean mandatory-negativity towers, and product cones | `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 28 headline `#print axioms` standard only |
| `WdCsdMasterTheorem.lean` | 46 theorems on arbitrary-dimension congruence invariance, Cauchy-Schwarz cluster pruning, Kubo-Ando geometric mean optimality, RoPE centralizer folding, and inverse-residual bounds | `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 25 headline `#print axioms` standard only |
| `verify_definition_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (`0` floats, `0` bare asserts) | 14/14 checks passed, 8/8 planted faults caught |
| `verify_wd_csd_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (`0` floats, `0` bare asserts) | 10/10 checks passed, 9/9 planted faults caught |
| `lean_axioms.out` | Recorded `#print axioms` output for all 53 headline theorems | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean-toolchain` and `lakefile.toml` | Pins `leanprover/lean4:v4.36.0` with zero external packages | Matches repository toolchain |

## `DefinitionMasterTheorem.lean` Summary

1. **Gram-defect rigidity (`Thms 1 to 4`):** For any `n` points in a `BareCatZeroCone`, the squared cone-sum norm equals the full Gram sum plus twice the cumulative defect. Negative weighted Gram sums force strict defect, zero defect forces `c >= -1 / (n - 1)`, and `StarPoint n` extends the 3-ray tripod to all `n >= 2`.

2. **Woodbury-Schur renormalization (`Thms 5 to 9`):** Proves the Mobius law `(c_k)_j = c_{k+j}`, exact determinant telescoping `(1 - c)^n (1 + n c)`, monotone variance contraction, and simplex invariance `c = -1/(n - 1) -> c_k = -1/(n - k - 1)`.

3. **Metallic-mean tower (`Thms 10 to 13`):** Proves `(k + 1)^2 (4k + 1) - (3k + 1)^2 = 4 k^3 > 0` for `k >= 1`, oblong rational thresholds `1 / (m + 1)`, and the arbitrary-`k >= 1` primal-dual `iff` PSD law `bipartite_bridge_psd_iff`. Applies both directions to `k = 1` (`x <= -11/64`) and `k = 2` (`x <= -9/40`).

4. **`C_5` conjugacy and product cones (`Thms 14 to 17`):** Proves `4 r^2 - 2 r - 1 = (2 r - 1)^2 + (2 r - 1) - 1`, the rank-3 SOS witness on `C_5`, a zero-sqrt `69/32` four-point non-tree gap on `k = 1`, and `productCone (StarPoint n) euclid2Cone` preserving `coneDefect`.

## `WdCsdMasterTheorem.lean` Summary

1. **Congruence invariance and certified pruning (`Thms 1 to 8`):** Proves `(L^T q)^T (L^{-1} k) = q^T k` for any `n` and invertible `L`, constructive Lagrange Cauchy-Schwarz over `Rat`, zero-sqrt cluster pruning soundness (`q^T k <= tau`), and pointwise minimax dominance `min(raw, congruence)`.

2. **Diagonal and non-commuting SPD Kubo-Ando optimality (`Thms 9 to 16`):** Proves scale-unique diagonal optimality `m_i = t * (b_i / a_i)` and arbitrary-`n` non-commuting SPD optimality `(tr(G Sigma_Q))^2 <= tr(M Sigma_Q) tr(M^{-1} Sigma_K)` with equality at `M = t G`. Witnesses prove `9 < 10 < 642001/400` and non-commuting `81 < 97 < inf_diag < 98 < 170`.

3. **RoPE centralizer, key-bias decoupling, QK-Norm folding, and residual slack (`Thms 17 to 20`):** Proves `c I_2` commutes with `[[a, -b], [b, a]]` (arbitrary `2p` pairs, zero trig), `b_k` contributes zero slack, post-RMS gain folding preserves RoPE dot products, and defect `E = L L_inv - I` obeys `((L^T q)^T (L_inv d) - q^T d)^2 <= ||q||^2 ||E||_F^2 ||d||^2`.

## Scope Boundary

Zero of the six open target conjectures in `Foundation-0/definition` are claimed proved here. Constructing a full multiplicative, restriction-monotone functional over `Fin 4` remains open.

## Reproduce the Checks

```sh
cd explorations/rigidity_and_congruence
lean -o DefinitionMasterTheorem.olean DefinitionMasterTheorem.lean
LEAN_PATH=. leanchecker --fresh DefinitionMasterTheorem
lean -o WdCsdMasterTheorem.olean WdCsdMasterTheorem.lean
LEAN_PATH=. leanchecker --fresh WdCsdMasterTheorem
python3 -I -B verify_definition_theorem.py
python3 -I -B verify_wd_csd_theorem.py
```
