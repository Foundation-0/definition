# Equidistant Rigidity and Congruence Enclosure Proofs

This standalone Lean 4.36.0 package proves finite-dimensional rational identities and defect results for a local structural copy of `BareCatZeroCone` (not the Core declaration) and exact matrix-congruence enclosure bounds for certified sparse cluster pruning. Both Lean modules use only Lean's built-in `Init` library, with zero Mathlib imports, zero `sorry`, zero `native_decide`, and zero custom axioms.

## Files

| File | Purpose | Verification |
|---|---|---|
| `CatZeroGramDefect.lean` | 51 theorems on `BareCatZeroCone` gram-defect telescoping, Woodbury-Schur renormalization, metallic-mean mandatory-negativity towers, and product cones | `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 28 headline `#print axioms` standard only |
| `CongruenceCauchySchwarz.lean` | 46 theorems on arbitrary-dimension congruence invariance, Cauchy-Schwarz cluster pruning, Kubo-Ando geometric mean optimality, RoPE centralizer folding, and inverse-residual bounds | `lean -o` (0 errors, 0 warnings), `leanchecker --fresh` pass, 25 headline `#print axioms` standard only |
| `verify_definition_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (`0` floats, `0` bare asserts) | 14/14 checks passed, 8/8 planted faults caught |
| `verify_wd_csd_theorem.py` | Independent Python stdlib `int` and `Fraction` verifier (`0` floats, `0` bare asserts) | 10/10 checks passed, 9/9 planted faults caught |
| `lean_axioms.out` | Original recorded `#print axioms` output (old namespace names), retained unchanged for provenance; regenerate via Check.lean after renaming | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| `lean-toolchain` and `lakefile.toml` | Pins `leanprover/lean4:v4.36.0` with zero external packages | Matches repository toolchain |

## `CatZeroGramDefect.lean` Summary

1. **Gram-defect rigidity (`Thms 1 to 4`):** For any `n` points in a `BareCatZeroCone`, the squared cone-sum norm equals the full Gram sum plus twice the cumulative defect. Negative weighted Gram sums force strict defect, zero defect forces `c >= -1 / (n - 1)`, and `StarPoint n` extends the 3-ray tripod to all `n >= 2`.

2. **Woodbury-Schur renormalization (`Thms 5 to 9`):** Proves the Mobius law `(c_k)_j = c_{k+j}`, scalar product telescoping `(1 - c)^n (1 + n c)`, monotone variance contraction, and simplex invariance `c = -1/(n - 1) -> c_k = -1/(n - k - 1)`.

3. **Metallic-mean tower (`Thms 10 to 13`):** Proves `(k + 1)^2 (4k + 1) - (3k + 1)^2 = 4 k^3 > 0` for `k >= 1`, oblong rational thresholds `1 / (m + 1)`, and the arbitrary-`k >= 1` primal-dual `iff` PSD law `bipartite_bridge_psd_iff`. Applies both directions to `k = 1` (`x <= -11/64`) and `k = 2` (`x <= -9/40`).

4. **`C_5` conjugacy and product cones (`Thms 14 to 17`):** Proves `4 r^2 - 2 r - 1 = (2 r - 1)^2 + (2 r - 1) - 1`, five vanishing scalar chord entries and polynomial identity (no rank/PSD claim), two rational arithmetic identities including `69/32` (no formal four-point geometry claim), and `productCone (StarPoint n) euclid2Cone` preserving `coneDefect` only; no product non-cancellation or curvature claim.

## `CongruenceCauchySchwarz.lean` Summary

1. **Congruence invariance and certified pruning (`Thms 1 to 8`):** Proves `(L^T q)^T (L^{-1} k) = q^T k` for any `n` and invertible `L`, constructive Lagrange Cauchy-Schwarz over `Rat`, zero-sqrt cluster pruning soundness (`q^T k <= tau`), and pointwise minimax dominance `min(raw, congruence)`.

2. **Diagonal and non-commuting SPD Kubo-Ando optimality (`Thms 9 to 16`):** Proves scale-unique diagonal optimality `m_i = t * (b_i / a_i)` and arbitrary-`n` non-commuting SPD optimality `(tr(G Sigma_Q))^2 <= tr(M Sigma_Q) tr(M^{-1} Sigma_K)` with equality at `M = t G`. Witnesses prove `9 < 10 < 642001/400` and non-commuting `81 < 97 < inf_diag < 98 < 170`.

3. **RoPE centralizer, key-bias decoupling, QK-Norm folding, and residual slack (`Thms 17 to 20`):** Proves `c I_2` commutes with `[[a, -b], [b, a]]` (arbitrary `2p` pairs, zero trig), `b_k` contributes zero slack, post-RMS gain folding preserves RoPE dot products, and defect `E = L L_inv - I` obeys `((L^T q)^T (L_inv d) - q^T d)^2 <= ||q||^2 ||E||_F^2 ||d||^2`.

## Scope Boundary

The classical matrix/Schur interpretation is motivation, not formalized in the scalar module. The attention-related congruence lemmas are a separate exploration and not a Core result. Zero of the six open target conjectures in `Foundation-0/definition` are claimed proved here. Constructing a full multiplicative, restriction-monotone functional over `Fin 4` remains open.

The build/axiom results above are archived runs before module/namespace renaming. The renamed modules require independent replay. The review correction did not change theorem statements or proof terms beyond namespace names.

## Reproduce the Checks

```sh
cd explorations/rigidity_and_congruence
lake build
lake env leanchecker --fresh CatZeroGramDefect
lake env leanchecker --fresh CongruenceCauchySchwarz
lake env lean Check.lean
python3 -I -B verify_definition_theorem.py
python3 -I -B verify_wd_csd_theorem.py
```
