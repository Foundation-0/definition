# Iterated Incentre-Lattice Subdivision: Sierpiński Angle Dynamics, Schur Renormalization, and Convergence

This note analyzes recursive incentre subdivision starting from a doubly bisected square (four congruent `90-45-45` triangles) together with its periodic tessellation and `d`-simplex Kleetope lift.

Every claim is tested directly against the root object (`AdelicModel`, `FiltrationCone`), shared-base-`π` geometry ([PI_BASE_JOIN_REPORT.md](PI_BASE_JOIN_REPORT.md)), and golden-spiral convergence ([CONVERGENCE_SPIRAL_AND_CROSS_POLLINATION.md](CONVERGENCE_SPIRAL_AND_CROSS_POLLINATION.md)).

All eighteen algebraic identities, uniqueness proofs, renormalization closed forms, and obstructions below are machine-checked with zero external Lean dependencies in [lean/Definition/IncentreFractal.lean](lean/Definition/IncentreFractal.lean).

## 1. Exact centre disambiguation grounded in `incentre-lattices`

In `Foundation-0/incentre-lattices`, a unit square cut by both diagonals splits into four right isosceles triangles, and each triangle's incentre (`r = √2 - 1`, `t* = 2 - √2`) joins to its corners to form the `4.8.8` net (lifting to the `CaB_6` framework, continuous folds `F_n -> D_n` and `F_8 -> E_8`, and the 3D Maraldi rhombic dodecahedron with `cos θ = -1/3`).

Iterating the subdivision recursively separates three triangle centres sharply:

| Centre | Defining Equidistance | Gen-0 (`[(0,0), (2,0), (1,1)]`) | Iterated `k ≥ 1` Behaviour | Verdict vs `PiBase` |
| :--- | :--- | :--- | :--- | :--- |
| **Circumcentre** | Equidistant from 3 vertices (`d² = 1`) | `O = (1, 0)` sits on hypotenuse midpoint; child `(O, A, B)` has area `0` (`circumcentre_hypotenuse_zero_area`) | Every obtuse child pushes circumcentre strictly outside the triangle (`incentre_child_strictly_obtuse`) | **`OBSTRUCTED`** (boundary collapse & exterior escape) |
| **Incentre** | Equidistant from 3 edges (insphere centre) | `I = (1, √2 - 1)` strictly interior; splits into `3` non-degenerate children and bisects every vertex angle | Strictly interior for all `k`; unitary-`π` angles remain dyadic `m / 2^{k+2}` forever in 2D | **`CONVERGED`** (exact 2D dyadic `π`-rational IFS) |
| **Centroid** | Equal barycentric weights `(1/3, 1/3, 1/3)` | `G = (1, 1/3)` strictly interior; splits into `3` equal-area rational triangles | Preserves pure-`ℚ` coordinates forever, but Gen-1 angle gives `4 cos² θ = 18/5 ∉ ℤ` (`centroid_gen1_not_niven`) | **`PARTIAL/BRIDGE`** (`ℚ`-exact area, breaks `π`-rationality at Gen 1) |

## 2. 2D Sierpiński angle-simplex IFS, heptagonal uniqueness, and count-vs-area bifurcation

Write a triangle's angles in unitary-`π` coordinates `x = (α/π, β/π, γ/π)` on the open 2-simplex `Δ₂ = {x₁ + x₂ + x₃ = 1, x_i > 0}`. Because the incentre bisects all three vertex angles, the three sub-triangles have exact unitary-`π` angles:

```text
f₁(x₁, x₂, x₃) = ((1 + x₁)/2, x₂/2, x₃/2)
f₂(x₁, x₂, x₃) = (x₁/2, (1 + x₂)/2, x₃/2)
f₃(x₁, x₂, x₃) = (x₁/2, x₂/2, (1 + x₃)/2)
```

Each map `f_i(x) = (x + e_i) / 2` is a `1/2`-contraction toward vertex `e_i` of `Δ₂`, so the iterated angle system is literally the **Sierpiński gasket IFS** (`SG ⊂ Δ₂`, Hausdorff dimension `log 3 / log 2`). Four exact consequences follow:

1. **All-generation dyadic `π`-rationality vs golden-spiral anti-commensurability:** Starting from Raz's Gen-0 square-quarter `x_0 = (1/2, 1/4, 1/4)`, all `4 · 3^k` triangles at generation `k` have unitary-`π` angles in `(1 / 2^{k+2}) ℤ`.

   Hence `2 cos θ` stays inside the real 2-power cyclotomic tower `ℚ(cos(π / 2^{k+2})) = ℚ(√2, √(2 + √2), ...)` for every finite `k`. This is the exact structural opposite of the golden spiral (`θ_gold / π = 4 - 2φ`, which hits zero rational multiples of `π`).

2. **Mersenne `2^L - 1` periodic attractors and unique heptagonal fixed point:** Any length-`L` periodic word in `{f₁, f₂, f₃}` fixes a unique rational triple with Mersenne denominator `2^L - 1`, strictly interior iff all three symbols appear.

   `unique_interior_one_step_similarity` proves across all six permutations in `S_3` that the regular heptagonal triangle `(4π/7, 2π/7, π/7)` is the **unique** non-degenerate Euclidean triangle containing a similar copy of itself as a single-step incentre child (`heptagon_exact_3cycle`: `(1/7, 2/7, 4/7) -> (4/7, 1/7, 2/7) -> (2/7, 4/7, 1/7) -> (1/7, 2/7, 4/7)`).

3. **Count-weighted stability (`E[max] = 120°`, `E[min] -> 12°`):** Under uniform count weighting (`1/3` per child), `count_avg_max_eq_two_thirds` proves `E_count[max] = 2/3` (`120°`) **identically for every generation `k ≥ 1`** and every starting triangle.

   For `k ≥ 1`, `count_min_recurrence` and `count_min_fixed_point` prove `E_{k+1}[min] = (1/6) E_k[min] + 1/18`, giving the exact closed form `E_count[min](k) = 1/15 + 7 / (20 · 6^k) -> 1/15` (`12°`) on the quartered square. Count-weighted triangles never sliver to zero.

4. **Area-weighted bifurcation (`E[max] -> 135°`, `E[min] -> 0°`):** Because the incentre has equal distance `r` to all three edges, child `i` takes exact area fraction `a_i / (a₁ + a₂ + a₃) = sin(π x_i) / ∑_j sin(π x_j) < 1/2`.

   Once the smallest angle `x_min` shrinks, `sin(π x_min)` starves that side of area share, so the area-weighted walk concentrates onto the 2-symbol boundary `(x, 1 - x, 0)` where `sin(π x) = sin(π(1 - x))` gives exact `1/2, 1/2` weights.

   There, `boundary_avg_max_eq_three_quarters` proves `(((1 + x)/2) + (1 - x/2))/2 = 3/4` identically, yielding `E_area[max] -> 3/4` (`135°`), `P_area(> 135°) -> 1/2`, and `E_area[min] -> 0°` (`Gen 10`: `134.64°`, `0.499`, `0.50°`).

## 3. Exact `O(N)` diagonal-`L_II` Schur-complement RG and persistent non-tree curvature

At every generation `k ≥ 1`, the new incentres form a **strict independent set** of degree `d + 1` touching only older vertices. Eliminating generation `k` top-down via Schur complement `L_BB - L_BI L_II⁻¹ L_IB` therefore has a **strictly diagonal** block `L_II`, costing `O(N)` arithmetic operations with zero matrix inversion.

Under periodic tessellation of the square (or `d`-cube), interior incentres of different cells share no edges, so top-down diagonal elimination decouples cell-by-cell until only the coarse periodic skeleton remains.

### Universal all-dimension `d`-simplex Kleetope conductance RG law

Place unit conductance `1` on every spoke connecting a Gen-`k` incentre to the `d + 1` vertices of its parent `d`-simplex. Each parent boundary edge lies in `d - 1` child simplices and each interior spoke lies in `d` child simplices. Eliminating the degree-`(d + 1)` incentre yields the exact boundary-edge increment recursion:

```text
b(d, 0)     = 0
b(d, k + 1) = (d - 1) b(d, k) + (1 + d b(d, k)) / (d + 1)
            = λ_d b(d, k) + 1 / (d + 1),   where λ_d = (d² + d - 1) / (d + 1).
```

`kleetope_schur_rg_closed_form` proves universally for all `d ≥ 2` and all `k : ℕ`:

```text
(d² - 2) * b(d, k) = ((d² + d - 1) / (d + 1))^k - 1.
```

In 2D (`d = 2`), `λ₂ = 5/3` gives `b(2, k) = ((5/3)^k - 1) / 2`. In 3D (`d = 3`), `λ₃ = 11/4` gives `b(3, k) = ((11/4)^k - 1) / 7` (`0, 1/4, 15/16, 181/64`, matching exact full-matrix Schur elimination through `k = 3`).

### Persistent 4-point non-tree curvature on the iterated square

Eliminating all `k` incentre layers plus the square centre on the doubly bisected square yields exact effective conductances on the four outer corners `{0, 1, 2, 3}` with `S_k = 1 + 2 b(2, k) = (5/3)^k`:

```text
g_adj(k) = (3 S_k + 2) / 4,   g_opp(k) = S_k / 4,
R_opp(k) / R_adj(k) = (6 S_k + 4) / (5 S_k + 3).
```

At `k = 0..4`, `R_opp / R_adj` equals `5/4, 21/17, 93/76, 429/353, 2037/1684`. `square_non_tree_ratio_gt_six_fifths` proves **`6/5 < R_opp(k) / R_adj(k)` for every `k : ℕ`**.

Because `R_opp > R_adj` (`2 R_opp > 2 R_adj`), Raz's iterated planar 3-tree **never decays to a 4-point tree metric** (`R_opp / R_adj = 1`). It converges monotonically to `6/5`, holding a permanent non-tree curvature margin strictly above `Tripod` trees (`1`) and below the unbraced `C_4` cycle (`4/3`).

## 4. Multidimensional `d`-simplex lift: 3D Niven obstruction vs `d = 2^m - 1` binary branching

In `d ≥ 3`, the `2d` pyramids over a `d`-cube's facets have `2^{d-1} + 1` vertices and are not simplices. Refining each square face of the 3-cube by its diagonals yields the `24` congruent tetrahedra of `incentre-lattices` (the unique `n = 3` coincidence `4n(n - 1) = 2^{n-1} n!`), represented by `T_24 = conv(O, F, V₁, V₂)` with `O=(0,0,0), F=(0,0,1), V₁=(1,1,1), V₂=(1,-1,1)`.

Two sharp multidimensional theorems govern the `d`-simplex insphere-centre lift:

1. **Sharp 3D dihedral obstruction (the 2D dyadic miracle breaks at Gen 1):** Every one of `T_24`'s six parent dihedral angles is `π`-rational (`{45°, 60°, 60°, 90°, 90°, 90°}`). Its exact insphere centre is `I = (√2 / (1 + 2√2)) (1, 0, 2)`.

   Along the new Gen-1 interior edge `IO`, child `conv(I, O, V₁, V₂)` has face normals `n₁ = (-2, 1, 1)` and `n₂ = (2, 1, -1)` (`|n₁|² = |n₂|² = 6`, `n₁ · n₂ = -4`). `tet24_gen1_dihedral_cos_neg_two_thirds` and `tet24_gen1_not_niven` prove `2 cos θ = -4/3 ∉ ℤ` (`∀ k : ℤ, 3k ≠ -4`).

   By Niven's integrality theorem, `θ / π ∉ ℚ` at generation 1 in 3D, matching the denominator-3 obstruction of the Maraldi angle (`2 cos θ = -2/3`) and regular tetrahedron (`2 cos θ = 2/3`). The linear Sierpiński angle IFS is strictly a 2D planar-angle phenomenon.

2. **Exact `d = 2^m - 1` power-of-two Kleetope branching:** Each `d`-simplex splits into `d + 1` children (`(d + 1)^k` leaves at depth `k`). `kleetope_binary_branching` and `kleetope_binary_branching_dims` prove exact power-of-two branching `d + 1 = 2^m` precisely at `d = 2^m - 1`: `d = 3` (`4 = 2²`), `d = 7` (`8 = 2³`), `d = 15` (`16 = 2⁴`), and `d = 63` (`64 = 2⁶`).

   This contrasts directly with 2D ternary subdivision (`three_pow_ne_two_pow`: `3^k ≠ 2^b` for all `k ≥ 1`) and with raw/antipodal Coxeter shell counts (`pow2_ne_coxeter_shells`: `3 ∣ n` blocks `D_4`, `V120`, `E_8`, `V720`, `Λ_24(4)`). On sphere dimensions `S³`, `S⁷`, and `S⁶³`, simplicial Kleetope trees carry zero binary-slot waste (`m` bits per level).

## 5. Bare-operator convergence matrix against the root object

| Feature of Iterated Incentre Subdivision | Root / Wave 2-3 Counterpart | Exact Algebraic / Lean 4 Check | Verdict |
| :--- | :--- | :--- | :--- |
| **2D dyadic angles `m π / 2^{k+2}` & heptagon `(4,2,1)/7`** | `PiBase` unitary-`π` (`D1`) & `SpiralConvergence` golden angle `4 - 2φ` | `angleChild_sum_one`, `unique_interior_one_step_similarity`, `heptagon_exact_3cycle` vs `ZPhi.golden_angle_multiple_not_rat` | **`CONVERGED`** (exact complementary regime: `100%` dyadic `π`-rational vs `0%` golden-spiral commensurability) |
| **3D+ Kleetope dihedral angles (`T_24` Gen-1)** | `PiBase` `P5` & `SpiralConvergence` `maraldi_two_cos_not_int` / `v120_covering_not_div_two` | `tet24_gen1_dihedral_cos_neg_two_thirds` & `tet24_gen1_not_niven` (`3k ≠ -4`) | **`OBSTRUCTED`** (2D dyadic `π`-rationality fails at Gen 1 in 3D via denominator-3 Niven defect) |
| **Diagonal-`L_II` Schur RG & square `R_opp / R_adj > 6/5`** | `Seed/Main` 4-point non-tree break, `Tripod` cone (`O1`), `TapTripod` / `C_4` | `kleetope_schur_rg_closed_form`, `square_non_tree_ratio_gt_six_fifths` (`6/5 < (6 S_k + 4)/(5 S_k + 3)`) | **`CONVERGED`** on exact `O(N)` Schur RG & persistent non-tree resistance; **`OBSTRUCTED`** as literal multiplicative Strassen functional |
| **Count-vs-area angle bifurcation (`120°/12°` vs `135°/0°`)** | `FiltrationCone` measure/ultralimit erasure & `AdelicModel` `RankModule` | `count_avg_max_eq_two_thirds`, `count_min_fixed_point`, `boundary_avg_max_eq_three_quarters` | **`PARTIAL/BRIDGE`** (proves combinatorial vs geometric measure divergence on the same attractor; no internal `AdelicModel` metric) |
| **`d = 2^m - 1` Kleetope tree branching (`d = 3, 7, 15, 63`)** | `SpiralConvergence` `pow2_ne_coxeter_shells` & `P5` `d = 8` (`S⁷`) / `S³` / `S⁶³` | `kleetope_binary_branching`, `kleetope_binary_branching_dims`, `three_pow_ne_two_pow` | **`CONVERGED`** (bypasses Coxeter shell `3 ∣ n` binary-slot waste on `S³`, `S⁷`, `S⁶³` via simplicial tree addressing) |
| **Periodic tessellation & finite-prime valuations (`P3`)** | `AdelicModel` `PlaceModule` / `GlobalLattices` (`p`-adic uniformizer) | Real Euclidean coordinates in `ℚ(cos(π/2^{k+2}))`; zero prime-valuation Rees structure | **`OBSTRUCTED`** for internal `AdelicModel` transfer (`P3` intact; connects only at archimedean / discrete-Laplacian boundary) |

## 6. Machine-checked Lean 4 verification (`IncentreFractal.lean`)

[lean/Definition/IncentreFractal.lean](lean/Definition/IncentreFractal.lean) adds 18 audited pure-`Init` Lean 4 (`v4.36.0`) declarations (bringing [lean/Check.lean](lean/Check.lean) to **67 total kernel-checked declarations** with zero `sorry`, zero Mathlib, and only standard axioms `[propext, Classical.choice, Quot.sound]`).

| Group | Verified Declarations in `BareDefinition.IncentreFractal` | Mathematical Role |
| :--- | :--- | :--- |
| **Centre disambiguation** | `circumcentre_hypotenuse_zero_area`, `centroid_gen1_not_niven`, `incentre_child_strictly_obtuse` | Gen-0 circumcentre zero-area collapse, Gen-1 centroid Niven obstruction (`18/5 ∉ ℤ`), and universal obtuse-child exterior obstruction. |
| **2D Sierpiński IFS & measures** | `angleChild_sum_one`, `heptagon_exact_3cycle`, `unique_interior_one_step_similarity`, `count_avg_max_eq_two_thirds`, `count_min_recurrence`, `count_min_fixed_point`, `boundary_avg_max_eq_three_quarters` | Exact angle-simplex invariance, complete `S_3` uniqueness of `(4π/7, 2π/7, π/7)`, count stability (`120°`, `12°`), and area-boundary mean (`135°`). |
| **Schur RG & non-tree** | `kleetope_schur_rg_closed_form`, `ratPow_five_thirds_pos`, `square_non_tree_ratio_gt_six_fifths` | Universal all-`d` Kleetope conductance closed form `(d² - 2) b(d,k) = λ_d^k - 1` and permanent non-tree ratio `R_opp / R_adj > 6/5` on the square. |
| **3D Niven & binary branching** | `tet24_gen1_dihedral_cos_neg_two_thirds`, `tet24_gen1_not_niven`, `kleetope_binary_branching`, `kleetope_binary_branching_dims`, `three_pow_ne_two_pow` | `T_24` Gen-1 dihedral obstruction (`-4/3 ∉ ℤ`), exact `d = 2^m - 1` power-of-two branching (`d = 3, 7, 15, 63`), and 2D ternary impossibility (`3^k ≠ 2^b`). |
