# Non-Rigid Quadrilaterals, Ray-Constrained Sliding Points, and Multidimensional Simplex IFS

This report analyzes two geometric relaxations of the iterated incentre construction ([ITERATED_INCENTRE_CONVERGENCE.md](ITERATED_INCENTRE_CONVERGENCE.md)) and their combination in dimensions `d = 2, 3, 4, 7, 8, 15, 63`.

Experiment A drops the `90°` square and hypercube rigidity to an arbitrary quadrilateral `Q` or sheared `d`-parallelotope `A [0, 1]^d`. Experiment B constrains each interior meeting point `P` to slide strictly along the vertex spokes of its simplex, separating single-spoke `K_{1, d+1}` sliding (`B1`), iterative barycentric ray-walks (`B2`), and recursive ray-shifted subdivision (`B3`).

Experiment C combines both relaxations and isolates what transfers to the root object (`AdelicModel`, `FiltrationCone`, `PiBase`, `SpiralConvergence`, `IncentreFractal`). Fourteen new algebraic proofs are machine-checked with zero external Lean dependencies in [lean/Definition/QuadRaySlide.lean](lean/Definition/QuadRaySlide.lean).

## 1. Experiment A: arbitrary quadrilateral `Q` and `GL_d(ℝ)`-sheared `d`-parallelotopes

### 1.1 Convexity boundary and periodic tessellation

A quadrilateral `Q = (V_0, V_1, V_2, V_3)` admits a strictly interior diagonal intersection `C = V_0 V_2 ∩ V_1 V_3` if and only if `Q` is strictly convex. On any non-convex dart, the diagonal lines meet strictly outside `Q`, breaking the interior 4-triangle partition (`nonconvex_dart_exterior_crossing`: for `(0,0)-(2,0)-(1/2,1/2)-(0,2)`, diagonals cross at `(1,1)` with parameter `t = 2 > 1`).

By contrast, periodic tessellation survives without `90°` angles. Every simple quadrilateral tiles `ℝ²` edge-to-edge by `180°` half-turns about edge midpoints, and every sheared `d`-parallelotope `A [0, 1]^d` (`A ∈ GL_d(ℝ)`) tiles `ℝ^d` by `A ℤ^d` translations.

### 1.2 Angle-IFS universality, cyclic heptagon fiber, and Japanese theorem precision

For every convex quadrilateral `Q`, each diagonal triangle `T_0, ..., T_3` enters the exact same 2D Sierpiński angle IFS `f_i(x) = (x + e_i) / 2` (`dim_H = log 3 / log 2`), with the exact same count-vs-area bifurcation (`E_count[max] = 2/3` vs `E_area[max] -> 3/4`, `E_area[min] -> 0`).

Special `π`-rational fibers occupy a measure-zero subset of the 4-DOF similarity moduli space of convex quadrilaterals:

1. **Exact heptagon ceiling (`2/4` maximum):** At crossing `C`, adjacent central angles satisfy `ω + (1 - ω) = 1` in unitary-`π`. `quad_heptagon_at_most_two` proves that if `ω ∈ {1/7, 2/7, 4/7}`, then `1 - ω ∉ {1/7, 2/7, 4/7}`, so at most two of the four diagonal triangles can realize the unique heptagonal fixed point `(4π/7, 2π/7, π/7)`.

2. **Sharp attainment on cyclic `{0, 1, 2, 4}`:** Taking vertices `{0, 1, 2, 4}` of the regular 7-gon yields exact Gen-0 triangles `(3,3,1)π/7`, `(4,2,1)π/7`, `(3,3,1)π/7`, and `(4,2,1)π/7`, attaining the `2/4` ceiling from generation 0.

3. **Japanese theorem scope check:** For any cyclic quadrilateral, the four incentres of the **overlapping** diagonal-halves `(V_i, V_{i+1}, V_{i+2})` form an exact rectangle (`max |dot| = 4.3e-17` on `{0, 1, 2, 4}`). The four **crossing-point quarter-triangles** `(V_i, V_{i+1}, C)` do NOT form a rectangle in general (`dots = [-0.005, -0.080, 0.132, 0.039]`).

### 1.3 Topological vs conformal Schur curvature on `Q` and `A [0, 1]^d`

Under uniform unit-bar conductances, every convex quadrilateral (and every `GL_d(ℝ)`-sheared `d`-parallelotope with simplicial refinement) preserves the identical graph topology. Hence the Kleetope Schur-RG law `(d² - 2) b(d, k) = ((d² + d - 1) / (d + 1))^k - 1` and the square non-tree floor `R_opp(k) / R_adj(k) = (6 S_k + 4) / (5 S_k + 3) > 6/5 > 1` are **100% `GL_d(ℝ)`-invariant**.

Under Euclidean **cotangent (FEM) stiffness**, however, dropping `90°` unlocks a continuous conformal modulus:

- **Every orthodiagonal quad (`ω = 90°`, including squares and all rhombi):** Because `cot 90° = 0`, all four outer edges carry zero cotangent weight, reducing `W_4` to a pure 4-star tree `K_{1,4}` whose Schur-eliminated 4-point resistances satisfy the exact tree tie (`R_02 + R_13 = R_01 + R_23 = R_03 + R_12 = 2(a² + 1)/a`, excess `= 0`).

- **Non-orthodiagonal rectangles `Q_rect(a)` (`a ≠ 1`):** Eliminating `C` yields exact conductances `g_h = (3 - a²)/(8a)`, `g_v = (3a² - 1)/(8a)`, `g_d = (a² + 1)/(8a)`.

  `rect_cotangent_4pt_excess` and `rect_cotangent_4pt_excess_pos` prove `(R_01 + R_23) - (R_02 + R_13) = 2(a² - 1) / (a(a² + 1))`, vanishing iff `a = 1` and strictly positive for all `a > 1` (dimensionless ratio `(a² - 1)/(a² + 1)²` peaks at `a = √3`).

- **Critical `d ≥ 3` dihedral test:** On `T_24` (`1/24`-cube), Gen-1 broke Niven integrality via `2 cos θ = -4/3 ∉ ℤ`. Testing the Kuhn `1/6`-cube orthoscheme (`[45°, 45°, 60°, 90°, 90°, 90°]`) shows all `12` Gen-1 interior spoke dihedrals fail Niven (`2 cos θ = -1 + 1/√2` solves `2 x² + 4 x + 1 = 0`, non-monic over `ℤ`, `kuhn_gen1_not_monic_int`).

  The structural reason is spherical trigonometry: around each spoke `I V_k`, the three interior dihedrals are central angles from the spherical incentre of the vertex figure `S_k`, which are automatically `2π/3` only when `S_k` is equilateral. Requiring all four vertex figures to be equilateral forces the regular tetrahedron (`2 cos θ = 2/3 ∉ ℤ` at Gen 0).

## 2. Experiment B: ray-constrained sliding interior point in `Δ_2` and `Δ_d`

Keeping the three distinct mathematical realizations of ray-constrained sliding strictly separated prevents conflating single-step gauge moves with iterated dynamical systems.

### 2.1 Mode B1: single-spoke 1-DOF slide on the fixed star `Y_3` and `K_{1, d+1}`

Restricting `P` to slide along the rays `I V_j` (`P(t) = (1 - t) I + t V_j`) confines `P` to a 1D `(d + 1)`-spoke star `K_{1, d+1}` (`Y_3 = K_{1,3}` in 2D, `K_{1,4}` in 3D, `K_{1,8}` in 7D, `K_{1,64}` in 63D). Four exact theorems hold:

1. **Exact flat cotangent `T2` gauge invariance (`d S_cot / d t ≡ 0`):** On any flat simplex `Δ_d ⊂ ℝ^d`, affine boundary interpolants satisfy `Δ u_lin = 0`, so Dirichlet energy is uniquely minimized by barycentric interpolation at `P`, leaving the Schur-eliminated boundary stiffness matrix identically independent of `P`.

   `flat_cotangent_schur_invariant` proves this algebraically in pure `Rat` on the reference triangle `(0,0)-(1,0)-(0,1)` for every strictly interior point `(x, y)` (`w_AB + w_AP w_BP / piv = 1/2`, `w_CA + w_AP w_CP / piv = 1/2`, `w_BC + w_BP w_CP / piv = 0`).

2. **Curvature and metric breakdown:** Replacing flat cotangent weights by inverse-length conductances (`δ_AB` drops from `0.319` to `0.093` along `y ∈ [0.1, 0.8]`) or moving to a curved spherical octant on `S²` (`Δ_{S²} x = -2x ≠ 0`; `w_AB` varies from `-0.152` to `+0.056` vs unsplit `0`) breaks `T2` invariance immediately.

3. **Global min-angle optimality at `t = 0` (`I`):** Sliding along `I V_j` keeps the angle at `V_j` bisected (`α_j / 2, α_j / 2`) while shearing the other two corners. `incentre_maximizes_min_corner_angle` proves `min(a_1, a_2) ≤ α / 2` with equality iff `a_1 = a_2 = α / 2`, so no point on `Y_3` (or anywhere inside `T`) can exceed `(1/2) min(α, β, γ)` in one step.

4. **Opposite-face contact limit (`t -> -t_max`):** `spoke_opposite_edge_contact` proves the `V_0` barycentric weight vanishes at `t = -a / (b + c) ∈ (-1, 0)` (strictly interior to `(-1, 0)` by triangle inequality `a < b + c`), landing on the angle-bisector foot `D_0` (`|B D_0| / |D_0 C| = c / b`) and splitting the opposite edge.

### 2.2 Mode B2: all-`d` barycentric ray-walk IFS `T_{j, λ}(w) = (1 - λ) w + λ e_j`

Iteratively stepping by fraction `λ ∈ (0, 1)` along the instantaneous line from `P_n` to vertex `V_{j_n}` gives `T_{j, λ}(w) = (1 - λ) w + λ e_j` on `Δ_d`. At `d = 2, λ = 1/2`, `rayWalk_half_eq_angleIFS` proves exact coordinate equality with the 2D unitary-`π` angle IFS `f_j(x) = (x + e_j) / 2`.

Across `λ ∈ (0, 1)` in arbitrary dimension `d ≥ 2`, the IFS exhibits **four exact regimes** separated by three sharp thresholds (not two: `1 / (d + 1) < λ < 1/2` still leaves a permanent central hole!):

| Regime in `λ ∈ (0, 1)` | Topological / Geometric Phase on `Δ_d` | Exact Proof in `QuadRaySlide.lean` |
| :--- | :--- | :--- |
| **`0 < λ ≤ 1 / (d + 1)`** | **Zero-hole surjective cover:** `⋃_j T_{j, λ}(Δ_d) = Δ_d` covers every point of `Δ_d` with no holes (`dim = d`). | `rayWalk_zero_hole_cover` (pigeonhole `∃ j, w_j ≥ 1/(d+1) ≥ λ`) |
| **`1 / (d + 1) < λ < 1/2`** | **Overlapping yet holed:** pairwise edges overlap, yet the open central simplex `{w : ∀ j, w_j < λ}` is a permanent hole. Contains `λ_vol(d) = 1 - (d+1)^{-1/d}` strictly inside `(1/(d+1), 1/2)`. | `rayWalk_barycentre_hole` (`w* = (1/(d+1), ...)` missed by all `j`); `d_volume_balance_lower_bound` (`(d+1)^{d-1} < d^d`) & `d_volume_balance_upper_bound` (`d+1 < 2^d`) |
| **`λ = 1/2`** | **Critical `d`-Sierpiński gasket:** zero interior overlap, `dim_H = log₂(d + 1)`, which is an **exact integer `m` iff `d = 2^m - 1`** (`d = 3 -> 2`, `7 -> 3`, `15 -> 4`, `63 -> 6`). | `rayWalk_half_eq_angleIFS` + `IncentreFractal.kleetope_binary_branching` |
| **`1/2 < λ < 1`** | **Totally disconnected Cantor dust:** distinct images are pairwise disjoint (`w_i + w_j ≥ 2λ > 1`), `dim_H = log(d + 1) / log(1 / (1 - λ))`. | `rayWalk_cantor_disjoint` |

| Dimension `d` | Zero-Hole Ceiling `1/(d+1)` | Volume-Balance `λ_vol(d)` | Critical Gasket `λ = 1/2` | `dim_H(1/2) = log₂(d+1)` |
| ---: | ---: | ---: | ---: | ---: |
| `2` | `1/3 = 0.333333` | `0.422650` | `0.500000` | `1.5850` |
| `3` | `1/4 = 0.250000` | `0.370039` | `0.500000` | **`2.0000`** (`2²`) |
| `4` | `1/5 = 0.200000` | `0.331260` | `0.500000` | `2.3219` |
| `7` | `1/8 = 0.125000` | `0.257003` | `0.500000` | **`3.0000`** (`2³`) |
| `8` | `1/9 = 0.111111` | `0.240164` | `0.500000` | `3.1699` |
| `15` | `1/16 = 0.062500` | `0.168762` | `0.500000` | **`4.0000`** (`2⁴`) |
| `63` | `1/64 = 0.015625` | `0.063882` | `0.500000` | **`6.0000`** (`2⁶`) |

### 2.3 Mode B3: depth-`k` ray-shifted subdivision cures area starvation and shrinks vertex holes

In recursive subdivision, shifting `P` away from the largest-angle vertex toward the longest opposite edge (`t < 0` as fraction of `t_max = a_max / (s - a_max)`) reverses the area starvation discovered at `t = 0`:

| B3 Policy (`Gen 6`, `N = 729`) | Count `E[max]` | Count `E[min]` | Area `E[max]` | Area `E[min]` | Origin Vertex Gap `d_min(0)` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Standard incentre (`t = 0.00`) | `120.00°` | `12.00°` | `133.33°` | `2.36°` | `0.8743` |
| Max-angle ray, `t = -0.50 t_max` | `120.12°` | `14.64°` | `121.62°` | `9.79°` | `0.5078` |
| Max-angle ray, `t = -0.90 t_max` | `122.72°` | `14.85°` | `99.66°` | **`32.80°`** | `0.2244` |
| Max-angle ray, `t = -0.99 t_max` | `123.36°` | `14.86°` | `91.12°` | **`43.55°`** | **`0.1809`** |
| Min-angle ray, `t = +0.30` (control) | `169.02°` | `4.05°` | `161.45°` | `7.12°` | (severe slivering) |

As `t -> -t_max`, the obtuse opposite child shrinks to zero area while the two main children bisect the largest angle and split the longest edge, cutting the origin vertex-hole gap by `4.8x` (`0.874 -> 0.181` at Gen 6) and raising area-weighted `E[min]` by `13.9x` (`2.36° -> 32.80°` at `t = -0.90`).

## 3. Experiment C: combo (`Q` × ray-slide) and root-object synthesis

Combining an arbitrary convex quadrilateral `Q` (or sheared `d`-parallelotope `A [0, 1]^d`) with ray-sliding interior points `(P_0, ..., P_r)` cleanly separates gauge artifacts from rigid mathematical structure across the root-object framework:

| Mechanism in Combo `(Q, P(t))` | Class | Exact Structural Status Inside `AdelicModel` / `PiBase` / `Seed` |
| :--- | :--- | :--- |
| Flat `ℝ^d` cotangent Schur complement under `P(t)` (`B1`, all `k`) | **Gauge invariant (`T2`)** | Identically invariant (`flat_cotangent_schur_invariant`), like `log -> log_π` rescaling (`PiBase.rescale_slope_iff`); breaks immediately on curved `S^d` or metric-length bars. |
| Unit-bar Kleetope Schur RG & `R_opp / R_adj > 6/5` under `GL_d(ℝ)` | **Topological invariant (`T4`)** | 100% invariant across all convex `Q` and `A [0, 1]^d`; strictly positive non-tree resistance ratio, analogous to `Seed` (not a multiplicative Strassen functional). |
| Cotangent 4-point curvature across `Q` conformal moduli (`a ≠ 1`) | **Continuous moduli (`T4`)** | Orthodiagonal `Q` (`ω = 90°`) collapses to a degenerate `K_{1,4}` tree tie; shearing `a > 1` turns on continuous non-tree excess `2(a² - 1)/(a(a² + 1)) > 0`. |
| `90°` square (`t = 0`) & cyclic `{0, 1, 2, 4}` inside `(Q, t)` | **Discrete `π`-rational fibers (`T4`)** | Isolated rational/cyclotomic fibers inside a continuous 4-DOF quad × 1-DOF ray moduli space; generic `(Q, t)` and all tested `d ≥ 3` cube/Kuhn simplices fail Niven integrality. |
| Fixed star `K_{1, d+1}` (`Y_3 -> K_{1,64}`) vs `Tripod` cone (`O1`) | **Structural bridge (`PARTIAL`)** | The feasible ray locus inside `Δ_d` IS the metric tree `K_{1, d+1}`, directly lifting the 3-ray `Tripod` (`K_{1,3}`) while keeping zero finite-prime valuation structure (`P3` intact). |
| Mode B2 `λ ≤ 1/(d+1)` cover vs `λ = 1/2` integer `dim_H = m` (`d = 2^m - 1`) | **Dimension resonance (`CONVERGED`)** | Exact zero-hole covering drops as `1/(d+1)` (`1/64` in `d = 63`), while critical `λ = 1/2` hits integer `dim_H = 2, 3, 4, 6` at `d = 3, 7, 15, 63`, matching binary Kleetope trees. |

### Multidimensional and representation-geometry transfer note

In high dimension (`d = 7, 15, 63`), `1 / (d + 1)` shrinks rapidly (`1/8, 1/16, 1/64`), showing that fixed-step barycentric interpolation needs tiny step size `λ ≤ 1/(d+1)` to avoid central holes around the simplex centroid.

Meanwhile, Mode B3 (`t -> -t_max` along the max-angle / longest-edge spoke) shows a clean geometric tradeoff: preserving exact flat Dirichlet Schur invariance (`T2`) while dynamically eliminating vertex-free holes and aspect-ratio collapse.

## 4. Machine-checked Lean 4 verification (`QuadRaySlide.lean`)

[lean/Definition/QuadRaySlide.lean](lean/Definition/QuadRaySlide.lean) adds 14 audited pure-`Init` Lean 4 (`v4.36.0`) declarations (bringing [lean/Check.lean](lean/Check.lean) to **81 total kernel-checked declarations** with zero `sorry`, zero Mathlib, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

| Group | Verified Declarations in `BareDefinition.QuadRaySlide` | Mathematical Role |
| :--- | :--- | :--- |
| **Exp A (Quad moduli)** | `quad_heptagon_at_most_two`, `nonconvex_dart_exterior_crossing`, `rect_cotangent_4pt_excess`, `rect_cotangent_4pt_excess_pos` | `2/4` heptagon triangle ceiling, non-convex exterior crossing (`t = 2 > 1`), exact cotangent excess `2(a² - 1)/(a(a² + 1))` vanishing iff `a = 1`. |
| **Exp B1 (Flat `T2` & `Y_3`)** | `flat_cotangent_schur_invariant`, `incentre_maximizes_min_corner_angle`, `spoke_opposite_edge_contact` | Pure-`Rat` flat cotangent Schur invariance for arbitrary `(x, y)`, global min-corner optimality of `I`, exact contact `t = -a / (b + c) ∈ (-1, 0)`. |
| **Exp B2 (All-`d` IFS)** | `rayWalk_half_eq_angleIFS`, `rayWalk_zero_hole_cover`, `rayWalk_barycentre_hole`, `rayWalk_cantor_disjoint` | Exact `λ = 1/2` duality, all-`d` zero-hole covering iff `λ ≤ 1/(d+1)`, permanent barycentre hole for `λ > 1/(d+1)`, Cantor disjointness for `λ > 1/2`. |
| **All-`d` bounds & 3D Kuhn** | `d_volume_balance_lower_bound`, `d_volume_balance_upper_bound`, `kuhn_gen1_not_monic_int` | Universal `(d+1)^{d-1} < d^d` and `d+1 < 2^d` (`d ≥ 2`) bracketing `λ_vol(d) ∈ (1/(d+1), 1/2)`, plus Kuhn Gen-1 non-monic Niven obstruction. |
