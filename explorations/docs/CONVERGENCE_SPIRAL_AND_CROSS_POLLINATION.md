# 3D Golden Spiral, Multidimensional Recurring Patterns, and Portfolio Cross-Pollination

This note connects the root object (`AdelicModel` and `FiltrationCone`, see [DEFINITION.md](DEFINITION.md)) and the shared-base-`π` analysis ([PI_BASE_JOIN_REPORT.md](PI_BASE_JOIN_REPORT.md)) to two concrete questions.

First, it locates every prior study across our repositories matching the earlier 3D golden-spiral and multidimensional recurring-pattern work, citing exact paths, commits, and equations before testing convergence.

Second, it runs bare-operator transfer tests across nine research repositories to separate verified structural bridges from sharp mathematical obstructions. Every new algebraic identity and obstruction in this note is machine-checked in [lean/Definition/SpiralConvergence.lean](lean/Definition/SpiralConvergence.lean) with zero external Lean dependencies.

## 1. Prior findings: 3D golden spiral and multidimensional recurring patterns

A direct search of the git histories, branches, issues, and pull requests of `Foundation-0/continuum`, `Foundation-0/math0`, `Foundation-0/incentre-lattices`, `Foundation-0/fractals`, `Foundation-0/vitruvian3d`, and `Foundation-0/0ld-ways` establishes one factual baseline first: no single standalone file is literally titled "3D golden spiral".

Instead, the work matching a 3D golden spiral or a multidimensional recurring pattern lives across six concrete study clusters. Each is cited below on its own terms with exact commits and verified equations before any comparison to `AdelicModel`.

| Cluster | Repository & Exact Location | Commit / PR | Verbatim Mathematical Object & Equations |
| :--- | :--- | :--- | :--- |
| **C1. Golden-angle spiral & `S²` Fibonacci lift** | `continuum`: `src/cell-layout.js` (lines 29, 69); `math0`: `results/oeis-a172164/README.md` | `afa7eb9`; `2ceb0fd` / `d401aac` | Vogel phyllotaxis `θ_gold = π(3 - √5) = 2π/φ²`, `θ_k = k θ_gold`; spherical Fibonacci `S²` equal-area lift (`26.45x` over tensor equal-area grids at poles, collapsing at `S⁷`); Theodorus spiral turn second differences in `{18, 19, 20, 21}`. |
| **C2. Algebraic `φ`-lifts: `H₃`, `H₄` 600-cell `V120`/`V720`, Hopf `S³`, `E₈`** | `math0`: `studies/coxeter-h4-600cell-rope-epijepa/REPORT.md`, `studies/hypersphere-tensors-torus/REPORT.md`; `continuum`: `studies/h4-600cell-isotropy-audit/README.md`, `packages/pi-packing-covering-dichotomy/`, `packages/coxeter-pi-dichotomy-nonade/` | `math0` PR `#60`, `#64`; `continuum` `eae934d` (`#86`), `d02c95b` (`#32`), `0994c4c` (`#33`), `1cc1db3` (`#84`) | `120` unit icosians `V120 = 2I ⊂ (1/2) ℤ[φ]⁴ ⊂ S³` (`14,400` closure, spherical `11`-design, degree-12 witness `133/4096 != 33/1024`), packing `cos(π/5) = φ/2`, covering `cos² θ_cov = (2 + 3φ)/8`, dual `V600` & `V720`, 3D hop cancellation `B_6 = B_8 = B_10 = 0` (`625:512:243`), Hopf `T² -> S³ -> S²`, Moody-Patera `2I ∪ φ·2I <-> E₈` (`240/240`, `det G_8 = 1`), plastic ratios `x^(d+1) - x - 1 = 0`. |
| **C3. Quasicrystal scale invariants & Sturmian words** | `continuum`: `studies/quasicrystal-scale-invariants/{README.md,QuasicrystalInvariants/{FrickeVogt,SturmianFarey,MobiusScaleInvariance}.lean}` | `645e26d` / `b3d3d96` (PR `#74`, `94` Lean theorems) | Fibonacci Cassini `F_{n+2} F_n - F_{n+1}² = (-1)^{n+1}`, Farey mediants `bc - ad = 1`, Sturmian balance on `1 -> 10, 0 -> 1`, Fricke-Vogt cubic `I(x,y,z) = x² + y² + z² - xyz - 4` preserved by `T(x,y,z) = (y, z, yz - x)`, Kohmoto escape cone, and Möbius cross-ratio / Weber / Stevens scale invariance. |
| **C4. `n`-D incentre lattices, silver ratio & Maraldi honeycomb** | `incentre-lattices`: `README.md`, `drift.html`, `studies/maraldi-rhombic-dodecahedron-exact/README.md`, PR `#106`, `#107`, `#113`, `#116` | `18dcb6e`, `ab74f0f6` (`#111`), `fe5856e3` (`#116`), `63e0efe` | Single 2D rule (square, diagonals, triangle incentres) lifted to all `n`: `CaB_6` net, `t* = 2 - √2`, silver ratio `δ_S = 1 + √2`, `SL(2, ℤ)` Stern-Brocot covolume invariance, all-`n` elastic ratio `C_11 / C_12 = (n - 1)²`, continuous folds `F_n -> D_n` and `F_8 -> E_8`, and 3D Maraldi rhombic dodecahedron (`cos θ = -1/3`, `hole/ball = 1` in `ℚ[√2, √3]`). |
| **C5. Discrete scale invariance, periodic table & arithmetic-places notes** | `continuum`: `thesis/continuum.md`, `periodic-table-invariants/README.md`, `studies/arithmetic-places-and-pi-unit/README.md`, `studies/brownian-tap-schur-tripod/README.md`, `studies/signed-defect-daze-bridge/`, open PR `#94` | `1c9a9ef`, `73ebf5b`, `2d8ae56` (`#80`), `2269124` (`#87`), PR `#90`, PR `#94` | Discrete scale invariance `O(x) = x^β P(ln x / ln λ)` with complex dimensions `s_n = β + 2πi n / ln λ`; `16`-entry cross-civilizational periodic table (`82/82` exact checks, Qin Jiushao `37,960`-cycle CRT); grounded chain Schur reduction & 4-point tripod Gram `G = 2I_3 - 11ᵀ` (`1ᵀ G 1 = -3`, `det = -4`); signature-free parallelogram flatness; reading notes on base-`π`, `x/π`, and `lsernau/abc-lean`. |
| **C6. Cross-scale self-similarity and breakdown witnesses** | `fractals`: `README.md`, issue `#20`, `notes/self-similarity.md`, `studies/expedition-mult-farkas-dsi/` | `969f3de`, PR `#39`, `#58`, `#60` (`2d2836d`) | Exact conditions where scale repetition holds or breaks: 2D Ising `T_c = 2 / ln(1 + √2)`, cosmic homogeneity `D_2(r) -> 3`, zero-log multiplicative BigInt interval sheaf obstructions, and complete `4`-ray dyadic Farkas curvature refuting K41 locally-feasible Sabra cascades globally. |

Two historical clusters stand closest to the original memory of a 3D golden spiral and a multidimensional recurring pattern. For the golden spiral itself, **C1 + C2 + C3** trace the exact progression from 2D/3D golden-angle phyllotaxis (`θ_gold = 2π / φ²`) and 1D Fibonacci-Sturmian recurrence into 3D/4D icosahedral `ℤ[φ]` geometry (`H₃` and the 4D `H₄` 600-cell `V120` in `S³`) and its 8D `E₈` lift.

For a single multidimensional recurring pattern carried across scales, **C4 + C5 + C6** capture the other half. `incentre-lattices` lifts one 2D rule into arbitrary dimension `n` (silver ratio `1 + √2`, landing on `D_4`, `D_8`, `E_8`), while `continuum` and `fractals` test where discrete scale repetition holds or breaks.

## 2. Bare-operator convergence and obstruction tests (Part 2)

Every test below strips informal labels down to typed operators, runs a concrete algebraic or Lean 4 check against the Wave 1-2 root object (`AdelicModel`, `FiltrationCone`, `boxDeg`, `Seed` non-tree curvature, `Tripod`, and `PiBase` obstructions `P1` to `P5` plus `O1`), and assigns one of three verdicts: `CONVERGED`, `PARTIAL/BRIDGE`, or `OBSTRUCTED`.

### Test S1: Golden-angle spiral `θ_gold = 2π / φ²` vs unitary-`π` grid `x / π ∈ ℚ`

- **Source bare operator:** Unitary-`π` phase lattice `θ̃ = θ / π ∈ ℚ` (`PiBase` discrete interface `D1`), where rational multiples of `π` correspond to algebraic-integer values of `2 cos θ` under Niven's criterion.

- **Target bare operator:** Vogel / spherical Fibonacci spiral stepping `θ_k = k θ_gold` (`continuum/src/cell-layout.js`), where `θ_gold / π = 2 / φ² = 3 - √5 = 4 - 2φ ∈ ℤ[φ]`.

- **Exact check:** `SpiralConvergence.ZPhi.golden_angle_minpoly` proves `u = 4 - 2φ` solves `u² - 6u + 4 = 0`, and `ZPhi.golden_angle_multiple_not_rat` proves that for every nonzero integer `k` and nonzero denominator `s`, `s k (4 - 2φ) ≠ r` in `ℤ[φ]`.

- **Verdict: `OBSTRUCTED` (anti-commensurability).** No nonzero multiple of the golden angle ever lands on a rational multiple of `π`. The golden spiral achieves `O((log N) / N)` discrepancy on `S¹` and `S²` precisely by avoiding rational `π`-resonances, not by aligning with them.

### Test S2: 3D/4D `H₃`/`H₄` 600-cell in `ℤ[φ]⁴` and Moody-Patera `E₈` lift vs `P5` dimension-8 ceiling

- **Source bare operator:** `PiBase` obstruction `P5` (and `continuum` `PiDichotomy` / `CoxeterPiDichotomy`), isolating the exact Class-I spherical root shells where both packing and covering angles lie in `π ℚ`: `{A_2, A_3, D_4, A_7, D_8, E_8}` plus `S³` polytopes `{β_4, γ_4, D_4}`, with a hard ceiling at `d = 8`.

- **Target bare operator:** The 4D `H₄` 600-cell `V120 = 2I ⊂ (1/2) ℤ[φ]⁴` (`math0` PR `#60`, `continuum` PR `#86`) with packing angle `π/5` (`2 cos(π/5) = φ`) and covering cosine `4 cos² θ_cov = (2 + 3φ) / 2`, together with the Moody-Patera bijection `2I ∪ φ·2I <-> E₈` (`240/240`, `det G_8 = 1`) lifting `ℤ[φ]⁴` into `ℝ⁸`.

- **Exact check:** `ZPhi.v120_covering_norm_eq_one` proves `N(2 + 3φ) = 1`, and `ZPhi.v120_covering_not_div_two` proves `∀ w ∈ ℤ[φ], 2w ≠ 2 + 3φ`. Hence `4 cos² θ_cov ∉ ℤ[φ]`, blocking `θ_cov / π ∈ ℚ` by Niven's theorem.

  Separating `(a + bφ) ↦ (a, b)` maps `V120 ∪ φ·V120` onto the 240 roots of `E₈`, restoring Class-I `π`-rationality at the `d = 8` ceiling (`θ_pack = π/3`, deep hole `D_8` at `θ_cov = π/4`).

- **Verdict: `CONVERGED` on the `d = 2 -> 4 -> 8` dimensional spine; `OBSTRUCTED` on `V120` covering and for `d > 8`.** The golden-spiral packing family transitions sharply across dimensions: non-lattice Fibonacci spiral on `S²` (collapsing on `S⁷`), to Class-II `11`-design `V120` on `S³`, to Class-I `E₈` on `S⁷`, and then loses spherical `π`-rationality past `d = 8` (`Λ_24(4)`).

### Test S3: Can a 2-base `(π, φ)` or algebraic-plus-transcendental bridge rescue `T2` or `P1` to `P5`?

- **Source bare operator:** `BareAdelicHeight` gauge rescaling (`PiBase.rescale_slope_iff`) and obstructions `P1` (`π / ln π ∉ ℚ`), `P2` (`{1} ∪ {log_π p}` `ℚ`-linearly independent), `P3` (zero `π` at finite places), `P4` (Stirling chirp), and `P5` (`d = 8` ceiling).

- **Target bare operator:** Any positive two-base height gauge `κ_mix = w_1 κ_1 + w_2 κ_2` combining `log_π` and `log_φ`, or using `φ` alongside `π` as a dual base for prime frequencies `log_φ p` and unitary phases `x / π`.

- **Exact check (inside `AdelicModel`):** `SpiralConvergence.two_base_slope_iff` proves that any positive mixture `w_1 κ_1 + w_2 κ_2 > 0` collapses to a single scalar rescaling of `BareAdelicHeight` with an exact `↔` equivalence on Bost's slope inequality.

- **Exact check (against `P1` and `P2`):** `ZPhi.phi_pow_eq_fib` and `ZPhi.phi_pow_not_rat` prove `φ^n ∉ ℚ` for all `n ≥ 1`. Hence `π / ln φ ∉ ℚ` holds unconditionally by Gelfond-Schneider (`φ^r = e^{s π}` cannot be both algebraic and transcendental), prime ratios stay irrational by `PiBase.coprime_pow_ne_pow`, and Baker keeps `{ln φ, ln p_i}` `ℚ`-independent.

- **Exact check (against `P3` and `P4`):** Because `φ` is quadratic algebraic, it belongs to the finite base-change field `K = ℚ(√5)` already supported by `AdelicModel` (split at `p ≡ ±1 (mod 5)`, inert at `p ≡ ±2 (mod 5)`, ramified at `p = 5`), not to the archimedean factor `Γ_ℝ(s)`.

- **Verdict: `OBSTRUCTED`.** Adding `φ` as a second base does not bypass `T2` or rescue any of `P1` through `P5`; it hits an even sharper Gelfond-Schneider and Baker wall.

### Test S4: Discrete scale invariance and Fibonacci quasicrystals vs `ModP.SpectralMeasure`

- **Source bare operator:** `ModP.SpectralMeasure` in `lsernau/abc-lean` (`ℝ_+ / p^ℤ` circle with scale-invariant Haar measure `dμ / μ` and Frobenius rounding `⌈p f⌉ = p ⌈f⌉`), coupled globally via `Zeta.CastelnuovoSeveri` across all prime powers `m` weighted by `Λ(m)`.

- **Target bare operator:** `continuum` discrete scale invariance `O(x) = x^β P(ln x / ln λ)` (`s_n = β + 2πi n / ln λ`, Haar measure `dμ / μ`) and `quasicrystal-scale-invariants` Fibonacci-Sturmian scaling (`λ = φ`, Fricke-Vogt invariant `I(x,y,z) = x² + y² + z² - xyz - 4`, `SL(2, ℤ)` Cassini determinant `±1`).

- **Exact check:** `fib_cassini` proves unimodular determinant `(-1)^{n+1}`, and `frickeVogt_iter_invariant` proves `I(T^n(x,y,z)) = I(x,y,z)`. At one prime `p`, `ModP.SpectralMeasure` matches single-step discrete scale invariance (`λ = p`) identically (`continuum` PR `#94`).

  Globally over `Spec ℤ`, summing over all primes replaces the single step `λ` with infinitely many `ℚ`-incommensurable steps `{ln p}` (`P2`), while `FiltrationCone`'s `k! -> ∞` ultralimit erases fixed additive discretization drift (`PiBase.slack_vanishes_at_scale`).

- **Verdict: `CONVERGED` at fixed prime `p` (`λ = p`); `OBSTRUCTED` for global periodic or Sturmian recurrence across all primes.**

### Test S5: 4-point non-tree curvature (`Seed/Main`, `Tripod`) vs `brownian-tap-schur-tripod` and `signed-defect-daze-bridge`

- **Source bare operator:** `New.Seed.Main` in `lsernau/abc-lean` (strict violation of the 4-point tree inequality `d(0,2) + d(1,3) > max(d(0,1) + d(2,3), d(0,3) + d(1,2))` generating Gaussian curvature `ν(t, 1) = 1 + t² + o(t²)`) paired with `Witnesses.Tripod` (`BareCatZeroCone` with non-associative, non-cancellative cone sum `∔`, `O1`).

- **Target bare operator:** `continuum/studies/brownian-tap-schur-tripod/TapTripod.lean` (unit 3-arm star Gram matrix `G = 2 I_3 - 1 1ᵀ` obstructing isometric Hilbert embedding), `thomson-schur-resistance-gram` (cyclic resistor networks breaking the 4-point condition), and `signed-defect-daze-bridge` (`continuum` PR `#90`, signature-free parallelogram law).

- **Exact check (tree obstruction):** `tripod_gram_neg_witness` proves `1ᵀ (2 I_3 - 1 1ᵀ) 1 = -3 < 0` (the 4-point unit tripod fails Hilbert embedding even though `Witnesses.Tripod.cone` satisfies `BareCatZeroCone`), and `tripod_four_point_tree_tie` verifies all three 4-point sums tie at `3`.

- **Exact check (cycle break and flatness):** `cycle4_breaks_four_point` proves that `C_4` unit resistors satisfy `3/4 + 3/4 < 1 + 1` (breaking the tree inequality as an analogy to `Seed/Main`, though resistance is not a Strassen functional), and `signed_parallelogram_flat` proves parallelogram flatness for every integer signature `σ`.

- **Verdict: `CONVERGED`.** This is the sharpest structural bridge between `continuum` and `lsernau/abc-lean`: trees supply non-associative `CAT(0)` cones (`Tripod`), cycles break the 4-point condition, and `Seed/Main` requires both non-tree failure and strict positivity to grow Gaussian curvature.

### Test S6: `incentre-lattices` `n`-D silver-ratio folds and Maraldi dodecahedron vs `P5` and Niven integrality

- **Source bare operator:** `PiBase` Class-I root-shell endpoints `{D_4, D_8, E_8}` (`P5`), Niven's integrality test (`θ / π ∈ ℚ => 2 cos θ` algebraic integer), and `AdelicModel` linear-programming duality (`boxDeg` / Hahn-Banach).

- **Target bare operator:** `incentre-lattices` all-dimension continuous folds `F_n -> D_n` and `F_8 -> E_8` (PR `#106`), silver-ratio `SL(2, ℤ)` Stern-Brocot reduction (`BrocotUnimodularLattices`, PR `#116`), and the 3D Maraldi rhombic dodecahedron Farkas insphere certificate (`cos θ = -1/3`, `hole/ball = 1`, PR `#111`).

- **Exact check:** `F_n -> D_n` and `F_8 -> E_8` land directly on the `d = 4` and `d = 8` Class-I endpoints of `P5`. Conversely, `maraldi_two_cos_not_int` (`∀ k : ℤ, 3k ≠ -2`) blocks Niven integrality for `2 cos θ_Maraldi = -2/3`.

  The symmetry coincidence `4n(n - 1) = 2^(n - 1) n!` holds only at `n = 3` (`24 = 24`), and silver-ratio `ℤ[√2]` scaling hits the same Gelfond-Schneider / Baker wall as `ℤ[φ]`.

- **Verdict: `PARTIAL/BRIDGE` on `F_n -> D_4, D_8, E_8` and Farkas duality; `OBSTRUCTED` on Maraldi `π`-rationality and `ℤ[√2]` base rescue.**

## 3. Portfolio-wide cross-pollination matrix (Part 1)

Testing the Wave 1-2 root object (`AdelicModel`, `FiltrationCone`, `boxDeg`, `Seed`, `O1`) and shared-base-`π` operators (`t̃`, `T2`, Wallis core, `P1` to `P5`) across all nine portfolio pillars separates concrete transferable machinery from incompatible regimes.

| Pillar & Ref | Source Bare Operator | Target Bare Operator | Concrete Check / Exact Seam | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **`continuum`** (`4a378ab`, PR `#32`, `#33`, `#74`, `#80`, `#86`, `#87`, `#90`, `#94`) | `Seed` non-tree functional, `Tripod` cone, `ModP` `ℝ_+/p^ℤ`, `P5` `d=8` ceiling, `PiBase` `x/π` | `TapTripod`, `Thomson`, `SignedDefect`, `QuasicrystalInvariants`, `PiDichotomy`, `WallBreakerA` Bruhat-Tits, `arithmetic-places-and-pi-unit` | `tripod_gram_neg_witness` (`-3 < 0`), `cycle4_breaks_four_point` (`3/2 < 2`), `signed_parallelogram_flat`, exact `dμ/μ` match at fixed `p`, `203 + 255` Coxeter `π`-dichotomy decls, independent base-`π` negative check | **`CONVERGED`** (4 active bridges; `P2` blocks global periodicity) |
| **`math0`** (`d401aac`, PR `#53`, `#60`, `#64`, `#74`, `#98`, `#106`, `#287`, `#293`, `#300`) | `Seed` Strassen duality, `PiBase.wallis_closed_form`, `FiltrationCone` ultralimit erasure, `abc` tower bounds | `strassen-positivstellensatz-converse` (`f4331b22`), `daze-correction-wall-sphere-wallis` (`#293`/`#300`), `anti-holospheric-cancellation` (`#287`), `alpoge-oai-tower-fidelity` (`#98`), `spectral-combinatorial` (`#53`) | Exact finite-power catalytic Strassen + rational Farkas converse vs non-constructive diagonalization; identical Wallis rational core; exact decoder erasure `f(x)=f(y) => g(x)=g(y)`; 3-storey vs 4-storey vs 6-storey `abc` tower calibration | **`CONVERGED`** (direct algebraic, Wallis, erasure & tower bridges) |
| **`incentre-lattices`** (`63e0efe`, PR `#106`, `#107`, `#111`, `#113`, `#116`) | `P5` Class-I endpoints `{D_4, D_8, E_8}`, Niven criterion, Farkas LP duality | `F_n -> D_n`, `F_8 -> E_8` folds, Maraldi rhombic dodecahedron (`ab74f0f6`), `BrocotUnimodularLattices` (`fe5856e3`) | Continuous folds hit `D_4`, `D_8`, `E_8`; primal-dual Farkas certifies `hole/ball = 1`; `maraldi_two_cos_not_int` (`3k ≠ -2`) blocks Maraldi `π`-rationality | **`PARTIAL/BRIDGE`** (`E_8`/`D_4` + Farkas converge; Maraldi angle `OBSTRUCTED`) |
| **`fractals`** (`2d2836d`, PR `#39`, `#58`, `#60`, issue `#20`) | `PiBase` `T2` log-base invariance, 4-point local-vs-global failure | Zero-log multiplicative BigInt Quotient-LP & 4-ray dyadic Farkas curvature (`PR #60`); cosmic/turbulence scaling (`PR #39`) | Clearing logs into `(U_j/L_i)^q >= (x_j/x_i)^p` realizes `T2` log-base independence in pure integer arithmetic; 4-ray local-yes/global-no Farkas witnesses refute K41 on Sabra `F_2, F_6` | **`CONVERGED`** on zero-log `T2` & 4-point sheaf logic; **`OBSTRUCTED`** on exact physical cascade repetition |
| **`bayt-al-hikma`** (`b6e008c`/`8011484`, `heritage-corpus-atlas`, `heritage-exact-operators`) | Niven-Chebyshev / `ℤ[φ]` exact rational operators, stereographic / rotational charts | Al-Kāshī cubic contraction (`1/225`, `1/625`), Girih `6`-term Chebyshev in `(1/2) ℤ[φ]`, Al-Ṭūsī isoclinic sum/diff, Al-Bīrūnī stereographic chart | Exact pure-`ℚ` algebraic primitives feed `ℤ[φ]` polytope verifiers and rotational charts; zero numerological lift to `AdelicModel` | **`PARTIAL/BRIDGE`** (shared exact-`ℚ` Chebyshev & `ℤ[φ]` primitives; no finite-prime bridge) |
| **`tidepool`** (C++20 spherical diffusion engine: `codecs.hpp`, `pressure.hpp`, `algebra_checks.hpp`) | `boxDeg` Hadamard bound, `TapTripod` Schur complement, `P5` `d=8` ceiling, `O1` cone sum | `GF(16)` byte code on `S^63` (`max_offdiag = 1/4`, `min_dist = √(3/2)`), Cholesky ridge resolvent `A = I_32 + (λ/64) U W Uᵀ`, exact `__int128` Cholesky = Faddeev-LeVerrier = Schur check (`p=1..8`) | Resolvent `log det A` obeys Hadamard `boxDeg` and shares exact Schur elimination with `TapTripod`; sitting at `d=64 >> 8` (`P5`) forces sparse `GF(16)` codes over Class-I lattices; positive-definite Hilbert dynamics have no `O1` non-associative sum or finite primes (`P3`) | **`PARTIAL/BRIDGE`** on Hadamard/Schur; **`OBSTRUCTED`** on `O1` and `P3`/`P5` |
| **`interp`** (`transverse-interp` @ `6460996`/`a863d5c`) | `Seed` 2nd-order quadratic curvature `ν(t,1) = 1 + t² + o(t²)` where 1-cut linear rank fails | Transverse Differential Tomography (`TDT`): 2nd-order bending ridges `κ_2`, tangent skew, 3rd-order jet (`0.996` F1 vs `0.000` PCA/OLS on ReLU `m/d = 2x..4x`) | Parallel structural lesson (2nd-order curvature resolves superposition invisible to 1st-order linear cuts), yet `TDT` is a local differential jet that washes out on smooth `R=2` activations (`0.000` F1) and crowds at `m/d = 8x`, with no functor into `AdelicModel` | **`OBSTRUCTED`** as a literal functor; **`PARTIAL/BRIDGE`** only as a finite-rank witness regime |
| **`quant`** (`siliquant` @ `065718f`/`a932382`) | `P5` `d=8` spherical `π`-rational ceiling (`D_4`, `E_8`), Coxeter shell sizes vs powers of `2` | Nearest-point decoders (`D_n`, `E_8`, `2E_8` zero-LUT Voronoi codes), `V120`/`V720` `64 B` cache-line packets, ball indexing | `E_8` (`d=8`) directly rescues `S⁷` golden-spiral collapse (`-30.9%` MSE at `4 bpw` vs `W6a` `0/5`); `pow2_ne_coxeter_shells` proves `2^b ∉ {24, 120, 240, 720, 196560}`, explaining exact binary-slot waste (`24/32`, `120/128`, `240/256`) and why Voronoi mod `2^R` or `V720 <= 1024` packing is needed | **`CONVERGED`** on `P5` `E_8`/`D_4` optimality and binary-slot arithmetic |
| **`HoloSphere`** (`Moissanite-Labs/holosphere` @ `bc7ee8a`/`7d5ab7f`) | `GaussianModel` `SO(2)` rotation equivariance (`a² + b² = 1`), `P5` `S³` boundary, `FiltrationCone` erasure | `Cayley-SU(2)` `S³` `float4` kernels (`norm_drift ~ 1e-7`), Hopf `p_L q p_R = rope4(a+b, a-b)`, orthogonal `H_2 × (H_256 × bent4)` basis on `S^511`, `math0#287` cancellation dichotomy | Exact lift of `SO(2)` equivariance to `SU(2) × SU(2) -> SO(4)` and exact characterization of spherical norm erasure (`math0#287`); strictly associative archimedean group action with zero finite-prime valuations (`P3`) and zero `O1` non-associativity | **`CONVERGED`** on `SO(2)/SO(4)` equivariance & `S³` erasure; **`OBSTRUCTED`** on `O1` and `P3` |

### Three highest-leverage concrete cross-pollination transfers

1. **Constructive finite Strassen testbeds (`math0` PR `#106` & `#53` -> `AdelicModel` `Seed`):** `lsernau/abc-lean` proves `AdelicModel.nonempty` non-constructively with no explicit constant inside `Seed/Main`.

   Pairing `Seed`'s 4-point non-tree condition with `math0`'s finite-power catalytic Strassen Positivstellensatz converse (`PR #106`) and exact 2-adic/ultrametric tensor-rank witnesses (`PR #53`) gives finite laboratories to test tighter explicit bounds.

2. **Log-free multiplicative bounds and erasure decoders (`fractals` PR `#60` & `math0` PR `#287` -> `PiBase`):** `fractals` PR `#60` executes `T2` log-base invariance in zero-float integer ratios.

   In parallel, `math0` PR `#287` (`f(x) = f(y) => g(x) = g(y)`) supplies the exact algebraic criterion separating what survives `FiltrationCone`'s `k! -> ∞` quotient from what is erased.

3. **`d = 2 -> 4 -> 8` geometry and binary-slot packing (`continuum` + `incentre-lattices` + `siliquant` + `tidepool`):** Combining `P5`'s `d = 8` ceiling with `pow2_ne_coxeter_shells` maps each dimension cleanly to its native geometry.

   Golden Fibonacci spirals fit `S²`, `D_4` or `V120`/`V720` fit `S³` (`HoloSphere`), `E_8` Voronoi codes fit `d = 8` (`siliquant`), and sparse `GF(16)` codes fit `d >> 8` (`tidepool`).

## 4. Recursive structural peel of the top three convergences

### Peel 1: Why the golden spiral hands off at `d = 2 -> 4 -> 8`

1. **Observation:** The Vogel / Fibonacci golden spiral (`θ_gold = 2π / φ²`) dominates equal-area sampling on `S¹` and `S²`, yet collapses by `d = 8` (`S⁷`), where `E₈` takes over.

2. **Why? (Algebraic degree vs dimension):** On `S¹`, low discrepancy is controlled by bounded continued-fraction partial quotients; `φ = [1; 1, 1, ...]` is the worst-approximable quadratic irrational, so `ZPhi.golden_angle_multiple_not_rat` guarantees zero rational `π`-resonances. On `S²`, Archimedes' equal-area cylinder map (`z ∈ [-1, 1]`) pulls back 1D `S¹` spacing to `S²` with only polar area distortion.

3. **Why does that break in `d ≥ 4`?** A 1D Kronecker or spiral orbit cannot uniformly fill `S^{d-1}` without exponential discrepancy growth in `d`. In `d = 4`, `ℤ[φ]` survives by abandoning the 1D spiral for a finite multiplicative group: the `120` unit icosians `V120 = 2I ⊂ S³` (`11`-design), whose covering angle is already `π`-irrational (`ZPhi.v120_covering_not_div_two`).

4. **Bedrock:** Separating the `1` and `φ` components of `ℤ[φ]⁴` (Moody-Patera `2I ∪ φ·2I <-> E₈`) doubles dimension from `4` to `8` and lands on the exact unimodular Class-I ceiling `E₈` of `P5`. Beyond `d = 8`, both Niven algebraic integrality (`PiDichotomy`) and Coxeter root-shell covering (`LeechDecoupling`) decouple from spherical `π`-rationality.

### Peel 2: Why non-tree 4-point failure is the seed of Gaussian curvature

1. **Observation:** Both `lsernau/abc-lean` (`Seed/Main`, `FiltrationCone`) and `continuum` (`TapTripod`, `Thomson`, `SignedDefect`) hinge on a four-point distinction between trees and non-trees.

2. **Why? (Metric vs algebraic obstruction):** Every metric tree satisfies the 4-point condition (the two largest pairing sums tie, `tripod_four_point_tree_tie`). Yet even a 4-point unit tripod fails Hilbert embeddability (`tripod_gram_neg_witness`: `1ᵀ G 1 = -3 < 0`), so tree cones like `Witnesses.Tripod` can satisfy `CAT(0)` only by giving up associativity and cancellation (`O1`).

3. **Why does breaking the 4-point condition not suffice by itself?** Parallelogram flatness (`signed_parallelogram_flat`) holds identically for every quadratic signature `σ ∈ ℤ` (Euclidean, degenerate, Krein), so vanishing curvature defect never enforces positivity. Meanwhile, naive products of two crossing cuts fail subadditivity on tensor sums (`(m - 1)² > 4m` for `m ≥ 6`).

4. **Bedrock:** Growing a genuine positive Euclidean/Gaussian norm `ν(t, 1) = 1 + t² + o(t²)` requires a multiplicative, restriction-monotone, subadditive functional that strictly breaks the 4-point tree condition. That is why `Seed/Main` spends its entire non-constructive diagonalization proving `HasNonTreeFunctional` before a single Gaussian enters `AdelicModel`.

### Peel 3: Why single-step scale invariance works at one prime `p` and breaks over `Spec ℤ`

1. **Observation:** `ModP.SpectralMeasure` in `lsernau/abc-lean` uses the exact scale-invariant Haar measure `dμ / μ` on the circle `ℝ_+ / p^ℤ` matching `continuum`'s discrete scale invariance (`s_n = β + 2πi n / ln λ`), yet Riemann zeta zeros are not periodic and do not form a Fibonacci-Sturmian crystal.

2. **Why? (Rank of the log-period group):** A Fibonacci quasicrystal (`frickeVogt_iter_invariant`, `fib_cassini`) or a curve over `𝔽_p` has a rank-1 scaling group (`φ^ℤ` or `p^ℤ`), forcing periodic complex dimensions or bounded-drift Sturmian words.

3. **Why can no finite-base bridge (`π`, `φ`, or `√2`) compress `Spec ℤ` back to finite rank?** Distinct primes satisfy `p^a ≠ q^b` (`PiBase.coprime_pow_ne_pow`), so `{ln p : p prime}` has infinite `ℚ`-rank (`P2`). By `two_base_slope_iff`, rescaling by any mixture of bases is inert inside `AdelicModel`, while Gelfond-Schneider and Baker keep `π`, `ln φ`, and `{ln p}` algebraically decoupled.

4. **Bedrock:** `AdelicModel` handles infinite prime rank not by finding a single common base, but by separating local rank-1 prime circles (`ModP.SpectralMeasure` at each `p`) from global log-base-invariant height comparison (`boxDeg` and Bost's slope inequality).

## 5. Machine-checked Lean 4 verification (`SpiralConvergence.lean`)

[lean/Definition/SpiralConvergence.lean](lean/Definition/SpiralConvergence.lean) extends the standalone zero-Mathlib Lean 4 (`v4.36.0`) package with 23 audited declarations (bringing [lean/Check.lean](lean/Check.lean) to 49 total kernel-checked declarations with zero `sorry` and only standard Lean axioms).

| Group | Verified Declarations in `BareDefinition.SpiralConvergence` | Mathematical Role |
| :--- | :--- | :--- |
| **`ℤ[φ]` & golden obstructions** | `fib_pos`, `fib_cassini`, `ZPhi.mul_comm`, `ZPhi.mul_assoc`, `ZPhi.norm_mul`, `ZPhi.phi_sq_eq`, `ZPhi.phi_pow_eq_fib`, `ZPhi.phi_pow_not_rat`, `ZPhi.golden_angle_minpoly`, `ZPhi.golden_angle_multiple_not_rat`, `ZPhi.v120_covering_norm_eq_one`, `ZPhi.v120_covering_not_div_two`, `maraldi_two_cos_not_int` | Exact `ℤ[φ]` ring and norm; irrationality of every `φ^n` (`n ≥ 1`); anti-commensurability of `θ_gold / π = 4 - 2φ`; Niven covering obstructions for `V120` (`600`-cell) and Maraldi (`-2/3 ∉ ℤ`). |
| **Quasicrystal trace** | `frickeVogt_traceMap_invariant`, `frickeVogt_iter_invariant` | Exact cubic invariance `I(T^n(x,y,z)) = I(x,y,z)` under iterated Fibonacci trace map. |
| **2-base gauge collapse** | `two_base_mix_pos`, `two_base_slope_iff` | Any positive weighted mixture `w_1 κ_1 + w_2 κ_2 > 0` collapses to a single `PiBase` gauge equivalence on Bost's slope inequality. |
| **4-point tree vs cycle** | `tripod_gram_neg_witness`, `tripod_four_point_tree_tie`, `cycle4_breaks_four_point`, `signed_parallelogram_flat` | Tripod Hilbert obstruction (`-3 < 0`), tree 4-point tie (`3 = 3 = 3`), `C_4` resistance 4-point break (`3/2 < 2`), and signature-free parallelogram flatness for all `σ : ℤ`. |
| **Coxeter slot waste** | `pow2_mod_three_ne_zero`, `pow2_ne_coxeter_shells` | `2^b ∉ {24, 120, 240, 720, 196560}` for all `b : ℕ` (`3 ∤ 2^b`), formalizing binary-slot waste for `D_4`, `V120`, `E_8`, `V720`, and `Λ_24(4)`. |
