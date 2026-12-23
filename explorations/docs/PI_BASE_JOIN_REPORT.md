# Shared-Base-`π` Join Analysis: Continuous `log_π` and Discrete `x / π` Inside the Root Object

This report evaluates what happens mathematically when continuous `log_π` scaling is joined with discrete `π`-denomination (`x / π`, or unitary `π`) inside the single root object (`AdelicModel` and `FiltrationCone`) that proves the six targets of issue #1: `abc` over number fields, Vojta's conjecture, effective Zilber-Pink, the new proof of ERH, Artin's conjecture, and Dedekind's conjecture.

Every claim is tested by separating genuine canonical cancellations from pure base-change rescaling and checking exact arithmetic, transcendence, and geometric obstructions. The algebraic invariance, Wallis cancellation core, prime-frequency incommensurability, and discretization-erasure theorems are formally verified in [lean/Definition/PiBase.lean](lean/Definition/PiBase.lean).

## 1. Re-anchoring on issue #1 and PR #3

PR #3 completes the opening half of [bridge.md](bridge.md) and frames why the single root object matters:

1. **Effective finiteness:** upgrading ineffective theorems (Roth, Mordell, Szpiro, Vojta) to explicit height bounds.
2. **Cross-branch unification:** generating `abc` over number fields, Vojta, effective Zilber-Pink, ERH, Artin, and Dedekind from one structure.
3. **The shared-base-`π` inquiry:** asking whether measuring continuous heights in `log_π` while stepping discretely in intervals of `π` reveals structural mechanics inside that root object.

As documented in [DEFINITION.md](DEFINITION.md) and [ROOT_ISOLATION.md](ROOT_ISOLATION.md), the verified Lean 4 source (`lsernau/abc-lean`, commit `6b1a33c`) identifies this root object as **`AdelicModel`** (`src/New/Model/Adelic/Defs.lean:52`) together with its ultralimit **`FiltrationCone`** (`src/New/Lift/FiltrationCone/Defs.lean:135`). All six targets of issue #1 intersect in the exact same 490 modules and enter the root through two call sites of `AdelicModel.nonempty` (`New.Zeta.CastelnuovoSeveri:122` and `New.WittVanishing.DigitHeight.Scales:82`), with effective Zilber-Pink (`Theorems.ZilberPink`) consuming both branches.

Crucially, `AdelicModel` has **zero archimedean inner product** on its module `W`. Unlike the pre-definition GRH proof (`lsernau/grh-lean`, commit `72fead1`), which relied on archimedean theta kernels `e^{-π x²}` and Chowla-Selberg periods `Ω ∝ 2π / rd_E`, `AdelicModel` replaces archimedean metrics by matrix houses (`boxDeg`) and gets its Gaussian curvature `t² / 2` from non-tree tensor networks (`New.Seed.Main`).

## 2. Steelman formulation: the strongest coherent shared-base-`π` join

To give the shared-base-`π` idea its sharpest mathematical formulation, keep its continuous coordinate and its three distinct discrete `π`-denominations strictly typed apart so no two notions are conflated:

- **Continuous `log_π` coordinate:** map every positive multiplicative scale `X > 0` to `log_π(X) = ln(X) / ln(π)`. One unit step multiplies `X` by `π`. Inside `AdelicModel`, this rescales prime weights `w_𝔭^{(π)} = log_π(N𝔭) / [K : ℚ]`, the Gaussian scale axiom `‖F_π(e_{2,0})‖² = log_π 2`, the Hadamard size `hadamardSize_π(p)`, the subspace height `η_π`, and `boxDeg_π` by the single constant `κ = 1 / ln(π)`.
- **Discrete interface D1 (unitary-`π` Fourier and Euler phase):** measure angles and complex phases in half-turns `θ̃ = θ / π ∈ ℝ / 2ℤ`, so `e^{i θ} = e^{i π θ̃} = (-1)^{θ̃}`. On the real line, the self-dual Gaussian `g(x) = e^{-π x²}` satisfies `∫ g(x) dx = 1` and `ĝ = g`, making the integer lattice `ℤ ⊂ ℝ` self-dual under Fourier character `e^{-2π i x ξ}`.
- **Discrete interface D2 (step-quantized heights):** replace continuous heights by integer bin counts, either `H_π(X) = ⌊ln(X) / π⌋` (grid points `X = e^{k π}`, powers of Gelfond's constant `e^π`) or `H̃_{log_π}(X) = ⌊log_π(X)⌋` (grid points `X = π^k`).
- **Discrete interface D3 (sphere and lattice `π`-denomination):** normalize spherical area by `ω_{d-1} = 2 π^{d/2} / Γ(d/2)` (sphere-unit Zador `1 / (d + 2) ∈ ℚ`, Chern-Weil windings `(1 / 2π i) ∮ dz/z ∈ ℤ`) and test whether discrete lattice packing and covering angles satisfy `θ / π ∈ ℚ`.

### The unique canonical joined coordinate on the critical line

On the critical line `s = 1/2 + i t`, each finite Euler local factor `z_p(s) = p^{1/2 - s} = p^{-i t}` is unitary (`|z_p| = 1`) if and only if `Re s = 1/2`. Rewriting both the archimedean completion factor `π^{-s/2}` and every finite factor `p^{-i t}` in a single joined coordinate `t̃ := (ln π / π) t` gives `s = 1/2 + i (π / ln π) t̃`, where two cancellations occur at once:

```text
π^{-s/2}     = π^{-1/4} * exp(-i * (π / 2) * t̃)          [unitary-π rate = -1/2 half-turns per t̃]
p^{1/2 - s}  = exp(-i * π * (log_π p) * t̃)               [unitary-π rate = -log_π(p) half-turns per t̃]
```

In this unique joined coordinate `t̃`, the factor `ln π` cancels identically from the archimedean factor `π^{-s/2}` (giving an exact rational quarter-turn rate `-1/2`, period `4` in `t̃`), while every finite prime `p` rotates at the exact continuous `log_π`-height rate `-log_π(p)` in unitary-`π` half-turns.

## 3. Genuine canonical cancellations vs trivial base-change rescaling

### 3.1 Genuine canonical cancellations (at the archimedean completion boundary)

Four exact identities simplify canonically under the shared base of `π`, all living at the archimedean completion boundary connecting `CastelnuovoSeveri` prime counts to completed L-functions:

1. **Mellin-Sphere completion (`Γ_ℝ(s) = 2 / ω_{s-1}`):**
   The real Gamma factor `Γ_ℝ(s) = π^{-s/2} Γ(s/2)` is `2 / ω_{s-1}`, so the completed zeta function `Λ(s) = Γ_ℝ(s) ζ(s) = (2 / ω_{s-1}) ζ(s)` is the sphere-area-normalized zeta function. Applying `log_π` turns the transcendental prefactor `π^{-s/2}` into an exact rational linear term:

   `log_π Γ_ℝ(s) = -s / 2 + log_π Γ(s / 2)`.

2. **Archimedean shift and Wallis rational core:**
   Taking the ratio `s ↦ s + 1` gives `ζ(s) / ζ(s + 1) = π^{-1/2} (Γ((s+1)/2) / Γ(s/2)) (Λ(s) / Λ(s+1))`. At even integers `s = 2m`, the `√π` from `Γ(1/2) = √π` cancels the `π^{1/2}` from `π^{-s/2} / π^{-(s+1)/2}` identically:

   `Γ_ℝ(2m) / Γ_ℝ(2m + 1) = 4^m / (m * C(2m, m)) ∈ ℚ`,

   leaving the exact Wallis rational product `∏_{k=1}^m (4k² / (4k² - 1)) = 16^m / ((2m + 1) * C(2m, m)²)`. This rational core is formally proved with zero external dependencies in [lean/Definition/PiBase.lean](lean/Definition/PiBase.lean) (`PiBase.wallis_closed_form`).

3. **Euler-Basel even-zeta closure:**
   From `ζ(2k) = |B_{2k}| (2π)^{2k} / (2 (2k)!)`, taking `log_π` extracts the exact integer `2k`:

   `log_π ζ(2k) = 2k + log_π(|B_{2k}| * 2^{2k-1} / (2k)!)`.

   Both (1), (2), and (3) share one single theorem-level bedrock: Fourier self-duality of `e^{-π x²}` coupled with Poisson summation on `ℤ ⊂ ℝ`.

4. **Euclidean unit-ball volume slope:**
   Replacing `boxDeg` by a Euclidean ball `B^d(1)` of volume `π^{d/2} / Γ(d/2 + 1)` gives `log_π Vol(B^d(1)) = d/2 - log_π Γ(d/2 + 1)`, matching the exact linear `1/2`-per-dimension slope of `Γ_ℝ(s)`.

### 3.2 Trivial base-change rescaling (inside `AdelicModel` and `FiltrationCone`)

Inside `AdelicModel` and `FiltrationCone` themselves, switching `ln` to `log_π` is a pure positive gauge rescaling by `κ = 1 / ln(π)`:

1. **Rank module (`RankModule`):** `dim` is a dimensionless ratio in `[0, |ι|]` and does not depend on any logarithm base. Scaling `val` by any `κ > 0` preserves every axiom and rescales `dist` by `κ` (`PiBase.rescalePremodule`, `PiBase.rescalePremodule_dist`).
2. **CAT(0) Gaussian model (`GaussianModel`):** scaling squared distances and inner products by `κ > 0` (`‖F_π‖² = κ ‖F‖²`) preserves every CAT(0) axiom and rotation invariance `a² + b² = 1` (`PiBase.rescaleCatZeroCone`).
3. **Adelic height and Bost slope inequality (`AdelicModel`):** scaling `η`, `index`, `logDenom`, and `hadamardSize` by `κ > 0` scales presentation degree by `κ` (`PiBase.rescaleAdelicHeight_deg`) and yields an exact logical equivalence (`↔`) on the master Bost slope inequality (`PiBase.rescale_slope_iff`). Changing base to `log_π` cannot produce a sharper slope or break an existing bound.
4. **Row slack and `k! -> ∞` ultralimit erasure:** in `slope_inequality_row`, doubling a radius costs `+1` in base `e` (from `2 ≤ e`) and only `log_π 2 ≈ 0.6055 < 1` in base `π`. However, in `FiltrationCone` every fixed additive slack (whether `1`, `log_π 2`, or a discrete `π`-bin rounding error `2π`) is divided by `k! -> ∞` along `hyperfilter ℕ` and vanishes identically (`PiBase.quantized_ineq_slack`, `PiBase.slack_vanishes_at_scale`). Likewise in `Theorems.abc`, discretizing `h` to `⌊log_π c⌋` shifts `K_ε` by at most a factor of `π`.

## 4. Five provable arithmetic, transcendence, and geometric obstructions

Joining continuous `log_π` with discrete `x / π` hits five exact, provable boundaries:

### Obstruction P1: Incommensurability of the `log_π` grid and the `x / π` log grid (Nesterenko, 1996)

Stepping by `1` in `log_π(X)` lands on powers `π^a`; stepping by `1` in `ln(X) / π` lands on powers `e^{b π}` (the Jacobi theta points `q = e^{-π b}`). Their step ratio is `π / ln(π) ≈ 2.74438`.

**Theorem:** `π / ln(π) ∉ ℚ`, and `{π^a : a ∈ ℤ} ∩ {e^{b π} : b ∈ ℤ} = {1}`.

**Proof:** Suppose `π / ln(π) = a / b` with positive integers `a, b`. Then `a ln(π) = b π`, so `π^a = (e^π)^b`, giving a nonzero integer polynomial `X^a - Y^b ∈ ℤ[X, Y]` vanishing at `(π, e^π)`. By Nesterenko's theorem (1996), `π`, `e^π`, and `Γ(1/4)` are algebraically independent over `ℚ`, a contradiction. Therefore no rational rescaling ever aligns the continuous `log_π` grid with the discrete `π`-stepped logarithmic grid.

### Obstruction P2: Unconditional `ℚ`-linear independence of archimedean and prime frequencies (Lindemann + UFD)

In the canonical joined coordinate `t̃ = (ln π / π) t`, the archimedean factor `π^{-s/2}` has frequency `1/2` and each prime `p` has frequency `log_π(p)`.

**Theorem:** The set `{1} ∪ {log_π(p) : p prime}` is unconditionally linearly independent over `ℚ`.

**Proof:** Suppose `c_0 + ∑_{i=1}^k c_i log_π(p_i) = 0` with `c_0, ..., c_k ∈ ℚ` not all zero. Clear denominators so `c_j ∈ ℤ`, multiply by `ln(π)`, and exponentiate to get `π^{c_0} ∏ p_i^{c_i} = 1`, hence `π^{c_0} = ∏ p_i^{-c_i} ∈ ℚ_{>0}`. If `c_0 ≠ 0`, then `π` satisfies a nontrivial integer equation `A X^{|c_0|} - B = 0`, contradicting Lindemann's theorem (1882) that `π` is transcendental. Thus `c_0 = 0`, and unique factorization in `ℤ` forces every `c_i = 0`. The pairwise coprime-power case `p^a ≠ q^b` (`log_π p / log_π q ∉ ℚ`) is proved directly in [lean/Definition/PiBase.lean](lean/Definition/PiBase.lean) (`PiBase.coprime_pow_ne_pow`).

Two immediate consequences follow. First, no integer `n ≥ 2` ever lands on a `π^k` boundary (confirming the non-degeneracy observation in [bridge.md](bridge.md)) or an `e^{k π}` boundary (by Gelfond-Schneider). Second, no finite product of prime factors ever achieves rational phase resonance with `π^{-s/2}` on the critical line.

### Obstruction P3: Zero `π` at finite places and firewall to `AdelicModel`

Every non-archimedean component of `AdelicModel` carries zero `π`: `p`-adic Haar measure normalizes `μ(ℤ_p) = 1`, `PlaceModule` log-volumes obey `val(π_𝔭^s o) = -s` (where `π_𝔭` is the local uniformiser, unrelated to `3.14159...`), and `ModP.SpectralMeasure` uses the multiplicative circle `ℝ_+ / p^ℤ` of circumference `ln(p)` (`log_π p` under `log_π`). Moreover, `New.Zeta.CastelnuovoSeveri` proves ERH from smoothed real prime-error inequalities and Landau's lemma without evaluating `ζ_K(1/2 + it)` on the critical line. No exact operator bridges `AdelicModel` or `HasFullNorm` directly to critical-line phases `z_p(1/2 + it)`.

### Obstruction P4: Nonlinear Stirling chirp and odd-zeta Bernoulli vanishing

Even in the canonical joined coordinate `t̃ = (ln π / π) t`, the Gamma factor `Γ(s / 2)` carries an asymptotic phase `(t / 2) ln(t / (2 e)) - π / 8 + O(1 / t)`, which grows nonlinearly as `t̃ ln(t̃)` and cannot be linearized by any constant base change. On the special-value side, the odd Bernoulli numbers vanish (`B_{2k+1} = 0` for all `k ≥ 1`), obstructing any rational `π`-denominator closure `ζ(2k+1) / π^{2k+1} ∈ ℚ`.

### Obstruction P5: Dimension-8 ceiling of discrete `π`-rational spherical geometry

Suppose one tries to replace `AdelicModel`'s house-based `boxDeg` with finite-dimensional Euclidean approximations `W = ℝ^N` whose discrete spherical codes or root lattices remain `π`-rational (`θ / π ∈ ℚ` for both packing and covering angles, i.e., unitary-`π` geometry). By Niven's criterion (`θ / π ∈ ℚ` forces `2 cos θ` to be an algebraic integer with all Galois conjugates in `[-2, 2]`), exact algebraic classification of spherical packing and covering angles proves a hard finite-dimensional ceiling:

- **Regular polytopes (`d ≥ 3`):** only three regular polytopes in all dimensions `d ≥ 3` are dual `π`-rational (both packing and covering angles rational multiples of `π`): the 16-cell `β_4`, the 8-cell `γ_4`, and the 24-cell `D_4`, all in `S^3`. Zero regular polytopes in `d ≥ 5` are dual `π`-rational.
- **Simply-laced ADE root shells (`n ≥ 2`):** only six root shells are dual `π`-rational: `A_2`, `A_3`, `D_4`, `A_7`, `D_8`, and `E_8` (with `E_8` already splitting into a `π`-rational `D_8` deep hole at `π / 4` and a `π`-defect `A_8` shallow hole with `2 cos θ = 3 / 2 ∉ ℤ`). For every rank `n > 8`, `A_n` and `D_n` suffer covering `π`-defects (`θ_cov / π ∉ ℚ`).
- **Leech lattice `Λ_{24}`:** Euclidean lattice deep holes are `π`-rational (`π / 4`), whereas the spherical minimal shell `Λ_{24}(4) ⊂ S^{23}` decouples and has a spherical covering `π`-defect (`4 cos² θ_cov ∈ ℚ ∩ (1, 3/2]`, non-integer).

Therefore the `N -> ∞` continuous-geometry limit that builds `RankModule` and `AdelicModel` cannot live inside discrete `π`-rational spherical lattices. Using continuous real rotations `a² + b² = 1` (`GaussianModel`) and matrix houses (`boxDeg`) is what lets `AdelicModel` escape the dimension-8 ceiling.

## 5. Verdict summary

| Component of the shared-base-`π` join | Mathematical status | Exact mechanism or obstruction | Lean 4 verification |
|---|---|---|---|
| `log_π` inside `AdelicModel` (`RankModule`, `CatZeroCone`, `η`, `boxDeg`, Bost slope) | Exact gauge equivalence (`↔`) | Positive scalar rescaling by `κ = 1 / ln π`; zero new slope bound | `PiBase.rescalePremodule`, `rescaleCatZeroCone`, `rescaleAdelicHeight`, `rescale_slope_iff` |
| Discrete `π`-step quantization (`⌊ln X / π⌋` or `⌊log_π X⌋`) inside `FiltrationCone` | Erased in limit | Additive slack `≤ 2 δ` vanishes under `k! -> ∞` (or shifts `K_ε` by `≤ π`) | `PiBase.quantized_ineq_slack`, `slack_vanishes_at_scale` |
| `log_π` on archimedean `Γ_ℝ(s)` and even `ζ(2k)` | Genuine canonical cancellation | `log_π Γ_ℝ(s) = -s/2 + log_π Γ(s/2)`; `Γ_ℝ(2m)/Γ_ℝ(2m+1) ∈ ℚ`; `log_π ζ(2k) = 2k + log_π(ℚ)` from `e^{-π x²}` Fourier self-duality | `PiBase.wallis_closed_form` |
| Canonical joined frequency `t̃ = (ln π / π) t` on `Re s = 1/2` | Genuine boundary coordinate; obstructed from linearizing `Γ(s/2)` or entering `AdelicModel` | Sets `π^{-s/2} = π^{-1/4} e^{-i(π/2) t̃}` and `z_p = e^{-iπ (log_π p) t̃}`; Stirling `t̃ ln t̃` chirp remains; no exact map to `HasFullNorm` | `PiBase.coprime_pow_ne_pow` |
| Aligning `log_π` grid `π^ℤ` with `x / π` log grid `e^{π ℤ}` | Provably obstructed | `π / ln π ∉ ℚ` by Nesterenko (1996); `{π^a} ∩ {e^{b π}} = {1}` | Classical transcendence reduction |
| Rational resonance between `π^{-s/2}` and finite primes | Provably obstructed | `{1} ∪ {log_π p}` is unconditionally `ℚ`-linearly independent (Lindemann + UFD) | `PiBase.coprime_pow_ne_pow` (pairwise primes) |
| Discrete unitary-`π` spherical lattices for `N -> ∞` limit | Provably obstructed above `d = 8` | Packing-vs-covering `π`-defect beyond `{A_2, A_3, D_4, A_7, D_8, E_8}` and `Λ_{24}(4)` decoupling | Classical Niven-Chebyshev obstruction |

Joining continuous `log_π` with discrete `x / π` does not alter the internal machinery of `AdelicModel`, which is scale-invariant and archimedean-metric-free. Its real mathematical bite sits at the archimedean boundary of the ERH/Artin branch, where `e^{-π x²}` Fourier self-duality makes `log_π Γ_ℝ(s)` and the joined critical-line coordinate `t̃ = (ln π / π) t` canonical, while Nesterenko's theorem, Lindemann's theorem, and the dimension-8 spherical covering `π`-defect explain precisely why `AdelicModel` had to abandon archimedean `e^{-π x²}` kernels and discrete `π`-rational lattices to unify ERH with `abc`, Vojta, and effective Zilber-Pink.
