# Which assumptions do the proofs need?

A small example can show why a proposed shortcut fails. Two distinct points on a tripod can give the same sum with a third. Two matrices with the same determinant can have different kernels modulo five. A proof that cancels the common point or reads the kernel from the determinant will fail on those examples.

The [research guide](AGENT_CONTEXT.md) gives the layer definitions and open proof obligations. The [experiment index](explorations/README.md) links each file. Upstream paths refer to `lsernau/abc-lean` at `6b1a33c` under `src/New/` unless another project or directory is named.

## Where to test a proposed proof

| Start with | Test in the explorations | What would rule out the proposed step? |
|---|---|---|
| `Premodule` and `ResidualEqualizer` | `ResidualExamples`, `S2BarrierCerts` and `S3UnifiedCerts` compare kernel counts, matrix data and characters. | The same proposed input produces different outputs. For `p5_gram_index_null` even the Gram matrix and determinant together miss the difference. |
| `CatZero` and O1 | `SpiralConvergence`, `IncentreFractal`, `QuadRaySlide` and `TriadCerts` give four-point, subdivision and sign tests. `S6Parent/UnfoldingInvariance` and `PluckerTransposeRigidity` add tree and crossing tests. | A candidate tensor functional loses its strict four-point gap under the required symmetries, or fails multiplicativity or restriction monotonicity. A distance table alone cannot settle this. |
| `PlaceLattices` | `S3SeamCerts`, `S4SeamCerts`, `Lpi259PiCerts`, `S5HermitianUnitCerts` and `S5MilgramCerts` examine carries, denominators, congruences and lost digits. | For `X_n = lat S n`, any failure of `(o ∩ π^(−k) X_(k+n+l)) + B_n = X_n` rules out `IsRay` in arity one. An integral map with decreasing index contradicts `truncatedIndex_mono`. |
| `AdelicSlope` and O5 | `AdelicAlignment` gives input index sum 2 and output sum 0 despite individual height bounds. `Barrier`, `Covariant`, `Op2Duality` and `P3Join` test lost signs, changes of cost and cancellation. | A negative corrected difference in `presentation_gap` refutes that local comparison. For `IsEnvelope`, exhibit a failed witness inequality or a failure of the proposed lower bound. |
| Uniformity in the scale | `ScaleArithmetic`, `S6PhylogeneticCore`, `Amplification`, `AdamsSurvival`, `TriadIndependence` and `OrdaRefinements` separate rescaling, divisibility, signs and growth. | If the error grows proportionally to the scale, dividing by the scale need not remove it. `PiBase.slack_vanishes_at_scale` treats a fixed error. |
| Rank and the cost of higher digits | `GuidedFlow` and `GrowthWitness` compute rows. `TowerObstruction` and `PlainCountFloor` bound different numerical families. `WittJetObstruction` and `CollectiveWittObstruction` test conditional order and volume arguments. | A nonzero vector killed by every row refutes injectivity. Counting rows alone can overestimate rank. A lower bound for one certificate family leaves other families open. |

**Next experiment.** Prove the depth comparison for an actual lattice family, then sum its weighted losses over a finite set of places. Test the four presentations on that same family. On a finite lattice of subspaces, construct the height envelope as a minimum and verify the witness inequality. This would connect the rank calculation to an actual cost.

The full model still needs complete real rank spaces, Gaussian filtrations on those spaces, symmetry at every prime, reduction compatible with addition, density, the tail estimate and a single invariant height controlling every finite sum. Neither an isolated tripod nor independent integer predicates supply those links.

## 1. Four-stage recursive peeling

### Stage 1: Strip Lean encoding and effectivity bookkeeping

Removing implementation scaffolding leaves the core axioms untouched:

- **Universe and carrier tricks:** `Premodule.Obj : ∀ ι, Type 1` and `ValuedModule.Carrier` exist only to construct subspaces from positive-primitive formulas (`PPFormula`) and take metric completions without fixing an elementwise vector space first.
- **Effectivity bookkeeping:** `Definitions.Size.*`, `HeightScales.scales` (`Magnitudes`), and the numerals of the double-exponential thresholds (`2^{2^{12n+89}}` in `Abc.SlopeOne`) come from crude constants (`2³⁵` in `InVanishingRange`, `512` in counting, `j = 2900` in `AuxiliaryPolynomial`), not from the root definition. The height of the tower does not come from those constants; see Direction 2.
- **Discretization scaffolding:** `HasIntegerJumps`, `k!` factorial rescaling, and `hyperfilter ℕ` ultralimits exist solely to erase bounded additive errors (`+1` from `2 ≤ e` in `slope_inequality_row` and `E(3 + log E)` in `capacity_bound`).
- **Non-constructive existence oracle:** The 33 files of `New.Seed` lie in the shared import closure. The two explicit callers ask for an adelic model. A direct construction of the required functional could replace the existence argument at `Seed/Main.lean:116`.

### Stage 2: Strip arithmetic vocabulary and test basis invariance

Stripping all mentions of number fields, primes, discriminants, radicals, and L-functions leaves a bare mathematical tuple `(W, Sub, dim, F, L, η)`:

1. `Sub_ι` is a complete modular lattice of subobjects of `W^ι` with real valuation `dim(⊥) = 0`, `dim(W^ι) = |ι|`, and exact rank-nullity `dim(t A + B) + dim(A ∩ t⁻¹ B) = dim A + dim B`.
2. `F` maps finite-site profiles `x` to filtrations in a CAT(0) cone (`∔`, `⟪·, ·⟫`), positively homogeneous, additive in coefficients, normalized by `‖F(e)‖² = log 2`, and equivariant under local permutations and rotations `a² + b² = 1`.
3. `L_𝔭` is a family of valuation-ring place modules with compatible rays `lat_𝔭(S, n)` and Rees pairings `b_𝔭`, weighted by `w_𝔭 > 0`.
4. `η` is a direct-sum-additive, local-permutation-invariant real height on definable subobjects obeying `η(A ∩ ker p) + index(p, A) ≤ η(A) + size(p)`.

**Basis-swap survival test:**

- **Matrix laws.** [Premodule](lean/Definition/Premodule.lean) proves contraction for every matrix in the given action. [AdelicSlope](lean/Definition/AdelicSlope.lean) assumes direct-sum additivity and needs a local comparison for `presentation_deg_add_deg_le`. Transport to a new base requires these hypotheses again.
- **Scope of equivariance.** `GaussianModel` equivariance holds strictly for the symmetry monoid generated by `LocalPerm` and rotations `a² + b² = 1`, not for all invertible linear transformations; `η` is averaged only over `LocalPerm`, not rotations.

### Stage 3: Dualities and inversions

Every rigidity bound in the tree arises from pairing a primal bound with an exact duality:

| Duality or inversion | Location in source | Role in the proof |
|---|---|---|
| Modular pair `(t A + B, A ∩ t⁻¹ B)` | `Foundations/RankModule/Premodule.lean:119,247` and `Defs.lean:94` | Exact rank-nullity conservation; simultaneously contracts both operations in the lattice metric and cancels `η` in Bost's slope inequality |
| Inversion `x ↦ 1/x` and `S₃` on `{0, 1, ∞}` | `New/Vojta/Abc/Chart.lean`, `SlopeOne.lean` | Keeps `logRadical x` and `absLogHeight₁ x` invariant while swapping the three puncture charts `x = c + U^k w` |
| Functional equation `s ↦ 1 - s` | `New/Zeta/RiemannHypothesis/Main.lean`, `Artin/Positivity.lean` | Reflects the zero-free half-plane `Re s > 1/2` (from the one-sided prime bound) onto `Re s < 1/2`, isolating all nontrivial zeros on `Re s = 1/2` |
| Harder-Narasimhan gradient duality on `ℙ¹` | `Foundations/Sections/HarderNarasimhan.lean:58,284,288` | Defines the HN filtration as the CAT(0) gradient of `parabolicDegree`, turning parabolic degree inequalities into exact inner-product bounds on fibres |
| Witt jet duality | `New/WittVanishing/JetDuality/Main.lean` | Replaces missing algebraic heights of characteristic-`p` Witt polynomials by dual digit filtrations annihilating them like `∂^i δ_z / i!` |
| Shift from `grh-lean` to `abc-lean` | `grh-lean/grh/GUIDE.md` vs `abc-lean/README.md` | Replaces archimedean Poisson self-duality (`e^{-π x²}`) and Rallis seesaw duality with Strassen asymptotic-spectrum duality (`Seed`), Hahn-Banach separation (`Adelic`), and CAT(0) Busemann pairings |

### Stage 4: True bedrock (the four classical obstructions dissolved)

Why does one non-probabilistic modular-valuation Gaussian-adelic model force both extreme Diophantine height bounds (`abc`) and zero-line rigidity (GRH, ERH, Artin RH)? Because `AdelicModel` dissolves four classical obstructions simultaneously:

1. **Obstruction A (Measure-theoretic non-existence / the independence paradox):** A map sending finite-site profiles to Gaussian variables cannot be both additive in coefficients and equivariant under all local permutations such as `(a, b) ↦ (a, a xor b)` in classical probability or Hilbert space `L²`: if `X_a + X_b = X_a + X_c`, cancellation forces `X_b = X_c = X_a`.
   **Dissolution:** Replace a probability measure by a von Neumann continuous-geometry `RankModule` (`dim W = 1`), and random variables by filtrations in a **CAT(0) cone** (`CatZeroCone`), where `∔` is **non-cancellative** (`1_A ∔ 1_B = 1_P = 1_A ∔ 1_C` for three distinct lines `A, B, C` in a plane; formally proved in [lean/Definition/Witnesses.lean](lean/Definition/Witnesses.lean) for centred rays as `Tripod.non_cancellative`). This blocks the cancellation argument. Constructing the equivariant map requires more.
2. **Obstruction B (Archimedean vs non-archimedean unification without a global metric):** A continuous-dimension limit module `W` carries no archimedean inner product and no global `O_K`-lattice to localize.
   **Dissolution:** Drop archimedean metrics completely. Glue independent prime-by-prime `PlaceModule` lattices (`Δ_𝔭`) to global matrix houses (`hadamardSize`) via the tensor Liouville inequality (`Geodesic.ObeysLiouville`) and Hahn-Banach separation (`AdelicModel.η`). That recovers Arakelov degrees (`boxDeg`), Bost's slope inequality, and Harder-Narasimhan capacity bounds with zero Hermitian metric on `W`.
3. **Obstruction C (No differentiation and no self-product over `Spec ℤ`):** Mason-Stothers (`abc`) needs `d/dx`; Weil's proof of RH for curves needs intersection theory (`D · D ≤ 2 d₁ d₂`) on `C × C`. Neither exists natively over `ℤ`.
   **Dissolution:** Inside `AdelicModel`, Frobenius rounding modulo `p` (`ModP.SpectralMeasure`) unrolls digits into a continuous spectral circle `ℝ_+ / p^ℤ` with measure `dμ / μ`. Lifting full-norm digit filtrations back to characteristic `0` turns `FiltrationCone` into an arithmetic space of divisor classes equipped with a nonnegative subadditive height `H` and local pairings `β_𝔭`:
   - On the **Zeta / GRH / ERH / Artin** branch, digits at `(τ, p μ)` and `(Frob_𝔭 τ, μ)` are orthogonal in characteristic `0` yet coincide modulo `𝔭`, producing local intersection gains that force Castelnuovo-Severi `D · D ≤ 2 d₁ d₂` for primes.
   - On the **`abc` / Vojta** branch, the same digit filtrations act via Witt-vector Teichmüller lifts as duals to `∂^i δ_z / i!`, converting filtration submodularity into Witt vanishing.
4. **Obstruction D (Non-constructibility of curved tensor functionals):** Producing the quadratic exponent `t² / 2` requires a tensor functional whose wire metric breaks the piecewise-linear tree condition (`d(0,2) + d(1,3) > max(...)`). No explicit non-tree functional is known.
   **Dissolution:** Assuming every functional is tree-like implies planar tensor networks can be compressed in vertex count, which Cantor circuit diagonalization refutes (`New.Seed.Main`). Computational hardness (no universal planar circuit compression) serves as the existence witness for Gaussian curvature in arithmetic geometry.

## 2. Explicit obstructions and honest boundaries

| ID | Obstruction | Exact source | Consequence |
|---|---|---|---|
| O1 | `∔` is non-associative and non-cancellative; negative coefficients do not restore cancellation | `Model/Gaussian/Model/Basic.lean:53-65`, `src/Lib/CatZero/Basic.lean:80`; formally proved as `Tripod.non_associative` and `Tripod.non_cancellative` in [lean/Definition/Witnesses.lean](lean/Definition/Witnesses.lean) | The tripod rules out general subtraction by undoing a sum. The separate symmetry action remains available |
| O2 | `dim` is a modular lattice valuation, not a countably additive measure | `Foundations/RankModule/Defs.lean:100-116`, `Model/Gaussian/Model/Basic.lean:47-49` | A density or conditional probability law would need extra structure |
| O3 | Rotation equivariance (`a² + b² = 1`) replaces the Gaussian law; the tail bound is an explicit exponential inequality | `Model/Gaussian/Model/Basic.lean:47-49`, `Model/Adelic/Defs.lean:60-61` | Exact Gaussian moments beyond orthogonality and thin tails are never derived |
| O4 | Explicit thresholds are towers (`exp(2^{2^{12n+89}})` for `abc`, `tower 5` for Vojta) | `Vojta/Abc/SlopeOne.lean:174`, `src/Theorems/Abc.lean:31` | Computationally inert for concrete Diophantine search. Tuning `2³⁵` and `j = 2900` only moves the innermost exponent (Direction 2); it does not remove a tower level |
| O5 | Bare axioms without local arithmetic indices are satisfied by trivial or continuous-geometry models | [lean/Definition/Witnesses.lean](lean/Definition/Witnesses.lean) (`M3.rankModule`, `RationalRank.rankModule`, `toyAdelicHeight`) | Arithmetic force lives in the coupling between global matrix houses and prime-by-prime local indices; bare axioms alone yield no arithmetic theorem |
| O6 | Hand-defined algebraic geometry objects in `abc-lean/src/Definitions/` (`Shimura`, `GeneralType`, `FaltingsHeight`) are not proved equivalent to textbook definitions | `abc-lean/README.md` (Limits section) | Clean pure-Mathlib statements hold for `Theorems.riemannHypothesis`, `Theorems.generalizedRiemannHypothesis`, `Theorems.abc`, and `Theorems.erdos_szemeredi`; higher geometric theorems inherit semantic-bridge risk |

## 3. Candidate third branches and open directions

Each direction below states the exact operator taken from the root object, a falsifiable kill gate, and the active obstruction.

### Direction 1: Direct non-tree tensor functional (eliminating `New.Seed`)

- **Operator:** A concrete `Functional (O_K) (Fin 4)` satisfying `max(d(0,1)+d(2,3), d(0,3)+d(1,2)) < d(0,2)+d(1,3)` without diagonalization.
- **Payoff:** A witness with the required laws over each ring of integers would give a direct input to `Model/Geodesic/Main.lean:133`. The later limit and separation arguments would remain.
- **Kill gate:** Produce a concrete multiplicative, restriction-monotone functional `F` on `TensorClass ℤ (Fin 4)` with a verified strict four-point violation. A failed inequality rejects the candidate tested. Failure of a list of candidates does not establish impossibility.

### Direction 2: Standalone `WittVanishing` extraction and tower collapse

- **Operator:** The gluing and one-denominator elimination pipeline (`New/WittVanishing/Gluing`, `OneDenominator`) and the auxiliary polynomial deficit count (`New/Vojta/Abc/AuxiliaryPolynomial.lean`, `j = 2900`).
- **Where the tower comes from** (read off `lsernau/abc-lean@6b1a33c`; every line reference is to `src/New/`). The constant `exp(2^{2^{12n+89}})` has three nested levels, and each has its own cause:
  1. `K = exp(T)`: the argument works above a threshold `T` on the *logarithmic* height (`FormBounds.threshold`, `Vojta/Abc/WittVanishingOnLine.lean:288`).
  2. `T = Y^(2³⁵ · 25 · a · (m + 1))` over `ℚ`, with `Y = bound^(2m + 7)`, `a = 160 · r · e`, `bound = 64 (r + m e + D + j)`. So `log₂ T ≈ 2³⁵ · 4000 · r · log₂(bound) · (2m + 7)(m + 1)`: quadratic in the last Witt index `m`, with `2³⁵ · 4000` as a *factor*.
  3. `m = 2^l` with `l + 3 ≈ ρ (t + 2)` for exponent `1 + 1/(t + 1)`, where `ρ = j (l + 3) / D`. The count in `Vojta/Abc/AuxiliaryPolynomial.lean` (`mul_meanDeficit_add_lt`) yields a differential degree `D = 512 (l + 3)` that grows only like `l = log₂ m` while `M − D = j` stays bounded, and the slope step needs `j / D + 96 / r ≤ 1 / (t + 2)`.

  Putting the levels together, the innermost exponent is `e ≈ 2l + log₂(2³⁵ · 4000 · r · log₂ bound)`. Its slope in `n` is `2ρ` (upstream: `ρ = 2900 / 512 ≈ 5.66`, rounded to `6`, hence `12n`), and its intercept `89` is where every numeral lands.
- **What the numerals buy.** A constant can only move `e`; it cannot remove a level.
  - Replacing `2³⁵` by `2^k` lowers the intercept by `35 − k` and nothing else. With `2¹⁰` the bound would read `exp(2^{2^{12n+64}})`: the same tower. *An earlier version of this section said that this step collapses the bound to single-exponential `exp(2^{O(n)})`. That was wrong and is withdrawn.*
  - Lowering `j` alone does not lower the slope. The count is scale-invariant: for a unit `d` it gives `D = 16 d (l + 3)` and `j ≈ 89.5 d` (upstream is `d = 32`), so only the ratio `ρ = j (l + 3) / D ≈ j / (16 d)` matters. A degree below `100` already exists (`Abc.auxiliary93` in `studies/abc-improved`: `d = 1`, `j = 93`, `D = 16 (l + 3)`), and its ratio `ρ = 93 / 16 ≈ 5.81` is slightly *worse* than upstream's. Within the present shape of the count, `j = ⌈89.52 d⌉ + 3` or so, and the floor is `ρ → 89.52 / 16 ≈ 5.595` as `d` grows: a slope of about `11.19` against the current `12`.
  - Rounding. Upstream and the first sharpening round every factor up to a power of two and use one closed form for all `n`. Evaluating the threshold exactly for each `n` is worth more than either of the above at small `n`.
- **Status.** Sharpened so far, all by constants and therefore all on the same tower:

  | exponent `1 + 1/(n+1)`, `n =` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | upstream `12n + 89` | 89 | 101 | 113 | 125 | 137 | 149 | 161 | 173 | 185 | 197 | 209 | 221 | 233 |
  | `Foundation-0/math0` `studies/abc-improved` v1, `⌊23n/2⌋ + 84` | 84 | 95 | 107 | 118 | 130 | 141 | 153 | 164 | 176 | 187 | 199 | 210 | 222 |
  | certificate table, `AbcImproved.Tuned` ([Foundation-0/math0#301](https://github.com/Foundation-0/math0/pull/301)) | 75 | 87 | 99 | 111 | 123 | 135 | 147 | 158 | 170 | 182 | 193 | 205 | 216 |

  The last row is `Abc.Tuned.abc_explicit_tuned`: `c ≤ exp(2^{2^{e(n)}}) · rad(abc)^{1 + 1/(n+1)}`; its case `n = 0` is `Abc.Tuned.abc_quadratic`, `c ≤ exp(2^{2^{75}}) · rad(abc)²`. The module is `lean/AbcImproved/Tuned.lean` in `studies/abc-improved`, proposed in the same pull request. It keeps v1's range constant `211815584` and v1's generic count `Abc.exists_aux`, and changes three things:

  1. the parameter tuple `(d, u, b, l)` is chosen per `n` instead of once;
  2. power-of-two rounding is replaced by the exact product `n (2m + 7) · 211815584 · 4000 · r · (m + 1) ≤ 2^e`;
  3. the slope step is stated with the error its proof actually spends. `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` charges `96 D h / r`, but the proof only uses `(48 (D + j) + 2) h / r`; the new `…_tight` lemma states that, and no longer needs `j < D`. This alone is worth one unit in eleven of the thirteen rows.

  Each row is then six closed numerical side conditions. Checked on 2026-12-21 at `Foundation-0/math0@321577cd` plus that change (Lean `v4.36.0`, Mathlib `fc4f59e`, `abc-lean@6b1a33c`) with the package's own `scripts/check-package.sh sharp`: the build completes, `leanchecker -v` replays all eleven modules including `AbcImproved.Tuned`, and the audit reports `propext`, `Classical.choice`, `Quot.sound` for `abc_explicit_tuned` and `abc_quadratic`. A copy with every table entry lowered by one fails in all thirteen rows. The module needs Mathlib and upstream, so this repository's zero-Mathlib build does not check it.

  For `n = 0` the value `75` is the floor of these levers, not just the best found: the count forces `j > 89.52 d`, hence `l ≥ 9`; a tuple with `d > 96` or `b > 256` then has `r > 18000` and a product above `2^76`; and the remaining tuples are enumerated in exact integer arithmetic by `scripts/verify_tuned_certificates.py` in that PR. Going below `75` needs a smaller range constant (`211815584` contributes `27.7` bits), a smaller `4000 · (2m + 7)(m + 1)` shape (`31` bits at `m = 2⁹`), or a better count. For `n ≥ 1` the entries are the best with `d ≤ 96`, `b ≤ 256`, checked by the same script.
- **Relation to the amplification slot of issue #4.** Issue #4 names as the remaining global slot an amplification semigroup `ψ^m` with local constants independent of `m` and `p`, glued by a product formula. The source has a concrete object of exactly that shape, and it is the count above. This identification is a reading of the source, not a statement made in it.
  - *Level.* The Witt length `m + 1`: jet polynomials in the coordinates `x_0, …, x_m`, with `x_j` of weight `p^j`.
  - *Uniform local constants.* `Abc.exists_isAuxiliary_two_pow` (`Vojta/Abc/AuxiliaryPolynomial.lean:92`) gives, for every prime `p` and every `m = 2^l`, a nonzero `P` that has at most the poles of `dx^D` times a polynomial of degree `2900` at both centres, with `D = 512 (l + 3)`. The numerals `512`, `3`, `2900` do not depend on `p` or `m`.
  - *Glue.* `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` (`Vojta/Abc/WittVanishingOnLine.lean:637`) takes that family over all primes `p > r` as one hypothesis (`forms`) and returns one inequality between `absLogHeight₁` and `logRadical`, both sums over places.
  - *Law of amplification.* The gain is `D` per unit of height against a fixed cost `j + 96`, so the slope excess at level `m` is `ε(m) ≈ ρ / (log₂ m + 3)` with `ρ ≈ 5.6` to `5.9`. Amplification is uniform across levels, as asked, but only logarithmic in the level. The fixed-scale toy in `explorations/lean/Explorations/S6PhylogeneticCore.lean` (`op2_slope_one_threshold`, `Gain = 5` at `n = 1` against `n = 100`) corresponds in the source to this rate: slope `1 + ε` needs level `m ≥ 2^{ρ/ε − 3}`, and that requirement is level 3 of the tower.
- **Why the rate is logarithmic.** The count weighs a monomial in the Witt coordinates by `exp(−β · level)`, where `x_j` has weight `p^j` and level `j p^j`; it may do so because substitutions do not raise the level (`WittVector.IsIsobaricWithPole.mul`, `Vojta/AuxiliaryPolynomial/Level.lean`). Under that law the coordinate `j` contributes the mean weight `p^j / (exp(β j p^j) − 1) ≤ 1 / (β j)`, so the weight of `x_1, …, x_m` has mean at most `(1 + log m) / β` with fluctuations of order `1 / β`. The affordable `D` is that mean and the slack `j` is of the order of the fluctuation, which is the ratio `ρ / (l + 3)` above. The logarithm is a harmonic sum; `Gibbs.lean` cites Rényi for it.
  - *The level cannot be regraded.* In characteristic `p`, `V^i[a] · V^j[b] = V^{i+j}[a^{p^j} b^{p^i}]`. So any level `lvl` kept by Witt products has `p^j · lvl(i) + p^i · lvl(j) ≤ lvl(i + j)`, hence `lvl(j) ≥ j p^{j−1} · lvl(1)`. The level `j p^j` of the source is therefore the least one with `lvl(1) ≥ p`, and every other such level gives a Gibbs mean of at most `(1 + log m) / β` as well. Machine-checked in `AbcImproved.StableLevel` in the same pull request: `IsStable.superadditive`, `IsStable.levelWeight_le`, `isStable_levelWeight`, `IsStable.gibbsMeanWeight_le`. The condition `lvl(1) ≥ p` is the case `j = 1` of "level at least the weight in `x_1, …, x_m`", which the source uses to make pole conditions cheap (`tailBound`).
  - *What stays open.* The count is a sufficient condition; for `m ≥ 3` nothing here bounds the true rank of the linear system. And a level with `lvl(1) = 0` escapes the argument: on vectors of length `m + 1`, charging `p^j` only for the coordinates `j > m / 2` is kept by sums and products (exact check for `(p, m) = (2, 4), (3, 3), (5, 2)` in `scripts/verify_stable_level.py` of the same pull request, not proved in general). Its Gibbs mean is of order `m / β` with fluctuations of order `√m / β`, which points to a polynomial rate, but the Gibbs factor then no longer pays for pole conditions in the coordinates `j ≤ m / 2`.
  - *The true rank for `m = 1` and `m = 2`.* The system has been solved exactly over `𝔽_p` for small parameters, twice and independently: `scripts/verify_auxiliary_rank.py` in the same pull request, and the team's run reported on [#4](https://github.com/ahrazzle/definiton/issues/4). Both give the same least degree `M_min(p, m, D)` with a nonzero solution. For `m = 1` the conditions at the centre `0` hold monomial by monomial, and those for `k < 0` are shared by the two centres. What is left is nearly of full rank: in 60 cases (`p ≤ 17`, `D ≤ 12`) `M_min` is the least `M` at which the allowed monomials outnumber the remaining conditions, or one less. This plain count is positive for every prime `p > D + 1` exactly when `2 (D + 1) j + 2 h (j − h − 1) ≥ D (D + 1)`, with `j = M − D` and `h = ⌊j / 2⌋`, so it needs `j / D → √6 − 2 ≈ 0.4495`. For `m = 2` the least degree equals the one for `m = 1` in every case computed (`p = 5`, `D ≤ 6`; `p = 7`, `D ≤ 4`). Three readings:
    - Small primes mislead. At a fixed prime the limit of `j / D` is `√(6 − 4 / (p − 1)) − 2`, which is `0` at `p = 3`; hence `M_min = D` there. The charts of the source need `p > r`.
    - The gap between the rank and the number of rows is redundancy among the rows. At `m = 1` the solution space exceeds the count by at most `4` in the range computed, so there is no hidden structure to exploit there. The exploratory file `explorations/lean/Explorations/S6Parent/GrowthWitness.lean` formalises the same two bands of conditions and the counts at `M = D + 1` and `M = 2 D`.
    - Exponent `2` does not need `2^9` Witt coordinates. It needs `j / D < 1/2`, and the plain count gives that with two coordinates, first at `(D, j) = (15, 7)`. Read with `m = 1`, the certificate conditions at `t = 0` hold for `(D, j, r, n) = (24, 11, 1682, 17)` and give the inner exponent `59` instead of `75`. `PlainCountFloor.plain_count_m1_global_floor_e_ge_59` proves the numerical floor under its stated hypotheses. This local proof does not construct the auxiliary polynomial. Upstream `Abc.SlopeTwo` is the case `(D, j) = (2, 1)` of the same count. The cases `n ≥ 1` need `j / D < 1/3`, which the count does not give with two coordinates.
- **Kill gate (corrected).** The tower loses a level only if `m` can be taken polynomial in `1/ε`, that is, only if a count gives `j / D ≤ C / m^α` for some `α > 0`, instead of `j / D ≈ ρ / log₂ m`. Level 2 cannot do it alone: even with `Y` polynomial in `m`, the exponent of `T` is linear in the Witt depth `m + 1`. By the item above, no count of the present kind does it: every level that is kept by Witt products and dominates the weight gives a logarithm. So the question that decides "collapse the tower" is now narrower: can pole conditions in the low Witt coordinates be bounded without the Gibbs factor, so that only the top coordinates carry a level? If not, record that the triple-exponential dependence on `1/ε` is intrinsic to level-weighted counts for the two-centre Witt method and stop tuning numerals; if so, the bound drops to `exp(2^{poly(n)})`. The arithmetic of this dichotomy, and the floor `75` at `n = 0` for all natural tuples, are formalised without Mathlib in `explorations/lean/Explorations/S6Parent/TowerObstruction.lean`. That floor is for certificates built on the Gibbs count; the item on the true rank above leaves that family.

### Direction 3: Non-number-field arithmetic and spectral instantiations

- **Operator:** `BareRankModule` + `HarderNarasimhan` parabolic capacity bound on `ℙ¹` + local pairings at places of a finite graph or function-field curve (for example, Ihara zeta functions of regular graphs, or finite-field incidence geometry over `𝔽_q`).
- **Obstruction (`O5`):** Over function fields `𝔽_q(t)`, classical derivations `d/dt` and Weil's `C × C` already exist, so `AdelicModel` adds value only when a global base lacks derivations or a smooth self-product (such as mixed-characteristic rings, non-abelian graph covers, or `p`-adic dynamical heights).
- **Kill gate:** Construct an explicit `LocalLattices` family with nontrivial `index > 0` for a non-number-field base whose `slope_inequality` beats existing elementary bounds; if the local pairing collapses to a trivial rank bound (`O5`), kill the candidate.

### Direction 4: Exact-operator cross-domain bridges (non-arithmetic)

Three exact algebraic formulas from the root object transfer cleanly outside number theory, subject to strict obstructions:

1. **Modular subspace interference index:** From `dim(A + B) + dim(A ∩ B) = dim A + dim B` (`dim W = 1`), the parameter-free rank defect `I(A, B) = dim(A ∩ B) - dim(A) dim(B)` measures linear subspace overlap in high-dimensional representations. Blocked from any probabilistic or Bayesian interpretation by `O2`. Kill gate: Spearman correlation `< 0.5` against measured joint-ablation interference across 3 models and 3 seeds.
2. **Approximate submodular allocation guard:** From `slope_inequality_row` (`deg U + deg V ≤ deg(U+V) + deg(U∩V) + b(dim V - dim U) + 1`), empirical log-loss or reconstruction error on laminar families can be checked at runtime for bounded submodularity defect `gap ≤ slack`. Because `+1` breaks exact matroid submodularity, greedy guarantees hold only up to additive slack. Kill gate: violation of `gap ≤ slack` on held-out sequences or `< 5%` gain over uniform allocation at matched compute.
3. **Forward-only variance-additive rotation algebra:** The rotation law `F(a x ⊕ b x') = a F(x) ∔ b F(x')` (`a, b ≥ 0`, `a² + b² = 1`) matches forward cosine-schedule variance addition (`‖F‖²` additive in variance, matching `Var(a X + b X') = a² Var(X) + b² Var(X')`). **Hard obstruction (`O1`):** because `∔` is non-associative and non-cancellative (formally proved in `Tripod.non_associative` and `Tripod.non_cancellative`), it cannot govern reverse/DDIM denoising steps that subtract noise (`x_0 = x_t - σ_t ε`).
