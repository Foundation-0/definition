# Root Isolation and Instantiation Maps (GRH, RH, Artin, and `abc`)

This document compares `lsernau/grh-lean` and `lsernau/abc-lean` at the definition layer, documents which upstream modules belong to the shared root versus each theorem branch, traces how both GRH/Artin and `abc` instantiate `AdelicModel`, and reconciles the upstream source with [alpoge.md](alpoge.md) and the archived exploratory notes in [explorations/docs/bridge.md](explorations/docs/bridge.md).

**Verification boundary:** every module count, symbol name, and `path:line` citation below was verified against `lsernau/grh-lean@72fead1` and `lsernau/abc-lean@6b1a33c`. None of the upstream arithmetic theorems (RH, GRH, ERH, Artin, `abc`, Vojta, Zilber-Pink) are re-proved locally here; local verification covers only the bare core in [DEFINITION.md](DEFINITION.md) Section 5.

## 1. Two-generation split: `grh-lean` vs `abc-lean`

Pinned upstream commits inspected:

- `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (2026-11-25, Lean `v4.35.0`, 1,601 Lean files across `grh/` and `grh-compact/`).

- `lsernau/abc-lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (2026-12-18, Lean `v4.36.0`, 2,515 Lean files, 559,279 lines).

Direct cross-repository search establishes complete architectural disjointness between the proof engine of `grh-lean` and the proof engine of `abc-lean`:

| Feature | `lsernau/grh-lean` (`72fead1`, Nov 25, 2026) | `lsernau/abc-lean` (`6b1a33c`, Dec 18, 2026) |
|---|---|---|
| Core height/lattice object | `TwistedLattice` (`grh/src/New/Reduction/Lattices/TwistedLattice.lean:109`) and `HeightLe` over `PrimePadicIso` (`Heights.lean:41`) | `AdelicModel` (`src/New/Model/Adelic/Defs.lean:52`) and `FiltrationCone` (`src/New/Lift/FiltrationCone/Defs.lean:135`) |
| Multiplicity mechanism | Chaining `m ≈ √x` iterated theta lifts `X₀ -> ... -> X_m` between definite unitary groups, Rallis seesaw, Bessel periods, formal-group derivatives, Selmer groups | Continuous `p`-adic digit spectral measure on `ℝ_+ / p^ℤ` (`ModP.SpectralMeasure`) lifted to `FiltrationCone`, plus Witt-vector `JetDuality` on the Diophantine branch |
| Archimedean input | Explicit complex Hermitian inner products, discrete series kernels, Chowla-Selberg period `Ω ∝ 2π / rd_E` | Zero archimedean metric on `W`; matrix houses (`boxDeg`) and curved tensor norm from `Seed` circuit diagonalization |
| Upstream theorems stated | RH and GRH for Dirichlet L-functions (`grh/src/Statements.lean:3,10`) | RH, GRH (Dirichlet), ERH (Dedekind), Artin holomorphy + Artin RH, Dedekind, Brauer, `abc` (`ℚ` and number fields), Szpiro, Roth, Subspace, Vojta, Mordell, Bombieri-Lang, Faltings, Zilber-Pink, Erdős-Szemerédi, Skolem |
| Cross-repo overlap of core proof symbols | Zero occurrences of `RankModule`, `GaussianModel`, `AdelicModel`, `FiltrationCone`, `HasNonTreeFunctional`, `PlaneNet` | Zero occurrences of `TwistedLattice`, `PrimePadicIso`, `compositeLift`, `seesaw_identity` |

This matches the chronology recorded in [alpoge.md](alpoge.md) and issue #1. `grh-lean` is the pre-definition architecture using iterated theta lifts; `abc-lean` replaces it with `AdelicModel` and `FiltrationCone`.

## 2. Exact import-closure isolation inside `abc-lean`

Parsing every `import` across all 2,515 files in `lsernau/abc-lean` (`6b1a33c`) and intersecting the transitive module closures of all six flagship targets named in issue #1 gives:

| Target module | Total local modules | Uses `AdelicModel` | Uses `CastelnuovoSeveri` | Uses `WittVanishing` | Shared across all six |
|---|---|---|---|---|---|
| `Theorems.Riemann` (RH + GRH + ERH) | 542 | Yes | Yes | No | 490 |
| `Theorems.Artin` (Artin + Dedekind + Brauer) | 563 | Yes | Yes | No | 490 |
| `Theorems.Abc` (`abc` over `ℚ`) | 597 | Yes | No | Yes | 490 |
| `Theorems.AbcNumberField` (`abc` over number fields) | 644 | Yes | No | Yes | 490 |
| `Theorems.Vojta` (Vojta's conjecture) | 757 | Yes | No | Yes | 490 |
| `Theorems.ZilberPink` (effective Zilber-Pink + André-Oort) | 1,757 | Yes | Yes | Yes | 490 |

All six targets intersect in the same 490 modules. `Theorems.ZilberPink` consumes both downstream branches: `WittVanishing` supplies the Vojta, general-type, and Shimura height bounds, while `CastelnuovoSeveri` and ERH supply effective Frobenius split-prime density (`New.Period.SplitPrimes.FrobeniusDensity`).

The 490-module intersection splits by folder:

| Folder | Modules in intersection | Role |
|---|---|---|
| `New.Foundations` | 31 | `RankModule`, `PlaceModule`, `IntegralStructure`, `FiltrationPairing`, `HarderNarasimhan` |
| `New.Seed` | 33 | Planar tensor networks, Strassen duality, circuit diagonalization (`hasNonTreeFunctional`) |
| `New.Model` | 59 | `Geodesic`, `GaussianModel`, `AdelicModel`, `slope_inequality`, `capacity_bound` |
| `New.ModP` | 47 | Parabolic HN filtration mod `p`, Frobenius rounding, `SpectralMeasure` |
| `New.Lift` | 33 | `FiltrationCone`, full-norm lifting, `lipschitzHeight`, product formula |
| `Lib` | 277 | General math utilities (`CatZero`, `ValuedLattice`, `NumberField`, `Circuit.Shellsort`, etc.) |
| `Definitions` | 10 | Incidental transitive imports through `Lib` (audit below) |
| `New.Zeta` | 0 | Exclusive to RH / GRH / ERH / Artin branch |
| `New.WittVanishing` / `New.Vojta` | 0 | Exclusive to `abc` / Vojta / Diophantine branch |

### Audit of the 10 shared `src/Definitions/` files and rejected candidates

All 10 `Definitions.*` files inside the 490-module intersection (`Curve.Basic`, `NumberField.CMNumbers`, `NumberField.Place`, `NumberField.Radical`, `Shimura.LieLattice`, `Size.Polynomial`, `Size.Tower`, `Variety.DisjointCompositum`, `Variety.GeneralType`, `Variety.RationalFunction`) have zero direct importers in `New.Foundations` through `New.Zeta`; they enter only via `Lib.*`.

This rules out five false candidates for the root object:

1. `absLogHeight₁`: standard Mathlib absolute logarithmic height, not new to this architecture.

2. `logRadical` (`Definitions/NumberField/Radical.lean`): consumed semantically only by `New.Vojta.Abc.*`; `New.Zeta.*` never calls it.

3. `Definitions.Size.*`: effectivity bookkeeping for polynomial degree and coefficient-sum bounds, not the proof engine.

4. `Statements.*`: standalone Mathlib-typed theorem signatures sharing no common internal structure.

5. `TwistedLattice` / `HeightLe`: belongs exclusively to the superseded pre-definition proof in `grh-lean`.

By contrast, `AdelicModel.nonempty` (`src/New/Model/Adelic/Main.lean:83`) has two call sites in the entire repository:

- `src/New/Zeta/CastelnuovoSeveri.lean:122`: `obtain ⟨X⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk`

- `src/New/WittVanishing/DigitHeight/Scales.lean:82`: `have ⟨A⟩ := AdelicModel.nonempty F`

## 3. Instantiation Map A: RH, GRH, ERH, and Artin RH

Full GRH (Dirichlet L-functions), ERH (Dedekind zeta functions), and Artin RH require no character or representation extension inside `AdelicModel`:

| Stage | Declaration and source (`lsernau/abc-lean@6b1a33c`) | How it consumes the root object |
|---|---|---|
| 1. Instantiate root | `exists_castelnuovoSeveri` (`New/Zeta/CastelnuovoSeveri.lean:111,122`) | Calls `AdelicModel.nonempty L` once for a Galois field `L ∋ √-1` with group `G = Gal(L/ℚ)`, obtaining `X : FiltrationCone L` |
| 2. Digit coincidence as intersection | `CastelnuovoSeveri.lean:24-54` | Takes a random vector `V = U + Q^r W` over `O_L`. Places trapezoid windows `h_i φ(μ / s_i)` at sheets `τ ∈ G` to form digit points `y_i ∈ X`. Over `L`, digits at `(τ, p μ)` and `(Frob_𝔭 τ, μ)` are orthogonal; modulo `𝔭`, they coincide and generate local pairing gains `β_𝔭` |
| 3. Two-sided height comparison | `CastelnuovoSeveri.lean:111-173` | Upper bound `∑ H(y_i) ≤ z ∫ f dμ` meets lower bound `B / d + r log Q ∫ f dμ ≤ ∑ H(y_i)` (from `lipschitzHeight_nonneg` and `lipschitzHeight_coneAdd_sub_le`). Cancelling `r` proves the prime Castelnuovo-Severi inequality |
| 4. ERH (all Dedekind zeta) | `NumberField.riemannHypothesis` (`New/Zeta/RiemannHypothesis/Main.lean:35`) | Embeds any number field `K` into Galois `L ∋ √-1`. `exists_hasLadderBound` gives a one-sided prime error bound `e_σ(u) ≤ C u`; Bombieri's trick, Landau's lemma, and the functional equation force all nontrivial zeros of `dedekindXi K` onto `Re s = 1/2` |
| 5. Classical RH and full GRH | `Theorems.riemannHypothesis` (`Theorems/Riemann.lean:21`), `generalizedRiemannHypothesis` (`:32`), `extendedRiemannHypothesis` (`:39`) | Factors `∏_χ L(s, χ) = ζ_K(s) E(s)` inside the cyclotomic field `K = ℚ(ζ_N)` (`Theorems/Bridge/CyclotomicZeta.lean`). Every Dirichlet L-function zero in `0 < Re s < 1` is a zero of `entireZeta K`, hence has `Re s = 1/2` |
| 6. Artin holomorphy + Artin RH + Dedekind + Brauer | `NumberField.order_nonneg_of_isPosDefFun_of_re_eq_half` (`New/Zeta/Artin/Positivity.lean:296`), `Theorems.artin_holomorphy_riemannHypothesis` (`Theorems/Artin.lean:49`) | Twists the already-proved `HasLadderBound` externally by any positive-definite class function `W : G → ℂ` and imaginary phase `e^{(1/2 - ρ) u}` (`HasLadderBound.exists_add_re_mul`, `Positivity.lean:110`), excluding poles on `Re s = 1/2` while ERH excludes poles off the line |

## 4. Instantiation Map B: `abc` and the Diophantine hierarchy

| Stage | Declaration and source (`lsernau/abc-lean@6b1a33c`) | How it consumes the root object |
|---|---|---|
| 1. Instantiate root | `DigitHeight.exists_heightScales` (`New/WittVanishing/DigitHeight/Scales.lean:62,82`) | Calls `AdelicModel.nonempty F` once for a number field `F`, packaging `A : FiltrationCone F` with height scales `n ≪ L ≪ W ≪ U ≪ J` |
| 2. Witt-vector Teichmüller action | `exists_isTeichmullerAction` (`New/ModP/SpectralMeasure/Main.lean:51`) and `exists_jetDuality` (`New/WittVanishing/JetDuality/Main.lean`) | Over `𝔽̄_p`, digit filtrations `ζ(X + z V)` on the special fibre `AdelicModel.fibre` admit an action of `W(𝔽̄_p)` with Teichmüller homotheties `[t]`, dualizing polynomials in Witt coordinates `x_0, ..., x_m` as `∂^i δ_z / i!` do |
| 3. Liouville inequality on filtrations | `Atlas.exists_vanishingChain` (`New/WittVanishing/Main.lean:166`) | Combines strong-approximation gluing, Harder-Narasimhan pencil interpolation from integers to fractions `N / t₀^i`, and submodularity of `lipschitzHeight` (`lipschitzHeight_inf_add_sup_le`, `Lift/Height/Lipschitz.lean:566`) to produce a Witt vanishing chain at arbitrarily large primes `p` |
| 4. Auxiliary Witt differential | `Abc.SlopeOne.exists_imitatesDifferential` (`New/Vojta/Abc/SlopeOne.lean:65`) | Uses Witt coordinates `x_0, ..., x_m` (`m = 2^l`) to build a nonzero polynomial `P` imitating `dx^r x^j` (`r = 512(l+3)`, `j = 2900`) in every chart `x = c + U^k w` |
| 5. `abc` over number fields and `ℚ` | `Abc.abc_inequality_slope_one` (`New/Vojta/Abc/SlopeOne.lean:174`), `Theorems.abc_numberField` (`Theorems/AbcNumberField.lean:29`), `Theorems.abc` (`Theorems/Abc.lean:18`) | Absence of a vanishing chain clearing `1` forces `(r - 2900) h < r (logRadical x + 96 h / r)`, giving uniform `abc` over all number fields and `c ≤ exp(2^{2^{12n+89}}) rad(abc)^{1 + 1/(n+1)}` over `ℚ` |
| 6. Vojta and effective Zilber-Pink | `Theorems.vojta` (`Theorems/Vojta.lean:32`), `Theorems.zilber_pink_effective` (`Theorems/ZilberPink.lean:86`) | Steps 9 to 16 build short tangent vectors, arithmetic derivations, log-Jacobian and theta bounds, and Shimura Galois orbits from `WittVanishing`; effective Zilber-Pink rejoins Branch A via `NumberField.riemannHypothesis` in `New.Period.SplitPrimes.FrobeniusDensity` |

## 5. Reconciliation with `alpoge.md` and `explorations/docs/bridge.md`

Testing the exploratory hypotheses in [explorations/docs/bridge.md](explorations/docs/bridge.md) against the upstream Lean 4 source sharpens four points:

1. **"Differentiation over `ℤ`":** In `grh-lean`, multiplicity came from `√x` iterated theta lifts. In `abc-lean`, there is no single algebraic derivative over `ℤ`; instead, `AdelicModel` supplies a continuous `p`-adic digit parameter `μ ∈ ℝ_+ / p^ℤ` driving Frobenius digit coincidence in `CastelnuovoSeveri` and Witt-vector `JetDuality` in `WittVanishing`.

2. **"Candidate notion of absolute shtuki":** The word `shtuka` does not occur in `abc-lean` or `grh-lean`. The actual geometric structure playing that conceptual role is the parabolic vector bundle on `ℙ¹` over `AdelicModel` (`Foundations/Sections/HarderNarasimhan.lean`), coupled with Frobenius rounding `f ↦ ⌈f⌉` on `ℝ_+ / p^ℤ` and isometric prime-reduction maps.

3. **"Complexity theory with number theory":** Complexity does not enter as a circuit-complexity norm attached to rational points or divisors. It enters strictly at Step 1 (`New.Seed.Main`), where Cantor diagonalization on planar tensor networks produces a non-tree 4-point tensor metric; once Step 2 magnifies it to `ν(t, 1) = 1 + t² + o(t²)`, complexity exits the proof.

4. **Log-base `π` gauge invariance:** Changing all logarithms from `e` to `π` rescales `‖F(e_{2,0})‖² = log 2`, prime weights `w_𝔭`, and `boxDeg` by `1 / ln π`, leaving every slope inequality invariant (proved locally in [`lean/Definition/PiBase.lean`](lean/Definition/PiBase.lean)).

   Discrete log stepping occurs along `ℝ_+ / p^ℤ` (step `ln p`) and integer-jump discretization (`+1` slack erased by `k! → ∞`). Factors of `π` are absent from `AdelicModel` and re-enter only outside it via `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`.
