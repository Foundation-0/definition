# Where the proofs use the same model

One proof uses a model to count primes. Another uses it to compare heights. Both call `AdelicModel.nonempty`, which guarantees a model over any number field. The earlier GRH proof uses a different construction.

## What the evidence shows

The proof trace follows constants in Lean declaration types and bodies through `New`, `Lib`, `Definitions` and `Theorems`. In `lsernau/abc-lean` at `6b1a33c` it reaches `AdelicModel.nonempty` (`src/New/Model/Adelic/Main.lean:83`) from five declarations.

| Starting declarations in `Theorems` | Direct caller reached |
|---|---|
| `riemannHypothesis`, `generalizedRiemannHypothesis`, `extendedRiemannHypothesis` (`src/Theorems/Riemann.lean:21,32,39`) | `ExplicitFormula.exists_castelnuovoSeveri` (`src/New/Zeta/CastelnuovoSeveri.lean:111,122`) |
| `abc`, `abc_explicit` (`src/Theorems/Abc.lean:18,31`) | `DigitHeight.exists_heightScales` (`src/New/WittVanishing/DigitHeight/Scales.lean:62,82`) |

The other four target modules have import checks and selected source readings only. An import makes a declaration available. It cannot establish that a particular proof uses it. [The definition](DEFINITION.md) diagrams the separate height and spectral inputs and identifies the smaller local results.

## 1. Two-generation split: `grh-lean` vs `abc-lean`

Pinned upstream commits inspected:

- `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (2026-11-25, Lean `v4.35.0`, 1,601 Lean files across `grh/` and `grh-compact/`).

- `lsernau/abc-lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (2026-12-18, Lean `v4.36.0`, 2,515 Lean files, 559,279 lines).

A case-sensitive search of the tracked Lean files separates the two sets of names. This test covers the strings in the last row.

| Feature | `lsernau/grh-lean` (`72fead1`, Nov 25, 2026) | `lsernau/abc-lean` (`6b1a33c`, Dec 18, 2026) |
|---|---|---|
| Core height/lattice object | `TwistedLattice` (`grh/src/New/Reduction/Lattices/TwistedLattice.lean:109`) and `HeightLe` over `PrimePadicIso` (`Heights.lean:41`) | `AdelicModel` (`src/New/Model/Adelic/Defs.lean:52`) and `FiltrationCone` (`src/New/Lift/FiltrationCone/Defs.lean:135`) |
| Multiplicity mechanism | Chaining `m ≈ √x` iterated theta lifts `X₀ -> ... -> X_m` between definite unitary groups, Rallis seesaw, Bessel periods, formal-group derivatives, Selmer groups | Continuous `p`-adic digit spectral measure on `ℝ_+ / p^ℤ` (`ModP.SpectralMeasure`) lifted to `FiltrationCone`, plus Witt-vector `JetDuality` on the Diophantine branch |
| Archimedean input | Explicit complex Hermitian inner products, discrete series kernels, Chowla-Selberg period `Ω ∝ 2π / rd_E` | No archimedean metric specified on `W`; matrix houses (`boxDeg`) and curved tensor norm from `Seed` circuit diagonalization |
| Upstream theorems stated | RH and GRH for Dirichlet L-functions (`grh/src/Statements.lean:3,10`) | RH, GRH (Dirichlet), ERH (Dedekind), Artin holomorphy + Artin RH, Dedekind, Brauer, `abc` (`ℚ` and number fields), Szpiro, Roth, Subspace, Vojta, Mordell, Bombieri-Lang, Faltings, Zilber-Pink, Erdős-Szemerédi, Skolem |
| Cross-repo overlap of core proof symbols | Zero occurrences of `RankModule`, `GaussianModel`, `AdelicModel`, `FiltrationCone`, `HasNonTreeFunctional`, `PlaneNet` | Zero occurrences of `TwistedLattice`, `PrimePadicIso`, `compositeLift`, `seesaw_identity` |

This matches the chronology recorded in [alpoge.md](alpoge.md) and issue #1. `grh-lean` is the pre-definition architecture using iterated theta lifts; `abc-lean` replaces it with `AdelicModel` and `FiltrationCone`.

## 2. Exact import-closure isolation inside `abc-lean`

The scan removes comments and follows local imports under `src/` at `lsernau/abc-lean` commit `6b1a33c`. Counts include the starting module and exclude external packages. The three membership columns test `New.Model.Adelic.Main`, `New.Zeta.CastelnuovoSeveri` and `New.WittVanishing.DigitHeight.Scales` respectively.

| Target module | Total local modules | Imports adelic main | Imports zeta caller | Imports Witt caller | Shared across all six |
|---|---|---|---|---|---|
| `Theorems.Riemann` (RH + GRH + ERH) | 542 | Yes | Yes | No | 490 |
| `Theorems.Artin` (Artin + Dedekind + Brauer) | 563 | Yes | Yes | No | 490 |
| `Theorems.Abc` (`abc` over `ℚ`) | 597 | Yes | No | Yes | 490 |
| `Theorems.AbcNumberField` (`abc` over number fields) | 644 | Yes | No | Yes | 490 |
| `Theorems.Vojta` (Vojta's conjecture) | 757 | Yes | No | Yes | 490 |
| `Theorems.ZilberPink` (effective Zilber-Pink + André-Oort) | 1,757 | Yes | Yes | Yes | 490 |

`Theorems.ZilberPink` imports both callers and `New.Period.SplitPrimes.FrobeniusDensity`. The latter invokes `riemannHypothesis` at `src/New/Period/SplitPrimes/FrobeniusDensity.lean:134`. A complete trace for `Theorems.zilber_pink_effective` remains open.

`New.Lift.Height.Lipschitz` imports the filtration cone and reduction transitively. Its closure excludes `New.ModP.SpectralMeasure.Main` and every `FullNorm` module. The spectral theorem is applied to a fibre in `src/New/Lift/DigitPoint/DigitFiltration.lean:128-129`. Both strands reach `FullNorm.Criterion`. The zeta caller imports six `FullNorm` modules and the Witt caller three.

The 490-module intersection splits by folder:

| Folder | Modules in intersection | Role |
|---|---|---|
| `New.Foundations` | 31 | `RankModule`, `PlaceModule`, `IntegralStructure`, `FiltrationPairing`, `HarderNarasimhan` |
| `New.Seed` | 33 | Planar tensor networks, Strassen duality, circuit diagonalization (`hasNonTreeFunctional`) |
| `New.Model` | 59 | `Geodesic`, `GaussianModel`, `AdelicModel`, `slope_inequality`, `capacity_bound` |
| `New.ModP` | 47 | Parabolic HN filtration mod `p`, Frobenius rounding, `SpectralMeasure` |
| `New.Lift` | 33 | `FiltrationCone`, full-norm lifting, `lipschitzHeight`, product formula |
| `Lib` | 277 | General math utilities (`CatZero`, `ValuedLattice`, `NumberField`, `Circuit.Shellsort`, etc.) |
| `Definitions` | 10 | Transitive imports through `Lib` |
| `New.Zeta` | 0 | Outside the common closure |
| `New.WittVanishing` / `New.Vojta` | 0 | Outside the common closure |

### How the ten shared `src/Definitions/` files enter the graph

The ten `Definitions.*` files (`Curve.Basic`, `NumberField.CMNumbers`, `NumberField.Place`, `NumberField.Radical`, `Shimura.LieLattice`, `Size.Polynomial`, `Size.Tower`, `Variety.DisjointCompositum`, `Variety.GeneralType`, `Variety.RationalFunction`) enter the intersection through `Lib.*`. Among the shared modules outside `Definitions`, only `Lib` modules import any of these ten directly.

Sharing a name or file is a weak test for the model. For example, `absLogHeight₁` measures a number, `logRadical` (`src/Definitions/NumberField/Radical.lean:36`) records a prime sum and `Definitions.Size` tracks bounds. The `Statements` files give theorem signatures. The older `TwistedLattice` and `HeightLe` names occur in the earlier project.

Searching for the literal `AdelicModel.nonempty` outside comments gives its declaration and two explicit uses.

- `src/New/Zeta/CastelnuovoSeveri.lean:122`: `obtain ⟨X⟩ := (AdelicModel.nonempty L).map FiltrationCone.mk`

- `src/New/WittVanishing/DigitHeight/Scales.lean:82`: `have ⟨A⟩ := AdelicModel.nonempty F`

## 3. Instantiation Map A: RH, GRH, ERH, and Artin RH

The character and representation arguments occur downstream of the model. Paths in both tables start at `src/` in `lsernau/abc-lean` at `6b1a33c`.

| Stage | Declaration and source (`lsernau/abc-lean@6b1a33c`) | How it consumes the root object |
|---|---|---|
| 1. Instantiate root | `ExplicitFormula.exists_castelnuovoSeveri` (`New/Zeta/CastelnuovoSeveri.lean:111,122`) | Calls `AdelicModel.nonempty L` once for a Galois field `L ∋ √-1` with group `G = Gal(L/ℚ)`, obtaining `X : FiltrationCone L` |
| 2. Digit coincidence as intersection | `CastelnuovoSeveri.lean:25-50` | Takes a random vector `V = U + Q^r W` over `O_L`. Places trapezoid windows `h_i φ(μ / s_i)` at sheets `τ ∈ G` to form digit points `y_i ∈ X`. Over `L`, digits at `(τ, p μ)` and `(Frob_𝔭 τ, μ)` are orthogonal. At `𝔭` the first acts as an extra digit at the place of the second, giving a local pairing gain |
| 3. Two-sided height comparison | `CastelnuovoSeveri.lean:111-173` | Combining the upper and lower estimates gives `primeSide ≤ T.degreeProduct h + C * T.errorTerm h` for positive window heights. The error term remains in the conclusion. |
| 4. ERH (all Dedekind zeta) | `NumberField.riemannHypothesis` (`New/Zeta/RiemannHypothesis/Main.lean:35`) | Embeds any number field `K` into Galois `L ∋ √-1`. `exists_hasLadderBound` gives a one-sided prime error bound `e_σ(u) ≤ C u`; Bombieri's trick, Landau's lemma, and the functional equation force all nontrivial zeros of `dedekindXi K` onto `Re s = 1/2` |
| 5. Classical RH and full GRH | `Theorems.riemannHypothesis` (`Theorems/Riemann.lean:21`), `generalizedRiemannHypothesis` (`:32`), `extendedRiemannHypothesis` (`:39`) | Factors `∏_χ L(s, χ) = ζ_K(s) E(s)` inside the cyclotomic field `K = ℚ(ζ_N)` (`Theorems/Bridge/CyclotomicZeta.lean:96,134`). Every Dirichlet L-function zero in `0 < Re s < 1` is a zero of `entireZeta K`, hence has `Re s = 1/2` |
| 6. Artin holomorphy + Artin RH + Dedekind + Brauer | `NumberField.order_nonneg_of_isPosDefFun_of_re_eq_half` (`New/Zeta/Artin/Positivity.lean:296`), `Theorems.artin_holomorphy_riemannHypothesis` (`Theorems/Artin.lean:49`) | Twists the already-proved `HasLadderBound` externally by any positive-definite class function `W : G → ℂ` and imaginary phase `e^{(1/2 - ρ) u}` (`HasLadderBound.exists_add_re_mul`, `Positivity.lean:109`), excluding poles on `Re s = 1/2` while ERH excludes poles off the line |

## 4. Instantiation Map B: `abc` and the Diophantine hierarchy

| Stage | Declaration and source (`lsernau/abc-lean@6b1a33c`) | How it consumes the root object |
|---|---|---|
| 1. Instantiate root | `DigitHeight.exists_heightScales` (`New/WittVanishing/DigitHeight/Scales.lean:43,62,82,91,96`) | For `n > 0` and the stated bounds on `z,J`, the call supplies a model over `F`. The result `S : HeightScales F n` extends `FiltrationCone F` and satisfies `z ≤ S.L` and `S.J = J`, with `W = L^(32n)` and `U = W^16` |
| 2. Witt-vector Teichmüller action | `exists_isTeichmullerAction` (`New/ModP/SpectralMeasure/Orbit/Scalars.lean:159`) and `exists_jetDuality` (`New/WittVanishing/JetDuality/Main.lean:115`) | Under the profile hypotheses in `Scalars`, Witt vectors act with Teichmüller scalings `[t]`. Jet duality relates digit filtrations to polynomials in Witt coordinates |
| 3. Liouville inequality on filtrations | `Atlas.exists_vanishingChain` (`New/WittVanishing/Main.lean:166`) | Combines strong-approximation gluing, Harder-Narasimhan pencil interpolation from integers to fractions `N / t₀^i`, and submodularity of `lipschitzHeight` (`lipschitzHeight_inf_add_sup_le`, `New/Lift/Height/Lipschitz.lean:555`) to produce a chain at arbitrarily large primes `p` under the range, width, size and multiplier assumptions |
| 4. Auxiliary Witt differential | `Abc.SlopeOne.exists_imitatesDifferential` (`New/Vojta/Abc/SlopeOne.lean:49-65`) | For primes `p > r` uses Witt coordinates `x_0, ..., x_m` (`m = 2^l`) to build a nonzero polynomial `P` imitating `dx^r x^j` (`r = 512(l+3)`, `j = 2900`) in every chart `x = c + U^k w` |
| 5. `abc` over number fields and `ℚ` | `Abc.abc_inequality_slope_one` (`New/Vojta/Abc/SlopeOne.lean:116-119,174`), `Theorems.abc_numberField` (`Theorems/AbcNumberField.lean:29,60`), `Theorems/Abc.lean:18,31` | For large height with the stated discriminant bound and `HasSmallInterpolants`, `r (h - logRadical x) < 3000 h`. The number-field statement has field terms. Over `ℚ` the explicit integer theorem gives `c ≤ exp(2^{2^{12n+89}}) rad(abc)^{1 + 1/(n+1)}` for coprime positive `a,b` with `a+b=c`. |
| 6. Vojta and effective Zilber-Pink | `Theorems.vojta` (`Theorems/Vojta.lean:32`), `Theorems.zilber_pink_effective` (`Theorems/ZilberPink.lean:86`) | Both modules import the Witt caller. Of these two, only the second imports the zeta caller. |

## 5. Reconciliation with `alpoge.md` and `explorations/docs/bridge.md`

Testing the exploratory hypotheses in [explorations/docs/bridge.md](explorations/docs/bridge.md) against the upstream Lean 4 source sharpens four points:

1. **"Differentiation over `ℤ`":** In `grh-lean`, multiplicity came from `√x` iterated theta lifts. In `abc-lean`, there is no single algebraic derivative over `ℤ`; instead, `AdelicModel` supplies a continuous `p`-adic digit parameter `μ ∈ ℝ_+ / p^ℤ` driving Frobenius digit coincidence in `CastelnuovoSeveri` and Witt-vector `JetDuality` in `WittVanishing`.

2. **"Candidate notion of absolute shtuki":** The literal `shtuka` is absent from the Lean files surveyed. One possible analogy (**speculation**) is the parabolic vector bundle on `ℙ¹` over `AdelicModel` (`New/Foundations/Sections/HarderNarasimhan.lean:58`), coupled with Frobenius rounding `f ↦ ⌈f⌉` on `ℝ_+ / p^ℤ` and isometric prime-reduction maps.

3. **Complexity theory and number theory.** Planar tensor networks enter the existence argument at `New/Seed/Main.lean:116`. The next step turns the four-point inequality into curvature `ν(t, 1) = 1 + t² + o(t²)` (`New/Model/Geodesic/Main.lean:133`). Neither call site asks for a circuit bound on a rational point.

4. **Changing units.** [PiBase](lean/Definition/PiBase.lean) proves invariance of a presentation inequality when all its terms are rescaled by the same positive rational factor. It does not define real logarithms or prove a change to base `π` for the full model. The `π` in a place lattice denotes a uniformizer.
