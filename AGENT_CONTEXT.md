# Research and agent context

A matrix can have the same size and determinant as another matrix and still lose more information at one prime. In [ResidualExamples](explorations/lean/Explorations/ResidualExamples.lean), `p5_gram_index_null` compares `5I` with the matrix whose rows are `(3,−4)` and `(4,3)`. Both have Gram matrix `25I` and determinant 25. Their kernels modulo five have 25 and 5 elements.

Any construction that predicts the loss at depth one from those two summaries alone has to give the same answer for both. [CoreBridge](explorations/lean/Explorations/CoreBridge.lean) models both operators in Smith normal form `(1,1)` and `(0,2)` inside a rank-2 `5`-adic `BarePlaceModule` and `BareIntegralStructure`.

At depth one the local indices are `2` and `1`; at depth two both equal `2 = v_5(det)`. Modeling general non-diagonal `2 × 2` integer actions over `ℤ₅²` stays open here.

[The definition](DEFINITION.md) gives the upstream assumptions. [Root isolation](ROOT_ISOLATION.md) separates five proof traces from import evidence. All upstream paths below refer to `lsernau/abc-lean` at `6b1a33c` under `src/New/` unless marked otherwise.

## What connects the four layers

The local files use `Init` and rational values. `PlaceLattices` imports `Premodule`. `AdelicSlope` imports `PlaceLattices`. `CatZero` stands alone. In particular, the variable `X` in the envelope proofs need not be a cone. Upstream the filtrations all come from the same rank module. Establishing that link is part of constructing the model.

### 1. How much reaches the target?

[Premodule](lean/Definition/Premodule.lean) uses `mapSup A t B` for `tA + B` and `infComap A t B` for `A ∩ t⁻¹B`. Their values add to `val A + val B`. Taking `B = ⊥` gives `rank_nullity`. Changing both inputs gives `dist_mapSup_add_dist_infComap_le`. [ResidualEqualizer](lean/Definition/ResidualEqualizer.lean) derives monotonicity and closure under composition from fewer laws.

**Gap.** A `MatrixAction` need not come from matrices over a ring. Upstream needs every finite arity, submodules of matrices as morphisms, normalization, and metric completeness (`Foundations/RankModule/Premodule.lean:88,128` and `Defs.lean:107`). The diamond and rational chain in [Witnesses](lean/Definition/Witnesses.lean) test distinct consequences of those laws in one arity.

### 2. What can we add?

[CatZero](lean/Definition/CatZero.lean) derives `normSq_coneAdd_eq` and Cauchy-Schwarz for an abstract sum. On the tripod, adding branch 0 to either of the other unit rays gives the apex. Cancelling it would identify the two rays. This is O1 in [the obstruction list](PEELING_AND_FRONTIERS.md), the issue raised by the bit permutation in `Model/Gaussian/Model/Basic.lean:53-65`.

**Gap.** Build real filtrations of layer 1 with a finite second moment. Supply the symmetry action and the profile map `F`. Prove equivariance, positive homogeneity, coefficient additivity and the squared norm `log 2` (`Basic.lean:66-87` in that same directory). The tripod supplies no such map. Orthogonality does not determine a probability law or the required tail estimate.

### 3. What changes with depth?

In [PlaceLattices](lean/Definition/PlaceLattices.lean) let `O = basePow ι`, `B_n = πⁿO` and `X_n = lat S n`. Here `π` shifts the lattice. `BarePlaceModule.IsRay` requires, for all natural `k,n,l`,

`(O ∩ π^(−k) X_(k+n+l)) + B_n = X_n`.

Taking `k = 0` recovers `lat_sup_ball` and `lat_antitone`. The full law also relates the middle digits to the beginning of the ray. Compare `Foundations/Place/Basic.lean:209` and `Ray.lean:43,62`. A place module has no prescribed bottom of value zero because a positive twist of the base has negative value.

Write `I_n(t,S) = val(lat(tS,n)) − val(t lat(S,n) + B_n)`. Integrality and `isLax` give nonnegativity, and `I_n ≤ n dim(tS)` needs no integrality.

Using the `k > 0` shift law (`basePow_inf_twist_lat`, `twist_infComap`, `val_infComap_sup_ball`), [PlaceLattices](lean/Definition/PlaceLattices.lean) derives both upstream `truncatedIndex_add_sub` (`Foundations/Place/IntegralStructure.lean:154`) and its target-side modular duals (`truncatedIndex_sub_eq_inf_diff`, `truncatedIndex_sub_eq_exact`).

For integral `t,u` and `n ≤ m`, `truncatedIndex_mono`, `truncatedIndex_sub_le`, `truncatedIndex_map_le` and `truncatedIndex_comp_le` give

`0 ≤ I_m(t,S) − I_n(t,S) ≤ (m − n) dim(tS)`, and
`I_n(u,tS) ≤ I_n(ut,S) ≤ I_n(u,tS) + I_n(t,S)`.

Strictness pins both endpoints: `I_m − I_n = (m − n) dim(tS)` iff `(t lat(S,m) + B_m) ∩ B_n = B_m` (`truncatedIndex_sub_eq_max_iff`), and `I_m = I_n` iff `(t lat(S,m) + B_m) ∩ B_n = lat(tS,m) ∩ B_n` (`truncatedIndex_eq_iff_saturation`).

On the dyadic witness, `witness_truncatedIndex_sub_before_saturation` and `witness_truncatedIndex_sub_after_saturation` verify exact growth before `t.exp` and zero gain afterwards.

**Gap.** Upstream uses scalar extension from the integers of a number field to two rings, a complete place module at each prime, annihilation by ideal powers and an equivariant action (`Model/Adelic/Lattices/Defs.lean:38-48,64`). The step inclusions at depth one must hold for the same `F` as in layer 2. These give addition on the special fibre (`Model/Adelic/Reduction.lean:63-74`).

### 4. What pays for the loss?

[AdelicSlope](lean/Definition/AdelicSlope.lean) assumes an additive height and a kernel bound. `singlePlace_bot_deg_eq_zero` and `finitePlaces_bot_deg_eq_zero` match a presentation to its source, kernel, image dimension and weighted index over one place or any `List (WeightedPlace R)`. When the image is zero, rank-nullity forces the kernel to equal the source, and the local index vanishes term by term.

For any finite list of weighted places sharing `R`, `totalTruncatedIndex` lifts nonnegativity, monotonicity, depth-increment bounds (`totalTruncatedIndex_sub_le`), composition subadditivity (`totalTruncatedIndex_comp_le`), and uniform height budgets (`totalTruncatedIndex_le_of_height_bound`).

In [Witnesses](lean/Definition/Witnesses.lean), `twoPlaces` combines a `2`-adic place (weight `1`) and a `3`-adic place (weight `2`) over `pairRankModule`. For `t = 18 = 2¹ · 3²`, place `2` saturates at depth `1` while place `3` grows to depth `2` (`3 → 5 → 5`).

For presentations `P,Q,Z,V` matching the sources, kernels, denominators and dimension sum in `presentation_gap` and `finitePlaces_presentation_gap`, set `J(P) = pP + index(P)`. The corrected output degree minus the input degree equals `J(Z) + J(V) − J(P) − J(Q)`.

When that local difference is negative, `finitePlaces_slope_fails_of_neg_local_gap` strictly refutes the slope inequality. This is witnessed on `twoPlaces` by `twoPlaces_presentation_positive_and_negative_test` and on `AdelicAlignment` by `CoreBridge.adelicAlignment_negative_gap_in_core`.

For `IsEnvelope`, `listEnvelope` constructs the exact rational minimum for any nonempty finite witness list (`listEnvelope_isEnvelope`, `listEnvelope_lip`). On `M₃`, [Witnesses](lean/Definition/Witnesses.lean) pairs `listEnvelope`, Layer 1 contraction (`BarePremodule.dist_inf_and_sup_le`), and a non-modular `1`-Lipschitz shift `envelopeT` (`submodularGap T l0 l1 = 1/2`).

That diamond witness proves `M3.envelope_submodularity` (tight equality `5/2 = 5/2` on `(l0, l1)`, strict separation `H l2 = 3/2 < 7/2 = H'' l2`) and `M3.envelope_product` with zero unproved hypotheses.

**Gap to the definition.** The eight fields in `Model/Adelic/Defs.lean:52-93` require density from filtration steps, thin tails, global lattices, the depth-one interval law, an additive height, the finite weighted kernel bound at every depth and local-permutation invariance.

Here the carriers of `M₃`, `Tripod`, `twoPlaces` and `toyAdelicHeight` stay separate, and the index in `BareAdelicHeight` is supplied data.

**Further work after constructing a model.** Passing to depth suprema and the weighted prime sum, constructing Rees pairings and taking box suprema are separate theorems. See `Foundations/Place/Pairing.lean:123,306,332` and `Model/Adelic/Degree/SlopeInequality.lean:81,106,174,317,428`. Neither those results nor a lifted height are extra fields in `AdelicModel`.

## Next proofs to try

These open tests target the remaining gaps between the checked local pieces and a unified model.

1. **Non-diagonal rank-2 lattices and Rees pairings.** Upgrade `CoreBridge.p5Rank2PlaceModule` from diagonal Smith exponents to general `2 × 2` integer matrices acting on `ℤ₅²` sublattices (Hermite normal form). Test when actual Rees pairings make the local sum in `finitePlaces_presentation_gap` nonnegative on non-commuting matrices.

2. **One carrier across Layers 1, 2 and 3.** Build a single `BareRankModule` carrying both a non-cancellative cone map `F` (testing O1) and a `BarePlaceModule` lattice family satisfying the depth-1 modulo-`π` step sandwich `V(ξ,a) ∩ V(η,b) ≤ V(ξ+η,a+b) ≤ V(ξ,a) + V(η,b)`.

3. **Real infima and linear-map soundness.** Over `Rat`, `listEnvelope` requires a finite witness list; upstream takes real infima over definable subspaces (`Lift/Height/Lipschitz.lean:101,479,509,555`). Separately, prove the finite matrix list checks in `GuidedFlow` and `GrowthWitness` sound for linear maps before using their dimensions as costs.

4. **Full upstream proof-term trace.** Extend the five kernel proof-term traces in [Root isolation](ROOT_ISOLATION.md) (`Riemann` and `Abc`) to `Artin`, `AbcNumberField`, `Vojta`, and `ZilberPink`, separating actual proof-term calls to `AdelicModel.nonempty` from module import closures.

[PiBase](lean/Definition/PiBase.lean) bounds fixed rounding errors after rescaling. It cannot remove errors growing with depth for free. Open collaborator work on `New.Seed` (such as PR #17 `NoSeed.lean` on four-point cut metrics and two-vertex networks over `Int`) tests the discrete four-point boundary outside Core.

## Which experiments bear on each step?

The [module index](explorations/README.md) links every file and states what each test establishes. A shared question can connect two files even when neither imports the other. Only the exploration package depends on Core.

| Question | Modules and use |
|---|---|
| Does geometry force the required addition or curvature? | `SpiralConvergence` reuses `PiBase` and compares a tripod with a cycle. `IncentreFractal` and `QuadRaySlide` test four-point distances and holes in subdivisions. `TriadCerts` checks finite signs and tails. `S6Parent/UnfoldingInvariance` tests the tree obstruction. `PluckerTransposeRigidity` tests crossing identities. The strict four-point examples lack a multiplicative tensor functional. |
| Can a shorter summary recover local information? | `CoreBridge` models `5I` and `[[3,-4],[4,3]]` as an actual rank-2 `5`-adic `BarePlaceModule` and `BareIntegralStructure`, separating them at depth 1 (`2` vs `1`) and certifying saturation at depth 2. `CyclotomicGluing` proves integer identities behind `Z[C_2]` characteristic-2 gluing, the `SL_2(F_3) ~= Hurwitz_24` spinor transfer (`F_2`-rank `4` on `A_4`, annihilating all `16` order-3 cosets of rank `8`, versus index-2 rank `1`), and exact `C_4, C_8, C_9` Smith normal form factors. Their numerical comparison with separate Witt-switch and Brauer results is not a theorem linking the objects. `ResidualExamples`, `S2BarrierCerts`, `S3SeamCerts`, `S3UnifiedCerts`, `S4SeamCerts`, `Lpi259PiCerts`, `S5HermitianUnitCerts` and `S5MilgramCerts` give the matrix, carry, character and finite-group controls. |
| Can one infer a global comparison from the separate laws? | `CoreBridge.adelicAlignment_negative_gap_in_core` embeds the `AdelicAlignment` defect (`-2`) into Core `presentation_gap`. `ScaleArithmetic` separates finite normalization identities from the real theory. `S6PhylogeneticCore` tests cancellation, signs and divisibility. In `S6Parent`, `Covariant`, `Op2Duality`, `Barrier` and `P3Join` test which operations preserve information. `OrdaRefinements` and `TriadIndependence` separate predicates in their own models. |
| Can a cost stay bounded at growing depth? | `Amplification` and `AdamsSurvival` test recurrence growth. `TowerObstruction` bounds the Gibbs certificate family and also proves linear-defect constant-floor saturation (`linear_error_constant_floor_saturation`) and conditional `tower2` lower bounds assuming `2^(A s) ≤ A(s+1)` (`sequential_cutoff_tower_lower_bound`). `GuidedFlow` and `GrowthWitness` compute small matrices; `f5_carry_degree_stratification` checks explicit vectors and a pivot; Python `verify_carry_depth_and_gluing.py` computes rank and kernel counts by carry degree (`b = 0, 1, 2`), refutes `m`-independence for the tested cells and observes top-coordinate dead-weight saturation. `PlainCountFloor`, `WittJetObstruction` and `CollectiveWittObstruction` bound count families and order assumptions. To use any of these in `IsEnvelope`, first exhibit the cost and a witness inequality. |

`Explorations.S6Parent` is the import file for the 17 modules in that directory. To extend the core, import the new module from [Definition.lean](lean/Definition.lean) and audit each new public name in [Check.lean](lean/Check.lean). A finite counterexample that only tests a proposed interpretation belongs in the separate exploration build.
