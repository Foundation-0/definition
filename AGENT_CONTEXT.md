# Research and agent context

A matrix can have the same size and determinant as another matrix and still lose more information at one prime. In [ResidualExamples](explorations/lean/Explorations/ResidualExamples.lean), `p5_gram_index_null` compares `5I` with the matrix whose rows are `(3,−4)` and `(4,3)`. Both have Gram matrix `25I` and determinant 25. Their kernels modulo five have 25 and 5 elements.

Any construction that predicts the loss at depth one from those two summaries alone has to give the same answer for both. That is a useful first test for a proposed model. Relating the finite count to a valuation in Lean is still open here.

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

Write `I_n(t,S) = val(lat(tS,n)) − val(t lat(S,n) + B_n)`. Integrality and `isLax` give nonnegativity. The rank bound `I_n ≤ n dim(tS)` holds even without integrality. For integral `t,u`, `truncatedIndex_mono`, `truncatedIndex_map_le` and `truncatedIndex_comp_le` give

`I_n(t,S) ≤ I_m(t,S)` for `n ≤ m`, and
`I_n(u,tS) ≤ I_n(ut,S) ≤ I_n(u,tS) + I_n(t,S)`.

**Gap.** Upstream uses scalar extension from the integers of a number field to two rings, a complete place module at each prime, annihilation by ideal powers and an equivariant action (`Model/Adelic/Lattices/Defs.lean:38-48,64`). The step inclusions at depth one must hold for the same `F` as in layer 2. These give addition on the special fibre (`Model/Adelic/Reduction.lean:63-74`).

### 4. What pays for the loss?

[AdelicSlope](lean/Definition/AdelicSlope.lean) assumes an additive height and a kernel bound. `singlePlace_bot_deg_eq_zero` identifies a presentation with the source, kernel, image dimension and weighted index of a map. A zero image forces the kernel to equal the source by rank-nullity and strictness. The local index vanishes even for a nonzero source.

For presentations `P,Q,Z,V` matching the sources, kernels, denominators and dimension sum in `presentation_gap`, set `J(P) = pP + index(P)`. The corrected output degree minus the input degree equals `J(Z) + J(V) − J(P) − J(Q)`. The slope inequality needs this last number to be nonnegative. A bound for one composition does not give a comparison of four presentations.

**Gap to the definition.** The eight fields added in `Model/Adelic/Defs.lean:52-93` require density of the subspaces generated from filtration steps, the exponential tail bound, global lattices, the depth-one interval law, a height on definable subspaces, additivity, the finite weighted kernel bound at every depth and local-permutation invariance. Here the index in `BareAdelicHeight` is supplied data.

**Further work after constructing a model.** Passing to depth suprema and the weighted prime sum, constructing Rees pairings and taking box suprema are separate theorems. See `Foundations/Place/Pairing.lean:123,306,332` and `Model/Adelic/Degree/SlopeInequality.lean:81,106,174,317,428`. Neither those results nor a lifted height are extra fields in `AdelicModel`.

## Three next proofs to try

These are proposed tests. Each needs a bridge between declarations that currently stand apart.

1. **Depth increments.** For integral `t` and `n ≤ m`, try to prove `I_m − I_n ≤ (m−n) dim(tS)`. Rewrite both indices by `lat_sup_ball` and bound the change in the image modulo the two balls. The lower bound is `truncatedIndex_mono`. Check equality before saturation and zero gain afterwards in `witness_truncatedIndex_formula`. Compare the stronger upstream increment identity at `Foundations/Place/IntegralStructure.lean:154`.
2. **From one place to a finite sum.** Specify a finite list of positive weights and actual integral structures over the same generic module. Sum the composition inequalities. For zero image, derive vanishing term by term. For a nonzero image, require a uniform height budget independent of depth. Test `presentation_gap` on four compatible maps. A negative local difference rules out that choice of pairings.
3. **From costs to heights.** `IsEnvelope W d H T Λ` says that `H(x)` is the greatest lower bound of `c − T(ξ) + Λ d(x,ξ)` for `W ξ c`. Start with a nonempty finite list of costs on the diamond. Prove existence by a minimum and the Lipschitz bound by the triangle inequality. Use layer 1 contraction for meet and join. Check the witness inequality separately before applying `lipschitz_submodularity_formula`.

For the product formula one also needs subadditivity of the shifted envelope and the variation bound for `T`. A finite test must check both. For general rational costs an infimum need not be rational. Upstream uses real witnesses (`Lift/Height/Lipschitz.lean:101,479,509,555`). [PiBase](lean/Definition/PiBase.lean) bounds fixed rounding errors after rescaling. It cannot remove errors growing with depth for free.

## Which experiments bear on each step?

The [module index](explorations/README.md) links every file and states what each test establishes. A shared question can connect two files even when neither imports the other. Only the exploration package depends on Core.

| Question | Modules and use |
|---|---|
| Does geometry force the required addition or curvature? | `SpiralConvergence` reuses `PiBase` and compares a tripod with a cycle. `IncentreFractal` and `QuadRaySlide` test four-point distances and holes in subdivisions. `TriadCerts` checks finite signs and tails. `S6Parent/UnfoldingInvariance` tests the tree obstruction. `PluckerTransposeRigidity` tests crossing identities. The strict four-point examples lack a multiplicative tensor functional. |
| Can a shorter summary recover local information? | `ResidualExamples` and `S2BarrierCerts` give matrix controls. `S3SeamCerts` and `S3UnifiedCerts` compare carries, ranks and finer signs. `S4SeamCerts` tests denominators. `Lpi259PiCerts` separates two and three digits. `S5HermitianUnitCerts` and `S5MilgramCerts` test finite group actions and loss of jet length. Use these to challenge a proposed `lat` before asserting `IsRay`. |
| Can one infer a global comparison from the separate laws? | `ScaleArithmetic` separates finite normalization identities from the real theory. `S6PhylogeneticCore` tests cancellation, signs and divisibility. In `S6Parent`, `Covariant`, `Op2Duality`, `Barrier` and `P3Join` test which operations preserve information. `AdelicAlignment` gives a negative local comparison. `OrdaRefinements` and `TriadIndependence` separate predicates in their own models. |
| Can a cost stay bounded at growing depth? | `Amplification` and `AdamsSurvival` test recurrence growth. `GuidedFlow` and `GrowthWitness` compute small matrices. `TowerObstruction` and `PlainCountFloor` bound two different certificate families. `WittJetObstruction` and `CollectiveWittObstruction` expose the extra assumptions on orders and ranks. To use any of these in `IsEnvelope`, first exhibit the cost and a witness inequality. |

`Explorations.S6Parent` is the import file for the 17 modules in that directory. To extend the core, import the new module from [Definition.lean](lean/Definition.lean) and audit each new public name in [Check.lean](lean/Check.lean). A finite counterexample that only tests a proposed interpretation belongs in the separate exploration build.
