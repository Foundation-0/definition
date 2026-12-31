# Explorations

Two matrices can look equally large and still lose different amounts of information. These Lean proofs and small calculations test which measurements can tell the difference. They also give examples where a proposed rule fails.

[Research and agent context](../AGENT_CONTEXT.md) explains the missing links to the [core](../lean/Definition/). The experiments build separately. A link to a layer below identifies the question being tested. It does not imply that the file constructs the upstream object.

## From a small example to a proof

1. **Rank and addition.** Layer 1 measures how much reaches the target. Layer 2 gives a rule for adding filtrations. Check a proposed distance or sum against the diamond and tripod in [Witnesses](../lean/Definition/Witnesses.lean). The examples leave open the construction of a Gaussian profile map.
2. **Depth.** At layer 3 the same subspace must give compatible lattices at all depths. [CoreBridge](lean/Explorations/CoreBridge.lean) models the mod-five pair below in a diagonal rank-2 `5`-adic `BarePlaceModule` and `BareIntegralStructure`, proving `IsRay`, separating them at depth one (`2` vs `1`), and certifying saturation at depth two (`2 = 2`). Extending that construction to non-diagonal `2 × 2` integer actions stays open.
3. **Height.** At layer 4, use `presentation_gap` and `finitePlaces_presentation_gap` to calculate the sign required of local indices and pairings. In Core [Witnesses](../lean/Definition/Witnesses.lean), `twoPlaces` tests positive and negative local gaps on two weighted places, and `M3.envelope_submodularity` / `M3.envelope_product` construct finite rational envelopes via `listEnvelope`. Neither a finite witness nor an integer inequality establishes the global real height bound.

## Files outside S6Parent

| Module | Result and connection |
|---|---|
| [CoreBridge](lean/Explorations/CoreBridge.lean) | Models `5I` (`(1,1)`) and `[[3,-4],[4,3]]` (`(0,2)`) from `ResidualExamples.p5_gram_index_null` as an actual rank-2 `5`-adic `BarePlaceModule` and `BareIntegralStructure`, separating them at depth 1 (`2` vs `1`) and certifying saturation at depth 2 via `truncatedIndex_eq_iff_saturation`; also embeds `AdelicAlignment`'s `-2` defect into Core `presentation_gap`. |
| [CyclotomicGluing](lean/Explorations/CyclotomicGluing.lean) | Proves the integer identities behind `Z[C_2]` characteristic-2 fiber-product gluing, the `SL_2(F_3) ~= Hurwitz_24` isomorphism on all `576` pairs, and the `2T -> A_4` spinor transfer (primitive Hurwitz `F_2`-rank `4` annihilating all `16` order-3 cosets of rank `8`, versus index-2 rank `1`). Also certifies unimodular Smith normal forms of `(T - I)^r` on `Z[C_4]`, `Z[C_8]`, and `Z[C_9]`, and juxtaposes the SNF factors with separate Witt-switch and Brauer results. The numerical comparison is not a proved connection. |
| [ScaleArithmetic](lean/Explorations/ScaleArithmetic.lean) | `wallis_closed_form` and `coprime_pow_ne_pow` concern finite products and powers. The positive rational change of units remains in Core `PiBase`. |
| [ResidualExamples](lean/Explorations/ResidualExamples.lean) | Integer versions of the layer 1 defect. `p5_gram_index_null` gives equal Gram matrices and determinant but kernel sizes 25 and 5 modulo five. `mod4_frob_jet_overlap_witnesses` separates joint from marginal image sizes. |
| [SpiralConvergence](lean/Explorations/SpiralConvergence.lean) | `two_base_slope_iff` applies `PiBase.rescale_slope_iff`. A negative Gram sum on the tripod tests a proposed inner product. The four-cycle breaks the tree equality. |
| [IncentreFractal](lean/Explorations/IncentreFractal.lean) | Angle recurrences and a three-cycle test repeated subdivision. `square_non_tree_ratio_gt_six_fifths` gives a strict ratio at every iteration. |
| [QuadRaySlide](lean/Explorations/QuadRaySlide.lean) | A positive four-point excess for aspect parameter above one and holes in the subdivision test possible geometry. A geometric ray here has no lattice shift law. |
| [TriadCerts](lean/Explorations/TriadCerts.lean) | Walsh sign identities, trace bounds and finite product tails test cancellation and error estimates. A bound on a finite product does not establish filtration tails. |
| [S2BarrierCerts](lean/Explorations/S2BarrierCerts.lean) | Small matrices, parity and determinant examples test which data are lost by taking a scalar summary of a map. Imports `ResidualExamples`. |
| [S3SeamCerts](lean/Explorations/S3SeamCerts.lean) | `witt_w2_path_laws_p2` and its 3 and 5 counterparts compute carries on pairs. Period and graph tests give other compatibility checks for layer 3. |
| [S3UnifiedCerts](lean/Explorations/S3UnifiedCerts.lean) | Finite examples separate equal ranks from character data and compare Pfaffian signs with determinants. A proposed symmetry action needs more than rank preservation. |
| [S4SeamCerts](lean/Explorations/S4SeamCerts.lean) | `s4a_h_gt_r_forces_n2_ge_two` needs a product bound. The file also tests power substitutions, ideals and Schur complements before a possible layer 4 comparison. |
| [Lpi259PiCerts](lean/Explorations/Lpi259PiCerts.lean) | `w3_detects_swan_bit_w2_blind` distinguishes a third digit invisible at length two. Equal-product examples and kernel checks test how much depth a proposed invariant needs. |
| [S5HermitianUnitCerts](lean/Explorations/S5HermitianUnitCerts.lean) | `sl2List_eq_filter` checks the list of 24 determinant-one matrices against all 81 matrices over the field of three elements. Subsequent tests concern multiplication, Hermitian units and congruences. |
| [S5MilgramCerts](lean/Explorations/S5MilgramCerts.lean) | Signed forms and gluing test integral constraints. `s5_jet_threshold_loss_universal` gives a length loss of `n−1` under its threshold assumptions. |
| [Phi quotient convergence](docs/PHI_QUOTIENT_CONVERGENCE.md) | Shows why the golden ratio is a unit, when a summary loses information, and how two lines in a lattice at five give a negative index gap. |
| [S6PhylogeneticCore](lean/Explorations/S6PhylogeneticCore.lean) | Integer cancellation, a four-cycle, finite character sums of squares and a derivative that vanishes in characteristic three test the limits of sign and divisibility arguments. |

## S6Parent

[The import file](lean/Explorations/S6Parent.lean) collects the following modules. The integer models have their own predicates. Separating these predicates proves no independence result for the eight fields of `AdelicModel`.

| Module | Result and connection |
|---|---|
| [Covariant](lean/Explorations/S6Parent/Covariant.lean) | Cubic identities and an integral shear that changes the sum of absolute values. A basis change can alter the cost used in a height estimate. |
| [Op2Duality](lean/Explorations/S6Parent/Op2Duality.lean) | Compares removing a recurrence term with polynomial division. A wrong root leaves remainder six. This tests exact cancellation before allowing slack in layer 4. |
| [Barrier](lean/Explorations/S6Parent/Barrier.lean) | A root flip preserves autocorrelation. Marked coefficients can distinguish it. Other examples separate positivity from integrality, a constraint on passing from layer 2 to 3. |
| [Amplification](lean/Explorations/S6Parent/Amplification.lean) | The discriminant controls uniform Lucas bounds. `lucas_bound_four` makes the constant explicit. `psi_semigroup_uniform_squeeze` needs lower and upper cost bounds at each scale. |
| [P3Join](lean/Explorations/S6Parent/P3Join.lean) | Tests functions constant on fibres and failure of a fixed finite pool of places. `rank_three_and_divisibility` records the numerical value and why `p > m ≥ 1` suffices to avoid divisibility. |
| [AdelicAlignment](lean/Explorations/S6Parent/AdelicAlignment.lean) | Negative cost cycles obstruct heights. `independence_local_index_supermod_needed_for_bost_slope` tests the missing sign in `presentation_gap`. `pairPresentation_values` has index one by stipulation and degree −1. |
| [TowerObstruction](lean/Explorations/S6Parent/TowerObstruction.lean) | `t0_global_floor_e_ge_75` bounds the stated numerical certificate family. `linear_error_constant_floor_saturation` contrasts linear-in-scale error floors against bounded-error squeezing, and `sequential_cutoff_tower_lower_bound` proves `tower2 m` lower bounds under the assumed recurrence `2^(A s) ≤ A(s+1)`, not that cutoff schemes satisfy it. |
| [AdamsSurvival](lean/Explorations/S6Parent/AdamsSurvival.lean) | Tests composition of power maps, divisibility at moving primes and unbounded Lucas examples. These give controls for a claim of uniformity in depth. |
| [TriadIndependence](lean/Explorations/S6Parent/TriadIndependence.lean) | Three examples separate the file’s power-map, prime and cone predicates. A stronger nondegeneracy assumption changes the implication. |
| [OrdaRefinements](lean/Explorations/S6Parent/OrdaRefinements.lean) | Separates eight integer predicates, distinguishes clamping from distance contraction and varies a rate with other data fixed. A rate must be proved separately. |
| [GuidedFlow](lean/Explorations/S6Parent/GuidedFlow.lean) | `coefficientMatrix` computes sparse rows at two centres. At five, explicit vectors pass all 30 equations in 18 unknowns, and `f5_carry_degree_stratification` certifies three pure `x_0` kernel vectors, zero column 17 in the listed kernel vectors, and a pivot in row 8. The Python verifier computes restricted-system ranks and kernels (`b = 1`: +6 kernel/+0 rank, `b = 2`: +1 rank/+0 kernel). |
| [GrowthWitness](lean/Explorations/S6Parent/GrowthWitness.lean) | Checks the rows at three and seven. `witt_stable_exact_iff_lvl1_threshold` relates the growth floor of a stable weight to its value at one. |
| [PlainCountFloor](lean/Explorations/S6Parent/PlainCountFloor.lean) | `plain_count_m1_global_floor_e_ge_59` bounds a different count with two coordinates. The tuple `(24,11,1682,17,59)` tests sharpness for that count. |
| [WittJetObstruction](lean/Explorations/S6Parent/WittJetObstruction.lean) | `incompatible_degree_and_order_bounds` and related estimates test which degree and vanishing-order assumptions can hold together. Geometric intersection and lifting bounds remain assumptions. |
| [CollectiveWittObstruction](lean/Explorations/S6Parent/CollectiveWittObstruction.lean) | Integer partitions and polynomial relations test dependence among conditions. Interpreting the count as the rank of a map needs a proof. |
| [UnfoldingInvariance](lean/Explorations/S6Parent/UnfoldingInvariance.lean) | Tests slope invariance under taking powers, restrictions on carries and the four-point obstruction for star trees. |
| [PluckerTransposeRigidity](lean/Explorations/S6Parent/PluckerTransposeRigidity.lean) | Crossing identities and a transpose bound test whether a proposed four-point construction survives extra symmetry. The examples do not construct the tensor functional. |

## What the matrix checks mean

For `D = 1, M = 2`, columns enumerate `x^a y^b` with `a + p b ≤ 2p`. The second centre substitutes `1+x` and `y + (1+x^p−(1+x)^p)/p`. The code selects low coefficients by `k i < (k−1)p` and weights the last column by `k²`. It then checks supplied row expansions, inverse blocks and kernel vectors.

| Prime | Rows | Columns | Supplied reduced rows | Kernel vectors in the list |
|---|---:|---:|---:|---:|
| 3 | 8 | 12 | 5 | 7 |
| 5 | 30 | 18 | 9 | 9 |
| 7 | 66 | 24 | 13 | 11 |

These list checks leave two further tasks. Prove that the tests imply the corresponding statements about linear maps. Identify those maps with the auxiliary conditions in the original proof. The [Python calculations](scripts/verify_witt_obstruction.py) and [carry-depth and gluing checks](scripts/verify_carry_depth_and_gluing.py) test finite ranges separately in exact arithmetic. They do not read Lean declarations.

[Archived notes](docs/) include a [speculative discussion](docs/bridge.md). [Root isolation](../ROOT_ISOLATION.md) compares it with the pinned sources.

## Reproduce the checks

From the repository root run

```sh
(cd explorations/lean && lake build Explorations ExplorationsCheck &&
  lake env leanchecker --fresh Explorations &&
  lake env leanchecker --fresh ExplorationsCheck)
python3 -I -B explorations/scripts/verify_witt_obstruction.py
python3 -I -B explorations/scripts/verify_carry_depth_and_gluing.py
```
