# definiton
"the definition" as implied by the world's smartest jokester levent alpoge

originals:
[rh](https://github.com/lsernau/grh-lean)
[abc](https://github.com/lsernau/abc-lean)

our improvement of abc:
[peer collab repo](https://github.com/1337isnot1337/alpoge-lean-deobfuscated)
[our swarm repo](https://github.com/Foundation-0/math0/tree/main/studies/abc-improved)

## What "the definition" is

This repository isolates and verifies the single root mathematical object behind the unified Lean 4 proofs of `abc` over number fields, Vojta's conjecture, effective Zilber-Pink, the new proof of the Extended Riemann Hypothesis (ERH), and Artin's and Dedekind's conjectures (see issue #1).

Comparing the two upstream Lean 4 repositories reveals a sharp two-generation split. `lsernau/grh-lean` (commit `72fead1`, November 25, 2026) is the pre-definition proof of GRH. It builds iterated theta lifts on definite unitary groups, Bessel periods, Rallis seesaw identities, Selmer groups, and `TwistedLattice` heights, and it shares zero core proof declarations with `lsernau/abc-lean`.

`lsernau/abc-lean` (commit `6b1a33c`, December 18, 2026) introduces the unified root object **`AdelicModel`** and its ultralimit **`FiltrationCone`**. It replaces the iterated theta-lift proof for RH, GRH, ERH, Artin, and Dedekind, while driving `abc` over number fields, Vojta, Mordell, Faltings, Szpiro, and effective Zilber-Pink from the same two calls to `AdelicModel.nonempty`.

In coordinate-free terms, **`AdelicModel`** is a four-layer object over a number field `K`:

1. A **continuous-rank modular lattice (`RankModule`)**: subspaces of finite powers `W^ι` carry a real dimension `dim` with `dim W = 1` and exact rank-nullity `dim(t A + B) + dim(A ∩ t⁻¹ B) = dim A + dim B`.

2. A **symmetry-equivariant CAT(0)-cone Gaussian filtration (`GaussianModel`)**: profiles map to filtrations `F(x)` that are additive under a non-associative, non-cancellative cone sum `∔`, homogeneous for nonnegative scalars, and equivariant under local permutations and rotations `a² + b² = 1`.

3. **Prime-by-prime valuation lattices (`GlobalLattices`)**: `PlaceModule` and `IntegralStructure` data compatible modulo `π^n` with `dim`, giving Rees lattices and local height pairings `b_𝔭(y, x)` at every prime `𝔭`.

4. **An invariant, direct-sum-additive, kernel-Lipschitz Arakelov height `η`**: no archimedean Hermitian metric is placed on `W`; matrix houses supply the archimedean degree `boxDeg`, yielding Bost's slope inequality and Harder-Narasimhan capacity bounds on `ℙ¹`.

Existence (`AdelicModel.nonempty`) is non-constructive. It uses Cantor circuit diagonalization over planar tensor networks (`New.Seed.Main`, Pratt Shellsort, Strassen duality) to obtain a non-tree tensor metric, which magnifies to quadratic curvature `ν(t, 1) = 1 + t² + o(t²)`.

## Repository layout

| File | Role |
|---|---|
| [DEFINITION.md](DEFINITION.md) | Canonical coordinate-free specification of the root object, axioms, existence witness, derived invariants, and master rigidity inequalities |
| [ROOT_ISOLATION.md](ROOT_ISOLATION.md) | Line-by-line diff of `grh-lean` vs `abc-lean`, exact 490-module import intersection, full instantiation maps for GRH/Artin and `abc`, and reconciliation with `alpoge.md` and `bridge.md` |
| [PEELING_AND_FRONTIERS.md](PEELING_AND_FRONTIERS.md) | Four-stage structural peel, the four classical obstructions dissolved at bedrock, explicit obstructions `O1` to `O6`, and open third-branch directions with kill gates |
| [PI_BASE_JOIN_REPORT.md](PI_BASE_JOIN_REPORT.md) | Mathematical analysis of joining continuous `log_π` scaling with discrete `x / π` (unitary `π`) denomination inside the root object and at its archimedean boundary, with transcendence and geometric obstructions |
| [CONVERGENCE_SPIRAL_AND_CROSS_POLLINATION.md](CONVERGENCE_SPIRAL_AND_CROSS_POLLINATION.md) | Excavation of prior 3D golden-spiral and multidimensional recurring-pattern studies, exact bare-operator convergence and obstruction tests (including 2-base `(π, φ)` limits), and nine-pillar cross-pollination matrix |
| [ITERATED_INCENTRE_CONVERGENCE.md](ITERATED_INCENTRE_CONVERGENCE.md) | Analysis of recursive incentre-lattice subdivision: centre disambiguation, 2D Sierpiński angle-simplex IFS and unique heptagonal fixed point, count-vs-area bifurcation, all-`d` diagonal-`L_II` Schur RG, 3D dihedral Niven obstruction, and `d = 2^m - 1` binary branching |
| [QUAD_RAY_SLIDE_CONVERGENCE.md](QUAD_RAY_SLIDE_CONVERGENCE.md) | Non-rigid quadrilaterals and `GL_d(ℝ)`-sheared `d`-parallelotopes, ray-constrained `K_{1, d+1}` sliding interior points, exact flat cotangent Schur invariance, all-`d` barycentric ray-walk IFS thresholds (`λ ≤ 1/(d+1)`, `λ_vol`, `λ = 1/2`), and recursive area-starvation repair |
| [alpoge.md](alpoge.md) | Paraphrased announcement notes on the transition from GRH to `abc` and "The Definition" |
| [bridge.md](bridge.md) | Original exploratory conversation on "The Definition", `log_π`, and discrete `π`-interval steps |
| [lean/](lean/) | Standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization of the bare root axioms, derived contraction/CAT(0)/Bost-slope theorems, residual-equalizer core (`ResidualEqualizer.lean`), global barrier and crossover certificates (`S2BarrierCerts.lean`: `A11` independence, Smith decoupling, translation blindness, `p = 2` biadditive and Witt `W_2` non-split obstructions, `Q_8` and `SL_2(𝔽_3)` sign barriers, bare two-regime crossover inversion, and `det(I + P P^T)` Cauchy-Binet), prismatic cyclic-seam and period-sieve certificates (`S3SeamCerts.lean`: `δ`-ideal `(q^p - 1)` versus cyclotomic `[p]_q`, ordered traversal currents and `W_2(𝔽_p)` path laws, twisted cocycle and graph-Gram cost bounds, nested-cycle rational period quantization, flat-vacua marginal incompatibility, and `SL_2(𝔽_3)` exterior-power amplification), unified equivariant-determinant and Grothendieck-Witt certificates (`S3UnifiedCerts.lean`: cubic metric norm, minimal first-jet `ℤ/16` obstruction, `SL_2(𝔽_3)` rank twin, Swan even gate, Hamilton norm anisotropy, finite Fröhlich proof of `Cl(ℤ[Q_8]) = ℤ/2` and `Swan(3) = W`, relative `K_0` `k`-parity and decoupling, skew Pfaffian split, and `GW^+(ℤ[Q_8])`/`GW^+(ℤ[SL_2(𝔽_3)])` free-module signature theorems), two-filtration Bott-Chern, prismatic no-go, and block-Schur gap certificates (`S4SeamCerts.lean`: exact residual conjugation, cyclic trace similarity invariance, universal denominator bound `H(H-1) ≤ N_2 R^2`, balanced witness `(169, 343, -512)`, good-prime-3 `GL_6(𝔽_3)` order `24`, universal prismatic Frobenius-lift obstruction at `d ≥ 3`, sharp `4 × 4` block-Schur gap threshold `Δ* = 16`, and constructive geometric leakage tail), marked logarithmic `q`-derivative, Witt `W_3`, conductor-24 descent, equal-product twin, and higher-jet residual-kernel certificates (`Lpi259PiCerts.lean`: exact `D_q^{log}` Bezout and block-carry extraction identities, `W_3(𝔽_2)` versus `W_2(𝔽_2)` Swan-sign separation, conductor-24 `Γ_0(8)` versus `Γ(3)` descent witnesses and orthogonal SOS pencil, universal `M = 24k` equal-product height-gap twins inside the `N_2 = 1` safe zone with ordered-mark `BC_2` separation, and `k = 2`/`k = 3` Frobenius-pullback residual kernels with the `p = 2, d = 2` Witt-carry phase transition), non-central Hermitian unit, `Ext^1` splitting, and Brauer valuation-floor certificates (`S5HermitianUnitCerts.lean`: explicit non-central unit `W ∈ ℤ[SL_2(𝔽_3)]^×` with `α* = 1`, universal mod-3/mod-2 Wedderburn trace congruences, divisible `Ext^1 = 0` splitting versus non-divisible torsion `ℤ/mℤ`, CRT discriminant orthogonality, universal `v_2(D) ≥ 8` and `v_3(D) ≥ 3` valuation floors over `ℤ[SL_2(𝔽_3)]` and `ℤ[Q_8]`, and the `5 + W` simultaneous `D_2 = (ℤ/8ℤ)^8`, `D_3 = (ℤ/3ℤ)^3` witness bridging to the `k = 3` Witt-carry switch), equivariant Milgram-Nikulin, higher-jet convergence, and successive-minimum certificates (`S5MilgramCerts.lean`: universal signed-plane unimodular isometry versus `48` versus `48 t` squared-minimum separation, unsigned prime-`7` separation, exact `μ_1(B_{5+W}) = 7` and equal-covolume successive-minimum wall, fixed-even-base Swan parity and scale-6 `Q_8` boundary collision, second logarithmic derivative `F(w) = w(2w+1)` bijectivity mod `2^k` and mod-4 lift invariance, `𝔽_2` reciprocal period-3 cycle unifying the `p = d = 2, 3 ∣ n` jet exception, divided-power minors, quadratic kernel invisibility, and cyclotomic `Φ_72` Milgram phase arithmetic), phylogenetic core-operator and multi-species recombination certificates (`S6PhylogeneticCore.lean`: non-tree `C_4` metric defect, universal amplified squeeze-cancel and `SlopeOne` elimination, universal Bombieri one-sided equivalence and rational-circle Pringsheim/Landau inequality versus signed counterexamples, universal rank-4 Hurwitz sum-of-squares PSD proof for `χ_{2a}` on `SL_2(𝔽_3)` despite pointwise `χ_{2a}(-I) = -2`, universal Lagrange PSD for the Dedekind quotient `reg - 1`, Brauer-Dedekind 4-field character multiplicities without class field theory, universal integer divisibility vanishing and coprime auxiliary cancellation, `𝔽_3[t]` Mason-Stothers derivative-zero obstruction `t^3 + 1 = (t + 1)^3` versus moving-prime `p > d` elimination, marked cubic quotient-jet imbalance envelope `2 H^2 |a - b| ≤ |Q(a, b)| ≤ (9/4) H^2 |a - b|`, universal `M = 24k` equal-product height-gap twins, quadratic height retention and `(121, 4, -125)` witness, and the 8-species by 7-chromosome incidence matrix with exact trunk inclusion-exclusion `C_3 + C_5 - C_7 = 1`, unified parent forward specializations, 7-model finite orthogonality and minimality, bidirectional positivity-versus-integrality separation, `Effective Zilber-Pink` hybrid recombination, universal Hasse-Weil integral PSD degree-form equivalence `m^2 - a m n + p n^2 ≥ 0 ↔ a^2 ≤ 4 p`, and universal pinned-mean two-sided bound `-((n - 1) C) ≤ e_i`), shared-base-`π` theorems (`PiBase.lean`), golden-spiral/quasicrystal/4-point-curvature theorems (`SpiralConvergence.lean`), iterated incentre-subdivision theorems (`IncentreFractal.lean`), quad/ray-slide/all-`d` IFS theorems (`QuadRaySlide.lean`), Triad algebraic certificates (`TriadCerts.lean`), and concrete witnesses |

## Verify the standalone Lean 4 core

The [lean/](lean/) package pins `leanprover/lean4:v4.36.0` (matching `lsernau/abc-lean`) with zero external dependencies and compiles in a few seconds:

```sh
cd lean
lake build
lake env leanchecker --fresh Definition
lake env leanchecker --fresh Check
```

`Check.lean` prints the axiom dependencies of every theorem and witness, confirming zero `sorry` and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
