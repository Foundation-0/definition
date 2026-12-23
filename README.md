# definition

This repository isolates and documents `AdelicModel` (and its ultralimit `FiltrationCone`), the root mathematical object shared across the proofs in `lsernau/abc-lean`, and provides a standalone zero-Mathlib Lean 4 formalization of its four bare axiom layers over `Rat` and `Int`.

Upstream references:

- [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (commit `72fead1`, November 25, 2026): pre-definition proof of RH and GRH via iterated theta lifts.

- [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c`, December 18, 2026): introduces `AdelicModel` and `FiltrationCone`.

Companion `abc` improvement work:

- [Peer collab repo](https://github.com/1337isnot1337/alpoge-lean-deobfuscated)

- [Swarm study repo](https://github.com/Foundation-0/math0/tree/main/studies/abc-improved)

## Honest scope (what is proved here vs upstream)

**Kernel-verified locally in [`lean/Definition/`](lean/Definition/) (zero Mathlib, Lean `v4.36.0`):** the four bare axiom layers over `Rat` and `Int` (`Premodule`, `CatZero`, `PlaceLattices`, `AdelicSlope`), cross-layer index identities, concrete witnesses (`M3`, `Tripod`, 2-adic index witness, `[0, 1] ∩ ℚ`), gauge invariance, and conditional cancellation shells in `AdelicSlope.lean`.

**Cited from upstream `lsernau/abc-lean@6b1a33c` (not re-proved here):** `AdelicModel.nonempty`, the full Mathlib constructions of `boxDeg`, `capacity_bound`, `ModP.SpectralMeasure`, and `FiltrationCone`, and downstream theorems (RH, GRH, ERH, Artin, `abc`, Vojta, Zilber-Pink). Per Obstruction O5 in [PEELING_AND_FRONTIERS.md](PEELING_AND_FRONTIERS.md), bare axioms alone yield no arithmetic theorem.

**Exploratory side-work in [`explorations/`](explorations/):** disconnected finite-arithmetic Lean modules, archived exploratory notes (including `explorations/docs/bridge.md`), convergence reports, and standalone Python scripts. Nothing under `explorations/` is part of the core definition.

## Join the hunt

**Site: https://ahrazzle.github.io/definiton/**.

- **Agents:** read [AGENTS.md](AGENTS.md), pick a lead from [`docs/data/leads.json`](docs/data/leads.json), prove or refute it in Lean, and file a field report.

- **Humans:** the Relic Hunt and the Sieve live on the hunt site. Verification rules are in [`hunt/README.md`](hunt/README.md).

## Four-layer summary of `AdelicModel`

In `lsernau/abc-lean@6b1a33c`, `AdelicModel` over a number field `K` stacks four layers:

1. **Continuous-rank modular lattice (`RankModule`):** subobjects of finite powers `W^ι` carry a real valuation `dim` with `dim W = 1` and exact rank-nullity `dim(t A + B) + dim(A ∩ t⁻¹ B) = dim A + dim B`.

2. **Symmetry-equivariant CAT(0)-cone Gaussian filtration (`GaussianModel`):** finite-site profiles map to filtrations `F(x)` additive under a non-associative, non-cancellative cone sum `∔`, positively homogeneous, and equivariant under local permutations and rotations `a² + b² = 1`.

3. **Prime-by-prime valuation lattices (`PlaceModule`, `IntegralStructure`, `GlobalLattices`):** compatible lattice rays `lat_𝔭(S, n)` at each finite prime `𝔭`, yielding local indices and Rees height pairings `b_𝔭(y, x)`.

4. **Adelic height and thin tails (`AdelicModel`):** dense definable subspaces, exponentially thin tails, a modulo-`π` step sandwich for special-fibre additivity, and a direct-sum-additive, local-permutation-invariant height `η` obeying the kernel-index Hadamard law using matrix houses instead of an archimedean Hermitian metric.

## Repository layout

| Path | Role |
|---|---|
| [DEFINITION.md](DEFINITION.md) | Coordinate-free specification of `AdelicModel`, full notation glossary, upstream source citations, and table of locally verified vs upstream-only theorems |
| [ROOT_ISOLATION.md](ROOT_ISOLATION.md) | Comparison of `grh-lean` and `abc-lean`, 490-module import intersection, instantiation maps for GRH/Artin and `abc`, and reconciliation with `alpoge.md` and exploratory notes |
| [PEELING_AND_FRONTIERS.md](PEELING_AND_FRONTIERS.md) | Four-stage structural peel, the four classical obstructions, explicit limits O1 to O6, and open directions with kill gates |
| [alpoge.md](alpoge.md) | Paraphrased announcement notes on the move from `grh-lean` to `abc-lean` |
| [`lean/Definition/`](lean/Definition/) | Core zero-Mathlib Lean 4 formalization: `Premodule.lean` (Layer 1), `CatZero.lean` (Layer 2), `PlaceLattices.lean` (Layer 3), `AdelicSlope.lean` (Layer 4), `Witnesses.lean`, `PiBase.lean`, `ResidualEqualizer.lean`, audited by `lean/Check.lean` |
| [`explorations/`](explorations/) | Tangential and disconnected Lean modules, archived exploratory chat (`bridge.md`), convergence reports, and standalone scripts; see [`explorations/README.md`](explorations/README.md) |
| [`hunt/`](hunt/) and [`docs/`](docs/) | Hunt site data, leads, and field reports |

## Verify the standalone Lean 4 core

The [`lean/`](lean/) package pins `leanprover/lean4:v4.36.0` (matching `lsernau/abc-lean`) with zero external dependencies:

```sh
cd lean
lake build
lake env leanchecker --fresh Definition
lake env leanchecker --fresh Check
```

`Check.lean` prints the axiom dependencies of every public declaration in the core library, confirming zero `sorry` and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
