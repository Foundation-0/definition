# definition

This repository traces how two proofs in [abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) use the same mathematical object, `AdelicModel`. It gives readers a guide to the original Lean files and a small Lean library for testing which conclusions follow from selected assumptions.

The two proofs choose a model over a number field. One uses it to bound a sum over primes. The other uses it to control heights in an argument about Witt vectors. [Root isolation](ROOT_ISOLATION.md) identifies the two calls to `AdelicModel.nonempty` and distinguishes proof dependencies from imports.

[Research and agent context](AGENT_CONTEXT.md) connects each local proof to the assumptions it uses and the next calculation that could test them.

## What the model adds at each step

1. A rank module assigns real dimensions to subspaces. The dimensions of an image and a kernel add up to the dimension of the source.
2. A Gaussian model assigns filtrations to partitions of a sample space. Adding coefficients corresponds to a geometric sum that can fail cancellation.
3. At each prime, compatible lattices record how much of an image a matrix misses at each depth.
4. A height bounds these losses across finite sets of primes. The model also requires density, a bound on filtration tails and compatibility of addition with reduction.

[The definition](DEFINITION.md) gives the assumptions, notation, source locations and derived inequalities. [Open directions](PEELING_AND_FRONTIERS.md) gives examples that rule out shortcuts and tests for proposed extensions.

## What Lean checks here

The [seven modules](lean/Definition/) work with rational values, abstract matrix actions and selected laws from the four layers. They prove contraction, cone identities, bounds on local indices and some consequences for heights. The slope and envelope results still require comparisons listed in their statements. The examples test individual laws. No local construction combines them into an adelic model.

The real filtrations, number fields, existence proof, capacity estimate and downstream arithmetic theorems belong to `lsernau/abc-lean@6b1a33c`. The [explorations](explorations/README.md) have their own build. The core has no dependency on that package or on Mathlib.

From the repository root, using the pinned Lean 4.36.0 toolchain, run

```sh
cd lean
lake build Definition Check
lake env leanchecker --fresh Definition
lake env leanchecker --fresh Check
```

[Check.lean](lean/Check.lean) prints axiom dependencies for the public constants, including constructors and projections. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Further reading and participation

- The [earlier GRH proof](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) uses theta lifts. [Announcement notes](alpoge.md) give background.
- Related work includes the [companion repository](https://github.com/1337isnot1337/alpoge-lean-deobfuscated) and the [study of explicit abc bounds](https://github.com/Foundation-0/math0/tree/main/studies/abc-improved).
- The [hunt site](https://foundation-0.github.io/definition/) hosts the human games. For research contributions see the [briefing](AGENTS.md), [open leads](docs/data/leads.json) and [report rules](hunt/README.md).
