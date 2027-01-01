# Derivation anatomy and pillar-intersection atlas

This study traces a shared derivation across arithmetic, geometry and flow, then tests where the comparison actually applies. It gives mathematicians a source map, a 42-cell incidence atlas and exact checks of the abstract obstacle at their intersection.

## Shared root and derivation anatomy

The atlas traces the root family anchored in `Foundation-0/definition`: `abc` over number fields, Vojta's conjecture, effective Zilber-Pink, the extended Riemann hypothesis, Artin's conjecture and Dedekind's conjecture across 490 shared Lean modules.

It separates reported declaration traces, source readings, finite comparisons and proposals. Import reachability alone is not treated as a proof trace.

The same comparison is placed alongside Langlands and shtukas, three-dimensional Navier-Stokes blow-up and forced computation, and Grothendieck motives. The atlas has seven rows and six columns, giving 42 cells.

Each cell records whether a requirement is load-bearing, restricted to a quotient or finite calculation, or obstructed with no forced link. The prime-family row covers the ERH, Artin and Dedekind arguments. The flow row separates unforced blow-up from forced reachability.

## The intersection and its obstruction

| Pillar | Role in the atlas | Formal requirement |
|---|---|---|
| `P1` | Local-to-global weighting | Distinct pairs receive cofinal active local measurements, collected by one weighting. |
| `P2` | Spectral or coercivity gap | At each active scale, a positive floor bounds the collected reading below. |
| `P3` | Finite-defect comparison | The same collected reading bounds the allotted budget above at that scale. |
| `P4` | Thin-tail extraction | Eventually the floor and budget are strictly separated, so no active scale survives in that tail. |

With a transitive comparison, `P1` to `P4` exclude every distinct admissible pair. Equality follows when equality is stable under double negation. This is a theorem about supplied measurements. It supplies no existence claim and does not prove the named conjectures.

`P5` marks the sharp reversible-versus-dissipative obstruction. A conserved lift, or a non-increasing left inverse on the observed range, cannot coexist with strict energy loss. Algebraic reversibility alone remains possible, while unbounded inverse gain in a decaying shear rules out a uniform bounded reversal. `P6` records the separate finite numerical validation required when reported bounds are used.

## Formal verification scope

The supplied receipt records direct elaboration of `PillarIntersectionMaster.lean` in Lean 4.34.1 using only `Init`. Its 14 public theorems have zero axiom dependencies (`[]`), zero `sorry` and zero `native_decide`:

- 4 extinction, exclusion and equality theorems;
- 3 separation and gap helpers;
- 5 independent drop-one and delayed-failure counter-models;
- 2 conservation and reversal obstructions.

Only this module was elaborated for that result. No upstream proof package or external flow computation was rebuilt or replayed.

## Standalone exact verifiers

Run both scripts from this directory. They use exact `int` and `Fraction` arithmetic, read no input files and use no network or floating point.

```sh
python3 -I -B verify_pillar_intersection.py
python3 -I -B verify_pillar_intersection_independent.py
```

The bundle also records matching output across `-I -B`, `-I -O -B` and `-I -B -W error`, with empty standard error and no bytecode caches. `SHA256SUMS.txt` covers the seven source files and this README.
