# Non-diagonal mod-five lattices and exact arithmetic bridges

This self-contained study uses exact integer and rational arithmetic to examine non-diagonal rank-two mod-five lattice actions alongside derivative, Witt-vector, series, and finite combinatorial witnesses. It accompanies the **Next experiment** in [PEELING_AND_FRONTIERS.md](../../PEELING_AND_FRONTIERS.md), which asks for general non-diagonal `2 × 2` integer actions on `ℤ₅²` sublattices and tests when actual Rees pairings force a nonnegative four-way local sum.

## Files

- `verify_nondiag_z5_snf_stepanov_witt_bridge.py`: pure-standard-library verifier with eight explicit checks and seven adversarial traps.
- `REPORT.md`: mathematical summaries, exact values, verification results, and scope limits.

## Reproduce the verifier

From this directory, run:

```sh
python3 -I -B verify_nondiag_z5_snf_stepanov_witt_bridge.py
python3 -I -O -B verify_nondiag_z5_snf_stepanov_witt_bridge.py
python3 -I -B -W error verify_nondiag_z5_snf_stepanov_witt_bridge.py
```

Each mode exits with status `0`, writes no stderr, reports `CORE=8/8` and `TRAPS=7/7`, and produces byte-identical stdout with SHA-256:

```text
8e2b3a72531e4716e71b5c70b866752058b404f53ad7ccfbb63bafb5eedd9bfe
```

The verifier uses only integer and `Fraction` arithmetic, with no floating-point literals or calls and no bare test statements. It also writes `nondiag_z5_snf_stepanov_witt_bridge_results.json` beside itself as a local output by-product; that file is not needed for the stdout checks and is not part of the versioned study.

## Scope

The mod-five computations are finite kernel-count witnesses. They do not construct the requested Rees pairings, extend the Lean `CoreBridge` module, or prove a global height bound. The combinatorial sections likewise distinguish exhaustive finite censuses from unrestricted general theorems.
