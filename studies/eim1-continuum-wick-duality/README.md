# Finite continuum-inspired calculations and synthetic controls

This standalone Python study checks only explicitly constructed fixtures; no external benchmark corpus or proof of a Definition lead is claimed. The original draft included unattributed numerical inputs and unsupported verdicts about external benchmarks; they are removed, not interpreted as falsified.

## Exact finite checks

- Lucas recurrence/gcd closed forms for m=1,2 and 1≤n≤240; 2160 exact integer divisibility/valuation comparisons over the nine listed primes. No universal lifting theorem follows from the finite checks.
- Fibonacci comparison for alternating words up to length 14, Cassini checks up to n=16, exhaustive permutation counts for two explicitly given eight-symbol multisets.
- Explicit parity-box examples and rational grounded-Laplacian calculations for K1,3 and C4. The determinants count spanning trees by the classical matrix-tree theorem; these examples are not a general equivalence to a four-point condition. The finite shuffle control is exploratory.
- Four explicit grid energy comparisons and rational elliptic brackets at N=10,20,50,100,200 (using the stated rational pi bounds).
- Rebuild-rule support graph traces through the full dimension S=24,108,112 for the three specified (h,q) pairs, sufficient by Newton identities to establish those finite characteristic polynomials. No 64-phase or high-dimensional gauge claim.
- Toy bounded-table enumeration (20→10→4) and arithmetic evaluation of the displayed occupancy formula (12641/14336); no general optimality theorem.

## Floating-point calculations

The queue root and bisection use math.exp and binary floating point; the six B values show monotone ratios in these runs and B^4 scaled remainders about −0.08533..−0.07502. No rigorous asymptotic remainder or Wick-duality proof is asserted.

A retrospective synthetic Monte Carlo sweep uses 10,000 uniform null draws per target family and two self-contained fixture-derived constants, four comparisons total. Here Holm-Bonferroni rejects 0/4 (minimum adjusted p=0.548745); this illustrative result is not an inference about any actual corpus and does not falsify a hypothesis. There is no preregistration.

## Reproduce

Run `./check.sh` here. It checks identical stdout in three interpreter modes, matches the pinned stdout digest `9dd16514560b5b3fd35513c06ef02585f71b914b7a7f7567a0fc57959392dd73`, and verifies SHA256SUMS. Payload digest: `e5ca13a43668965ca043716f692442fdb665055073564924cc139805c90a7e40`.

No external downloads, GPU or Lean are used. The inputs are defined directly by the fixture construction code.
