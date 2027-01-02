# Rank-r p-adic SNF, Dieudonne modules, Brauer-group quaternion splitting, and divided-power obstructions

This self-contained study uses exact integer and rational arithmetic to verify four structural results around the truncated-index machinery of `Foundation-0/definition` (`PlaceLattices.lean`, `AdelicSlope.lean`, `CoreBridge.lean`):

1. **General rank-r p-adic Smith Normal Form and non-commuting obstructions.** The determinantal-divisor SNF law `I_n = sum min(e_i, n)` is brute-force verified against exhaustive kernel counts on `(Z/p^n Z)^r` for `r in {2,3,4}` and `p in {2,3,5,7}`. Non-commuting pairs split `truncatedIndex_comp_le` by an exact `r/2` gap (rank 4 at `p = 5` gives `I_1(AB) = 4` vs `I_1(BA) = 2`, a `25x` kernel ratio), forcing a 4-way `AdelicSlope` `presentation_gap = -2` at depth 1 purely from non-commutativity, restored to `0` at depth 2.
2. **Finite Dieudonne modules and Mazur Newton-above-Hodge.** Six explicit rank-2,3,4 modules with `F V = V F = p I` certify `N(F) >= H(F)` with matching endpoints `N_r = H_r = I_1(F)`, exact `F`-`V` duality, and the Katz convergence identity `(1/2) H(F_ss^2) = N(F_ss)` on the supersingular module.
3. **Brauer group and Hilbert reciprocity bridge to quaternion RNS.** Across all 25 odd primes `<= 101` plus `p = 263`, Gaussian `Z[i]/(p)` splits only `12/25` (inert at `p = 263`), while Hamilton `H(Z)/(p) ~= M_2(F_p)` splits `25/25` plus `p = 263` (`Br(F_p) = 0`, Hilbert reciprocity `prod_v = +1`), verified across 5 definite quaternion orders including the triple-ramified `(-3,-10)` with `Ram_fin = {2,3,5}`.
4. **Divided-power `D_p(x)` and Stepanov obstruction.** Exact Legendre (`200` checks) and divided-power multiplication (`169` checks) show the unit-denominator blowup at `n = p`, mirroring Stepanov's Hasse-Schmidt radius and the Cayley `n = p + 1` `v_p = -1` break.

## Files

- `verify_rank_r_snf_dieudonne_brauer_rns.py`: pure-standard-library verifier with eight explicit checks and eight adversarial traps.
- `REPORT.md`: mathematical summaries, exact values, verification results, and scope limits.

## Reproduce the verifier

From this directory, run:

```sh
python3 -I -B verify_rank_r_snf_dieudonne_brauer_rns.py
python3 -I -O -B verify_rank_r_snf_dieudonne_brauer_rns.py
python3 -I -B -W error verify_rank_r_snf_dieudonne_brauer_rns.py
```

Each mode exits with status `0`, writes no stderr, reports `CORE=8/8` and `TRAPS=8/8`, and produces byte-identical stdout (see `REPORT.md` for the recorded SHA-256).

The verifier uses only integer and `Fraction` arithmetic, with no floating-point literals or calls and no bare test statements. It also writes `rank_r_snf_dieudonne_brauer_rns_results.json` beside itself as a local output by-product; that file is not needed for the stdout checks and is not part of the versioned study.

## Scope

The computations are finite exact-arithmetic witnesses. They do not extend the Lean `CoreBridge` module, construct general Rees pairings, or prove unrestricted global theorems; each check certifies only the explicit matrices, primes, and depth bounds it enumerates.
