# Global positivity via the Rosati polarization axiom, Sym^k Hasse-Hankel kills, and cusp-curve spectral recovery

This self-contained study uses exact integer and rational arithmetic to verify nine core results and eight adversarial traps around archimedean positivity for elliptic and `GL_n` L-functions:

1. **Rosati / Castelnuovo-Severi polarization axiom (S5).** On `Z[F_p]` with Rosati involution `F_p^dagger = V_p`, the Gram matrix `G_Ros(p, a_p) = [[2, a_p], [a_p, 2p]]` has `det = 4p - a_p^2`, so positivity is exactly the Hasse bound `|a_p| <= 2 sqrt(p)`, verified on all 9 good primes of `E: y^2 = x^3 + x + 1` and of `X_0(11)`. Every fake Dieudonne+Dwork lift `|a_p| > 2 sqrt(p)` is killed by the universal negative-degree witness `u_* = 2 F_p - a_p I_2` with `deg(u_*) = 4p - a_p^2 < 0` (on fake `a_5 = 5`: `deg(u_*) = -5`), closing the local positivity gap that Dieudonne duality and Dwork integrality alone cannot see.
2. **GSp_4 Markov-Krein factorization.** For degree-4 palindromic Weil polynomials with reduced quadratic `Q`, the interval-weighted Markov-Krein determinant factors exactly as `det(H_W) = Disc(Q) * Q(2 sqrt(p)) * Q(-2 sqrt(p))`, separating genuine surfaces from complex non-real lifts (`det H_0 = -20`) and real out-of-interval fakes (`det H_W = -3520`).
3. **Exact Sym^k (k = 1..6) Euler factors.** All 18 palindromic functional equations hold across genuine `E_5`, `X_0(11)`, and fake `a_5 = 5`; the `Sym^5` real sums amplify the fake prime along the exact ladder `[5/4, 5, 125/4]` against `< 1` on genuine curves, while unweighted Turan determinants `tau_k = p^k > 0` stay blind to the fake.
4. **Sato-Tate Catalan Hankel law and the sharp Sym^6 kill.** Hasse-weighted Catalan Hankel minors are exactly `2d + 3 = [3, 5, 7, 9, 11, 13]`; a single non-tempered prime out of 9 hides at `Sym^2` and `Sym^4` and flips sharply negative at exact `Sym^6` (both scalar and 2x2 Hankel).
5. **Rational GL_3 tempered criterion.** For self-dual Satake triples with rational trace `c_1`, the exact identity `det(T_2) = (c_1 + 1)(3 - c_1)/4` separates tempered (`-1 <= c_1 <= 3`) from non-tempered cases, killing fake `a_5 = 5` (`det T_2 = -5/4`) and the rational triple `(2, 1, 1/2)` (`-9/16`).
6. **Exact-Q global Weil-explicit barrier.** The Caratheodory-Toeplitz matrix `G_N(S)` built from purely rational `v_p = a_p^2/p - 2` stays strictly positive definite for `N = 1..6` on 9/9 genuine primes of both curves under uniform and harmonic weights, while one fake prime stays masked at `N = 1..3` and shatters globally at exact `N = 4`.
7. **X_0(11) Hecke oracle.** The exact `eta(tau)^2 eta(11 tau)^2` expansion satisfies 89/89 coprime multiplicativity laws and prime-square recurrences; perturbing `a_5: 1 -> 5` triggers a Hecke gap of `+24` (`a_25 = -4` vs `20`) together with Rosati failure and the `G_4` flip.
8. **Hankel-Prony recovery and the cusp-curve wall.** `det(H_3) = 14400` equals the squared Vandermonde and recovers the spectrum `[2, -3, 5]` over `Q` and `F_29`; observing only stride-2 and stride-3 moments recovers the spectrum uniquely via the cusp curve `Y^2 = X^3`, but the degree-4 integer pair `P_A = (T-1)^2(T^2-T+1)` vs `P_B = (T+1)^2(T^2+T+1)` fools all 16 stride-2/3 moments with `n <= 24` while splitting `+3` vs `-3` at `m_1` and `m_5`.

## Files

- `verify_global_positivity_spectral.py`: pure-standard-library verifier with nine explicit checks (C01..C09) and eight adversarial traps (T01..T08).
- `global_positivity_spectral_results.json`: canonical results payload emitted by the verifier (`--json`), byte-identical across all three run modes.
- `REPORT.md`: mathematical summaries, exact values, verification results, and scope limits.

## Reproduce the verifier

From this directory, run:

```sh
python3 -I -B verify_global_positivity_spectral.py
python3 -I -O -B verify_global_positivity_spectral.py
python3 -I -B -W error verify_global_positivity_spectral.py
```

Each mode exits with status `0`, writes no stderr, reports `CORE=9/9 PASS` and `TRAPS=8/8 FIRED`, and produces byte-identical stdout with SHA-256 `86e6ca006b17396feb4f2e0a2c82c909d60c9b472b14cf830771ae4c8e8a0b26` (see `REPORT.md`).

To regenerate the results payload:

```sh
python3 -I -B verify_global_positivity_spectral.py --json global_positivity_spectral_results.json
```

The verifier uses only integer and `Fraction` arithmetic, with no floating-point literals or calls and no bare test statements (AST-verified: 0 bare `assert`s, 0 float literals, 0 `float()` calls).

## Scope

The computations are finite exact-arithmetic witnesses. They do not extend the Lean modules or prove unrestricted global theorems; each check certifies only the explicit curves, primes, matrices, and moment bounds it enumerates.
