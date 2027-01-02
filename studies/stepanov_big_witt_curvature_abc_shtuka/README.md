# Big-Witt Stepanov curvature, exact ABC Wronskian wall, and adelic Witt-divided-power shtuka pair

This self-contained study uses exact integer and rational arithmetic to verify eight core results and eight adversarial traps around the truncated-index machinery of `Foundation-0/definition` (`PlaceLattices.lean`, `AdelicSlope.lean`, `CoreBridge.lean`):

1. **Point-blind universal Bombieri-Stepanov auxiliary engine.** On `E_p: y^2 = x^3 + x + 1` for `p in {19, 23, 29, 31, 37}`, a point-blind linear system over the strict mod-`p` degree-disjoint basis `{x^(a+pc), g(x) x^(a+pc)}` (with `g = f^((p-1)/2)`) builds nonzero auxiliary polynomials `Phi(x)` vanishing to order `m` at every `x` in the supersingular-value set `S_+`, without inspecting `S_+`, yielding unconditional bounds `|S_+| <= floor(deg(Phi)/m) < p`. The char-0 kernel collapse is certified exactly: in `F_5[t]` the joint kernel of `D^[1..4]` on degrees `<= 20` has dimension 5 (density `1/p`), while in `Z[t]` it collapses to dimension 1 (density 0), and dropping the Frobenius jump `x^(pc) -> x^c` collapses 28 distinct basis degrees to 10.
2. **Big-Witt ring `W(Z)` and Dwork's criterion.** An exact bijective Witt-ghost roundtrip on `N = 24` coordinates certifies Dwork's `Z`-integrality criterion `w_(p^k m) == w_(p^(k-1) m) (mod p^k)`, integrality of `F_2, V_2, F_3, V_3`, the exact reciprocity `F_m V_m = [m]`, same-prime non-commutativity `F_2 V_2 != V_2 F_2`, and coprime commutativity `F_2 V_3 = V_3 F_2`, `F_2 F_3 = F_3 F_2`.
3. **Universal non-abelian cross-prime curvature.** Even when Frobenius lifts commute flatly, the Joyal-Buium derivations `delta_p(x) = (F_p(x) - x^p)/p` obey an exact universal integral curvature identity driven by Fermat quotients `q_p(q) = (q^(p-1) - 1)/p` and Witt carries, verified on 65/65 integer pairs and symbolically on the `Z[t]` Lambda-ring (flat on pure monomials, `[delta_2, delta_3](1 + t) = -t^2 - t^3 - t^4` on additive sums). The carry `C_p(1,1) = (2^p - 2)/p` stays nonzero mod `p` across all 181 odd primes below the first Wieferich prime `p = 1093`.
4. **Function-field Mason-Stothers vs the char-0 ABC arithmetic-Wronskian wall.** Over `Q[t]`, `a = t^3, b = (1-t)^3` hits the sharp equality `max deg = deg(rad) - 1` with `W(a,b) = -3 t^2 (1-t)^2`; over `F_p[t]` the Frobenius collapse `t^p + 1 = (t+1)^p` kills the ordinary Wronskian and is repaired sharply by the Hasse-Schmidt `D^[p]`. Across 5 classic and record ABC triples (including Reyssat and de Weger), the arithmetic Wronskian `W_p(a,b) = a^p delta_p(b) - b^p delta_p(a)` satisfies the exact Witt-carry identities `W_p(a,c) = W_p(a,b) - a*C_p(a,b)` and `W_p(b,c) = -W_p(a,b) - b*C_p(a,b)`, pinpointing two complementary obstructions: at `p = 2` the carry `C_2(a,b) = ab` collapses `v_2(W_2(a,b))` from 20 to 0 on de Weger's triple, and at odd `p` the simple-factor preservation blows height up by `c^(p-1)` (over `5013 * c` on Reyssat).
5. **Adelic Witt-divided-power shtuka pair on `E: y^2 = x^3 + x + 1`.** Across all 9 good primes `p in {3, 5, 7, 11, 13, 17, 19, 23, 29}`: exact Hasse bound, Dieudonne duality `F_p V_p = p I_2`, the Katz depth-1 detector `I_1(F_p^2) = 2` isolating the supersingular primes `{3, 17}`, and 9/9 Big-Witt Dwork trace integrality. The Coprime Exact Additivity Theorem holds across all 10 distinct prime pairs in `{3, 5, 7, 11, 13}`: even though the global Weil matrices do not commute, `presentation_gap = 0` at every depth `n in {1, 2, 3}`, in sharp contrast to the same-prime wall `presentation_gap_1 = -2`. A fake Frobenius with `a_5 = 5` passes Dieudonne duality and Big-Witt Dwork integrality identically yet violates Hasse (`25 > 20`), proving archimedean positivity is an independent necessary axiom.
6. **Stepanov-Cartier mod-`p^2` cocycle and Babbage crossing.** Exact mod-`p^2` verification of `k D^[k](x^p + p g(x)) == p (k D^[k] g + (-1)^(k-1) x^(p-k))`, an exhaustive 0/125 vanishing-lift count on `F_5` (global moment always `-1 mod 5`), 24/24 Babbage congruences `p^2 | (C(np, p) - n)`, and the exact valuation crossing `v_p(D^[k](x^p)) >= 1` for `1 <= k < p` dropping to 0 at `k = p`.

## Files

- `verify_stepanov_big_witt_shtuka.py`: pure-standard-library verifier with eight explicit checks (C01..C08) and eight adversarial traps (T01..T08).
- `stepanov_big_witt_shtuka_results.json`: canonical results payload emitted by the verifier (`--json`), byte-identical across all three run modes.
- `REPORT.md`: mathematical summaries, exact values, verification results, and scope limits.

## Reproduce the verifier

From this directory, run:

```sh
python3 -I -B verify_stepanov_big_witt_shtuka.py
python3 -I -O -B verify_stepanov_big_witt_shtuka.py
python3 -I -B -W error verify_stepanov_big_witt_shtuka.py
```

Each mode exits with status `0`, writes no stderr, reports `CORE=8/8 PASS` and `TRAPS=8/8 FIRED`, and produces byte-identical stdout with SHA-256 `476a66babdbad6e3190e7f7df8d405e405b5b59d95c09f82f1b909fb3f006311` (see `REPORT.md`).

To regenerate the results payload:

```sh
python3 -I -B verify_stepanov_big_witt_shtuka.py --json stepanov_big_witt_shtuka_results.json
```

The verifier uses only integer and `Fraction` arithmetic, with no floating-point literals or calls and no bare test statements (AST-verified: 0 bare `assert`s, 0 float literals, 0 `float()` calls).

## Scope

The computations are finite exact-arithmetic witnesses. They do not extend the Lean `CoreBridge` module, construct general Rees pairings, or prove unrestricted global theorems; each check certifies only the explicit curves, primes, matrices, and depth bounds it enumerates.
