# REPORT: Big-Witt Stepanov curvature, exact ABC Wronskian wall, and adelic Witt-divided-power shtuka pair

Standalone exact-arithmetic study for `Foundation-0/definition`. Pure Python standard library (`int` / `Fraction` only): zero float literals, zero `float()` calls, zero bare `assert` statements, zero `math`/`random`/`numpy` imports. All results below are produced by `verify_stepanov_big_witt_shtuka.py` and recorded in `stepanov_big_witt_shtuka_results.json`.

## Verification summary

- Verdict: `PASS` | `CORE=8/8 PASS` | `TRAPS=8/8 FIRED`
- stdout SHA-256 (byte-identical across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):
  `476a66babdbad6e3190e7f7df8d405e405b5b59d95c09f82f1b909fb3f006311`
- Results JSON SHA-256 (byte-identical across the same three modes):
  `f5bc68c01dff914ee94762dfe5db0e323e9942ef85dbc196c414c00598baae4c`
- Canonical payload SHA-12: `f9eb2962836f`
- AST audit: 0 bare `assert`s, 0 float literals, 0 `float()` calls, 0 banned imports.
- Every mode exits `0` with empty stderr.

## C01: Point-blind universal Bombieri-Stepanov engine (E_19..E_37) and char-0 kernel collapse

On `E_p: y^2 = f(x) = x^3 + x + 1` for `p in {19, 23, 29, 31, 37}`, with `g = f^((p-1)/2)` and `S_+ = {x : g(x) = 1 mod p}`, the verifier solves the universal differential recurrence `f^k D^[k](g) = R_k g (mod p)` as a point-blind linear system over the strict mod-`p` degree-disjoint basis `{x^(a+pc), g(x) x^(a+pc)}` with `A <= (p-3)//2`, so every nonzero kernel vector yields `Phi != 0` automatically. The system has strictly fewer equations than variables, and the resulting `Phi` vanishes to order `m` at every `x in S_+`, giving the unconditional bound `|S_+| <= floor(deg(Phi)/m) < p`:

| p | \|S_+\| | deg(Phi) | bound floor(deg/m) | eqs | vars |
|---|--------|----------|--------------------|-----|------|
| 19 | 10 | 68 | 17 | 52 | 56 |
| 23 | 13 | 59 | 19 | 30 | 40 |
| 29 | 17 | 74 | 24 | 30 | 40 |
| 31 | 15 | 78 | 26 | 30 | 40 |
| 37 | 23 | 94 | 31 | 30 | 40 |

Char-0 kernel collapse (T01): in `F_5[t]` the joint kernel of `D^[1..4]` on monomials of degree `<= 20` is spanned by `{1, t^5, t^10, t^15, t^20}` (dimension 5, density `1/p`); in `Z[t]`, `ker(D^[1])` collapses to dimension 1 (density 0). Dropping the Frobenius jump `x^(pc) -> x^c` on the `E_19` basis collapses 28 distinct degrees to 10.

## C02: Big-Witt ring W(Z) and Dwork's criterion

Exact bijective Witt-ghost roundtrip `a <-> w` on `N = 24` coordinates (`w_n = sum_{d|n} d a_d^(n/d)`), certifying:

- Dwork's exact `Z`-integrality criterion `w_(p^k m) == w_(p^(k-1) m) (mod p^k)` for all primes `p <= 24`;
- integrality of the Big-Witt Frobenius and Verschiebung images `F_2, V_2, F_3, V_3`;
- exact reciprocity `F_m V_m = [m]` for `m = 2, 3`;
- same-prime non-commutativity `F_2 V_2 != V_2 F_2`;
- coprime commutativity `F_2 V_3 = V_3 F_2` and `F_2 F_3 = F_3 F_2`.

T02: perturbing `w_4` by `+2` still passes the mod-2 congruence but breaks Dwork mod 4 and yields the non-integral Witt coordinate `a_4 = 7/2`.

## C03: Universal non-abelian [delta_p, delta_q](x) Fermat-quotient curvature and Wieferich p = 1093

Even when Frobenius lifts commute flatly (`F_p F_q = F_q F_p`), the Joyal-Buium derivations `delta_p(x) = (F_p(x) - x^p)/p` never commute generically. They obey the exact universal integral polynomial identity

```
[delta_p, delta_q](x) = q_p(q) delta_q(x)^p - q_q(p) delta_p(x)^q
  + sum_{k=1}^{p-1} (C(p,k)/p) q^(k-1) x^(q(p-k)) delta_q(x)^k
  - sum_{j=1}^{q-1} (C(q,j)/q) p^(j-1) x^(p(q-j)) delta_p(x)^j,
```

with Fermat quotients `q_p(q) = (q^(p-1) - 1)/p`. Verified exactly on 65/65 integer pairs `((2,3),(2,5),(3,5),(3,7),(5,7)) x [-4..8]`; commutator values at `x = 2`: `[delta_2,delta_3](2) = -3`, `[delta_2,delta_5](2) = -21`, `[delta_3,delta_5](2) = 64`, `[delta_3,delta_7](2) = 1920`, `[delta_5,delta_7](2) = 337920`.

Symbolically on the `Z[t]` Lambda-ring (`F_p(t) = t^p`): flat on pure monomials (`[delta_2, delta_3](t) = 0`), curved on additive sums (`[delta_2, delta_3](1 + t) = -t^2 - t^3 - t^4`, confirmed both by direct computation and by the universal identity). T03 pins this: commuting Frobenius lifts still yield nonzero curvature.

Carry law: `C_p(1,1) = (2^p - 2)/p = 2 q_p(2)` takes values `[1, 2, 6, 18, 186, 630]` at `p = 2, 3, 5, 7, 11, 13`, stays nonzero mod `p` for all 181 odd primes `p < 1093` (T08), and first vanishes mod `p` at the Wieferich prime `p = 1093` (`2^1092 == 1 mod 1093^2`).

## C04: Function-field Mason-Stothers, char-0 sharp equality vs char-p Frobenius collapse

Over `Z[t]` with `a = t^3`, `b = (1-t)^3`, `c = a + b = 1 - 3t + 3t^2`: the Wronskian is exactly `W(a,b) = -3 t^2 (1-t)^2 = -3 abc/rad(abc)`, hitting the sharp Mason-Stothers equality `max deg = 3 = deg(rad) - 1`.

Over `F_p[t]` for `p in {5, 7}` with `a = t^p`, `b = 1`, `c = (t+1)^p = t^p + 1`: the ordinary Wronskian `W^[1](a,b)` vanishes identically and the naive bound `deg(rad) - 1 = 1 < p` fails (T04); the Hasse-Schmidt repair `W^[p](a,b) = -1 != 0` restores the bound sharply at `p = p (deg(rad) - 1)`.

## C05: Exact char-0 ABC arithmetic-Wronskian wall

Across 5 coprime triples (`1+2^3=3^2`, `3+5^3=2^7`, `1+2*3^7=5^4*7`, Reyssat `2+3^10*109=23^5` with `c/rad = 279841/654`, de Weger `11^2+3^2*5^6*7^3=2^21*23` with `c/rad = 1048576/1155`), the Buium-Joyal arithmetic Wronskian `W_p(a,b) = a^p delta_p(b) - b^p delta_p(a)` satisfies the exact universal Witt-carry identities

```
W_p(a, c) = W_p(a, b) - a * C_p(a, b),
W_p(b, c) = -W_p(a, b) - b * C_p(a, b),
```

at every prime `p <= 23` dividing `abc`. Two complementary obstruction mechanisms are certified exactly:

1. Even prime `p = 2` carry collapse (T05): `W_2(a,b) = ab(a-b)/2` misses `c = a + b` because `C_2(a,b) = ab` breaks additivity; on de Weger's triple `v_2(W_2(a,b))` drops from `e - 1 = 20` to `0`.
2. Odd prime `p >= 3` simple-factor preservation and height explosion: `W_p(a,b) = (abc(a-b)/p) * sum_k a^(p-3-2k) b^(2k)` hits the exact local valuation `v_p(W_p(a,b)) = v_p(abc) - 1` at every odd `p | abc`, yet `abc/p` divides `W_p(a,b)`, so the Wronskian blows height up by `c^(p-1)`: on Reyssat, `|W_3| / (abc/rad) >= 5013 * c` (exact integer floor 5013), opposite in sign to the Mason-Stothers inequality.

## C06: Adelic Witt-divided-power shtuka pair on E: y^2 = x^3 + x + 1

Verified across all 9 good primes `p in {3, 5, 7, 11, 13, 17, 19, 23, 29}` (discriminant `-496 = -2^4 * 31`):

- exact Hasse bound `a_p^2 <= 4p` with `a_p = p + 1 - |E(F_p)|`;
- Dieudonne duality `F_p V_p = V_p F_p = p I_2` for `F_p = [[0, -p], [1, a_p]]`, `V_p = [[a_p, p], [-1, 0]]`;
- Katz depth-1 detector `I_1(F_p^2) = 2` exactly at the supersingular primes `{3, 17}` (where `a_p = 0`) and `1` at the ordinary primes `{5, 7, 11, 13, 19, 23, 29}`;
- 9/9 Big-Witt Dwork trace integrality of the ghost tower `w_n = tr(F_p^n)`, `n = 1..12`.

## C07: Coprime Exact Additivity Theorem vs the same-prime presentation-gap wall

Across all 10 distinct prime pairs `(p, q)` in `{3, 5, 7, 11, 13}`, the global integer Weil matrices `F_p, F_q` do not commute (`F_p F_q != F_q F_p` in all 10/10 pairs), yet at every depth `n in {1, 2, 3}` over `S = {p, q}`:

```
I_n^(S)(F_p F_q) = I_n^(S)(F_q F_p) = I_n^(S)(F_p) + I_n^(S)(F_q) = 2,
presentation_gap_n = 0.
```

By contrast, sharing a single prime `p in {3, 5, 7}` with non-commuting matrices `A = diag(p, 1)`, `B = [[0, 1], [p, 0]]` collapses `presentation_gap_1` to `-2` (SNF `[1,1]` vs `[0,2]` at `p = 5`, T06), restored to `0` at depth 2. The `-2` failure is thereby cleanly bounded to the same-prime locus.

## T07: Hasse positivity is an independent necessary axiom

The fake Frobenius `F_fake = [[0, -5], [1, 5]]` (i.e. `a_5 = 5`) satisfies Dieudonne duality `F V = 5 I_2`, has SNF `[0, 1]`, and passes Big-Witt Dwork trace integrality for all `n = 1..12`, yet violates the Hasse bound (`a_5^2 = 25 > 4*5 = 20`). Local Dieudonne duality plus Witt integrality alone therefore cannot replace archimedean positivity (Castelnuovo-Severi / Hasse) in any candidate definition.

## C08: Stepanov-Cartier mod-p^2 cocycle and Babbage crossing

- For `phi_g(x) = x^p + p g(x)` with `p in {3, 5, 7}` and representative degree-preserving lifts `deg(g) <= p`, exact mod-`p^2` verification of `k D^[k](phi_g) == p (k D^[k] g + (-1)^(k-1) x^(p-k))` for `1 <= k < p`.
- Global moment obstruction: `sum_{a<p} a^(k-1) * (k Omega_k(g; a)) == (-1)^k (mod p)`; exhaustively over all `5^3 = 125` degree-`<=2` lifts on `F_5` at `k = 1`, zero lifts vanish on all of `F_5` and every moment equals `-1 mod 5` (T08).
- Babbage unit-promotion crossing: `p^2 | (C(n*p, p) - n)` verified in 24/24 cases for odd `p in {3, 5, 7, 11}`, `n = 1..6`.
- Exact Stepanov radius transition: `v_p(D^[k](x^p)) = v_p(C(p,k)) >= 1` for `1 <= k < p`, dropping to `0` at `k = p`, for `p in {2, 3, 5, 7, 11}`.

## Reproduction

```sh
cd studies/stepanov_big_witt_curvature_abc_shtuka
python3 -I -B verify_stepanov_big_witt_shtuka.py
python3 -I -O -B verify_stepanov_big_witt_shtuka.py
python3 -I -B -W error verify_stepanov_big_witt_shtuka.py
python3 -I -B verify_stepanov_big_witt_shtuka.py --json stepanov_big_witt_shtuka_results.json
```

All three stdout modes exit `0`, write zero bytes to stderr, and are byte-identical (SHA-256 `476a66babdbad6e3190e7f7df8d405e405b5b59d95c09f82f1b909fb3f006311`); the JSON payload is likewise byte-identical across modes (SHA-256 `f5bc68c01dff914ee94762dfe5db0e323e9942ef85dbc196c414c00598baae4c`).

## Scope limits

These are finite exact-arithmetic witnesses over explicitly enumerated curves, primes, matrices, and depth bounds. They do not formalize any result in Lean, do not extend `PlaceLattices.lean` / `AdelicSlope.lean` / `CoreBridge.lean`, and do not prove unrestricted global theorems; each check certifies only the instances it enumerates. Natural formalization targets are the universal `[delta_p, delta_q]` curvature identity (C03), the Witt-carry Wronskian identity (C05), and the Coprime Exact Additivity Theorem (C07).
