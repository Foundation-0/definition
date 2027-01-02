# Gross-Waldspurger Special Cycles on B_{37,inf}, From-Scratch B_{43,inf} Silver-Ratio Surface, and Ihara-Bass Ramanujan Graph Zeta RH

This folder contains a standalone exact-arithmetic verifier (pure Python standard
library, `int` and `Fraction` only) that certifies eight finite algebraic checks
(`C01` to `C08`) and fires eight adversarial traps (`T01` to `T08`) covering
Gross-Waldspurger optimal-embedding special cycles and signed genus characters on
`B_{37,inf}`, a from-scratch `B_{43,inf}` Brandt system with a `Q(sqrt(2))`
silver-ratio abelian surface inside `J_0(43)`, and exact Ihara-Bass graph zeta
function Riemann hypotheses across the Brandt graphs `B_{11}`, `B_{23}`, `B_{37}`,
`B_{43}`.

Zero hardcoded Brandt matrices or embedding counts: every maximal order, right
ideal class, unit count, Brandt matrix, Atkin-Lehner involution, optimal
embedding count, and Ihara-Bass determinant polynomial is computed from scratch
via exact integer HNF, rational LLL reduction, and `LDL^T` quadratic-form
enumeration. Zero floats, zero `float()` calls, zero bare `assert` statements.

Everything below is proved by exact computation inside the script. Nothing here
claims any open global conjecture; the proved-vs-conjectural boundary is stated
explicitly at the end.

## Files

| File | What it is |
|---|---|
| `verify_gross_waldspurger_b37_b43_ihara.py` | Standalone verifier, stdlib only, zero asserts, zero floats |
| `results.json` | Fresh machine-generated results payload from a clean run |
| `README.md` | This document |
| `SHA256SUMS.txt` | SHA-256 digests of all files in this folder |

## Reproduce the verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_gross_waldspurger_b37_b43_ihara.py
python3 -I -O -B verify_gross_waldspurger_b37_b43_ihara.py
python3 -I -B -W error verify_gross_waldspurger_b37_b43_ihara.py
```

All three modes must return exit code 0, write 0 bytes to stderr, and produce
byte-identical stdout. Reference stdout SHA-256:

```text
4eed13be9d98b000c1f34d072be30ede2b7cb19606b55050cfd8137a15b19530
```

Expected summary line:

```text
CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA256_12: d828ddd01c9e
```

The script also writes `results.json` next to itself; repeated runs produce a
byte-identical file (SHA-256
`22a2f17f2c003a6b37d880fa6ecf62183a2f554ee822c898f44e64e5ab42da18`).

## Verify file integrity

```sh
sha256sum -c SHA256SUMS.txt
```

## Exact contents

### C01 and C02: Gross-Waldspurger optimal embeddings e_D on B_{37,inf}, rank >= 2 twists of 37b1, and signed genus characters activating 37a1

The `B_{37,inf}` Brandt system (class number `h(37) = 3`, units `[2,2,2]`,
Atkin-Lehner `B(37)` fixing one class and swapping two) is recomputed from
scratch. For each of the nine inert fundamental discriminants
`D in {-8,-15,-19,-20,-23,-24,-31,-35,-59}` (those with `(D/37) = -1`), the
script counts optimal embeddings `e_D` of the quadratic order of discriminant
`D` into each of the three right maximal orders, and certifies:

- `B(37) e_D = +e_D` for all nine `D` (the special cycle is Atkin-Lehner fixed),
- the Eichler class-number identity `sum(e_D) = 2 h(D)` with
  `h(D) = 1,2,1,2,3,2,3,2,3`,
- `<e_D, v_37a1> = 0` for every inert `D < 0`: since `chi_D(-1) = -1`, the root
  number `eps(E^(D)) = chi_D(-37) eps(E) = +eps(E)` is preserved, so the twist
  `37a1^(D)` stays odd rank (analytic rank >= 1) and the Gross-Waldspurger
  period vanishes,
- `<e_D, v_37b1> = +-4` (square 16, nonzero) for `D in {-8,-15,-19,-20,-24,-35}`,
  while `<e_D, v_37b1> = 0` exactly at `D in {-23,-31,-59}` (where
  `e_D = [2,2,2]`, `h(D) = 3`), despite root number `+1`. By Waldspurger's
  formula this forces `ord_{s=1} L(37b1^(D), s) >= 2`: analytic rank >= 2 twists
  of the rank-0 curve `37b1` are discovered at `D = -23, -31, -59`.

For the five split discriminants `D in {-3,-4,-7,-11,-40}` (`(D/37) = +1`), the
embedding count is exactly `[0,0,0]` (local obstruction; trap `T01`).

C02: on the four `h(D) = 2` inert factorizations `D = d_1 d_2`
(`-15 = (-3)(5)`, `-20 = (-4)(5)`, `-24 = (-3)(8)`, `-35 = (-7)(5)`), the cycle
`e_D = [0,2,2]` splits across the two swapped ideal classes. Weighting by the
nontrivial genus character `chi` gives the signed cycle `e_{D,chi} = [0,2,-2]`
with `B(37) e_{D,chi} = -e_{D,chi}`, activating `<e_{D,chi}, v_37a1> = 4`
(normalized period `8 != 0`, so both twists `37a1^(d_1)`, `37a1^(d_2)` have
root number `+1` and nonvanishing central value) while
`<e_{D,chi}, v_37b1> = 0`.

### C03 and C04: from-scratch B_{43,inf} (rank-1 43a1 plus the Q(sqrt(2)) silver-ratio surface of J_0(43))

Exact HNF + LLL + `LDL^T` enumeration on the maximal order `O_0` of
`B_{43,inf} = (-1, -43 / Q)` certifies `det(G_Trd) = 1849 = 43^2`, class number
`h(43) = 4`, unit counts `[4,2,2,2]`, and Eichler mass `7/4 = (43-1)/24`. The
weighted symmetry `W = diag(1,2,2,2)` makes every Brandt matrix `B(ell)`
self-adjoint, and all `B(ell)` commute pairwise.

`B(43)` is an involution fixing two classes and swapping two; the script proves
`B(43) = I_4 - 2 Pi_-`, the reflection through the rank-1 projector onto the
`43a1` eigenvector `v_43a1`, and that Gross-Waldspurger zero-forcing holds on
both `F_43`-rational basepoints. All six live `F_ell` point counts
(`ell = 2,3,5,7,11,13`, traces `-2,-2,-4,0,3,-5`) of the rank-1 curve
`43a1: y^2 + y = x^3 + x^2` match the Brandt eigenvalues exactly, and the
Mestre-Nagao sum is exactly `-5531/2145 < -5/2` (rank-1 bias).

C04: for each `ell`, the degree-4 charpoly of `B(ell)` factors exactly as
`(x - (ell+1))(x - a_ell)(x^2 - s1 x + s2)` where the quadratic factor has
discriminant `8 k^2` or `2 k^2`, so the remaining two-dimensional factor lives
strictly in `Q(sqrt(2))`: an exact silver-ratio abelian surface inside
`J_0(43)`. At `ell = 2, 3` the factor is exactly `x^2 - 2`. All six primes
satisfy the exact rational RP inequalities `8 - P1 > 0` and
`16 - 4 P1 + Q1 > 0`, and two-sided Hasse-Weil Hankel determinants are positive
through degree 4. Power traces of `B(2) + I_4` restricted to the surface equal
the Pell-Lucas numbers `Q_k = (1+sqrt2)^k + (1-sqrt2)^k`:
`[2, 2, 6, 14, 34, 82, 198, 478]` for `k = 0..7`.

C07: optimal embeddings into the four right orders of `B_{43,inf}` certify
`e_{-4} = [2,0,0,0]` with Eichler mass `1/2` (the unique 4-unit order) and
`e_{-11} = [0,0,0,2]` with mass `1`, while the split discriminant `D = -7`
(`(-7/43) = +1`) gives `[0,0,0,0]`. The algebra also splits exactly as
`M_2(F_13)`: all 16 basis products match under the explicit mod-13
representation (rank 4).

### C05: exact Ihara-Bass Ramanujan graph zeta RH across B_11, B_23, B_37, B_43

For each `ell in {2,3,5}` and each of the four Brandt graphs (12 graphs total),
the script computes the exact `Z[u]` determinant
`det(I - B(ell) u + ell u^2 I)` by permutation expansion and certifies it
factors as `(1-u)(1-ell u)` times cuspidal polynomials whose zeros all lie
exactly on `|u| = ell^{-1/2}` (strict graph RH): elliptic factors
`1 - a u + ell u^2` with `a^2 < 4 ell` for `B_11`, `37a1`, `37b1`, `43a1`, and
quartic surface factors with exact RP inequalities for the `J_0(23)`
golden-ratio and `J_0(43)` silver-ratio surfaces.

Trap `T05` fires the converse direction: an explicit 14-vertex connected
6-regular barbell graph (two copies of `K_7` minus an edge joined by two
bridges) has exact antisymmetric quotient `[[-1,5],[2,4]]` with charpoly
`x^2 - 3x - 14`, whose root `(3+sqrt(65))/2 > 2 sqrt(5)` breaks the Ihara
graph RH in exact `Q` (`16 - 4 P1 + Q1 = -144/25 < 0`) and flips the two-sided
Hankel determinant negative at degree 0 (`B_0 = -237/50 < 0`).

### C06 and C08: Hankel positivity, Mestre-Nagao, and the unified registry

Two-sided Hasse-Weil Hankel determinants are strictly positive for `43a1`
(degrees 0..3) and for the `Q(sqrt(2))` surface of `J_0(43)` (degrees 0..4),
and the Mestre-Nagao rank bias on `43a1` is exactly `-5531/2145`. C08 registers
the full tower: `B_11` (rank-0 `11a1`), `B_23` (golden-ratio `Q(sqrt(5))`
surface of `J_0(23)`), `B_37` (rank-1 `37a1` vs rank-0 `37b1` with rank >= 2
twists at `D = -23,-31,-59` and genus cycles), `B_43` (rank-1 `43a1` plus
silver-ratio `Q(sqrt(2))` Pell-Lucas surface of `J_0(43)`), all obeying strict
Ihara graph RH.

### Adversarial traps (T01 to T08, all 8 fired)

- `T01`: split discriminants give exactly zero embeddings (`5/5`).
- `T02`: inert `D < 0` with trivial character never activates `37a1` (`9/9`
  have `<e_D, v_37a1> = 0`); a nontrivial genus character is required.
- `T03`: omitting the split prime `7` truncates `B_{43,inf}` to `h = 3`, mass
  `5/4 != 7/4`, and `B(2)` row-0 sum `1 != 3`.
- `T04`: the raw (unweighted) `B_{43}(2)` is asymmetric, and the ramified
  prime `ell = 43` has a rank-2 nilpotent radical with `I_43^2 = 0` mod 43.
- `T05`: the 14-vertex 6-regular non-Ramanujan barbell breaks Ihara graph RH
  (`-144/25`) and two-sided Hankel positivity (`-237/50`).
- `T06`: a non-`B(43)`-fixed basepoint breaks Gross-Waldspurger zero-forcing on
  `43a1` (spurious weighted pairing `2 != 0`).
- `T07`: the wrong sign `-ell u^2` in the Ihara-Bass determinant destroys the
  Eisenstein pole at `u = 1` (`-4 != 0`).
- `T08`: the single prime `a_11 = +3 > 0` on `43a1` inverts the Mestre-Nagao
  rank sign vs the cumulative `-5531/2145 < -5/2`.

## Scope and provenance

All matrices, orders, embedding counts, and determinant polynomials are derived
from scratch inside the script from the quaternion algebra presentations; the
only external inputs are the standard fundamental-discriminant class numbers
`h(D)` used as cross-checks and the live `F_ell` point counts of `43a1` used as
independent eigenvalue targets. The rank >= 2 conclusion for the twists
`37b1^(-23)`, `37b1^(-31)`, `37b1^(-59)` is an exact consequence of Waldspurger's
formula applied to the certified vanishing `<e_D, v_37b1> = 0` at root number
`+1`; exhibiting explicit Mordell-Weil generators on those twists remains open.
No open global conjecture (RH, GRH, BSD) is claimed or used.
