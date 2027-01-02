# Rank >= 2 Mordell-Weil Certification on 37b1 Twists, All-q Barbell Ramanujan Threshold, and Universal Confluent Jordan Hankel Laws

This folder contains a standalone exact-arithmetic verifier (pure Python standard
library, `int` and `Fraction` only) that certifies nine finite algebraic checks
(`C01` to `C09`) and fires eight adversarial traps (`T01` to `T08`) covering
three exact theorems:

1. Zero-float Rank >= 2 Mordell-Weil certification for three quadratic twists of
   the elliptic curve `37b1`, predicted by the `B_{37}` Gross-Waldspurger
   optimal-embedding engine, plus Rank >= 1 and Rank-0 controls.
2. An exact all-`q` parametric `(q+1)`-regular barbell family with a sharp
   Ramanujan threshold proving both `q = 2` and `q = 3` are strictly Ramanujan
   while every `q >= 4` fails.
3. A universal all-`(m_r)` confluent Jordan Hankel determinant law with exact
   Sato-Tate finite-`N` sandwich bounds.

Zero floats, zero `float()` calls, zero bare `assert` statements, stdlib only.
Everything below is proved by exact computation inside the script. Nothing here
claims any open global conjecture; the proved-vs-conjectural boundary is stated
explicitly at the end.

## Files

| File | What it is |
|---|---|
| `verify_rank2_twists_barbell_confluent_hankel.py` | Standalone verifier, stdlib only, zero asserts, zero floats |
| `results.json` | Fresh machine-generated results payload from a clean run |
| `README.md` | This document |
| `SHA256SUMS.txt` | SHA-256 digests of all files in this folder |

## Reproduce the verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_rank2_twists_barbell_confluent_hankel.py
python3 -I -O -B verify_rank2_twists_barbell_confluent_hankel.py
python3 -I -B -W error verify_rank2_twists_barbell_confluent_hankel.py
```

All three modes must return exit code 0, write 0 bytes to stderr, and produce
byte-identical stdout. Reference stdout SHA-256:

```text
042ce2b6f2494c4038441f056de6d66440b4684143130de4629579aca1e2d088
```

Expected summary line:

```text
CHECKS: 9/9 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA256_12: 9da7a4d4fbcf
```

The script also writes `results.json` next to itself; repeated runs produce a
byte-identical file (SHA-256
`3f3040b2cfc935be70ea35ca6c8765f42f3cd89e5326052edbd296c7d9dac755`).

## Verify file integrity

```sh
sha256sum -c SHA256SUMS.txt
```

## Exact contents

### Theorem 1 (C01, C02, C03, T01, T02): zero-float Rank >= 2 Mordell-Weil certification on 37b1 twists

The `B_{37}` Gross-Waldspurger optimal-embedding engine predicts analytic
rank >= 2 for the quadratic twists `37b1^(D)` at `D in {-23, -31, -59}` (root
number `+1` with vanishing special-cycle pairing). The script certifies this
with zero floats, using only exact rational arithmetic and finite-field point
counts:

- **Exact twist models (C01).** Live `F_p` point counts (`p = 5..23`) verify
  `a_p(E^(D)) = (D/p) a_p(E)` on `37b1^(D): Y^2 = X^3 + 4D X^2 - 368 D^2 X - 3184 D^3`
  (`D in {-23,-31,-59,-8}`) and `37a1^(D): Y^2 = X^3 - 16 D^2 X + 16 D^3`
  (`D in {-15,-3,5}`), and certify `E^(D)(Q)_tors = {O}` via exact
  `gcd(|E^(D)(F_p)|) = 1` on all seven curves. Trap `T01` fires: the wrong-sign
  twist `+23` fails the `a_p` identity at `p = 7, 11, 19`.
- **Rank >= 2 via a 3-line mod-2 obstruction (C02, C03).** If
  `E(Q)_tors = {O}` and points `P_1, P_2, P_1 + P_2` are all outside `2 E(F_p)`
  at explicit good primes, then `m P_1 + n P_2 = O` is impossible for coprime
  `(m, n)`, so `P_1, P_2` are independent of infinite order:
  - `37b1^(-23)`: `P_1 = (368, 2116)` (`u = -4`), `P_2 = (-3496/25, 979708/125)`
    (`u = 38/25`), witnesses `p = (5, 17, 5)`; the third point `u = 109/36` is
    exactly `2 P_1 - P_2`.
  - `37b1^(-31)`: `P_1 = (248, 3844)` (`u = -2`), `P_2 = (1953/4, 24025/8)`
    (`u = -63/16`), witnesses `p = (19, 5, 5)`; `u = -132/31` is exactly
    `2 P_1`.
  - `37b1^(-59)`: `P_1 = (-1180, 13924)` (`u = 5`), `P_2 = (243788/289, 11682236/4913)`
    (`u = -1033/289`), witnesses `p = (5, 19, 5)`; `u = -4493/59` is exactly
    `2 P_1`.

  Non-torsion is also verified directly across all Mazur orders
  `k in {1..10, 12}`. Trap `T02` fires: the linearly dependent pair
  `(P_1, 2 P_1)` on `37b1^(-31)` finds zero mod-2 witnesses across all good
  primes `p < 150`, so the certifier correctly rejects dependence.
- **Controls (C03).** `37a1^(-15)` (root number `-1`) has the exact integral
  point `P = (-20, 100)` with `2P = (184, 2348)` and trivial torsion, certifying
  Rank >= 1. The Rank-0 controls `37b1^(-8)`, `37a1^(-3)`, `37a1^(+5)` yield
  zero points in a bounded exact rational search, consistent with nonvanishing
  Gross-Waldspurger genus-character periods.

### Theorem 2 (C04, C05, T03, T04): all-q parametric barbell family and the sharp q >= 4 Ramanujan threshold

For every `q` the script builds the explicit `2(q+2)`-vertex `(q+1)`-regular
barbell (two copies of `K_{q+2}` minus an edge, joined by two bridges) and
verifies, for all `q in {2..9, 11, 13}`:

- **Full spectrum (C04).** The adjacency traces `Tr(A^k)`, `k = 1..4`, match the
  exact analytic spectrum `{(q+1)^1, 1^1, (-1)^(2q), roots of x^2 - (q-2)x - (3q-1)}`,
  and the 2-dimensional antisymmetric quotient acts as
  `M_q = [[-1, q], [2, q-1]]`.
- **Closed-form laws (C05).** With `p_1 = (q^2 + 2q + 2)/q` and
  `q_1 = (3q-1)^2/q^2` the two-sided uniform measure on squared normalized roots
  gives exact rational laws
  `I(q) = -(q-1)(4q^2 - 13q + 1)/q^2`,
  `B_0(q) = (-q^4 + 18q^2 - 12q - 2)/(2q^2)`, and
  `det H_1(q) = -(q-1)(q-2)^2(q+8)(3q-1)^2(4q^2 - 13q + 1)/(4q^5)`.
- **Sharp threshold.** The continuous critical point is
  `q_crit = (13 + sqrt(153))/8 ~ 3.1712`, the unique root of `4q^2 - 13q + 1`.
  Hence BOTH `q = 2` (`I = 9/4 > 0`, `B_0 = 15/4 > 0`, with the `det H_1 = 0`
  Dirac collapse of trap `T04`) AND `q = 3` (`I = 4/9 > 0`, `B_0 = 43/18 > 0`,
  `det H_1 > 0`) are strictly Ramanujan, while EVERY `q >= 4` breaks both the
  Ihara RH boundary and the degree-0 Hankel sign (`I(4) = -39/16`,
  `B_0(4) = -9/16`; `I(5) = -144/25`, `B_0(5) = -237/50`), certified by the
  algebraic shift identities `4q^2 - 13q + 1 = 4(q-4)^2 + 19(q-4) + 13 >= 13`
  and `q^4 - 18q^2 + 12q + 2 = (q-4)^4 + 16(q-4)^3 + 78(q-4)^2 + 124(q-4) + 18 >= 18`.
  Trap `T03` fires: the naive "all `q >= 3` non-Ramanujan" claim is refuted by
  the strictly Ramanujan `q = 3` barbell.

### Theorem 3 (C06, C07, C08, C09, T05..T08): universal confluent Jordan Hankel law and Sato-Tate sandwich bounds

- **Universal all-`(m_r)` law (C06).** For `mu_k = sum_r P_r(k) lam_r^k` with
  `deg P_r = m_r - 1`, leading coefficient `c_r`, and `M = sum m_r`:

  ```text
  det H_M(mu) = (prod_r (-1)^binom(m_r,2) ((m_r-1)!)^{m_r} c_r^{m_r} lam_r^{m_r(m_r-1)})
                * prod_{i<j} (lam_i - lam_j)^{2 m_i m_j}
  ```

  verified exactly for `m = 3` and `m = 4` (strictly invariant to all
  lower-degree polynomial terms, e.g. `a`-invariance for `(a+k)^2` at
  `a in {0, 1, 5/2}`), for mixed multiplicities `(3,2)` and `(3,2,1)`, and for
  general quadratics scaling strictly as `c_2^6`. Trap `T05` fires: the
  sub-maximal `det H_5` depends on `a` (non-invariance boundary). Trap `T06`
  fires: degree-drop `c_2 = 0` collapses `det H_5 = 0` and an oversized `H_7`
  on an `M = 6` spectrum vanishes.
- **Cyclic degenerate spectrum (C07).** On the cyclic 4th roots
  `{1/2, i/2, -1/2, -i/2}` with `m = 3` (`M = 12`), `det H_12 = -2^-48`
  exactly, and the Hankel system recovers the characteristic polynomial
  `(x^4 - 1/16)^3` coefficient-by-coefficient; direct recovery of
  `((x - 1/2)(x + 1/3))^3` and `(x - 1/2)^3 (x + 1/3)^2` also verified. Trap
  `T07` fires: `det H_1..H_4 = 0` and `det H_13 = 0` (sub-threshold blindness
  and oversize collapse).
- **Exact Sato-Tate finite-N sandwich (C08, C09).** A closed-form block-Laplacian
  inverse of the Sato-Tate Toeplitz matrix `G_N^(ST)` is verified exactly
  (`G_N * G_N^{-1} = I`) for all `N = 2..16`, giving
  `x_*^(ST)(2) - 4 = 2/w` (exact `N = 2` equality) and, for all `N = 3..16` and
  `w in {1/5, 1, 5}`,

  ```text
  1/(w q_UU_tilde(N)) < x_*^(ST)(N) - 4 < 1/(w Q_odd(N)) < 1440/(w N^5)
  ```

  with monotone relative gap `< 4.34%` at `N = 16`, backed by exact algebraic
  excess polynomials proving `Q_odd(N) > N^5/1440` for every integer `N >= 2`
  (even: `10N^4 + 35N^3 + 50N^2 + 24N > 0`; odd, shifted `s = N - 3`:
  `10s^4 + 150s^3 + 830s^2 + 1979s + 1677 >= 1677 > 0`), verified for
  `N = 2..100`. Trap `T08` fires: the `N = 2` boundary is an exact equality
  (not strict), and the inverted bound fails for all `N = 3..16`.

## Proved vs conjectural boundary

Proved here, by exact computation: the twist `a_p` identities and trivial
torsion on the seven curves listed; Rank >= 2 for `37b1^(-23,-31,-59)` and
Rank >= 1 for `37a1^(-15)` via the mod-2 obstruction (this is a rigorous lower
bound on Mordell-Weil rank, not an analytic-rank computation); the barbell
spectrum, closed forms, and the `q >= 4` failure with `q = 2, 3` strictly
Ramanujan; the confluent Hankel determinant identity on all tested spectra; and
the finite-`N` Sato-Tate sandwich for `N = 2..16`.

Not claimed: that `P_1, P_2` generate the full Mordell-Weil group (saturation
and regulator/BSD comparison remain open), that the bounded search proves
Rank 0 for the controls (it is consistent evidence only), any statement about
`q` outside the tested finite set beyond the parametric closed forms, and any
global Riemann hypothesis.
