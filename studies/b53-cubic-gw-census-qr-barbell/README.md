# From-Scratch B_{53,inf} S_3 Cubic Hecke Surface, Full |D| < 200 Gross-Waldspurger Rank >= 2 Census, and Two-Parameter (q, r) Barbell Ramanujan Phase Diagrams

This folder contains a standalone exact-arithmetic verifier (pure Python standard
library, `int` and `fractions.Fraction` only) that certifies nine finite algebraic
checks (`C01` to `C09`) and fires eight adversarial traps (`T01` to `T08`) covering
three exact theorems:

1. A from-scratch construction of the Brandt matrices of the definite quaternion
   algebra `B_{53,inf} = (-3, -53 / Q)` (discriminant `2809 = 53^2`, class number
   `h = 5`, unit counts `[6,2,2,2,2]`, mass `13/6`, weight matrix
   `W = diag(1,3,3,3,3)`), whose Hecke module splits into the Rank-1 newform `53a1`
   plus an irreducible `S_3` cubic Hecke factor living in the same discriminant-`148`
   totally real cubic field as `B_{41}`.
2. A full `|D| < 200` Gross-Waldspurger optimal-embedding census: on `B_{37}` all six
   vanishing discriminants are certified Rank >= 2 with zero floats via a mod-2
   finite-field obstruction, with explicit ideal-class swaps `[I_k * p_q]` verified;
   on `B_{53}` the genus character at `D = -235` vanishes identically, closing the
   loop with Rank >= 2 certificates on the twists `53a1^(-47)` and `53a1^(-59)`.
3. A two-parameter `(q, r)` generalized barbell Ramanujan phase diagram with exact
   restoration boundaries, an `r <-> q-r` duality, a double-violation false-positive
   trap, and a global `r`-regular bridge window.

Zero floats, zero `float()` calls, zero bare `assert` statements, zero hardcoded
Brandt matrices, stdlib only. Everything below is proved by exact computation inside
the script. Nothing here claims any open global conjecture.

## Files

| File | What it is |
|---|---|
| `verify_b53_cubic_gw_census_qr_barbell.py` | Standalone verifier, stdlib only, zero asserts, zero floats |
| `results.json` | Fresh machine-generated results payload from a clean run |
| `README.md` | This document |

## Reproduce the verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_b53_cubic_gw_census_qr_barbell.py
python3 -I -O -B verify_b53_cubic_gw_census_qr_barbell.py
python3 -I -B -W error verify_b53_cubic_gw_census_qr_barbell.py
```

All three modes return exit code 0, write 0 bytes to stderr, report `9/9 PASS` and
`8/8 FIRED`, and produce byte-identical stdout. Reference receipts:

```text
stdout SHA-256 (all three modes, byte-identical):
e1addc530b3c2d80e17bcbe4f584b4c60d27491022700a32de802579b510818f

verify_b53_cubic_gw_census_qr_barbell.py SHA-256:
1b65f78dbd0f65521f74b8ae73d3748e356949a1fd62ee4252a10272595c6e38

results.json SHA-256 (deterministic across runs):
e69f7e5a5d737badaab2ccc076c1258ec402b6f4e2571378fc3685e15a59f1d1

payload SHA-256 (first 12 hex of canonical JSON): eb61ea54ced1
```

Expected summary line:

```text
B53-CUBIC x GW-MW-CENSUS x QR-BARBELL VERIFIER: PASS
CHECKS: 9/9 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA256_12: eb61ea54ced1
```

## Theorem 1: From-scratch B_{53,inf} splits into 53a1 (Rank 1) plus an S_3 cubic Hecke factor (checks C01-C03, traps T01-T02)

The script builds all `h(53) = 5` maximal-order ideal classes of
`B_{53,inf} = (-3, -53 / Q)` from scratch via an HNF + LLL + LDL^T right-order
breadth-first search, with no hardcoded Brandt matrices. It certifies:

- `disc(O_0) = 2809 = 53^2`, unit counts `[6,2,2,2,2]`, mass `13/6 = (53-1)/24`,
  weight matrix `W = diag(1,3,3,3,3)` self-adjoint (`W B(ell) = B(ell)^T W`), and
  all `B(ell)` commute for `ell in {2,3,5,7,11,53}`.
- The Atkin-Lehner involution is exactly `B(53) = I_5 - 2 Pi_-` with the explicit
  sign convention `B(p)|_cusp = -W_p = a_p`: three fixed orders and one swapped
  pair `{s1, s2}`, and `Pi_-` is an exact rank-1 idempotent projection.
- `charpoly(B_53(ell))` splits as `(x - (ell+1))(x - a_ell(53a1)) P_ell^(3)(x)`.
  Live `F_p` point counts of `53a1: y^2 + xy + y = x^3 - x^2` match
  `a_p in [-1,-3,0,-4,0]` for `p = 2,3,5,7,11` (5/5 live match), and the unweighted
  Mestre-Nagao sum over `p <= 31` equals exactly `-307981/264180 < -1`, consistent
  with Rank 1.
- Each cubic factor `P_ell^(3)` is irreducible over `Q` (Rational Root Theorem) with
  non-square positive discriminant `148 = 4*37` (`ell = 2,3`: `x^3+x^2-3x-1`,
  `x^3-3x^2-x+1`) or `592 = 4*148` (`ell = 5,7,11`), so the cubic Hecke field is
  the smallest non-abelian `S_3` totally real cubic field, of discriminant `148`,
  the same field as the `B_{41}` cubic factor (discriminants `[1,1,4,4,4] * 148`).
- Zero-float exact rational Sturm chains on the squared-root polynomial
  `R(u = x^2)` certify all 3 roots strictly inside `(0, 4*ell)` for
  `ell = 2..11` (15/15 exact bounds), and `det(I_5 - B(ell) u + ell u^2 I_5)`
  factors verbatim over `Z[u]` for `ell = 2,3,5` (Ihara-Bass graph zeta RH on the
  Brandt graph), with the `53a1` Hasse factor satisfying `a_ell^2 < 4*ell`.

Traps: truncating the BFS to one hop stalls at `h = 3`, mass `7/6` with broken row
sums (`T01`); a fake non-Ramanujan cubic `x^3 + x^2 - 8x - 1` with 3 real roots is
caught by the exact Sturm chain (`T02`).

## Theorem 2: Full |D| < 200 Gross-Waldspurger census and zero-float Rank >= 2 certification (checks C04-C06, traps T03-T05)

- On `B_{37,inf}`: across all 33 inert fundamental discriminants `D` in
  `(-200, 0)`, the Eichler optimal-embedding identity `sum_D e_D = 2 h(D)` holds
  exactly (33/33). Exactly 6 discriminants vanish on `37b1`, all with `3 | h(D)`:
  `D in {-23, -31, -59, -87, -116, -199}`. ALL 6/6 are certified Rank >= 2 with
  zero floats: live twist `a_p` match on good primes, trivial torsion (`gcd = 1`
  over `#E(F_p)`), Mazur non-torsion (no small multiple vanishes), and mod-2
  finite-field witnesses proving `P_1`, `P_2`, `P_1 + P_2` are pairwise independent
  in `E(Q)/2E(Q)` (each point shown not to be a double in `E(F_p)` for an explicit
  prime `p`). Explicit new witnesses include `-87` (`u = -8/3, -1594/783`),
  `-116` (`u = 83/16, 355/116`), `-199` (`u = 0, -14190/9751`).
- Explicit ideal-class swaps `[I_k * p_q]` are verified from scratch (7/7): on
  `B_{53}`, `D = -20` (`p_2`), `D = -35` (`p_5`), `D = -88` (`p_11`) swap the two
  Atkin-Lehner-paired classes; on `B_{43}`, `D = -15, -24, -35, -40`. The principal
  ramified ideal `p_5 = (sqrt(-5))` in `Cl(O_{-20})` fixes both classes (`T04`),
  confirming the swap is genuinely non-principal.
- On `B_{53}`: all 31 inert `D` with `|D| < 200` are non-vanishing on the cubic
  surface (31/31; the lone `h = 13` discriminant `D = -191` gives
  `e_D = [6,6,6,4,8]`, not constant), and all 31 on `B_{43}` are non-vanishing on
  the 2D Silver-Ratio surface.
- Closing the genus-character loop on `B_{53}`: `D = -235 = (-47)*5` (`h = 2`)
  gives `e_{-235} = [0,0,0,4,0]`, and the explicit action `[I_3 * p_5] -> [3]*4`
  forces the genus character `e_{-235,chi} = 0` identically. This matches
  zero-float Rank >= 2 certification on both `53a1^(-47)` (`u = -2, -149/4`) and
  `53a1^(-59)` (`u = -19, -17/4`).

Traps: split primes give zero embeddings on `B_{37}` and every inert `D` with
`3` does not divide `h(D)` is non-vanishing (`T03`); the linearly dependent pair `(P_1, 2 P_1)` at
`u = -728/199` on `37b1^(-199)` is rejected across all good primes `p < 120`
(`T05`).

## Theorem 3: Two-parameter (q, r) generalized barbell Ramanujan phase diagrams (checks C07-C09, traps T06-T08)

All graphs are `(q+1)`-regular on `2(q+2)` vertices (two `K_{q+2}` halves joined by
bridges), analyzed with exact integer adjacency spectra and closed-form quotient
matrices.

- Matching-deletion bridges (delete an `r/2`-edge matching inside each half, add
  `r` bridges): restores Ramanujan at `(q,r) = (4,4)` (`I = +17/16`) and `(5,6)`
  (`I = +16/25`), then saturates non-Ramanujan for ALL `q >= 6` even at the maximum
  `r = q+2` (`T08`). The closed form is
  `I_match(q,r) = (-4q^3 + 17q^2 - 22q + 9 + 4r(q-3) + 4r^2) / q^2`.
- Clique-deletion bridges (delete `K_{r+1}` per half, `1 <= r <= q`): obeys the
  exact `r <-> q-r` duality for all `q = 2..9`, restores Ramanujan at `(4,2)`
  (`I = 9/16, S = 3/2, B_0 = 39/16`), and exposes a double-violation false-positive
  trap (`T07`): at `(6,3), (8,4), (9,4)` the naive criterion gives `I > 0`
  (`1/36, 81/64, 160/81`) despite BOTH nontrivial eigenvalues exceeding `2 sqrt(q)`,
  caught by the two-condition criterion `S = 8 - P_1 < 0` and `B_0 < 0`.
- Global `r`-regular bipartite bridges across all `q+2` vertices: the antisymmetric
  eigenvalue is `lam = q+1-2r`, and Ramanujan is restored for EVERY `q >= 2` iff
  `(q+1-2r)^2 <= 4q` (verified for `q = 2..12`).
- Handshaking parity (`T06`): a 1-bridge `(q+1)`-regular graph on `2(q+2)` vertices
  is impossible for all `q = 2..49` (odd degree sum). On `2(q+3)` vertices (even
  `q`), the true 1-bridge barbell has antisymmetric quotient charpoly
  `x^3 - (q-2)x^2 - (3q+1)x - 2`, which keeps `q = 2` Ramanujan (3/3 roots of
  `R(u)` in `(0,8)` by exact Sturm) and fails `q = 4, 6`.

## Proved-vs-conjectural boundary

Every statement above is a finite exact computation certified inside the script:
integer and `Fraction` arithmetic only, no floats, no bare asserts, no hardcoded
Brandt matrices. The Rank >= 2 certifications are unconditional lower bounds
(explicit independent non-torsion points plus mod-2 independence witnesses); they
do not claim exact ranks. The Gross-Waldspurger vanishing conclusions are certified
for the listed finite discriminants only.
