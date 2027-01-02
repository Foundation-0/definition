# Quaternionic Rosati Sato-Tate Stepanov R_abs Motives Razor

This folder contains a standalone exact-arithmetic verifier (pure Python standard
library, `int` and `Fraction` only) that certifies eight finite algebraic checks
(`C01` to `C08`) and fires eight adversarial traps (`T01` to `T08`) covering
supersingular quaternion orders, Brandt matrices, two-sided Sato-Tate Hankel
bounds, Stepanov Hasse-derivative auxiliary polynomials, and 2-adic `R_abs`
matrix identities.

Everything below is proved by exact computation inside the script. Nothing here
claims any open global conjecture; the proved-vs-conjectural boundary is stated
explicitly at the end.

## Files

| File | What it is |
|---|---|
| `verify_quaternionic_rosati_satotate_stepanov_motives_razor.py` | Standalone verifier, stdlib only, zero asserts, zero floats |
| `results.json` | Fresh machine-generated results payload from a clean run |
| `README.md` | This document |
| `SHA256SUMS.txt` | SHA-256 digests of all files in this folder |

## Reproduce the verification

Requires Python 3. Uses only the standard library.

```sh
python3 -I -B verify_quaternionic_rosati_satotate_stepanov_motives_razor.py
python3 -I -O -B verify_quaternionic_rosati_satotate_stepanov_motives_razor.py
python3 -I -B -W error verify_quaternionic_rosati_satotate_stepanov_motives_razor.py
```

All three modes must return exit code 0, write 0 bytes to stderr, and produce
byte-identical stdout. Reference stdout SHA-256:

```text
53f0781daeef307b4ad98a92654e9e7763f865838861860f414af7a3bc0e6c31
```

Expected summary line:

```text
CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA256_12: 2a2bfcb679b2
```

## Verify file integrity

```sh
sha256sum -c SHA256SUMS.txt
```

## Exact contents

### C01: Supersingular maximal orders and Rosati positivity

For `p` in `{2, 3, 5, 7, 11, 29}` the script builds explicit Hurwitz (`p = 2`)
and Pizer maximal orders `O` inside the definite quaternion algebra
`B_{p,inf} = (-q, -p / Q)` with `(q, p)` = `(1,1)`, `(1,3)`, `(3,5)`, `(1,7)`,
`(1,11)`, `(3,29)`. For each order it verifies, over exact rationals:

- closure under multiplication (all 16 basis products have integral coordinates),
- positive-definiteness of the Rosati trace Gram matrix
  `G_Trd[r][s] = Trd(e_r * conj(e_s))` by Sylvester's criterion,
- exact reduced discriminant `det(G_Trd) = p^2` (values `4, 9, 25, 49, 121, 841`),
- the Eichler-Deuring supersingular mass formula
  `sum_E 1/|Aut(E)| = (p - 1)/24`,
- direct unit counts `Nrd = 1`: 24 units at `p = 2`, 12 at `p = 3`, 4 at `p = 7`.

### C02: Split-vs-ramified RNS obstruction

For all 6 orders at split primes `ell` in `{13, 17}` (12/12 pairs) the script
constructs an explicit algebra isomorphism
`Phi_ell: O (x) F_ell -> M_2(F_ell)` preserving all 16 basis products, with
`det == Nrd`, `tr == Trd`, and full rank 4. It then recovers the exact integer
quaternion product `[11, -2, 4, 3]` of `alpha = 2 + 3i - j + k` and
`beta = 1 - 2i + 2j - k` by 2x2 matrix arithmetic mod 13 and mod 17 plus CRT
reconstruction mod 221.

Trap `T01`: at the ramified prime `ell = p` (all 6/6 primes) the rank of
`G_Trd mod p` collapses from 4 to 2 and the 2-dimensional kernel `I_p`
satisfies `I_p^2 = 0` in `O/pO`, a non-semisimple Jacobson radical that
obstructs any `M_2(F_p)` splitting exactly at `p`.

Trap `T02`: the non-maximal Lipschitz order `Z[1, i, j, k]` at `p = 2` inflates
`det(G_Trd)` to `16 != 4` and drops the unit count from 24 to 8.

### C03: Two-sided Sato-Tate Hankel boundary

With Catalan moments `C_k` of the Sato-Tate measure on `[0, 4]` (shifted
trace `x_q = 2 + a_q/sqrt(q)`), the script verifies four exact Hankel
determinant laws for `d = 0..8`:

- `det H_d(C) = 1` (unshifted),
- `det H_d(L C) = 1` where `LC_k = C_{k+1}` (lower wall `x >= 0`),
- `det H_d(R C) = 2d + 3` where `RC_k = 4 C_k - C_{k+1}` (upper wall `x <= 4`),
- `det H_d(B C) = d + 2` where `BC_k = 4 C_{k+1} - C_{k+2}` (two-sided wall
  `x(4 - x) >= 0`, i.e. the Hasse-Weil bound `|a_q| <= 2 sqrt(q)`).

It also computes live Frobenius traces `a_q` of `E_11a1`
(`y^2 + y = x^3 - x^2 - 10x - 20`) for `q` in `{2, 3, 5, 7, 13, 17, 19, 23}`
and confirms `a_q^2 < 4q` for all of them.

Trap `T03`: injecting a mass `eps = 1/1000` atom at `x_0 = 9/2 > 4` (upper
violation) or `x_0 = -1/2 < 0` (lower violation) leaves every unshifted
`det H_d(mu) > 0` while the two-sided determinant `det H_d(B mu)` flips
strictly negative at finite degree on BOTH sides (first flip at `d = 4` above
and `d = 5` below). The unshifted Hankel determinants miss both violations.

### C04: Brandt matrices at p = 11 and Jacquet-Langlands

From norm enumeration on the two maximal orders in `B_{11,inf}` (`O1` with
4 units, `O2` with 6 units, mass `1/4 + 1/6 = 10/24 = (11-1)/24`) the script
builds exact Brandt matrices:

```text
B(2) = [[1, 2], [3, 0]]    B(3) = [[2, 2], [3, 1]]    B(5) = [[4, 2], [3, 3]]
```

It verifies `W`-self-adjointness for `W = diag(3, 2)`, pairwise Hecke
commutativity, row sums `ell + 1`, and that the second eigenvalues
`(-2, -1, +1)` equal the live `E_11a1` traces `a_2, a_3, a_5` exactly.

Trap `T04`: dropping the weight `W` breaks symmetry (`2 != 3` off-diagonal),
and mistaking the Eisenstein eigenvalue `3` for `a_2` violates the Hasse bound
(`3^2 = 9 > 8 = 4*2`, while the true `(-2)^2 = 4 < 8`).

### C05: Exact 2x2 R_abs over F_2[eta]/(eta^2)

Over the dual numbers `F_2[eta]/(eta^2)` the matrices

```text
F = [[1, 0], [eta, 0]]    V = [[0, 0], [0, 1]]    d = [[eta, 1], [0, 0]]
```

satisfy all six global identities: `FV = 0`, `dF = 0`, `Vd = 0`,
`FdV = d + eta*I_2`, `d^2 = eta*d != 0`, `d^3 = 0`, with `V^2 = V` and
`F^2 = F` idempotent, plus the Witt ghost-coordinate torsion check
`FV = p` with `V(1)_0 = 0` for `p` in `{2, 3, 5}`.

Trap `T05`: an exhaustive 256-pair search (all `F`, `d` compatible with a
nilpotent Jordan-block `V`, `V^2 = 0`) finds zero solutions of
`FdV = d + eta*I` with `d^2 != 0`, matching the 3-line algebraic proof that
nilpotent `V` forces `d = eta*I` and hence `d^2 = 0`.

### C06: Stepanov Hasse-derivative auxiliary polynomials

From scratch (finite-field linear algebra only, no use of the point set during
construction) the script builds nonzero Stepanov auxiliary polynomials for the
supersingular curve `E: y^2 = x^3 + x`:

- over `F_11`: `deg Phi = 30`, Hasse vanishing order `>= 3` on all points of
  `S_+`, giving the nontrivial bound `|S_+| <= 10 < 11`;
- over `F_19`: `deg Phi = 50`, order `>= 3`, giving `|S_+| <= 16 < 19`.

Trap `T06`: on `g(x) = x^p - 1` over `F_p` (`p = 7, 11`) the ordinary derivative
collapses identically (`g' = 0` in characteristic `p`) while Hasse divided
powers isolate `D^(p)(g) = 1 != 0` exactly.

### C07: Absolute-shtuka monoid, Lie commutation, additive height

The script verifies the power-map monoid law `psi_m o psi_n = psi_{mn}`, the
Lie-lift flow commutation `tau_n o Phi_s = Phi_{ns} o tau_n` with additive
dilation `tau_n(w) = n*w`, a completely additive prime height
`f(n) = sum_p v_p(n)/(p-1)` checked on all `20 x 20` products, and exact
rational Taylor brackets for the fixed-point equations `e^{(n-1) w_n} = n`:
`w_2` in `(693147/10^6, 693148/10^6)` and `w_3` in `(549306/10^6, 549307/10^6)`.

Trap `T07`: characteristic-0 power maps are non-additive
(`(1+1)^n != 1^n + 1^n` for `n = 2, 3, 5, 7`) while characteristic-`p`
Frobenius is additive (`(a+b)^p = a^p + b^p mod p`).

### C08: Scope registry

`C08` aggregates the seven checks and lists, in the results payload, the open
conjectures explicitly NOT claimed proved.

Trap `T08` (honest scope limit): a mass `10^-6` outlier at `x_0 = 5 > 4` stays
strictly positive in `det H_d(B mu)` for all `d = 0..4` and only flips negative
at `d = 6`. Finite Hankel moments alone cannot certify a global bound; this is
why the study claims only finite operator identities.

## Trap summary

| Trap | What it certifies |
|---|---|
| `T01` | Ramified prime `ell = p`: rank drop 4 to 2 and nilpotent radical `I_p^2 = 0` (6/6 primes) |
| `T02` | Non-maximal Lipschitz order: `det = 16 != 4`, units 8 vs 24 |
| `T03` | Two-sided razor flips negative on both `x_0 > 4` and `x_0 < 0` while unshifted Hankel stays positive |
| `T04` | Unweighted Brandt asymmetry and Eisenstein-eigenvalue Hasse violation |
| `T05` | Nilpotent-`V` Fitting no-go: 0 of 256 pairs admit `d^2 != 0` |
| `T06` | Ordinary derivative collapse vs exact Hasse divided powers at `deg >= p` |
| `T07` | Char-0 non-additivity vs char-`p` Frobenius additivity |
| `T08` | Finite-moment blindness: `eps = 10^-6` leak at `x_0 = 5` undetected through `d = 4`, caught at `d = 6` |

## Honest scope limits

Proved here (exact, finite, machine-checked): maximal-order Rosati
discriminants `det = p^2` and the mass formula for `p <= 29`; the
split-vs-ramified `M_2(F_ell)` dichotomy with the `I_p^2 = 0` obstruction; the
two-sided Catalan Hankel identity `det H_d(B C) = d + 2` and its violation
detector; the `p = 11` Brandt-Hecke match to `E_11a1`; the 2x2 `R_abs`
realization and the nilpotent-`V` no-go; finite-field Stepanov Hasse bounds at
`p = 11, 19`; shtuka monoid/flow commutation and the additive height.

NOT claimed proved (open): the global Riemann hypothesis over `Q`, the ABC
conjecture and effective Vojta inequalities, 3D Navier-Stokes global
regularity, and unconditional motivic RH / Birch-Swinnerton-Dyer. Trap `T08`
quantifies exactly why finite moment data cannot settle these.
