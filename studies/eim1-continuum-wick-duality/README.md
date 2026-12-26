# Continuum Wick Duality and Extranumeric Pattern Audit

Pure Python standard-library verifier testing discrete-to-continuum algebraic bridges and candidate extranumeric patterns against matched permutation and synthetic nulls with Holm-Bonferroni correction (`m = 21`, `alpha = 0.05`). Zero GPU, zero Lean build, zero downloads, and zero bare `assert` statements.

## Structural invariants proved (exact rational and integer)

- **Wick-rotated dispersion duality (section `A4`):** rotation `u -> i*u` unifies the elliptic Steklov ratio `(u/sin u)^2 = 1 + u^2/3 + ...` (decreasing to `1` across `N = 10..200`) with the hyperbolic bounded-queue ratio `kappa*(u/sinh u)^2 = kappa*(1 - t_0^2/(12 B^2))` (increasing to `kappa = 1.5441386524` across `B = 2..64`, `B^4` remainder `-0.08533..-0.07502`).

- **`p`-adic Lucas lifting-the-exponent tower (section `A1`):** across `2,160/2,160` checks (`p in {2..23}`, `n <= 240`), `p | g_n` iff `tau(p) | n` and `v_p(g_n) = v_p(g_{tau(p)}) + v_p(n / tau(p))` (`g_24 = 144 = 2^4 * 3^2`; `m = 2` gives `27720`).

- **Fibonacci and silver-unit transfers (section `A2`):** exact round-robin count `F_{n+1}` for `n <= 14` (Cassini `(-1)^{n+1}`) and `P_2(z) = z^2 - 6z + 1` yielding `lambda_2 = delta_S^2`.

- **Kirchhoff vs 4-point tree dichotomy (section `A3`):** tree `K_{1,3}` has grounded Laplacian determinant `det L = 1` iff 4-point tie `[3, 3, 3]`, while 4-cycle `C_4` has `det L = 4` iff strict break `[3/2, 3/2, 2]`.

- **Quotient fibers and partial shadows (sections `A4`, `A5`, `A6`):** `det(xI - A) = x^{S-h}(x^h - q^h)` verified by exact traces on `(2,2), (2,3), (3,2)`; exact `20 -> 10 -> 4` affine quotient `(4, 1, z, 1, z, 5)`; occupancy optimum `D* = 12641/14336`; tropical lift shows an Eikonal `E = h` shadow rather than harmonic `h^2` (wave-ratio rounding converges at `O(1/W)`).

## Falsified or null-explained patterns (negative controls)

- **Global Holm-Bonferroni sweep (section `A6`, `m = 21`, `10,000` uniform nulls):** **`0/21` rejected** (`min holm_p = 0.20368`; raw `0.009699` fails correction).

- **Specific negative controls (sections `A1`, `A2`, `A3`, `A5`):** 3-adic resonance fails at prime `31` (`1,250/1,250` pairs non-rational); `{1, 3, 4}` matches `phi` yet fails at `1/2`; disjoint code boxes fail the 4-point inequality (`32 > 16`, `31/32` shuffles clear span `6`); `8` punctuation tokens force `11` pairs (`cond p = 0.099503`, Holm `1.0`), and `57,714 = 2 * 3 * 9619`.

## Reproduce

```sh
cd studies/eim1-continuum-wick-duality
./check.sh
```

`./check.sh` runs `verify_continuum_wick_duality.py` under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`, checks byte-identical stdout (`7742d38408ba582e0343ceaf3f17b04089c0a1ead3df6aa3811424022afb8bb9`, `PAYLOAD_SHA256=0b9fa2cd929cfe21ecc36a535a32473b58c9d25d64b7768bcbbed7a1d003b0f9`), and verifies `SHA256SUMS`.
