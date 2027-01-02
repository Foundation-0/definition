# Rational Categorical Local Langlands (`GL_n`) x Arithmetic Tensor Curve Fredholm Spectral Recovery

This study packages an exact-rational verification of three converging pillars:

1. the rational categorical local Langlands picture for `GL_n` (Iwahori-Hecke
   `Q`-structure, Brauer descent obstructions, Schur-Weyl kernels),
2. regularized Fredholm determinants and stable spectral multiset recovery on
   arithmetic tensor curves, and
3. an exact operator bridge to `Foundation-0/definition#85` (Sato-Tate /
   positivity) through `Sym^2` Satake power sums.

Every check runs in exact arithmetic over `Fraction` / `int`: zero float
literals, zero `float()` calls, zero bare `assert` statements, and zero
third-party imports (pure Python stdlib: `fractions`, `hashlib`, `itertools`,
`json`, `sys`). The verifier emits a canonical JSON report and exits nonzero
if any check or adversarial trap fails.

## Pillar 1: Rational CLLC for `GL_n`, Brauer and Non-Banal Obstructions (`C01`, `C02`, `C07`; traps `T01`, `T02`, `T07`)

- **Universal trace-Gram determinant (`C01`).** Building the exact 6-dimensional
  regular representation of the Iwahori-Hecke algebra `H_q(S_3)`
  (`T_i^2 = (q-1) T_i + q`, `T_1 T_2 T_1 = T_2 T_1 T_2`) certifies, across
  `q in {-1, 1, 2, 3, 4, 5}`, the exact closed form

  ```text
  det G_tr(H_q(S_3)) = -16 q^2 (q+1)^2 (q^2+q+1)^6
  ```

  together with the Satake normalization for `(G_m^n)/S_n`: minuscule cell
  dimensions `<omega_d, 2 rho> = d(n-d)` and cocharacter `gamma = -2 rho`
  (`<alpha_i, gamma> = -2`) for `n = 2, 3, 4`, plus `S_3`-invariance of the
  elementary symmetric polynomials `(e_1, e_2, e_3) = (10, 31, 30)`.
- **Non-banal prime collapse (`T01`).** At `q = 2` (the `GL_3(F_2)` fiber) the
  trace-Gram matrix keeps full rank `6` over `Q` and mod `5` (banal), yet drops
  rank strictly at the non-banal primes `ell = 3` (rank 5), `ell = 7`
  (rank 2), and `ell = 2` (rank 2), and the determinant vanishes identically at
  `q = -1`.
- **Rational descent obstructions (`C02`, `T02`).** The Satake half-twist
  exponent `d(n-d)/2` gives an exact parity dichotomy: odd `n in {1,3,5,7}`
  never needs `sqrt(q)`, while even `n in {2,4,6,8}` forces `sqrt(q) not in Q`
  for non-square `q`. Explicit Brauer division algebras over `Q` obstruct
  rational descent in degrees 2, 3, 4:
  - `n = 2`: `(-1,-1)_Q` (Schur index 2); `x^2 + y^2 + 1 = 0 (mod 4)` has zero
    solutions.
  - `n = 3`: `(Q(zeta_7)^+/Q, sigma, 2)` (index 3); `x^3+x^2-2x-1 == (x-2)^3
    (mod 7)`, and the norm image over all `7^3 = 343` triples mod 7 is exactly
    `{0, 1, 6}`, excluding `2`.
  - `n = 4`: `(Q(zeta_5)/Q, sigma, 2)` (index 4); `Phi_5(x) == (x-1)^4 (mod 5)`,
    and the norm image over all `5^4 = 625` tuples mod 5 is exactly `{0, 1}`,
    excluding both `2` and `4`.
  - `T02` certifies sharpness: `(-1,-1)` splits over `Q_p` for every odd
    `p in {3,5,7,11,13}`, `D_3` splits at `-1`, and `D_4` has exact exponent 4
    (`2^4 = 16` is a norm mod 5).
- **Schur-Weyl kernel and the characteristic-2 trap (`C07`, `T07`).** The
  Hook-Length Formula certifies `sum (f^lam)^2 = n!` for `n = 1..6`, and direct
  matrix-action ranks of `Q[S_n] -> End((Q^r)^{x n})` match the predicted kernel
  dimensions `[0, 1, 10, 0, 1]` for `(r,n) in {(2,2),(2,3),(2,4),(3,3),(3,4)}`,
  with the antisymmetrizer `A_n` vanishing identically iff `n > r`. Over `Q` the
  collision norm `I + tau` splits via orthogonal idempotents
  `e_+- = (I +- tau)/2`; over `F_2` it collapses to a nilpotent Jordan block
  (`(1 + tau)^2 = 0 mod 2`, `det = 0`), certifying why `2` must be inverted.

## Pillar 2: Arithmetic Tensor Curve Fredholm Determinant and Stable Spectral Recovery (`C03`, `C04`, `C08`; traps `T03`, `T04`, `T08`)

- **Exact recursion with zero `b_1` (`C03`, `T03`).** On the multiplicity-2
  spectrum `{1/2, 1/2, -1/3}` (`B = 11/18 <= 1`), the regularized recursion
  `p_0 = 1`, `p_1 = 0`, `k p_k = -sum_{n=2}^k b_n p_{k-n}` (using only `n >= 2`)
  matches the exact expansion of `D(z) = (1 - z/2)^2 (1 + z/3) e^{2z/3}`
  identically through `M = 14`. Exact 22-term rational exponential brackets
  certify the Section 3 inequality `|(1-w) e^w|^2 <= e^{|w|^2}` at 7 points of
  `Q(i)` and the Section 4 small-index bound `sum_{n>=2} |w|^n / n <= |w|^2`
  for `|w| <= 1/2` (sharp at `1/2`). Trap `T03`: unregularized Newton
  identities with the missing `b_1` set to 0 corrupt the reciprocal zeros
  (`Q_bad(2) = -64/81`, `Q_bad(-3) = 1/6`, both nonzero).
- **Stability envelope and its exact limitations (`C04`, `T04`).** Theorem 1
  truncation (`M = 10`, `R = 1`) and noisy-perturbation (`M = 8`,
  `eps = 1/100000`) bounds hold strictly over exact `Q`. Trap `T04` certifies
  both Section 7 / Theorem 2 limitations: (a) a ghost multiplier `l = 1/100`
  shifts every moment `b_n` (`n >= 2`) by at most `1/10000` while inserting a
  reciprocal zero at `z = 100`; (b) perturbing the double root `(1 - z/2)^2 = 0`
  by `eps = 1/10000` splits `z = 2` into `2 +- 1/50` (exact `200x` Puiseux
  `sqrt(eps)` amplification), while the exact Rouche margin `1/400 > 1/10000`
  on `|z - 2| = 1/10` conserves total cluster multiplicity `= 2`.
- **Hankel-Prony vs Fredholm and the cyclic-aliasing wall (`C08`, `T08`).** On
  `{1/2, 1/2, -1/3}` the Hankel rank drops `3 -> 2` (`det H_3 = 0`,
  `det H_2 = 25/18`), forcing a Vandermonde weight solve recovering `[2, 1]`,
  whereas `D(z)` encodes multiplicity 2 directly (`f(2) = f'(2) = 0`,
  `f''(2) = 5/6 != 0`). Trap `T08`: on the scaled 4th roots
  `{1/2, i/2, -1/2, -i/2}` (`b_2 = b_3 = 0`, `b_4 = 1/4`) the truncation
  `P_3(z) == 1` is completely blind (`P_3(2) = 1`), snapping to exact recovery
  at the sharp wall `M = 4` (`P_4(z) = 1 - z^4/16`, `P_4(2) = 0`).

## Pillar 3: Exact Operator Bridge to `definition#85` Sato-Tate / Positivity (`C05`, `C06`; traps `T05`, `T06`)

- **Satake-to-Fredholm bridge (`C05`, `T05`).** The identity
  `D_pi(T) = L_p(T, pi)^-1 * exp(e_1 T)` terminates identically at degree 3
  (`p_4..p_12 = 0`) on the trace-zero `SL_3` packet `{1/2, -1/3, -1/6}`
  (`e_1 = 0`). On the non-zero-trace `GL_3` packet `{1/2, 1/3, 1/6}` (`e_1 = 1`)
  the exact closed form `p_k = -(k-1)(k-4)(k-9) / (36 k!)` vanishes
  accidentally at the squares `k in {1, 4, 9}` while `p_5 = 1/270` and
  `p_10 = -1/2419200` stay nonzero: a false-termination trap that only exact
  de-regularization `[P_M(z) e^{-e_1 z}]` defeats, recovering `L_p(z)^-1`
  identically.
- **Pure-`Q` `Sym^2` positivity and the Lucas explosion (`C06`, `T06`).**
  Feeding exact rational `Sym^2` Satake power sums `b_n = 1 + 2 T_n(v_p/2)`
  (`v_p = a_p^2/p - 2`) into both Fredholm de-regularization and the
  Chebyshev-Toeplitz minor `det T_2 = (c_1+1)(3-c_1)/4` of
  `definition#85`: genuine `E_5` (`a_5 = -3`) gives `det T_2 = 99/100 > 0` with
  `|b_n| <= 3`, and de-regularization recovers the palindromic Euler factor
  `1 - c_1 z + c_1 z^2 - z^3` exactly. The fake `a_5 = 5` profile gives
  `det T_2 = -5/4 < 0` and explodes along exact Lucas numbers
  `b_n = L_{2n} + 1 = [4, 8, 19, 48, 124, 323]`, violating the bounded-spectrum
  condition `|l_j| <= 1`. Trap `T06`: at the genuine near-Hasse prime
  `p = 7`, `a_7 = 5` (`det T_2 = 75/196`, sharp margin `3/7`), noise
  `eps = 1/3 < 3/7` keeps `det T_2 > 0` while `eps = 1/2 > 3/7` flips it
  negative, a false non-tempered verdict from noisy measurement.

## Reproduction

```sh
cd studies/rational_cllc_gln_fredholm_spectral_recovery
python3 -I -B       verify_rational_cllc_spectral.py > results.json
python3 -I -O -B    verify_rational_cllc_spectral.py > /dev/null
python3 -I -B -W error verify_rational_cllc_spectral.py > /dev/null
```

Each mode must exit `0` with empty stderr and report `8/8` checks passed and
`8/8` traps passed; all three stdout streams are byte-identical.

## Verification receipts

- `verify_rational_cllc_spectral.py`: 1121 lines, 48781 bytes,
  SHA-256 `a4a7c010c274b1ed4024687d9164ac01c4f8f6d24be98872893edf7b5fd6e72d`.
- `results.json` (canonical verifier stdout): 248 lines, 6546 bytes,
  SHA-256 `b5d05221b9ee83605e5d97e7f2d5821a1742953fd48b7bbc098d7aa092a06caa`;
  embedded `payload_sha256_12 = 1a4bedd90b41`.
- Three-mode run (`python3 -I -B`, `python3 -I -O -B`,
  `python3 -I -B -W error`): all exit `0`, all stderr empty, stdout
  byte-identical across modes with SHA-256
  `b5d05221b9ee83605e5d97e7f2d5821a1742953fd48b7bbc098d7aa092a06caa`.
- Result: `8/8 PASS`, `8/8 TRAPS`, `R_HBoK = 1/1`, `R_trap = 1/1`.
- AST hygiene audit of the verifier: `0` bare `assert` statements, `0` float
  literals, `0` `float()` calls, `0` third-party imports, `0` absolute host
  paths.
