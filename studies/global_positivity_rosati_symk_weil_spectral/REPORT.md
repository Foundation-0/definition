# REPORT: Global positivity via the Rosati polarization axiom, Sym^k Hasse-Hankel kills, and cusp-curve spectral recovery

Standalone exact-arithmetic study for `Foundation-0/definition`. Pure Python standard library (`int` / `Fraction` only): zero float literals, zero `float()` calls, zero bare `assert` statements, zero `math`/`random`/`numpy` imports. All results below are produced by `verify_global_positivity_spectral.py` and recorded in `global_positivity_spectral_results.json`.

## Verification summary

- Verdict: `PASS` | `CORE=9/9 PASS` | `TRAPS=8/8 FIRED`
- stdout SHA-256 (byte-identical across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):
  `86e6ca006b17396feb4f2e0a2c82c909d60c9b472b14cf830771ae4c8e8a0b26`
- Results JSON SHA-256 (byte-identical across the same three modes):
  `dc768884069b9cca3b5f264278ec1038240d6a33cac6690cd6c0a1476abdd3dc`
- Canonical payload SHA-12: `acd178389b41`
- AST audit: 0 bare `assert`s, 0 float literals, 0 `float()` calls, 0 banned imports.
- Every mode exits `0` with empty stderr.

## C01: Rosati / Castelnuovo-Severi polarization axiom (S5) closes the local Dieudonne+Dwork positivity gap

On `Z[F_p]` inside `End(E_{F_p})` with Rosati involution `F_p^dagger = V_p`, the exact integer bilinear form `<u, v>_Ros = tr(u v^dagger)` has Gram matrix in basis `{I_2, F_p}`:

```
G_Ros(p, a_p) = [[2, a_p], [a_p, 2p]],   Delta_1 = 2 > 0,   Delta_2 = det(G_Ros) = 4p - a_p^2.
```

Sylvester's criterion gives `G_Ros >= 0` if and only if `|a_p| <= 2 sqrt(p)`, the exact integer Hasse bound. Verified positive across all 9 good primes of `E: y^2 = x^3 + x + 1` (determinants `4p - a_p^2` in `{12, 11, 19, 40, 36, 68, 75, 76, 80}`) and all 9 good primes of `X_0(11)` (`{4, 11, 19, 24, 36, 64, 76, 91, 116}`).

Conversely, for every fake Dieudonne+Dwork lift with `|a_p| > 2 sqrt(p)`, the universal explicit endomorphism

```
u_* = 2 F_p - a_p I_2    satisfies    u_* u_*^dagger = (4p - a_p^2) I_2,   deg(u_*) = 4p - a_p^2 < 0.
```

Across 6 fake lifts `(p, a_p) in {(2,3), (3,4), (5,5), (5,-5), (7,6), (11,7)}` the witness degrees are exactly `{-1, -4, -5, -5, -8, -5}`. On the fake `a_5 = 5` lift, `u_* = [[-5, -10], [2, 5]]` gives `deg(u_*) = -5 < 0` and `<u_*, u_*>_Ros = -10 < 0` (T01), closing the gap that Dieudonne duality `F_p V_p = p I_2` and Dwork integrality alone cannot see.

## C02: Higher-rank GSp_4 Markov-Krein interval matrix and its exact factorization

For a degree-4 palindromic Weil polynomial `P(T) = 1 - s_1 T + s_2 T^2 - p s_1 T^3 + p^2 T^4` with reduced quadratic `Q(X) = X^2 - s_1 X + (s_2 - 2p)`, the exact Hermite-Hankel matrix `H_0` and interval-weighted Markov-Krein matrix `H_W` obey the exact integer identity

```
det(H_W) = Disc(Q) * Q(2 sqrt(p)) * Q(-2 sqrt(p))
         = (s_1^2 - 4(s_2 - 2p)) * ((s_2 + 2p)^2 - 4 p s_1^2).
```

The identity holds exactly on all 5 test cases. It separates genuine split/simple surfaces (`det H_0 >= 0`, `m_0 >= 0`, `det H_W >= 0`) from complex non-real lifts (`det H_0 = -20 < 0`) and from real out-of-interval fakes (`E_5(5) x E_5(-3)`: `det H_0 = 64 > 0` but `det H_W = -3520 < 0`, T04).

## C03: Exact Sym^k (k = 1..6) Euler factors and Sym^5 real-sum amplification

Exact integer Newton-Girard Euler factors `L_p(Sym^k E, T)^(-1) in Z[T]` satisfy all 18/18 palindromic functional equations across `E_5` (`a_5 = -3`), `X_0(11)` (`a_5 = 1`), and the fake `a_5 = 5`. For `Sym^5` the three exact real-sum integers

```
(x_2, x_1, x_0) = (p^2 a_p, p(a_p^3 - 3 p a_p), a_p^5 - 5 p a_p^3 + 5 p^2 a_p)
```

amplify the fake `a_5 = 5` along the exact ladder `x_r^2 / (4 p^5) = [5/4, 5, 125/4]`, against all ratios `< 1` on genuine `E_5` (`[9/20, 81/125, 3249/12500]`) and `X_0(11)` (`[1/20, 49/125, 10201/12500]`). T02 pins the blindness trap: unweighted Turan determinants `tau_k = t_k^2 - t_{k-1} t_{k+1} = p^k > 0` identically for all `k = 1..6` even on the fake `a_5 = 5` (values `[5, 25, 125, 625, 3125, 15625]`).

## C04: Sato-Tate Catalan Hankel law and the sharp Sym^6 sign-flip

Hasse-weighted Catalan Hankel matrices `[4 C_{i+j} - C_{i+j+1}]_{0 <= i,j <= d}` have exact odd-integer determinants `2d + 3 = [3, 5, 7, 9, 11, 13]` for `d = 0..5`. On all 9 genuine primes of `E: y^2 = x^3 + x + 1`, every leading principal minor of the Stieltjes matrix `(W_d)_{ij} = sum_p (4 - x_p) x_p^{i+j}` with `x_p = a_p^2 / p` is strictly positive (`d = 0..4`, signs `[+1,+1,+1,+1,+1]`). Poisoning exactly 1 of 9 primes (`a_5 = 5`) stays masked at `Sym^2` (scalar `M_0 > 0`) and `Sym^4` (`M_1 > 0`), then flips sharply negative at exact `Sym^6`: scalar signs `[+1, +1, -1, -1, -1]` and Hankel signs `[+1, -1, -1, -1, -1]` (T03).

## C05: Rational GL_3 self-dual Satake tempered criterion

For a self-dual `GL_3` Satake triple `(alpha, 1, alpha^-1)` with rational trace `c_1 = alpha + 1 + alpha^-1`, the 2x2 Chebyshev-Toeplitz minor equals exactly

```
det(T_2) = (c_1 + 1)(3 - c_1) / 4 >= 0   <=>   -1 <= c_1 <= 3   <=>   tempered.
```

Verified on 5 cases: genuine `Sym^2` traces `c_1 = 4/5` (`det T_2 = 99/100`) and `c_1 = -4/5` (`19/100`) are tempered; the fake `a_5 = 5` gives `c_1 = 4`, `det T_2 = -5/4`; the non-tempered rational triple `(2, 1, 1/2)` gives `c_1 = 7/2`, `det T_2 = -9/16 < 0` (T05); the tempered root-of-unity triple gives `c_1 = 0`.

## C06: Exact-Q global Weil-explicit Caratheodory-Toeplitz barrier G_N(S)

Using purely rational Rankin-Selberg parameters `v_p = a_p^2/p - 2 in Q` (zero `sqrt(p)`), the global Toeplitz matrix `G_N(S)_{i,j} = sum_{p in S} w_p T_{|i-j|}(v_p / 2)` stays strictly positive definite for `N = 1..6` on all 9 genuine primes of both `E` and `X_0(11)` under both uniform (`w_p = 1`) and harmonic (`w_p = 1/p`) weights (all sign vectors `[+1,+1,+1,+1,+1,+1]`). Inserting a single fake prime `a_5 = 5` stays masked at `N = 1, 2, 3` and shatters globally at exact `N = 4` under both weightings (signs `[+1,+1,+1,-1,-1,-1]` on both curves).

## C07: X_0(11) Hecke-multiplicativity oracle

The exact Fourier expansion of `eta(tau)^2 eta(11 tau)^2` (`a_1..a_30`, with `a_2..a_13 = [-2, -1, 1, -2, 1, 4]` at primes `2, 3, 5, 7, 11, 13`) satisfies all 89/89 coprime multiplicativity relations with `m n <= 30`, the prime-square recurrences `a_{p^2} = a_p^2 - p` for `p = 2, 3, 5`, and split multiplicativity `a_11 = 1`. Perturbing `a_5: 1 -> 5` triggers a simultaneous Hecke gap `+24` (`a_25 = -4` true vs `20` fake), Rosati failure (`4p - a_p^2 = -5`), and the global `G_4 < 0` flip (T06).

## C08: Hankel-Prony spectral recovery and the cusp-curve cyclic-intersection theorem

From `L = 2d` consecutive moments of the spectrum `[2, -3, 5]`, the Hankel determinant `det(H_3) = 14400 = 120^2` equals the squared Vandermonde `prod_{i<j} (lambda_i - lambda_j)^2` and uniquely recovers `X^3 - 4 X^2 - 11 X + 30` over both `Q` and `F_29`. Observing only coprime strides `s_1 = 2` (moments `{m_2, m_4, m_6}`, giving `X = {4, 9, 25}`) and `s_2 = 3` (`{m_3, m_6, m_9}`, giving `Y = {8, -27, 125}`, with `m_1` never observed) recovers the spectrum uniquely by pairing `X = lambda^2` and `Y = lambda^3` on the cuspidal curve `Y^2 = X^3` (`lambda = Y / X`), recovering `{-3, 2, 5}`; even the sign-collision spectrum `[2, -2, 3]` (with `X = {4, 4, 9}`) still recovers `{-2, 2, 3}`.

## C09: Degree-4 integer collision fooling all stride-2/3 moments

The exact degree-4 integer palindromic pair

```
P_A(T) = (T - 1)^2 (T^2 - T + 1) = T^4 - 3 T^3 + 4 T^2 - 3 T + 1,
P_B(T) = (T + 1)^2 (T^2 + T + 1) = T^4 + 3 T^3 + 4 T^2 + 3 T + 1
```

has 100% identical stride-2 and stride-3 moments across all 16 indices `n <= 24` with `gcd(n, 6) > 1`, yet strictly opposite moments `+3 != -3` at every `gcd(n, 6) = 1` (all 8 such indices, including `m_1` and `m_5`). Moment sequences for `n = 1..12`: `P_A = [3, 1, 0, 1, 3, 4, 3, 1, 0, 1, 3, 4]`, `P_B = [-3, 1, 0, 1, -3, 4, -3, 1, 0, 1, -3, 4]`. T08 adds the non-coprime stride trap: strides `(2, 4)` cannot distinguish `[2, 3]` from `[-2, 3]` (all `m_{2k}`, `m_{4k}` agree for `k = 1..6`), and T07 pins the sharp `L = 2d` threshold: weighted `d = 2` spectra `{(1,-1),(1,1)}` and `{(8/5,-1/2),(2/5,2)}` share `(m_0, m_1, m_2) = (2, 0, 2)` with `L = 2d - 1 = 3` moments yet diverge at `m_3` (`0` vs `3`).

## Reproduce

```sh
cd studies/global_positivity_rosati_symk_weil_spectral
python3 -I -B verify_global_positivity_spectral.py
python3 -I -O -B verify_global_positivity_spectral.py
python3 -I -B -W error verify_global_positivity_spectral.py
python3 -I -B verify_global_positivity_spectral.py --json global_positivity_spectral_results.json
```

All three modes exit `0` with empty stderr and byte-identical stdout (SHA-256 `86e6ca006b17396feb4f2e0a2c82c909d60c9b472b14cf830771ae4c8e8a0b26`), reporting `CORE=9/9 PASS`, `TRAPS=8/8 FIRED`. The results JSON is likewise byte-identical across modes (SHA-256 `dc768884069b9cca3b5f264278ec1038240d6a33cac6690cd6c0a1476abdd3dc`).

## Scope

The computations are finite exact-arithmetic witnesses over explicitly enumerated curves, primes, matrices, and moment indices. They do not extend the Lean modules or prove unrestricted global theorems; each check certifies only the explicit instances it enumerates. Natural formalization targets are the C01 Rosati Gram determinant and universal witness `u_*`, the C02 Markov-Krein factorization, the C04 Catalan Hankel law `det = 2d + 3`, the C05 `GL_3` Toeplitz identity, and the C09 degree-4 collision pair.
