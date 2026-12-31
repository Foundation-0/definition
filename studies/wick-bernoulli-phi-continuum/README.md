# Wick-Bernoulli Dispersion Kernel, and the Golden Ratio Against Pi, sqrt(2) and Uniform Grids

A Python verifier that uses only the standard library and exact integer and rational arithmetic (`fractions.Fraction`, no floats, no GPU). It checks a kernel that is exact for the elliptic Steklov ratio and shares the second-order coefficient with the hyperbolic bounded-queue ratio; the fourth-order terms differ. It then measures what the golden ratio `phi` does and does not buy as a grid step, next to matched controls.

## Kernel results

Here `sigma` is the curvature sign, not the queue normalization. The Steklov expression is `C(1,N) = 2/(N^2 sin^2(pi/N)) = (2/pi^2) K(+1; pi/N)`. For integer queue capacity `B >= 2`, define `lambda_B = min_{x>1} x*(x^B - 1)/(x - 1)^2`, the bounded-queue (Q5) quantity. Let `t_0` be the positive root in (3/2,2) of `t = 2*(1-exp(-t))`, and `kappa = 1/(t_0*(2-t_0))`. Put `u = t_0/(2B)`. The ratio `lambda_B/B^2` shares the constant and second-order terms of `kappa K(-1; u)`: `kappa*(1 - t_0^2/(12B^2))`. This is not an identity for the full ratio.

The fixed-t hyperbolic kernel predicts the positive fourth-order coefficient `kappa*t_0^4/240 = +0.041497199`. Optimization shifts the minimizer, contributing the extra `-kappa*t_0^4/(144*(t_0-1)) = -0.116508039`. Their sum is the negative queue `C_4` below. The verifier checks this exact rational algebra at its bracket midpoint and samples `B=2,4,8,16,32,64` by rational bisection and direct sinh evaluation, not by replacing the full kernel with its series. The scaled difference `B^4*(lambda_B/B^2 - kappa*K(-1;t_0/(2B)))` approaches the nonzero minimizer-shift coefficient in these finite tests: `-0.116628893` at B=16, `-0.116515573` at B=64. Error relative to the shift is below 0.00003 at B=64 and decreases at each tested doubling. These finite checks support the asymptotic comparison, not a standalone proof of its limit.


- **Dispersion kernel, `K(sigma; u) = (u*sqrt(sigma)/sin(u*sqrt(sigma)))^2`:** the coefficients `c_0..c_6` are `(1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625)`, all positive. All seven are checked by a second route that uses no Bernoulli numbers. At `u = 1/5`, `sigma = +1` gives `1.01344068`, flat gives `1`, and `sigma = -1` gives `0.98677266`.

- **Fourth-order constant:** `C_4^(Q5) = t_0^3*(3*t_0 - 8)/(720*(2 - t_0)*(t_0 - 1)) = -0.075010840`. The error falls from `0.0103146` at `B = 2` to `0.0000086` at `B = 64`, by `4.54x` on the first doubling and close to `4x` after that. The Steklov constant is `+2*pi^2/15 = +1.3159473` (`N = 100` gives `1.3161534`).

- **Dissipation of one gradient-descent example:** with `(mu, L, eta) = (1/2, 3/2, 1)`, each step loses exactly `(3/4)*V(x)`. The loss runs from `21/4` at step `0` to `21/65536` at step `7` and is zero only at the minimum. This is a statement about this example, not a general law.

## Small divisors: `min q*||q*alpha||` for `q = 1..Q`

`||x||` is the distance from `x` to the nearest integer. A larger minimum means `alpha` stays further from fractions with small denominators.

| `Q` | `pi` floor | `phi` / `pi` | `sqrt(2)` / `pi` |
|---|---|---|---|
| `6` | `0.141593` | `2.70x` | `2.42x` |
| `7` to `112` | `0.061960` | `6.16x` | `5.54x` |
| `113` | `0.003406` | `112.13x` | `100.74x` |

- **The `112.13x` is about `pi`, not `phi`.** The `pi` floor drops `18.19x` at `q = 113`, because `355/113` is unusually close to `pi` (the next partial quotient is `292`). `sqrt(2)` gets nearly the same ratio.

- **Against other steps the `phi` margin is small.** It is `1.11x` over `sqrt(2)` and `5.0x` over the median step. The median is an exact length computed over all `alpha` in `[0, 1]`, not a random sample. Only `2.44%` of steps have a floor below that of `pi`.

- **The `phi` floor is `1/phi^2 = (3 - sqrt(5))/2 = 0.381966`, reached at `q = 1`.** It is not the Hurwitz constant `1/sqrt(5) = 0.447214`, which is the limit inferior of `q*||q*phi||` as `q` grows. At Fibonacci `q = F_n` with `n >= 2`, the value is exactly `(1 - (-1)^n/phi^(2n))/sqrt(5)`, checked here for `n = 2..11`.

- **The sense in which `phi` is best:** by Hurwitz's theorem, no irrational number has a limit inferior above `1/sqrt(5)`, and `phi` attains it. That is a classical theorem about large `q`. It is cited here, not proved, and the finite table above does not stand in for it.

## Star discrepancy of the first `N` points (lower is more even)

| `N` | `phi` | uniform `k/N` | `sqrt(2)` | `pi` | `k/16`, wrapped | `phi` vs uniform |
|---|---|---|---|---|---|---|
| `21` | `0.06789` | `0.04762` | `0.08615` | `0.07754` | `0.22619` | uniform wins |
| `34` | `0.02941` | `0.02941` | `0.04663` | `0.08224` | `0.11397` | exact tie |
| `55` | `0.02616` | `0.01818` | `0.03146` | `0.06531` | `0.13409` | uniform wins |
| `89` | `0.01124` | `0.01124` | `0.02034` | `0.02914` | `0.10674` | exact tie |
| `113` | `0.01722` | `0.00885` | `0.01607` | `0.00888` | `0.07080` | uniform wins |

- **`phi` never beats the matched uniform grid.** Any `N` points that include `0` have discrepancy at least `1/N`, and `k/N` attains it. The wrapped `k/16` grid repeats after `16` points, so beating it only shows that `phi` does not repeat.

- **What `phi` keeps:** one fixed step works for every `N`, while `k/N` has to be rebuilt when `N` changes. Among the three irrational steps, `phi` is lowest on the four Fibonacci rows. At `N = 113` both `pi` and `sqrt(2)` beat it.

## Where `phi` loses or gains nothing

- **Smooth periodic quadrature:** for `cos(2*pi*x)`, uniform `k/N` is exact and `phi` has errors from `0.000192` to `0.018966` (`N = 16, 32, 55, 64`).

- **Equal gaps:** at `N = 13` the `phi` grid has `8` long and `5` short gaps with ratio `1.61803399`, so it lacks the equal spacing that the discrete Fourier basis needs.

- **No gain either way:** a positive rescaling never changes an inequality, whether it comes from `pi`, `phi` or a mixture. The norm `N(2 + 3*phi) = 1`, called the V120 example in the verifier, with `4*cos^2(theta) = (2 + 3*phi)/2`, gives `4*cos^2(theta)` a minimal polynomial with coefficients `7/2` and `1/4`, so `theta/pi` is irrational by Niven's argument.

## Mutation tests

`mutation_suite.py` breaks one claim at a time and requires the verifier to stop on its own named check. Crashes and changed hashes do not count. `M01` to `M12` cover one published claim each: the first version of this study (`b5936ad9`) stops `4/12`, and this version stops `12/12`. `N01` to `N14` cover the added controls, also `14/14`; N13 checks the fourth-order coefficient identity and N14 rejects a false zero queue/kernel gap.

## Reproduce

```sh
cd studies/wick-bernoulli-phi-continuum
./check.sh
```

`check.sh` runs both scripts under `-I -B`, `-I -O -B` and `-I -B -W error`, requires identical output, and checks `SHA256SUMS` and the hashes below. To score another copy of the verifier against `M01` to `M12`, run `python3 -I -B mutation_suite.py --target FILE`.

- Verifier output: `f3c7f760b026b64d43da9e89bff246989718859d0bf928f3e83c802f44744bf1`
- `PAYLOAD_SHA256=f4315a3c5441d5daf4e930d1400686655164978432073e6e4918ebec2cf33716`
- Mutation output: `6df8380c7336d302535536fd4be19eec12d59cb2d099d4dd833b643ded681c6c`
