# Wick-Bernoulli Dispersion Kernel, and the Golden Ratio Against Pi, sqrt(2) and Uniform Grids

A Python verifier that uses only the standard library and exact integer and rational arithmetic (`fractions.Fraction`, no floats, no GPU). It checks one kernel that covers both the elliptic Steklov and the hyperbolic bounded-queue dispersion ratios. It then measures what the golden ratio `phi` does and does not buy as a grid step, next to matched controls.

## Kernel results

- **One kernel, `K(kappa; u) = (u*sqrt(kappa)/sin(u*sqrt(kappa)))^2`:** the coefficients `c_0..c_6` are `(1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625)`, all positive. All seven are checked by a second route that uses no Bernoulli numbers. At `u = 1/5`, `kappa = +1` gives `1.01344068`, flat gives `1`, and `kappa = -1` gives `0.98677266`.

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

- **No gain either way:** a positive rescaling never changes an inequality, whether it comes from `pi`, `phi` or a mixture. The norm `N(2 + 3*phi) = 1` gives `4*cos^2(theta)` a minimal polynomial with coefficients `7/2` and `1/4`, so `theta/pi` is irrational by Niven's argument.

## Mutation tests

`mutation_suite.py` breaks one claim at a time and requires the verifier to stop on its own named check. Crashes and changed hashes do not count. `M01` to `M12` cover one published claim each: the first version of this study (`b5936ad9`) stops `4/12`, and this version stops `12/12`. `N01` to `N12` cover the added controls, also `12/12`.

## Reproduce

```sh
cd studies/wick-bernoulli-phi-continuum
./check.sh
```

`check.sh` runs both scripts under `-I -B`, `-I -O -B` and `-I -B -W error`, requires identical output, and checks `SHA256SUMS` and the hashes below. To score another copy of the verifier against `M01` to `M12`, run `python3 -I -B mutation_suite.py --target FILE`.

- Verifier output: `6ab0eebf339066b0b3af7e297848fb3051697d7917d60bda1e013ae193fdf3ec`
- `PAYLOAD_SHA256=636fa6f89b4ed2541d405ad5ae6c9ec28a593677e50636a6ff25789deb463157`
- Mutation output: `28eaa1a5eed261f819ebab185de4f8eb5e39bf8f557444034e86be9be560e762`
