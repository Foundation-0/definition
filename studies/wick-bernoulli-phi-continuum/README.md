# Unified Wick-Bernoulli Dispersion Kernel and Golden-Ratio vs Pi Audit

Pure Python standard-library verifier using exact rational interval arithmetic (`fractions.Fraction`, zero floats, zero GPU, zero Lean build) to unify elliptic Steklov and hyperbolic bounded-queue dispersion ratios, derive the fourth-order correction in closed form, prove an equilibrium clock-rate decay law, and compare golden-ratio (`phi`) against `pi`-grid discretizations.

## Structural theorems verified

- **Unified kernel `K(kappa; u) = (u*sqrt(kappa)/sin(u*sqrt(kappa)))^2`:** exact Bernoulli coefficients `c_0..c_6` are `(1, 1/3, 1/15, 2/189, 1/675, 2/10395, 1382/58046625)`, all positive. At `u = 1/5`, curvature flips sign across `kappa = 0`: elliptic `kappa = +1` gives `1.01344068 > 1`, flat gives `1`, and hyperbolic `kappa = -1` gives `0.98677266 < 1`.

- **Closed-form fourth-order correction:** variational shift flips `c_2 = +1/15` to `C_4^(Q5) = t_0^3*(3*t_0 - 8)/(720*(2 - t_0)*(t_0 - 1)) = -0.075010840` (`B = 2..64` error drops `4x` per doubling from `0.0103146` to `0.0000086`), contrasting with elliptic Steklov `+2*pi^2/15 = +1.3159473` (`N = 100` gives `1.3161534`).

- **Equilibrium clock-rate law:** with `(mu, L, eta) = (1/2, 3/2, 1)`, step dissipation decays exactly as `(1/4)^k` (`21/4` at step `0` to `21/65536` at step `7`, exact ratio `1/16384`) and vanishes iff at equilibrium.

## Golden-ratio (`phi`) vs `pi` audit

- **Where `phi` wins (`W1`, `W2`):** prefix star discrepancy drops `0.06789 -> 0.01124` (`N = 21..89`, all points unique vs `1/16` stuck at `16` unique and `0.10674`), and the Hurwitz small-divisor floor over `q = 1..113` is `0.381966` vs `0.003406` for `pi` at `q = 113` (`112.13x` higher).

- **Negative controls where `phi` loses (`L1`, `L2`):** `cos(2*pi*x)` quadrature error is exact `0` (`< 1e-12`) on uniform `pi` grids vs `0.000192..0.018966` on `phi` grids (`N = 16, 32, 55, 64`). At `N = 13`, the two-gap ratio `1.61803399` breaks the Toeplitz DFT eigenbasis; two-base gauge rescaling is invariant, and `N(2 + 3*phi) = 1` blocks Niven angle rationality.

## Reproduce

```sh
cd studies/wick-bernoulli-phi-continuum
./check.sh
```

`./check.sh` runs `verify_wick_continuum_phi.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`, checks byte-identical stdout (`f6dc0a94a90de7f5b68eda820c8f0210c00115f01e40f7dbb2dcd08fbc70a7bc`, `PAYLOAD_SHA256=2b08fbc7855319bb0e81993db39bc6629df865b233ca55b5bae63cffaaa66d48`), and verifies `SHA256SUMS`.
