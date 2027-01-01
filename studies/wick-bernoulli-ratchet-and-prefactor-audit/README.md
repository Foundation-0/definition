# Wick-Bernoulli Ratchet and Prefactor Audit

Three exact-arithmetic Python scripts verify every formula in a circulated Wick-Bernoulli ratchet unification claim, using only integer and rational arithmetic with zero floating point. The scripts falsify the circulated prefactor, confirm the correct threshold structure, and establish explicit boundaries between formal algebraic identities and physical claims.

## What the scripts prove

The one-pass norm threshold for a sheared damping matrix `R = U^-1 D U` with `U = [[1,s],[0,1]]` and `D = diag(r,t)` is `s^2 = (1-r^2)(1-t^2)/(r-t)^2`. Under exponential rates `r = e^(-nu*l1)`, `t = e^(-nu*l2)`, this becomes the hyperbolic ratio `sinh(nu*l1)sinh(nu*l2)/sinh^2(nu*(l2-l1)/2)`.

This ratio factors through the Bernoulli kernel `K(-1;u) = u^2/sinh^2(u)` as `[4*l1*l2/(l2-l1)^2] * S(nu)`.

The circulated formula used prefactor 16 instead of 4. At the source material's own boundary case `r=3/5, t=5/13`, the true threshold is `|s| = 24/7` (since `(1-r^2)(1-t^2)/(r-t)^2 = 576/49` exactly). The circulated formula predicts `|s| = 48/7`, where `p(1) = -6912/4225 < 0` (already expansive). The prefactor 16 is correct only under a doubled-shear convention `U = [[1,s/2],[0,1]]`.

The circulated formula matches neither the one-pass nor the two-pass threshold. The exact two-pass threshold is `e^((l2-l1)*nu) * sinh(2*nu*l1)sinh(2*nu*l2)/sinh^2(nu*(l2-l1)/2)`, carrying an exponential factor and kernel arguments `2a, 2b` with odd powers of `nu` present. The circulated series is even in `nu` and first differs from the two-pass series at order `nu^1`.

## Higher-order coefficients

The threshold ratio series `S(nu)` has exact bivariate polynomial coefficients through order `nu^12`. The `nu^2` coefficient is `(l1+l2)^2/12`. The `nu^4` coefficient is `(-l1^4 + 8*l1^3*l2 + 18*l1^2*l2^2 + 8*l1*l2^3 - l2^4)/720`, which changes sign across rate ratios: `+4/9` at `(l1,l2)=(1,3)` but `-9849/80` at `(1,20)`.

New exact coefficients for `nu^6` through `nu^12` are computed and verified by two independent code paths.

Each coefficient `h_{2m}` factors as `l1^m * l2^m * q_m(y)` where `y = l1/l2 + l2/l1 >= 2`. The polynomials `q_m(y)` have exact factorizations over the rationals, with Sturm root counts giving the precise sign structure. For example, `q_4(y) = (y+2)(10-y)/720` has a single root at `y=10`, so `h_4 > 0` if and only if `l1/l2 + l2/l1 < 10`.

## Bandpass dwell windows

For the frame-dwell iteration `M_k = (U^-1 D^k U) D^k` with `D = diag(v^a, v^b)`, the gain condition reduces to a rational inequality in `x = v^k`. At `v=99/100`, `(a,b)=(9,1)`, `s=4/3`, the system is exactly safe for `k=1..3`, expansive for `k=4..17`, and safe for all `k >= 18`. The infinite tail is proven by a Sturm root count showing the reduced polynomial has no roots in `(0, v^30]` and is negative at `x=0`.

A 176-case grid sweep over rate pairs, bases, and shear values classifies each configuration as monotone safe (163 cases), immediately unsafe (12 cases), or bandpass (1 case). At most one gain peak occurs in all 176 cases.

## Spectral law and higher dimensions

For general determinant-1 `U`, the spectral radius of `U^-1 D U D` exceeds 1 if and only if `b > g_crit` where `b = U_12 * U_21`. The threshold `g_crit` applies to the off-diagonal product `b`, not to the shear `s` alone. Pure shear (`b=0`) never produces spectral gain in the two-pass map.

For Jordan-block shears `U = exp(sN)` in dimensions `d=3,4`, exact rational bisection gives threshold brackets. The identity `max_{Q in SO(d)} rho(QR) = ||R||_2` holds exactly for all `d`, proven via rational SVD witnesses with a determinant-sign fix.

## Wick rotation boundary

The formal series map `u -> iu` sends `K(-1;u) = u^2/sinh^2(u)` to `K(+1;u) = u^2/sin^2(u)` coefficient-wise, with `k(+1)_n = (-1)^n * k(-1)_n`. This is an exact algebraic duality of formal power series. The `K(+1)` series has double poles at `u = n*pi` that are invisible to the formal series (radius of convergence `pi`).

Physical viscous damping (governed by `sinh`, with a monotone gain window that collapses as `nu` grows) and unitary Floquet dynamics (governed by `sin`, with periodic resonance poles) are different systems. Pole structure, stability criteria, and gain windows do not transfer between them.

Every result in this study is a formal series identity or a finite exact-rational matrix fact, with no forced link to physical PDE, quantum, or fluid dynamics.

## Files

| File | Role | Checks | Failures |
| --- | --- | --- | --- |
| `verify_wick_bernoulli_ratchet.py` | Primary verification script | 9,875 | 0 |
| `verify_wick_bernoulli_independent.py` | Independent oracle (zero shared code) | 1,226 | 0 |
| `verify_wick_bernoulli_addendum.py` | Cross-verification addendum oracle | 448 | 0 |
| `WICK_BERNOULLI_RATCHET_UNIFICATION.md` | Full verification report | | |
| `WICK_BERNOULLI_INDEPENDENT_AUDIT.md` | Independent adversarial audit | | |
| `RECURSIVE_WHY_PEEL_WICK_BERNOULLI.md` | Recursive why-peel analysis | | |
| `SHA256SUMS.txt` | SHA-256 manifest over all files | | |

## Verification

All three scripts run under three Python invocation modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, exit code 0, zero bytes on stderr, and zero `__pycache__` directories created. All arithmetic uses Python's `int` and `Fraction` types exclusively. The scripts contain zero floating-point operations and zero bare `assert` statements.

Run any script directly:

```sh
python3 -I -B verify_wick_bernoulli_ratchet.py
python3 -I -B verify_wick_bernoulli_independent.py
python3 -I -B verify_wick_bernoulli_addendum.py
```

Verify file integrity:

```sh
sha256sum -c SHA256SUMS.txt
```
