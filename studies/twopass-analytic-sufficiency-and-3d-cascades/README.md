# Two-pass analytic sufficiency and 3D cascades

Exact results for damped linear transport in finite dimension. For an invertible transport $U$ and positive diagonal damping $D$, this study proves sharp bounds for the single-pass matrix $R = U^{-1}DU$ and the two-pass matrix $M = RD$: box suprema, shear thresholds, dwell windows and three-dimensional cascades. Every claim is replayed in integer and rational arithmetic by the companion verifier, with no floats.

## Results

- **T1, sharp box bounds in dimension two.** Over the whole damping box the squared norm supremum is $\max(1, c_1, c_2)$ and the spectral supremum is $\max(1, |h|)$, with $h = ad/\Delta$ and $c_1, c_2$ the squared corner norms. Uniform spectral safety is equivalent to the corner formula $-2 \le bc/\Delta \le 0$.

- **T2, shear thresholds.** For the planar shear $U = I + sE_{12}$ with distinct rates, the single-pass squared threshold factors through the Wick-Bernoulli kernel with prefactor $4ab/\delta^2$. The two-pass threshold is exact as well: doubled numerator arguments, a prefactor four times larger ($16ab/\delta^2$) and an order-dependent exponential $e^{\delta\nu}$.

- **T3, one gain interval.** In dimension two there is at most one open gain interval, with a unique-root characterisation, a sharp critical shear and an exact norm maximum. The integer dwell window is certified completely: at $(a,b,v,s) = (9,1,99/100,4/3)$ gain occurs exactly for $4 \le k \le 17$ and at no other positive integer.

- **T4, three-dimensional cascades.** Triangular transports stay spectrally safe across the box, and uniform norm safety holds exactly for diagonal transports. Against the stricter adjacent pair the sharp critical-shear ratio is $7/9$ at rates $(64,81,98)$. An explicit exponential shear with unequal gaps produces exactly two disjoint gain windows, certified by a finite polynomial sign certificate.

## Verification

`python3 -I -B verify_twopass_analytic_theorems.py` prints `TOTAL_CHECKS=35307 MATCHED_NULLS=2072 FAILURES=0`: 35,307 exact checks, 2,072 matched nulls, 0 failures. Stdout is byte-identical (SHA-256 `7215e7bec0838b150b256a9966930c84f660fbb7dda017355a3df72ab6d0951a`) under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, with empty stderr and no bytecode caches.

`sha256sum -c SHA256SUMS.txt` passes over all staged files.

## Scope

`NO_FORCED_LINK`. These are finite-dimensional identities for specified transport, metric, order and dwell. They imply no continuum instability, nonlinear cascade, PDE blowup or physical identification of queue and fluid dynamics.

## Files

- `TWOPASS_ANALYTIC_THEOREMS.md` proves T1 to T4.
- `RECURSIVE_WHY_PEEL_TWOPASS_ANALYTIC.md` records the false-bedrock sieve behind each result.
- `verify_twopass_analytic_theorems.py` is the exact verifier, standard library only.
- `SHA256SUMS.txt` carries the checksums.
