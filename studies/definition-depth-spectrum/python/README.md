# Track F0-C depth spectrum

This offline suite checks how much an arity-one Core lattice can lose at each depth. It uses Python's standard library, the bundled grading harness, and eight pinned Lean source files in [the sibling Lean tree](../lean).

Run `./verify_all.sh` with Python 3.10 or later. The script requires matching stdout and verdict bytes under isolated Python, optimization, and warnings as errors. It prints the frame counts, fault results, and stdout SHA-256. The grader verifies [verdict_f0c_spectrum.json](verdict_f0c_spectrum.json) byte-for-byte against the regenerated verdict without overwriting it.

## What the verifier checks

- The Core kernel formula expresses each extra digit of loss as the value of the kernel solutions reduced modulo the depth-one ball, minus a fixed term. Deeper solution lattices are smaller, so the steps decrease. The Core bounds each step between zero and the image rank. A zero step forces every later step to be zero.
- Each atom at depth `j` contributes its weight times `min(j, n)` to the index at depth `n`. The weights are `1 - Δ₀` at zero and `Δⱼ₋₁ - Δⱼ` at positive depths. A prefix ending at `Δₘ` puts that last mass at depth `m + 1`. This gives the exact index through depth `m + 1`. Longer prefixes give the same indices at all shared depths.
- The all-depth model uses integer coordinates that are constant beyond some depth. Its valuation uses the exact rational mass of that final group, `Δₘ`. Join and relative preimage use coordinatewise minimum and maximum. They stay constant past a finite cutoff because a positive matrix exponent shifts atom `j` by a positive multiple of `j`. Zero-mass coordinates are ignored.
- At prime 5, the two Smith shapes give weighted indices `[0, 2, 2, 2]` and `[0, 1, 2, 2]`. Their arity-one indices are half as large. The geometric and telescoping profiles both have rational least upper bound 1. Their gaps from 1 are `2⁻ⁿ` and `1/(n + 1)`.
- For the factorial profile, take `n = max(q, 2)` when testing a rational `p/q`. Either `Iₙ₊₁` exceeds it or spacing by multiples of `1/n!` puts it strictly above `Iₙ + 1/(n·n!)`. The tail bound follows by adding `1/j! ≤ (1/(j−1)! − 1/j!)/n` for every `j > n`. At `n = 2` this also gives a uniform upper bound of `7/4 ≤ 2`. The suite replays both branches over 601 rationals and checks the integer tail inequality.

## Files and evidence

- [f0c_exact_verifier.py](f0c_exact_verifier.py) runs the lattice checks. A ray frame checks both rank rays at one `(k, n, l)` triple. The Python replay checks concrete models and pins the Core sources by content.
- [f0c_counterfactual_grader.py](f0c_counterfactual_grader.py) builds five normalized slices and runs the four gates. It also checks exact zero chance separately and replays all four representation changes.
- [f0c_fault_suite.py](f0c_fault_suite.py) covers aletheia #171–#175 with 45 faults and their clean twins across 26 error codes. The audit CLI reads Markdown from stdin with `--audit`. Empty and header-only audits exit 2.
