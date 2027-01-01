# Cross-Pillar Operator Convergence

This study proves a finite operator theorem and tests where its conclusions transfer across six source domains. A decoder receives fixed observations and owes a target answer. The theorem gives the least possible rank of its error as the larger of two integers: one counts independent violations of a quadratic inequality, the other counts the shortage of decoder rank.

Both obstructions can be paid for on the same discarded subspace.

**This is a mathematical study with exact rational arithmetic.** It is not a device benchmark, a physics simulation or a trained-model evaluation. `NO_FORCED_LINK` applies to global arithmetic, PDE transfer, hardware speed and trained quality.

## What is proved

| Result | Statement |
| --- | --- |
| Finite operator theorem | The minimum residual rank of a constrained linear decoder equals the maximum of a negative index and a rank shortage. The bound is attained constructively over any field. |
| Two-sided product count | The number of singular values of a product above a threshold is at most the sum of two discounted path-test counts. The sum is sharp even in dimension two. |
| Six domain reductions | Curve, flags, comparator, graph, inference and depth problems each reduce to the same operator form. Each reduction states what can still escape. |
| Five falsification tests | Adjacent stability, active growth, damping passes, entropy dimension and shifted poles each fail under matched controls. |

## Reproduce

Python 3.10 or later is enough. There are no other dependencies. Run from this directory.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_grand_meta_convergence.py
python3 -I -B verify_grand_meta_convergence_independent.py
```

Both verifiers use standard-library integers and rational numbers. They share no code and read no files. Each exits 0 with identical stdout under `-I -B`, `-I -O -B` and `-I -B -W error`, with 0 B stderr and no bytecode cache.

## Files

| File | Contents |
| --- | --- |
| `GRAND_META_CONVERGENCE_THEOREMS.md` | The proof, the product count, six reductions and five reopen gates |
| `RECURSIVE_WHY_PEEL_META_CONVERGENCE.md` | T1-T4 sieve recording where each argument stops |
| `GRAND_META_CONVERGENCE_AUDIT.md` | Independent cross-check of every quoted number |
| `META_CONVERGENCE_RECEIPT.md` | Verification receipt with stdout hashes |
| `verify_grand_meta_convergence.py` | Primary exact verifier |
| `verify_grand_meta_convergence_independent.py` | Independent verifier, zero shared code |

See [GRAND_META_CONVERGENCE_THEOREMS.md](GRAND_META_CONVERGENCE_THEOREMS.md) for the proofs and [GRAND_META_CONVERGENCE_AUDIT.md](GRAND_META_CONVERGENCE_AUDIT.md) for the independent audit.
