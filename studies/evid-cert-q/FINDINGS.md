# Findings

Detailed results from the two studies in this directory. Every number below was produced by the verifiers in this repository and can be replayed with `python3 run_mode_parity.py`.

## Evidence certificates (evid_cert_q/)

A registered bundle lists documents, study subgroups with denominators, the full hypothesis family, and prespecified looks with fixed weights. The binder produces a certificate for each displayed text span. The checker recomputes every number from the bundle alone, using a different numerical method for the logarithm and the evidence function.

| Check | Result |
|---|---|
| Valid certificates accepted | 4 of 4 |
| Adversarial mutants killed | 75 of 75 |
| False accepts | 0 |
| Crashes counted as kills | 0 |
| Shared function bodies between checker and binder | 0 |
| Bare `assert` statements | 0 |
| Non-standard-library imports | 0 |

The 75 mutants cover scope omissions (dropped subgroups, moved spans, changed weights after looking), mathematical errors (inflated evidence, wrong p-values, hidden abstentions), and schema violations (duplicate keys, float tokens, unreduced rationals). Each mutant must fail with its expected status and reason code. A crash never counts as a kill.

Two controls document the trust boundary. A forged registration with a matching pin is accepted (the pin is the trust root). A missing certificate file gives an execution error, not a rejection.

## Inflation theorem (evid_cert_q/THEORY.md)

For p-values with unrestricted dependence, inverting the average of the evidence function E(p) = (1 - p + p log p) / (p log^2 p) at level alpha rejects too often. The sharp false-positive rate is:

| Looks (m) | alpha = 0.05 | alpha = 0.01 | alpha = 0.001 |
|---|---|---|---|
| 2 | 0.10 (exactly 2*alpha) | 0.02 | 0.002 |
| 3 | [0.13468235613417, 0.13468235613418] | [0.02703827501512, 0.02703827501513] | [0.00271408979042, 0.00271408979043] |
| 4 | [0.15370020219113, 0.15370020219114] | [0.03101631617647, 0.03101631617648] | [0.00312980811541, 0.00312980811542] |

The two-look case is exact: reflecting a uniform draw about alpha on [0, 2*alpha] attains 2*alpha. The three- and four-look cases use the Wang-Wang complete-mixability theorem as an external lemma, with all numerical hypotheses checked by rational interval arithmetic.

Fourteen finite coupling witnesses are verified row by row. Each witness is a set of permutations on a finite grid of worlds. The verifier checks that every row rejects and that the rejection rate stays below its dual upper bound.

For two looks with correlation rho, the excess false-positive rate h satisfies 1 - rho >= 16 h^3. Positive inflation persists arbitrarily close to correlation one.

Valid alternatives were compared. Bonferroni, the harmonic mean, the geometric mean and twice the arithmetic mean all dominate the corrected inverse-E rule at matched level. The corrected rule is inadmissible: a valid dual rule rejects at points where it does not.

The e-BH procedure controls FDR at alpha under arbitrary dependence. The verifier checks this pointwise on 300 random instances and one attaining instance. Among 15,150 exact boundary comparisons, binary64 floating point misses 913 rejections that the exact rational rule catches.

## kNN shell exclusion (certified_knn/)

For a query q, the closed kth shell contains every candidate at distance at most the kth smallest distance, including all boundary ties. A partition cell with lower bound L on the distance to q can be skipped only when L > R, where R is the kth smallest upper bound among retained candidates. The non-strict rule L >= R can delete a tied member.

| Experiment | Cases | Strict rule lost | Non-strict rule lost |
|---|---:|---:|---:|
| Exhaustive integer probe (d = 1) | 10,890 | 0 | 108 |
| Random partitions (d = 2, 8, 24) | 750 | 0 | 9 |
| Balls aligned with the boundary (d = 2, 8, 24) | 450 | 0 | 367 |
| Total | 12,090 | 0 | 484 |

Translation invariance holds exactly: recall at 15 is 1.0 for offsets 0, 10^4, 10^6 and 10^12 across dimensions 2, 8 and 24. All 1,152 query and offset combinations agree. The norm-expansion baseline (computing |q|^2 + |x|^2 - 2 q.x in floating point) loses recall because cancellation destroys the distance ordering.

At offset 10^12, two coordinates separated by 2^-30 round to the same binary64 value. No algorithm can recover the distinction after rounding.

The oracle also verifies two additional facts by exact enumeration: the rank-two Gram optimum for a regular tetrahedron is not unique (a square and a triangle with centre give different distance sets), and the two-stratum atlas estimator has exact bias -1/75 at the five-point design.

## Mode parity

All three verifiers produce byte-identical JSON output under three interpreter modes on both CPython 3.12.16 and CPython 3.14.8:

| Mode | Flags |
|---|---|
| Isolated | `-I -B` |
| Optimised | `-I -O -B` |
| Warnings as errors | `-I -B -W error` |

The SHA-256 of each result is recorded in `mode_parity_receipt.json`. All six runs (three modes times two interpreters) agree byte for byte.

## Limits

Acceptance of a certificate does not establish that the source document is true, that the statement follows from the data, that observations are disjoint, that the study design warrants the test, or that registration preceded selection. The markup is a checked string. No renderer or clinical workflow was tested.

The inflation theorem uses the Wang-Wang complete-mixability theorem as an external mathematical input. The verifier checks the numerical hypotheses of that theorem but does not reprove it.

The kNN oracle assumes ordinary binary64 arithmetic with gradual underflow, correctly rounded square roots and adjacent representable bounds from `math.nextafter`. It establishes no guarantee for incomplete search, device kernels or pre-rounded input data.
