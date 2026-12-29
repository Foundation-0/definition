# EvidCert-Q and certified kNN

Two verification studies with exact rational arithmetic. One checks that a label beside a sentence matches the calculation behind it. The other proves that a nearest-neighbour search can skip partition cells without losing tied points. Both run on the Python standard library alone, with no shared code between proposer and checker.

## Contents

| Path | What it does |
|---|---|
| `evid_cert_q/` | Binds displayed text spans to replayable evidence certificates. An independent checker recomputes every number from the original counts. |
| `certified_knn/` | Proves that strict shell exclusion in nearest-neighbour search never drops a tied point. |
| `run_mode_parity.py` | Runs all three verifiers under three interpreter modes and requires byte-identical output. |
| `mode_parity_receipt.json` | Records the SHA-256 of each JSON result in every mode. |
| `SHA256SUMS` | Checksums for every file in this directory. |
| `FINDINGS.md` | Detailed results, evidence boundaries and limits. |

## Results

| Study | Result |
|---|---|
| Evidence certificates | 4 of 4 valid accepted. 75 of 75 adversarial inputs rejected. 0 false accepts. 0 crashes. |
| Inflation theorem | 14 finite coupling witnesses verified. At level 0.05 the sharp false-positive rate for inverting mean evidence is 0.10 for two looks, in [0.13468235613417, 0.13468235613418] for three, and in [0.15370020219113, 0.15370020219114] for four. |
| kNN shell exclusion | Recall at 15 stays 1.0 under translation up to 10^12. The strict rule (lower bound exceeds the kth distance) lost 0 members across 12,090 cases. The non-strict rule lost 484. |
| Mode parity | Byte-identical output on CPython 3.12 and 3.14 across `-I -B`, `-I -O -B` and `-I -B -W error`. |

## Reproduce

```sh
cd studies/evid-cert-q
python3 run_mode_parity.py
sha256sum -c SHA256SUMS
```

The certificate format and replay commands are in `evid_cert_q/README.md`. The proofs are in `evid_cert_q/THEORY.md`. The kNN oracle is documented in `certified_knn/README.md`.
