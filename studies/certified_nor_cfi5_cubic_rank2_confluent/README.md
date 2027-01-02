# Certified NOR-CFI(K_5) x Cubic Rank-2 x Confluent Four-Pillar Study

Exact rational study (zero floats, zero bare asserts, pure Python stdlib:
`int` / `fractions.Fraction` only). Verdict: **ALL FOUR PILLARS CERTIFIED**,
3-mode byte-identical stdout, fully independent of all original routines.

## Pillar summary

| Pillar | Result | Key evidence |
| --- | --- | --- |
| 1. Two-operation (NOR, ;) relation algebra | 3-WL-blind 40-vertex `CFI(K_5)` separated | Size-free Boolean witness `C_37 & (C_37 ; C_37)`; forgetting edge adjacency makes the abstract tables isomorphic (explicit atom bijection checked); exact word-RAM `O(n^3)` per round; counterexample to unrestricted `FO^5` equivalence (`K_6 + 2K_4` vs `2K_5 + K_4`, order 14); exhaustive independent Paulus-15 `SRG(25,12,5,6)` classification (158 local graphs, 21,582 Gram factors, 344 completions, 15 classes) |
| 2. Integral quaternion arithmetic | `B_{41,inf}` and `B_{53,inf}` rebuilt from scratch | Modular-denominator defect in the level-53 neighbor classification repaired (one basis vector already disproves multiplicativity); explicit integral isomorphism of both `D_K = 148` cubic Hecke fields (`X^3-4X+2` and `X^3+X^2-3X-1`); all ten strict Ramanujan bounds; explicit 20/26-vertex bipartite multigraph construction proving the corrected indexed-dart Ihara-Bass determinant theorem |
| 3. Finite-field Mordell-Weil certificates | Rank >= 2 on all eight Gross-Waldspurger twists | 6/6 on `37b1` and 2/2 on `53a1`; all 24 good-reduction witnesses pass; explicit genus-character cancellation at `D = -235`; positive third lift `-2 P_1` for `37b1^{(-59)}` |
| 4. Confluent Jordan-Hankel determinants | Universal all-multiplicity formula proved symbolically | Zero nodes included under the stated convention; explicit connected counterexample at `(q, r) = (9, 4)` refutes the global barbell Ramanujan window; complete exact circulant classification (44 connected Ramanujan pairs; exhaustive for `2 <= q <= 23` plus an analytic tail for `q >= 24`) replaces it |

## Files

- `verify_nor_cubic_rank2_confluent_certified.py` -- standalone verifier
  (stdlib only, no external inputs, reads no result or graph files)
- `PROOF_AND_AUDIT_REPORT.md` -- full proofs, counterexamples, tables,
  and audit trail
- `SHA256SUMS.txt` -- artifact digests

## Reproduction

Run from this directory:

```bash
python3 -I -B verify_nor_cubic_rank2_confluent_certified.py
python3 -I -O -B verify_nor_cubic_rank2_confluent_certified.py
python3 -I -B -W error verify_nor_cubic_rank2_confluent_certified.py
```

All three modes exit 0 with empty stderr and byte-identical stdout:

| Mode | Exit | Stderr bytes | Stdout bytes | Stdout SHA-256 |
| --- | --- | --- | --- | --- |
| `python3 -I -B` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |
| `python3 -I -O -B` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |
| `python3 -I -B -W error` | 0 | 0 | 5,217 | `57b658ee7099c6cf1fd1fdb8d73aab147bc48a2ec83af6c88de63b77be77abf7` |

Final stdout line: `ALL FOUR PILLARS CERTIFIED`.

Verifier SHA-256: `9e95f08aeb72672f24c4ccf8c4061f49f6809d3d81cf0b3f02c27181adcc03a1`
(76,591 bytes). Tested on CPython 3.14.8 on Linux.
