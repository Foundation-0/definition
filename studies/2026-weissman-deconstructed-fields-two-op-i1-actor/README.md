# Weissman deconstructed fields and the two operation $I_1$ actor

This bundle cross-checks every chapter of Martin H. Weissman's *The Galois Theory of Deconstructed Fields* against the four layers in `DEFINITION.md`. It also audits and formalises the two operation $I_1$ equivalence. It makes no consistency claim for $I_1$.

## Mathematical scope

`DECONSTRUCTED_FIELDS_AND_I1_ACTOR_STUDY.md` derives the exact matrix loss and independent tensor bounds. It gives the sharp two-site floor $3/8$, tracks countable smooth witnesses, and states strict `NO_FORCED_LINK`.

`WEISSMAN_I1_ADVERSARIAL_AUDIT.md` checks the proof and its quantifier scope. `RECURSIVE_WHY_PEEL_WEISSMAN_I1.md` records the recursive review, and `WEISSMAN_I1_RECEIPT.md` records the original verification evidence.

`TwoOpRelationActor.lean` is a standalone 872-line Lean 4 development. The source contains 82 theorems. The independent PR review replayed all 200 declarations, including generated ones, finding only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, with zero `sorry` and zero custom axioms. The earlier receipt and audit used narrower query sets, not different theorem counts.

NOR and relational composition with $J(M)=M$ force identity and transpose preservation. The accompanying proof gives sharp $|D|=\lambda$, repairs transitivity with unordered pairs with repetition, and obtains the full algebra colouring obstruction.

## Verification

Both Python scripts passed as standalone files in the three required modes: `-I -B`, `-I -O -B`, and `-I -B -W error`. Every run had zero bytes on stderr and no cache files. The three stdout files for each script were byte-identical.

| Script | Stdout SHA-256 |
|---|---|
| `verify_weissman_i1.py` | `2ad6146ac110caf239796794fea5f7d7bff2ecf7595faafcfd2a14229da9492a` |
| `verify_weissman_i1_independent.py` | `6c75c5c38f2cc831b740f00311cce15be8dbd9512d7fc660e54f0153d54766ad` |

`SHA256SUMS.txt` covers eight files, including this README, and excludes itself. Run `sha256sum -c SHA256SUMS.txt` from this directory to check all eight hashes.

The original authors ran direct file elaboration, not a project build. The independent PR reviewer independently compiled the file on Lean 4.37.1 with no diagnostics and ran `leanchecker --fresh` successfully. This documentation revision does not change the Lean source.
