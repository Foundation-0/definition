# Weissman deconstructed fields and the two operation $I_1$ actor

This bundle cross-checks every chapter of Martin H. Weissman's *The Galois Theory of Deconstructed Fields* against the four layers in `DEFINITION.md`. It also audits and formalises the two operation $I_1$ equivalence. It makes no consistency claim for $I_1$.

## Mathematical scope

`DECONSTRUCTED_FIELDS_AND_I1_ACTOR_STUDY.md` derives the exact matrix loss and independent tensor bounds. It gives the sharp two-site floor $3/8$, tracks countable smooth witnesses, and states strict `NO_FORCED_LINK`.

`WEISSMAN_I1_ADVERSARIAL_AUDIT.md` checks the proof and its quantifier scope. `RECURSIVE_WHY_PEEL_WEISSMAN_I1.md` records the recursive review, and `WEISSMAN_I1_RECEIPT.md` records the original verification evidence.

`TwoOpRelationActor.lean` is a standalone 872-line Lean 4 development. The supplied audit records 140 dependency probes using standard foundations only, with zero `sorry` and zero custom axioms.

NOR and relational composition with $J(M)=M$ force identity and transpose preservation. The accompanying proof gives sharp $|D|=\lambda$, repairs transitivity with unordered pairs with repetition, and obtains the full algebra colouring obstruction.

## Verification

Both Python scripts passed as standalone files in the three required modes: `-I -B`, `-I -O -B`, and `-I -B -W error`. Every run had zero bytes on stderr and no cache files. The three stdout files for each script were byte-identical.

| Script | Stdout SHA-256 |
|---|---|
| `verify_weissman_i1.py` | `2ad6146ac110caf239796794fea5f7d7bff2ecf7595faafcfd2a14229da9492a` |
| `verify_weissman_i1_independent.py` | `6c75c5c38f2cc831b740f00311cce15be8dbd9512d7fc660e54f0153d54766ad` |

`SHA256SUMS.txt` covers eight files, including this README, and excludes itself. Run `sha256sum -c SHA256SUMS.txt` from this directory to check all eight hashes.

No Lean project build was run for this shipment. The dependency probe results above come from the supplied audit. A static check here confirmed the 872-line count, the sole `Std` import, and no proof placeholders or custom axiom declarations.
