# Explorations

This folder holds tangential experiments, archived drafts, and disconnected Lean modules moved out of the Core Definition tree. Nothing in `explorations/` is part of the Core Definition under `lean/Definition/`.

## Layout

- `docs/` holds exploratory write-ups and notes:
  - `bridge.md`: an archived exploratory conversation with an AI peer that seeded several early hypotheses. Later checks against upstream source in `../ROOT_ISOLATION.md` section 5 refuted several of those hypotheses (for example, "shtuka" does not appear in the upstream code cited there).
  - `PI_BASE_JOIN_REPORT.md`, `CONVERGENCE_SPIRAL_AND_CROSS_POLLINATION.md`, `ITERATED_INCENTRE_CONVERGENCE.md`, and `QUAD_RAY_SLIDE_CONVERGENCE.md`: follow-on geometric and `ℤ[φ]` write-ups derived from that branch of work.
- `lean/` is a separate Lake package (`Explorations` and `ExplorationsCheck`) with a local path dependency on `../../lean`:
  - 5 modules that import Core definitions but cover peripheral topics (`SpiralConvergence`, `IncentreFractal`, `QuadRaySlide`, `TriadCerts`, `S2BarrierCerts`; 2,167 lines).
  - 25 modules with no import path to the Core roots `Premodule`, `CatZero`, or `AdelicSlope` (`S3SeamCerts`, `S3UnifiedCerts`, `S4SeamCerts`, `Lpi259PiCerts`, `S5HermitianUnitCerts`, `S5MilgramCerts`, `S6PhylogeneticCore`, `S6Parent`, and the 17 files under `S6Parent/`; 21,045 lines before the removals listed below).
- `scripts/verify_witt_obstruction.py`: an independent standard-library Python witness-generator for finite-field Witt arithmetic on concrete instances. It does not parse or verify the Lean theorem statements in `WittJetObstruction.lean` or `CollectiveWittObstruction.lean`, and its mathematical scope differs in both directions from those Lean files.

## Disclaimers

- **Witt-named files do not formalize Witt rings or Witt vectors.** `Explorations/S6Parent/WittJetObstruction.lean` and `Explorations/S6Parent/CollectiveWittObstruction.lean` contain no `WittVector`, `WittRing`, or Teichmuller definition. They prove finite `Nat` and `Int` arithmetic identities and inequalities under explicit, self-disclosed hypothesis boundaries (such as the Bezout intersection bound and triangular-lifting inequalities in `WittJetObstruction.lean` lines 12 to 16). Carry helpers such as `wittAddMod` and `wittMulMod` in `S3SeamCerts.lean` are integer pair helpers, not full Witt polynomials.
- **`S6Parent/` finite-check theorems carry broad names.** Many public theorems under `Explorations/S6Parent/` end in `_universal` even when they check finite cases, literal tables, or arithmetic inequalities on explicit parameters (105 of 198 public `S6Parent/` theorems on the pre-reorg commit used that suffix). Hardcoded finite group tables (such as the 24 elements of `SL_2(F_3)`) are valid for finite computation, and the suffix should not be read as a proof of a general number-theory theorem.
- **No module here proves any flagship conjecture.** No Lean file in `explorations/lean/` proves `abc`, RH, GRH, ERH, Vojta, or effective Zilber-Pink, and none links its finite arithmetic checks to the Core Definition axioms unless explicitly listed under the 5 peripheral Core-importing modules above.

## Removed Theater Sections

Two sections flagged in audit review were removed during the move into `explorations/`:

1. `Explorations/S6Parent/P3Join.lean` (`AdelicCarrierInterface` and `trivialAdelicCarrier`): removed because two fields (`eta_add` and `eta_infKer_add_le`) were tautologies (`A -> A` and `le_refl`), and the sole instance was all-zero on `Unit`. The unused `wave3Carrier` field in `Explorations/S6Parent/AdelicAlignment.lean` and the `carrier` field in `AdamsSurvivalSlot` were removed with it.
2. `Explorations/S6PhylogeneticCore.lean` (`Species`, `Chromosome`, `speciesNeeds`, `ToyWorld`, `holdsChrom`, `holdsSpecies`, `parentAStar`, `counterWorld`, and the five `phylo_*` theorems): removed because they checked a hand-written 8-by-7 Boolean matrix with no link to the file's Op0 to Op3 computations or to the conjectures used as names. The Op0 to Op3 finite computations and Theorems 24 and 25 (`weil_form_hasse_disc_iff_universal`, `pinned_mean_two_sided_bound_universal`) were kept.

## Building Optionally

The default Core build in `lean/` does not build or depend on `explorations/lean/`. To build and check the exploratory library on its own, run from `explorations/lean/`:

```sh
lake build
```
