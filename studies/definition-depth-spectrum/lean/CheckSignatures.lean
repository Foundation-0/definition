import Lean
import DepthSpectrum

/-!
Exact structural signature and full-environment axiom verifier for `DepthSpectrum`.
Checks `Lean.Expr.equal` (types, binder names, and binder infos) and `levelParams`
for all 15 headline theorems, verifies every constant across the four `DepthSpectrum`
modules against the allowed axiom set `{propext, Classical.choice, Quot.sound}` with
zero declared axioms and zero opaque constants, and enforces two-way equality of the
exact set of 8 literal-`[]`-axiom theorems over all 74 explicitly declared public
theorems directly from the kernel environment.
-/

namespace F0CAudit

open BareDefinition
open DepthSpectrum

private theorem Spec_depthStep_antitone
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n : Nat) :
    depthStep L t S (n + 1) ≤ depthStep L t S n :=
  depthStep_antitone L t S ht n

private theorem Spec_depthStep_bounds
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n : Nat) :
    0 ≤ depthStep L t S n ∧ depthStep L t S n ≤ R.val (R.map t S) :=
  depthStep_bounds L t S ht n

private theorem Spec_depthStep_eq_iff
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (n : Nat) :
    depthStep L t S (n + 1) = depthStep L t S n ↔
      P.sup (P.infComap (L.lat S (n + 2)) t (P.ball κ ((n + 2 : Nat) : Int)))
          (P.ball ι ((1 : Nat) : Int)) =
        P.sup (P.infComap (L.lat S (n + 1)) t (P.ball κ ((n + 1 : Nat) : Int)))
          (P.ball ι ((1 : Nat) : Int)) :=
  depthStep_eq_iff L t S ht n

private theorem Spec_depthStep_zero_implies_saturated
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) {n : Nat} (h0 : depthStep L t S n = 0) :
    ∀ m, n ≤ m → L.truncatedIndex t S m = L.truncatedIndex t S n :=
  depthStep_zero_implies_saturated L t S ht h0

private theorem Spec_totalDepthStep_antitone
    {M : MatrixAction} {R : BareRankModule M}
    (places : List (WeightedPlace R)) {ι κ : M.Arity}
    (t : M.Mat κ ι) (S : R.Obj ι) (ht : allIntegral places t) (n : Nat) :
    totalDepthStep places t S (n + 1) ≤ totalDepthStep places t S n :=
  totalDepthStep_antitone places t S ht n

private theorem Spec_realize_concave_profile
    (prof : ConcaveProfile) :
    ∃ (M : MatrixAction) (ι : M.Arity) (P : BarePlaceModule M) (R : BareRankModule M)
      (L : BareIntegralStructure M P R) (t : M.Mat ι ι) (S : R.Obj ι),
      M.card ι = 1 ∧ L.integral t ∧ R.map t S = S ∧ R.val S = 1 ∧
      (∀ n, L.truncatedIndex t S n = partialSum prof.Δ n) ∧
      (∀ n, depthStep L t S n = prof.Δ n) :=
  realize_concave_profile prof

private theorem Spec_depth_spectrum_classification
    (Δ : Nat → Rat) :
    (∃ (M : MatrixAction) (ι κ : M.Arity) (P : BarePlaceModule M) (R : BareRankModule M)
      (L : BareIntegralStructure M P R) (t : M.Mat κ ι) (S : R.Obj ι),
      L.integral t ∧ R.val (R.map t S) ≤ 1 ∧ ∀ n, depthStep L t S n = Δ n) ↔
    (∀ n, 0 ≤ Δ n) ∧ (∀ n, Δ (n + 1) ≤ Δ n) ∧ Δ 0 ≤ 1 :=
  depth_spectrum_classification Δ

private theorem Spec_realize_with_height_bound
    (prof : ConcaveProfile) (B : Rat) (hB : ∀ n, partialSum prof.Δ n ≤ B) :
    ∃ (H : BareAdelicHeight) (Q : H.Presentation),
      (∀ n, totalTruncatedIndex prof.places tGen line n ≤ H.index Q) ∧
      H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) = B ∧
      ∀ n, totalTruncatedIndex prof.places tGen line n ≤
        H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) :=
  realize_with_height_bound prof B hB

private theorem Spec_fourier_no_rat_lub_int
    (p : Int) (q : Nat) (hq : 0 < q) :
    (p * ((fact (max q 2) : Int) / (q : Int)) ≤ (factSum (max q 2) : Int) ∧
      p * (fact (max q 2 + 1) : Int) < (q : Int) * (factSum (max q 2 + 1) : Int)) ∨
    ((factSum (max q 2) : Int) + 1 ≤ p * ((fact (max q 2) : Int) / (q : Int)) ∧
      ((max q 2 * factSum (max q 2) + 1 : Nat) : Int) * (q : Int) <
        p * ((max q 2 * fact (max q 2) : Nat) : Int) ∧
      ∀ m : Nat, factSum m * (max q 2 * fact (max q 2)) ≤
        (max q 2 * factSum (max q 2) + 1) * fact m) :=
  fourier_no_rat_lub_int p q hq

private theorem Spec_irrational_supremum_gap
    (r : Rat) :
    (∃ n, r < invFactProfile.integralStructure.truncatedIndex tGen line n) ∨
      ∃ r' : Rat, r' < r ∧
        ∀ n, invFactProfile.integralStructure.truncatedIndex tGen line n ≤ r' :=
  irrational_supremum_gap r

private theorem Spec_irrational_supremum_obstruction :
    ∃ (H : BareAdelicHeight) (Q : H.Presentation),
      (∀ n, totalTruncatedIndex invFactProfile.places tGen line n ≤ H.index Q) ∧
      H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) = 2 ∧
      (∀ n, totalTruncatedIndex invFactProfile.places tGen line n ≤ 2) ∧
      ¬ HasRatLub (fun n => invFactProfile.integralStructure.truncatedIndex tGen line n) ∧
      ¬ HasRatLub (fun n => totalTruncatedIndex invFactProfile.places tGen line n) :=
  irrational_supremum_obstruction

private theorem Spec_height_bound_does_not_imply_rat_lub :
    ¬ ∀ (M : MatrixAction) (R : BareRankModule M) (places : List (WeightedPlace R))
      (ι κ : M.Arity) (t : M.Mat κ ι) (S : R.Obj ι) (H : BareAdelicHeight) (Q : H.Presentation),
      allIntegral places t → (∀ n, totalTruncatedIndex places t S n ≤ H.index Q) →
      HasRatLub (fun n => totalTruncatedIndex places t S n) :=
  height_bound_does_not_imply_rat_lub

private theorem Spec_finite_support_has_rat_lub
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (h : ∃ N, depthStep L t S N = 0) :
    HasRatLub (fun n => L.truncatedIndex t S n) :=
  finite_support_has_rat_lub L t S ht h

private theorem Spec_depthStep_pos_of_not_hasRatLub
    {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
    (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)
    (ht : L.integral t) (h : ¬ HasRatLub (fun n => L.truncatedIndex t S n)) (n : Nat) :
    0 < depthStep L t S n :=
  depthStep_pos_of_not_hasRatLub L t S ht h n

private theorem Spec_telescoping_infinite_support_has_rat_lub :
    (∀ n, 0 < depthStep telescopingProfile.integralStructure tGen line n) ∧
      IsRatLub (fun n => telescopingProfile.integralStructure.truncatedIndex tGen line n) 1 :=
  telescoping_infinite_support_has_rat_lub

open Lean Meta

#eval show MetaM Unit from do
  let env ← getEnv
  let pairs : List (Name × Name) := [
    (`DepthSpectrum.depthStep_antitone, ``Spec_depthStep_antitone),
    (`DepthSpectrum.depthStep_bounds, ``Spec_depthStep_bounds),
    (`DepthSpectrum.depthStep_eq_iff, ``Spec_depthStep_eq_iff),
    (`DepthSpectrum.depthStep_zero_implies_saturated, ``Spec_depthStep_zero_implies_saturated),
    (`DepthSpectrum.totalDepthStep_antitone, ``Spec_totalDepthStep_antitone),
    (`DepthSpectrum.realize_concave_profile, ``Spec_realize_concave_profile),
    (`DepthSpectrum.depth_spectrum_classification, ``Spec_depth_spectrum_classification),
    (`DepthSpectrum.realize_with_height_bound, ``Spec_realize_with_height_bound),
    (`DepthSpectrum.fourier_no_rat_lub_int, ``Spec_fourier_no_rat_lub_int),
    (`DepthSpectrum.irrational_supremum_gap, ``Spec_irrational_supremum_gap),
    (`DepthSpectrum.irrational_supremum_obstruction, ``Spec_irrational_supremum_obstruction),
    (`DepthSpectrum.height_bound_does_not_imply_rat_lub, ``Spec_height_bound_does_not_imply_rat_lub),
    (`DepthSpectrum.finite_support_has_rat_lub, ``Spec_finite_support_has_rat_lub),
    (`DepthSpectrum.depthStep_pos_of_not_hasRatLub, ``Spec_depthStep_pos_of_not_hasRatLub),
    (`DepthSpectrum.telescoping_infinite_support_has_rat_lub, ``Spec_telescoping_infinite_support_has_rat_lub)
  ]
  for (thmName, specName) in pairs do
    let some (.thmInfo ti) := env.find? thmName
      | throwError "missing or non-theorem {thmName}"
    let some (.thmInfo si) := env.find? specName
      | throwError "missing signature spec {specName}"
    if ti.levelParams != si.levelParams || !Lean.Expr.equal ti.type si.type then
      throwError "exact Lean.Expr.equal/levelParams mismatch for {thmName}:\n  got: {ti.type} ({ti.levelParams})\n  exp: {si.type} ({si.levelParams})"

  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mods : List Name := [
    `DepthSpectrum,
    `DepthSpectrum.Concavity,
    `DepthSpectrum.Realization,
    `DepthSpectrum.Obstruction
  ]
  let mut totalConsts : Nat := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      totalConsts := totalConsts + 1
      let some ci := env.find? n | throwError "missing constant {n}"
      if ci matches .axiomInfo _ then
        throwError "declared axiom forbidden: {n}"
      if ci matches .opaqueInfo _ then
        throwError "opaque constant forbidden: {n}"
      let axs ← Lean.collectAxioms n
      for a in axs do
        if !allowed.contains a then
          throwError "unauthorized axiom {a} in {n}"
  if totalConsts != 412 then
    throwError "expected 412 DepthSpectrum constants, got {totalConsts}"

  let publicTheorems : List Name := [
    `DepthSpectrum.depthStep_eq,
    `DepthSpectrum.kernelLattice_antitone,
    `DepthSpectrum.kernelDigit_antitone,
    `DepthSpectrum.depthStep_antitone_le,
    `DepthSpectrum.depthStep_antitone,
    `DepthSpectrum.depthStep_bounds,
    `DepthSpectrum.depthStep_eq_iff,
    `DepthSpectrum.depthStep_zero_implies_saturated,
    `DepthSpectrum.totalDepthStep_nil,
    `DepthSpectrum.totalDepthStep_cons,
    `DepthSpectrum.totalDepthStep_antitone_le,
    `DepthSpectrum.totalDepthStep_antitone,
    `DepthSpectrum.ConcaveProfile.tail_nonneg,
    `DepthSpectrum.ConcaveProfile.mass_nonneg,
    `DepthSpectrum.ConcaveProfile.tail_antitone,
    `DepthSpectrum.ConcaveProfile.exists_cutoff,
    `DepthSpectrum.ConcaveProfile.mean_cutoff,
    `DepthSpectrum.ConcaveProfile.mean_cutoff_le,
    `DepthSpectrum.ConcaveProfile.mean_add,
    `DepthSpectrum.ConcaveProfile.mean_shift,
    `DepthSpectrum.ConcaveProfile.headSum_le,
    `DepthSpectrum.ConcaveProfile.mass_mul_le_headSum_sub,
    `DepthSpectrum.shift_zero,
    `DepthSpectrum.shift_add,
    `DepthSpectrum.shift_nonneg,
    `DepthSpectrum.le_shift,
    `DepthSpectrum.ConcaveProfile.logVol_eq,
    `DepthSpectrum.ConcaveProfile.Agree.symm,
    `DepthSpectrum.ConcaveProfile.Agree.maps,
    `DepthSpectrum.ConcaveProfile.lim_mul_le,
    `DepthSpectrum.ConcaveProfile.maps_zero_le,
    `DepthSpectrum.ConcaveProfile.logVol_mono,
    `DepthSpectrum.ConcaveProfile.logVol_congr,
    `DepthSpectrum.ConcaveProfile.int_le_of_mul_sub_nonpos,
    `DepthSpectrum.ConcaveProfile.agree_of_logVol_le,
    `DepthSpectrum.ConcaveProfile.logVol_modular,
    `DepthSpectrum.ConcaveProfile.logVol_twist,
    `DepthSpectrum.ConcaveProfile.logVol_const,
    `DepthSpectrum.ConcaveProfile.toLattice_eq,
    `DepthSpectrum.ConcaveProfile.maps_congr,
    `DepthSpectrum.ConcaveProfile.mapSup_congr,
    `DepthSpectrum.ConcaveProfile.infComap_congr,
    `DepthSpectrum.ConcaveProfile.twist_congr,
    `DepthSpectrum.lineRankModule_val_false,
    `DepthSpectrum.lineRankModule_val_true,
    `DepthSpectrum.map_tGen_line,
    `DepthSpectrum.ConcaveProfile.tGen_integral,
    `DepthSpectrum.ConcaveProfile.mean_min,
    `DepthSpectrum.ConcaveProfile.realize_truncatedIndex_eq,
    `DepthSpectrum.ConcaveProfile.realize_depthStep_eq,
    `DepthSpectrum.ConcaveProfile.places_allIntegral,
    `DepthSpectrum.ConcaveProfile.realize_totalTruncatedIndex_eq,
    `DepthSpectrum.realize_concave_profile,
    `DepthSpectrum.depth_spectrum_classification,
    `DepthSpectrum.realize_with_height_bound,
    `DepthSpectrum.fact_pos,
    `DepthSpectrum.dvd_fact,
    `DepthSpectrum.factSum_tail_strong,
    `DepthSpectrum.factSum_tail_bound,
    `DepthSpectrum.factSum_mono,
    `DepthSpectrum.factSum_upper,
    `DepthSpectrum.fourier_no_rat_lub_int,
    `DepthSpectrum.not_hasRatLub_of_gap,
    `DepthSpectrum.partialSum_invFact,
    `DepthSpectrum.partialSum_invFact_le_two,
    `DepthSpectrum.partialSum_invFact_gap,
    `DepthSpectrum.irrational_supremum_gap,
    `DepthSpectrum.irrational_supremum_obstruction,
    `DepthSpectrum.height_bound_does_not_imply_rat_lub,
    `DepthSpectrum.isRatLub_of_depthStep_zero,
    `DepthSpectrum.finite_support_has_rat_lub,
    `DepthSpectrum.depthStep_pos_of_not_hasRatLub,
    `DepthSpectrum.partialSum_telescoping,
    `DepthSpectrum.telescoping_infinite_support_has_rat_lub
  ]
  let zeroAxiomTargets : List Name := [
    `DepthSpectrum.shift_nonneg,
    `DepthSpectrum.fact_pos,
    `DepthSpectrum.dvd_fact,
    `DepthSpectrum.factSum_tail_strong,
    `DepthSpectrum.factSum_tail_bound,
    `DepthSpectrum.factSum_mono,
    `DepthSpectrum.factSum_upper,
    `DepthSpectrum.fourier_no_rat_lub_int
  ]
  if publicTheorems.length != 74 then
    throwError "expected 74 public theorem names, got {publicTheorems.length}"
  let mut actualZeroCount : Nat := 0
  for n in publicTheorems do
    let some (.thmInfo _) := env.find? n
      | throwError "public theorem target is not a theorem: {n}"
    let axs ← Lean.collectAxioms n
    let expectedZero := zeroAxiomTargets.contains n
    if axs.isEmpty != expectedZero then
      throwError "zero-axiom exact-set mismatch for {n}: axioms={axs.toList}, expectedZero={expectedZero}"
    if axs.isEmpty then
      actualZeroCount := actualZeroCount + 1
  if actualZeroCount != zeroAxiomTargets.length then
    throwError "expected {zeroAxiomTargets.length} zero-axiom public theorems, got {actualZeroCount}"

end F0CAudit
