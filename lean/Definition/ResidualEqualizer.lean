import Definition.Premodule

/-!
# Rank axioms and a quadratic defect

How many rules about dimension do we have to assume? Two of the rules
follow from the others. Squaring the dimensions also shows why a matrix
that sends some vectors to zero needs special care.

Strictness and the universal property of the relative image suffice to
recover two laws of a rank module. The quadratic defect can be negative
when the matrix has a kernel.
-/

namespace BareDefinition
namespace ResidualEqualizer

/-! ## 1. Recovering two laws (`[]`-axiom derivation of `val_mono` and `mul_mem`) -/

/-- Value-order-abstract derivation of monotonicity from strictness: uses zero axioms (`[]`). -/
theorem val_mono_derived_abs {α Obj : Type} (lev : α → α → Prop)
    (dec : ∀ x y, Decidable (lev x y))
    (tot : ∀ x y, ¬ lev y x → lev x y)
    (le : Obj → Obj → Prop) (val : Obj → α)
    (strict : ∀ {A B : Obj}, le A B → lev (val B) (val A) → A = B)
    {A B : Obj} (h : le A B) : lev (val A) (val B) :=
  match dec (val B) (val A) with
  | .isTrue hv => by
      have hAB : A = B := strict h hv
      subst hAB
      exact hv
  | .isFalse hv => tot _ _ hv

/-- Pruned abstract rank-module core WITHOUT `val_mono` and WITHOUT `mul_mem`. -/
structure PrunedRankCoreAbs (M : MatrixAction) (α : Type) (lev : α → α → Prop) where
  Obj : M.Arity → Type
  hom : {ι κ : M.Arity} → Obj ι → Obj κ → M.Mat κ ι → Prop
  mapSup : {ι κ : M.Arity} → Obj ι → M.Mat κ ι → Obj κ → Obj κ
  infComap : {ι κ : M.Arity} → Obj ι → M.Mat κ ι → Obj κ → Obj ι
  val : {ι : M.Arity} → Obj ι → α
  one_mem : ∀ {ι} (A : Obj ι), hom A A (M.idMat ι)
  mem_mapSup : ∀ {ι κ μ} {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s : M.Mat μ κ} {t : M.Mat κ ι},
    hom (mapSup A t B) Y s ↔ hom A Y (M.compMat s t) ∧ hom B Y s
  mem_infComap : ∀ {ι κ μ} {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s : M.Mat ι μ} {t : M.Mat κ ι},
    hom X (infComap A t B) s ↔ hom X A s ∧ hom X B (M.compMat t s)
  eq_of_val_le : ∀ {ι} {A B : Obj ι}, hom A B (M.idMat ι) → lev (val B) (val A) → A = B
  bot : (ι : M.Arity) → Obj ι
  top : (ι : M.Arity) → Obj ι
  bot_le : ∀ {ι} (A : Obj ι), hom (bot ι) A (M.idMat ι)
  le_top : ∀ {ι} (A : Obj ι), hom A (top ι) (M.idMat ι)

/-- **Redundancy Certificate (`[]` axioms):** composition closure `mul_mem` is derivable
from `one_mem`, `mem_mapSup`, `eq_of_val_le`, and totality over any decidable total order. -/
theorem mul_mem_derived_abs {M : MatrixAction} {α : Type} {lev : α → α → Prop}
    (dec : ∀ x y, Decidable (lev x y))
    (tot : ∀ x y, ¬ lev y x → lev x y)
    (C : PrunedRankCoreAbs M α lev)
    {ι κ μ : M.Arity} {A : C.Obj ι} {B : C.Obj κ} {D : C.Obj μ}
    {s : M.Mat μ κ} {t : M.Mat κ ι}
    (hs : C.hom B D s) (ht : C.hom A B t) : C.hom A D (M.compMat s t) := by
  have hEB : C.hom (C.mapSup A t B) B (M.idMat κ) :=
    C.mem_mapSup.mpr ⟨by rw [M.id_comp]; exact ht, C.one_mem B⟩
  have hBE : C.hom B (C.mapSup A t B) (M.idMat κ) :=
    (C.mem_mapSup.mp (C.one_mem _)).2
  have hv := val_mono_derived_abs lev dec tot (fun X Y => C.hom X Y (M.idMat κ)) C.val
    (fun h h' => C.eq_of_val_le h h') hBE
  have eq := C.eq_of_val_le hEB hv
  exact (C.mem_mapSup.mp (show C.hom (C.mapSup A t B) D s by rwa [eq])).1

/-- Pruned `Rat`-valued rank core (omits redundant `val_mono` and `mul_mem`). -/
structure PrunedRankCore (M : MatrixAction) extends PrunedRankCoreAbs M Rat (fun x y => x ≤ y) where
  modular : ∀ {ι κ} (A : Obj ι) (t : M.Mat κ ι) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B
  val_bot : ∀ (ι : M.Arity), val (bot ι) = 0
  val_top : ∀ (ι : M.Arity), val (top ι) = M.card ι

/-- Every `PrunedRankCore` upgrades canonically to a full `BareRankModule`. -/
def PrunedRankCore.toBareRankModule {M : MatrixAction} (C : PrunedRankCore M) :
    BareRankModule M where
  Obj := C.Obj
  hom := C.hom
  mapSup := C.mapSup
  infComap := C.infComap
  val := C.val
  one_mem := C.one_mem
  mul_mem := fun hs ht =>
    mul_mem_derived_abs (fun _ _ => inferInstance)
      (fun _ _ h => Rat.le_of_lt (Rat.not_le.mp h)) C.toPrunedRankCoreAbs hs ht
  mem_mapSup := C.mem_mapSup
  mem_infComap := C.mem_infComap
  val_mono := fun h =>
    val_mono_derived_abs (fun x y : Rat => x ≤ y) (fun _ _ => inferInstance)
      (fun _ _ h' => Rat.le_of_lt (Rat.not_le.mp h'))
      (fun X Y => C.hom X Y (M.idMat _)) C.val (fun h1 h2 => C.eq_of_val_le h1 h2) h
  modular := C.modular
  eq_of_val_le := C.eq_of_val_le
  bot := C.bot
  top := C.top
  bot_le := C.bot_le
  le_top := C.le_top
  val_bot := C.val_bot
  val_top := C.val_top

/-! ## 2. BareRankModule (`Rat`) Residual Equalizer Specialization -/

/-- Residual equalizer rank `r_+ = dim(t A + B) - dim B = dim A - dim(A ∩ t⁻¹ B)`. -/
def residualPlus {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ) : Rat :=
  R.val (R.mapSup A t B) - R.val B

/-- Dual residual rank `r_- = dim(t A + B) - dim A = dim B - dim(A ∩ t⁻¹ B)`. -/
def residualMinus {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ) : Rat :=
  R.val (R.mapSup A t B) - R.val A

/-- Quadratic defect identity on a `BareRankModule`.
`dim(A ∩ t⁻¹ B)^2 + dim(tA + B)^2 - dim A^2 - dim B^2 = 2 * r_+ * r_-`. -/
theorem residual_supermodularity {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ) :
    R.val (R.infComap A t B) * R.val (R.infComap A t B) +
      R.val (R.mapSup A t B) * R.val (R.mapSup A t B) -
      R.val A * R.val A - R.val B * R.val B =
    2 * residualPlus R A t B * residualMinus R A t B := by
  have hmod := R.modular A t B
  unfold residualPlus residualMinus
  grind

/-- Injective case.
If `dim(A ∩ ker t) = 0`, then both residual ranks are nonnegative, so `δ(A, B, t) >= 0`. -/
theorem residual_nonneg_of_injective {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ)
    (hInj : R.val (R.infKer A t) = 0) :
    0 ≤ 2 * residualPlus R A t B * residualMinus R A t B := by
  have hB : R.val B ≤ R.val (R.mapSup A t B) :=
    R.val_mono (R.mem_mapSup_self A t B).2
  have hmap_le : R.le (R.map t A) (R.mapSup A t B) :=
    R.mapSup_mono (R.le_refl A) (R.bot_le B)
  have hmap_val : R.val (R.map t A) ≤ R.val (R.mapSup A t B) := R.val_mono hmap_le
  have hrn : R.val (R.map t A) + R.val (R.infKer A t) = R.val A := R.rank_nullity t A
  rw [hInj] at hrn
  have hA : R.val A ≤ R.val (R.mapSup A t B) := by grind
  unfold residualPlus residualMinus
  have hp : 0 ≤ R.val (R.mapSup A t B) - R.val B := by grind
  have hm : 0 ≤ R.val (R.mapSup A t B) - R.val A := by grind
  have h2p : 0 ≤ 2 * (R.val (R.mapSup A t B) - R.val B) := by grind
  exact Rat.mul_nonneg h2p hm

/-- Kernel bound.
For any `A, t, B`, `δ(A, B, t) >= -2 * dim(t A) * dim(A ∩ ker t)`. -/
theorem residual_lower_bound_kernel {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ) :
    -(2 * R.val (R.map t A) * R.val (R.infKer A t)) ≤
      2 * residualPlus R A t B * residualMinus R A t B := by
  have hB : R.val B ≤ R.val (R.mapSup A t B) :=
    R.val_mono (R.mem_mapSup_self A t B).2
  have hmap_val : R.val (R.map t A) ≤ R.val (R.mapSup A t B) :=
    R.val_mono (R.mapSup_mono (R.le_refl A) (R.bot_le B))
  have hker_le : R.val (R.infKer A t) ≤ R.val (R.infComap A t B) :=
    R.val_mono (R.infComap_mono (R.le_refl A) (R.bot_le B))
  have hrn := R.rank_nullity t A
  have hmod := R.modular A t B
  have hk_nn := R.val_nonneg (R.infKer A t)
  unfold residualPlus residualMinus
  have h1 : 0 ≤ R.val (R.mapSup A t B) - R.val B := by grind
  have h2 : 0 ≤ R.val (R.mapSup A t B) - R.val A + R.val (R.infKer A t) := by grind
  have h3 : 0 ≤ R.val (R.map t A) - (R.val (R.mapSup A t B) - R.val B) := by grind
  have hm1 := Rat.mul_nonneg (show 0 ≤ 2 * (R.val (R.mapSup A t B) - R.val B) by grind) h2
  have hm2 := Rat.mul_nonneg (show 0 ≤ 2 * R.val (R.infKer A t) by grind) h3
  grind

/-- Rank-nullity bounds the quadratic loss in terms of the image and kernel.
No height or assumed slack enters this inequality. -/
theorem slope_inequality_residual {M : MatrixAction} (R : BareRankModule M) {ι κ}
    (A : R.Obj ι) (t : M.Mat κ ι) (B : R.Obj κ) :
    0 ≤ R.val (R.infComap A t B) * R.val (R.infComap A t B) +
        R.val (R.mapSup A t B) * R.val (R.mapSup A t B) -
        R.val A * R.val A - R.val B * R.val B +
        2 * R.val (R.map t A) * R.val (R.infKer A t) := by
  rw [residual_supermodularity]
  have := residual_lower_bound_kernel R A t B
  grind

end ResidualEqualizer
end BareDefinition
