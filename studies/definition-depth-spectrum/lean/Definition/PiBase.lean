import Definition.Premodule
import Definition.CatZero
import Definition.AdelicSlope

/-!
# Positive rational rescaling

Multiplying both sides of an inequality by the same positive number
preserves its direction. The same question for heights also involves
the units used for local losses and pairings.

The three rescalings are separate. Scaling a premodule valuation changes
the rank normalization. No real logarithm or limit is defined here.
-/

namespace BareDefinition
namespace PiBase

/-! ## 1. Positive rational changes of scale -/

/-- Rescaling a `BarePremodule` valuation by any positive factor `κ > 0`. -/
def rescalePremodule {M : MatrixAction} (C : BarePremodule M) (κ : Rat) (hκ : 0 < κ) :
    BarePremodule M where
  Obj := C.Obj
  hom := C.hom
  mapSup := C.mapSup
  infComap := C.infComap
  val A := κ * C.val A
  one_mem := C.one_mem
  mul_mem := C.mul_mem
  mem_mapSup := C.mem_mapSup
  mem_infComap := C.mem_infComap
  val_mono := by
    intro ι A B h
    have hv := C.val_mono h
    have hdiff : 0 ≤ C.val B - C.val A := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind
  modular := by
    intro ι κ' A t B
    have hm := C.modular A t B
    grind

theorem rescalePremodule_dist {M : MatrixAction} (C : BarePremodule M) (κ : Rat) (hκ : 0 < κ)
    {ι : M.Arity} (A A' : C.Obj ι) :
    (rescalePremodule C κ hκ).dist A A' = κ * C.dist A A' := by
  unfold BarePremodule.dist BarePremodule.sup rescalePremodule
  grind

/-- Rescaling a `BareCatZeroCone` squared distance and inner product by `κ > 0`. -/
def rescaleCatZeroCone {X : Type} (C : BareCatZeroCone X) (κ : Rat) (hκ : 0 < κ) :
    BareCatZeroCone X where
  zero := C.zero
  smul := C.smul
  coneAdd := C.coneAdd
  inner x y := κ * C.inner x y
  distSq x y := κ * C.distSq x y
  distSq_nonneg := by
    intro x y
    exact Rat.mul_nonneg (by grind) (C.distSq_nonneg x y)
  distSq_self := by
    intro x
    rw [C.distSq_self]
    grind
  distSq_comm := by
    intro x y
    rw [C.distSq_comm]
  eq_of_distSq_zero := by
    intro x y h
    apply C.eq_of_distSq_zero
    by_cases hd : C.distSq x y = 0
    · exact hd
    · have hpos : 0 < C.distSq x y := by
        have hnn := C.distSq_nonneg x y
        grind
      have hmul := Rat.mul_pos hκ hpos
      grind
  inner_eq := by
    intro x y
    have h := C.inner_eq x y
    grind
  inner_smul_left := by
    intro a ha x y
    rw [C.inner_smul_left]
    grind
  inner_add_inner_le := by
    intro z x y
    have h := C.inner_add_inner_le z x y
    have hdiff : 0 ≤ C.inner z (C.coneAdd x y) - (C.inner z x + C.inner z y) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind
  inner_coneAdd_self_le := by
    intro x y
    have h := C.inner_coneAdd_self_le x y
    have hdiff : 0 ≤ C.inner x x + C.inner y y + 2 * C.inner x y -
        C.inner (C.coneAdd x y) (C.coneAdd x y) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

/-- Rescaling a `BareAdelicHeight` by any positive log-base factor `κ > 0`.
Dimension `dimS` is dimensionless and stays unchanged; `η`, `logDenom`, `index`, and
`hadamardSize` all multiply by `κ`. -/
def rescaleAdelicHeight (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ) : BareAdelicHeight where
  DefObj := H.DefObj
  directSum := H.directSum
  η A := κ * H.η A
  η_add := by intro A B; rw [H.η_add]; grind
  Presentation := H.Presentation
  source := H.source
  kernel := H.kernel
  logDenom P := κ * H.logDenom P
  dimS := H.dimS
  index P := κ * H.index P
  hadamardSize P := κ * H.hadamardSize P
  η_kernel_add_index_le := by
    intro P
    have h := H.η_kernel_add_index_le P
    have hdiff : 0 ≤ H.η (H.source P) + H.hadamardSize P -
        (H.η (H.kernel P) + H.index P) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

theorem rescaleAdelicHeight_deg (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ)
    (P : H.Presentation) :
    (rescaleAdelicHeight H κ hκ).deg P = κ * H.deg P := by
  unfold BareAdelicHeight.deg rescaleAdelicHeight
  grind

private theorem mul_le_mul_left_iff_pos {κ a b : Rat} (hκ : 0 < κ) :
    κ * a ≤ κ * b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hgt : 0 < a - b := by grind
      have hmul := Rat.mul_pos hκ hgt
      grind
  · intro h
    have hdiff : 0 ≤ b - a := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ κ by grind) hdiff
    grind

/-- The presentation inequality is invariant under positive rational rescaling. -/
theorem rescale_slope_iff (H : BareAdelicHeight) (κ : Rat) (hκ : 0 < κ)
    (P Q Z V : H.Presentation) (pP pQ pZ pV : Rat) :
    let H' := rescaleAdelicHeight H κ hκ
    (H'.adelicPresentationDeg P (κ * pP) + H'.adelicPresentationDeg Q (κ * pQ) ≤
      H'.adelicPresentationDeg Z (κ * pZ) + H'.adelicPresentationDeg V (κ * pV) +
        (H'.logDenom Q - H'.logDenom P) * (H'.dimS V - H'.dimS Q)) ↔
    (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ ≤
      H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
        (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
  intro H'
  have hdP := rescaleAdelicHeight_deg H κ hκ P
  have hdQ := rescaleAdelicHeight_deg H κ hκ Q
  have hdZ := rescaleAdelicHeight_deg H κ hκ Z
  have hdV := rescaleAdelicHeight_deg H κ hκ V
  have hLHS :
      H'.adelicPresentationDeg P (κ * pP) + H'.adelicPresentationDeg Q (κ * pQ) =
        κ * (H.adelicPresentationDeg P pP + H.adelicPresentationDeg Q pQ) := by
    unfold BareAdelicHeight.adelicPresentationDeg
    rw [hdP, hdQ]
    grind
  have hRHS :
      H'.adelicPresentationDeg Z (κ * pZ) + H'.adelicPresentationDeg V (κ * pV) +
          (H'.logDenom Q - H'.logDenom P) * (H'.dimS V - H'.dimS Q) =
        κ * (H.adelicPresentationDeg Z pZ + H.adelicPresentationDeg V pV +
          (H.logDenom Q - H.logDenom P) * (H.dimS V - H.dimS Q)) := by
    unfold BareAdelicHeight.adelicPresentationDeg
    rw [hdZ, hdV]
    change κ * H.deg Z + κ * pZ + (κ * H.deg V + κ * pV) +
        (κ * H.logDenom Q - κ * H.logDenom P) * (H.dimS V - H.dimS Q) = _
    grind
  rw [hLHS, hRHS]
  exact mul_le_mul_left_iff_pos hκ

/-- Rounding the two inputs down and the outputs down by at most `δ`
costs at most `2 * δ` in an additive inequality. -/
theorem quantized_ineq_slack {x y z w qx qy qz qw δ : Rat}
    (hx : qx ≤ x)
    (hy : qy ≤ y)
    (hz : z ≤ qz + δ)
    (hw : w ≤ qw + δ)
    (hineq : x + y ≤ z + w) :
    qx + qy ≤ qz + qw + 2 * δ := by
  grind

/-- For any fixed rational error and positive tolerance, every sufficiently
large positive scale makes the error smaller than that tolerance. -/
theorem slack_vanishes_at_scale (S : Rat) {ε : Rat} (hε : 0 < ε) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → 0 < N ∧ S / (N : Rat) < ε := by
  refine ⟨(S / ε).floor.toNat + 1, ?_⟩
  intro N hN
  have hpos : 0 < N := by omega
  have hbig : S / ε < (N : Rat) := by
    have hi : (S / ε).floor < (N : Int) := by omega
    exact Rat.floor_lt_iff.mp hi
  have hn : 0 < (N : Rat) := by exact_mod_cast hpos
  exact ⟨hpos, (Rat.div_lt_iff' hn).mpr ((Rat.div_lt_iff hε).mp hbig)⟩

end PiBase
end BareDefinition
