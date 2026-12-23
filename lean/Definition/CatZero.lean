/-!
# Adding two points

Take their midpoint and double its distance from the origin. How much
can the sum move when one of the points moves?

`BareCatZeroCone` keeps algebraic laws from `lsernau/abc-lean@6b1a33c`,
`src/Lib/CatZero/Basic.lean:80`. Squared distances let us use rational
numbers. The laws imply the norm identity, a distance bound and
Cauchy-Schwarz. The cone here has no completeness assumption.
-/

namespace BareDefinition

/-- Algebraic CAT(0) cone over `Rat`: apex `0`, nonnegative scaling, inner product,
squared distance, and midpoint-doubling cone sum `coneAdd` (denoted `x ∔ y`). -/
structure BareCatZeroCone (X : Type) where
  zero : X
  smul : (a : Rat) → 0 ≤ a → X → X
  coneAdd : X → X → X
  inner : X → X → Rat
  distSq : X → X → Rat
  distSq_nonneg : ∀ x y, 0 ≤ distSq x y
  distSq_self : ∀ x, distSq x x = 0
  distSq_comm : ∀ x y, distSq x y = distSq y x
  eq_of_distSq_zero : ∀ {x y}, distSq x y = 0 → x = y
  inner_eq : ∀ x y, inner x y = (distSq x zero + distSq y zero - distSq x y) / 2
  inner_smul_left : ∀ (a : Rat) (ha : 0 ≤ a) (x y : X),
    inner (smul a ha x) y = a * inner x y
  inner_add_inner_le : ∀ z x y, inner z x + inner z y ≤ inner z (coneAdd x y)
  inner_coneAdd_self_le : ∀ x y,
    inner (coneAdd x y) (coneAdd x y) ≤ inner x x + inner y y + 2 * inner x y

namespace BareCatZeroCone

variable {X : Type} (C : BareCatZeroCone X)

/-- Squared norm `‖x‖² = d(x, 0)²`. -/
def normSq (x : X) : Rat := C.distSq x C.zero

theorem normSq_nonneg (x : X) : 0 ≤ C.normSq x :=
  C.distSq_nonneg x C.zero

theorem inner_comm (x y : X) : C.inner x y = C.inner y x := by
  rw [C.inner_eq, C.inner_eq, C.distSq_comm x y]
  grind

theorem inner_self (x : X) : C.inner x x = C.normSq x := by
  rw [C.inner_eq, C.distSq_self]
  unfold normSq
  grind

theorem inner_zero_left (x : X) : C.inner C.zero x = 0 := by
  rw [C.inner_eq, C.distSq_self, C.distSq_comm C.zero x]
  grind

theorem inner_zero_right (x : X) : C.inner x C.zero = 0 := by
  rw [C.inner_comm, C.inner_zero_left]

theorem distSq_eq (x y : X) :
    C.distSq x y = C.normSq x + C.normSq y - 2 * C.inner x y := by
  have h := C.inner_eq x y
  unfold normSq
  grind

theorem two_mul_inner_le (x y : X) :
    2 * C.inner x y ≤ C.normSq x + C.normSq y := by
  have h1 := C.distSq_eq x y
  have h2 := C.distSq_nonneg x y
  grind

theorem eq_of_inner_self_le {x y : X}
    (hx : C.inner x x ≤ C.inner x y) (hy : C.inner y y ≤ C.inner y x) : x = y := by
  apply C.eq_of_distSq_zero
  have h1 := C.distSq_eq x y
  have h2 := C.distSq_nonneg x y
  have sx := C.inner_self x
  have sy := C.inner_self y
  have hc := C.inner_comm x y
  grind

/-- Points in a CAT(0) cone are uniquely determined by their inner products. -/
theorem ext_inner_right {x y : X} (h : ∀ z, C.inner x z = C.inner y z) : x = y := by
  apply C.eq_of_inner_self_le
  · have h1 := h x; rw [C.inner_comm y x] at h1; grind
  · have h2 := h y; rw [C.inner_comm x y] at h2; grind

/-- Exact squared norm of a cone sum: equality follows from the two cone axioms. -/
theorem normSq_coneAdd_eq (x y : X) :
    C.normSq (C.coneAdd x y) = C.normSq x + C.normSq y + 2 * C.inner x y := by
  have hup := C.inner_coneAdd_self_le x y
  have h1 := C.inner_add_inner_le (C.coneAdd x y) x y
  have h2 := C.inner_add_inner_le x x y
  have h3 := C.inner_add_inner_le y x y
  have c1 := C.inner_comm (C.coneAdd x y) x
  have c2 := C.inner_comm (C.coneAdd x y) y
  have c3 := C.inner_comm x y
  have sx := C.inner_self x
  have sy := C.inner_self y
  have sxy := C.inner_self (C.coneAdd x y)
  grind

/-- Core CAT(0) expansion inequality (`‖s - x - y‖² >= d(s, x ∔ y)²`). -/
theorem distSq_coneAdd_le (s x y : X) :
    C.distSq s (C.coneAdd x y) ≤
      C.normSq s + C.normSq x + C.normSq y + 2 * C.inner x y -
        2 * C.inner s x - 2 * C.inner s y := by
  have hd := C.distSq_eq s (C.coneAdd x y)
  have hn := C.normSq_coneAdd_eq x y
  have hi := C.inner_add_inner_le s x y
  grind

/-- Scaling by a nonnegative rational multiplies squared norm by `a²`. -/
theorem normSq_smul (a : Rat) (ha : 0 ≤ a) (x : X) :
    C.normSq (C.smul a ha x) = a * a * C.normSq x := by
  have h1 := C.inner_self (C.smul a ha x)
  have h2 := C.inner_smul_left a ha x (C.smul a ha x)
  have h3 := C.inner_comm x (C.smul a ha x)
  have h4 := C.inner_smul_left a ha x x
  have h5 := C.inner_self x
  grind

private theorem div_nonneg_of_pos {u v : Rat} (hu : 0 ≤ u) (hv : 0 < v) : 0 ≤ u / v := by
  by_cases h : 0 ≤ u / v
  · exact h
  · have hneg : 0 < -(u / v) := by grind
    have hmul := Rat.mul_pos hneg hv
    have hcancel : (u / v) * v = u := Rat.div_mul_cancel (by grind)
    grind

/-- Algebraic Cauchy-Schwarz in any CAT(0) cone: `(⟪x, y⟫)² <= ‖x‖² ‖y‖²`. -/
theorem inner_sq_le_normSq_mul_normSq (x y : X) :
    C.inner x y * C.inner x y ≤ C.normSq x * C.normSq y := by
  by_cases hx : C.normSq x = 0
  · have hzero : x = C.zero := C.eq_of_distSq_zero hx
    rw [hzero, C.inner_zero_left]
    have h0 : C.normSq C.zero = 0 := C.distSq_self C.zero
    rw [h0]
    grind
  · have hx_pos : 0 < C.normSq x := by
      have hnn := C.normSq_nonneg x
      grind
    by_cases hneg : C.inner x y ≤ 0
    · let a : Rat := (-C.inner x y) / C.normSq x
      have ha : 0 ≤ a := div_nonneg_of_pos (by grind) hx_pos
      have hsum_nn : 0 ≤ C.normSq (C.coneAdd (C.smul a ha x) y) := C.normSq_nonneg _
      have hsum := C.normSq_coneAdd_eq (C.smul a ha x) y
      have hns := C.normSq_smul a ha x
      have his := C.inner_smul_left a ha x y
      have ha_mul : a * C.normSq x = -C.inner x y := Rat.div_mul_cancel (by grind)
      have hfinal : 0 ≤ a * a * C.normSq x + C.normSq y + 2 * (a * C.inner x y) := by grind
      have hmul := Rat.mul_nonneg hfinal (C.normSq_nonneg x)
      have hident :
          (a * a * C.normSq x + C.normSq y + 2 * (a * C.inner x y)) * C.normSq x =
            C.normSq x * C.normSq y - C.inner x y * C.inner x y := by
        grind
      grind
    · let a : Rat := C.inner x y / C.normSq x
      have ha : 0 ≤ a := div_nonneg_of_pos (by grind) hx_pos
      have hd := C.distSq_nonneg (C.smul a ha x) y
      have heq := C.distSq_eq (C.smul a ha x) y
      have hns := C.normSq_smul a ha x
      have his := C.inner_smul_left a ha x y
      have ha_mul : a * C.normSq x = C.inner x y := Rat.div_mul_cancel (by grind)
      have hfinal : 0 ≤ a * a * C.normSq x + C.normSq y - 2 * (a * C.inner x y) := by grind
      have hmul := Rat.mul_nonneg hfinal (C.normSq_nonneg x)
      have hident :
          (a * a * C.normSq x + C.normSq y - 2 * (a * C.inner x y)) * C.normSq x =
            C.normSq x * C.normSq y - C.inner x y * C.inner x y := by
        grind
      grind

end BareCatZeroCone

end BareDefinition
