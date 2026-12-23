namespace BareDefinition
namespace ResidualEqualizer

/-! ## 2. Pure Constructive `Int` Residual-Equalizer Algebra (`[]` axioms!) -/

private theorem int_sq_expand_sub (u v : Int) :
    (u - v) * (u - v) = u * u + v * v - 2 * u * v := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [Int.two_mul, Int.add_mul, Int.neg_add]
  ac_rfl

private theorem int_sq_add2 (u v : Int) :
    (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u, Int.two_mul]
  ac_rfl

/-- **Pure Constructive Master Identity (`[]` axioms):**
Whenever `sp + ip = a + b` over `Int`, writing `r_+ = sp - b` and `r_- = sp - a`,
`ip^2 + sp^2 = a^2 + b^2 + 2 * r_+ * r_-` (equivalently `δ = ip^2 + sp^2 - a^2 - b^2 = 2 r_+ r_-`). -/
theorem int_residual_supermodularity (a b ip sp : Int) (hmod : sp + ip = a + b) :
    ip * ip + sp * sp - a * a - b * b = 2 * (sp - b) * (sp - a) := by
  have hip : ip = a + b - sp := by
    rw [← hmod, Int.add_comm sp ip, Int.add_sub_cancel]
  have h1 : (sp - b) * (sp - a) = sp * sp - sp * a - b * sp + b * a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg]
    ac_rfl
  have h2 : ip * ip = a * a + b * b + sp * sp + 2 * (a * b) - 2 * (a * sp) - 2 * (b * sp) := by
    rw [hip, int_sq_expand_sub (a + b) sp, int_sq_add2 a b]
    rw [Int.mul_add 2 a b, Int.add_mul (2 * a) (2 * b) sp]
    rw [Int.mul_assoc 2 a sp, Int.mul_assoc 2 b sp]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add]
    ac_rfl
  rw [Int.mul_assoc 2 (sp - b) (sp - a), h1, h2]
  rw [Int.mul_comm b sp, Int.mul_comm b a, Int.mul_comm sp a]
  rw [Int.mul_add 2, Int.mul_sub 2, Int.mul_sub 2]
  rw [Int.two_mul (sp * sp)]
  simp only [Int.sub_eq_add_neg]
  have hc1 : a * a + -(a * a) = 0 := Int.add_right_neg (a * a)
  have hc2 : b * b + -(b * b) = 0 := Int.add_right_neg (b * b)
  calc
    a * a + b * b + sp * sp + 2 * (a * b) + -(2 * (a * sp)) + -(2 * (sp * b)) + sp * sp + -(a * a) + -(b * b)
        = (a * a + -(a * a)) + (b * b + -(b * b)) +
          (sp * sp + sp * sp + -(2 * (a * sp)) + -(2 * (sp * b)) + 2 * (a * b)) := by ac_rfl
    _ = 0 + 0 + (sp * sp + sp * sp + -(2 * (a * sp)) + -(2 * (sp * b)) + 2 * (a * b)) := by rw [hc1, hc2]
    _ = sp * sp + sp * sp + -(2 * (a * sp)) + -(2 * (sp * b)) + 2 * (a * b) := by
          rw [Int.zero_add, Int.zero_add]

/-- **Constructive Projection A (`[]` axioms):** whenever `b <= sp` and `a <= sp`
(injective transport), the residual defect `2 * (sp - b) * (sp - a)` is nonnegative. -/
theorem int_residual_nonneg_of_injective (a b sp : Int) (hb : b ≤ sp) (ha : a ≤ sp) :
    0 ≤ 2 * (sp - b) * (sp - a) := by
  have h1 : 0 ≤ sp - b := Int.sub_nonneg_of_le hb
  have h2 : 0 ≤ sp - a := Int.sub_nonneg_of_le ha
  have h2nn : (0 : Int) ≤ 2 := Int.ofNat_le.mpr (Nat.zero_le 2)
  have h3 : 0 ≤ (2 : Int) * (sp - b) := Int.mul_nonneg h2nn h1
  exact Int.mul_nonneg h3 h2

/-- **Constructive Projection B (`[]` axioms):** sharp kernel lower bound for arbitrary
(possibly nilpotent) transport `t` with kernel rank `k = dim(A ∩ ker t) >= 0`:
if `b <= sp`, `sp <= a + b - k` (i.e. `r_+ <= dim(tA) = a - k`), and `a - k <= sp`
(i.e. `r_- >= -k`), then `-2 * (a - k) * k <= 2 * (sp - b) * (sp - a)`. -/
theorem int_residual_lower_bound_kernel (a b sp k : Int)
    (hk : 0 ≤ k) (hb : b ≤ sp) (hker_lo : a - k ≤ sp) (himg_hi : sp ≤ a + b - k) :
    -(2 * (a - k) * k) ≤ 2 * (sp - b) * (sp - a) := by
  have hrp_nn : 0 ≤ sp - b := Int.sub_nonneg.mpr hb
  have hrp_le : sp - b ≤ a - k := by
    have h1 := Int.sub_le_sub_right himg_hi b
    have h2 : a + b - k - b = a - k := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      calc
        a + b + -k + -b = a + -k + (b + -b) := by ac_rfl
        _ = a + -k + 0 := by rw [Int.add_right_neg]
        _ = a + -k := Int.add_zero _
    rw [h2] at h1
    exact h1
  have hrm_ge : -k ≤ sp - a := by
    have h1 := Int.sub_le_sub_right hker_lo a
    have h2 : a - k - a = -k := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      calc
        a + -k + -a = -k + (a + -a) := by ac_rfl
        _ = -k + 0 := by rw [Int.add_right_neg]
        _ = -k := Int.add_zero _
    rw [h2] at h1
    exact h1
  have hstep1 : 2 * (sp - b) * (-k) ≤ 2 * (sp - b) * (sp - a) := by
    have h2rp : 0 ≤ 2 * (sp - b) := Int.mul_nonneg (by decide) hrp_nn
    have hdiff : 0 ≤ (sp - a) - (-k) := Int.sub_nonneg.mpr hrm_ge
    have hmul := Int.mul_nonneg h2rp hdiff
    rw [Int.mul_sub] at hmul
    exact Int.sub_nonneg.mp hmul
  have hstep2 : -(2 * (a - k) * k) ≤ 2 * (sp - b) * (-k) := by
    have hdiff : 0 ≤ (a - k) - (sp - b) := Int.sub_nonneg.mpr hrp_le
    have h2k : 0 ≤ 2 * k := Int.mul_nonneg (by decide) hk
    have hmul := Int.mul_nonneg h2k hdiff
    have heq : 2 * k * ((a - k) - (sp - b)) = 2 * (sp - b) * (-k) - (-(2 * (a - k) * k)) := by
      rw [Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_neg, Int.mul_neg]
      ac_rfl
    rw [heq] at hmul
    exact Int.sub_nonneg.mp hmul
  exact Int.le_trans hstep2 hstep1

/-- **Common-Source Joint Overlap Identity:**
For two additive observations `D, J` on a common source of rank `m` with kernels `U, V`,
rank-nullity (`cD + u = m`, `cJ + v = m`, `cDJ + uv = m`) and modularity (`s + uv = u + v`)
force `cDJ + (m - s) = cD + cJ` (where `m - s = codim(U + V)` is the exact overlap). -/
theorem int_common_source_overlap (m cD cJ cDJ u v uv s : Int)
    (hD : cD + u = m) (hJ : cJ + v = m) (hDJ : cDJ + uv = m) (hMod : s + uv = u + v) :
    cDJ + (m - s) = cD + cJ := by
  have h1 : (cDJ + (m - s)) + (s + uv) = (cD + cJ) + (u + v) := by
    calc
      (cDJ + (m - s)) + (s + uv) = (cDJ + uv) + (m + (-s + s)) := by
            rw [Int.sub_eq_add_neg]; ac_rfl
      _ = m + (m + 0) := by rw [hDJ, Int.add_left_neg]
      _ = m + m := by rw [Int.add_zero]
      _ = (cD + u) + (cJ + v) := by rw [hD, hJ]
      _ = (cD + cJ) + (u + v) := by ac_rfl
  rw [hMod] at h1
  have h2 := congrArg (fun z => z + -(u + v)) h1
  rw [Int.add_assoc (cDJ + (m - s)), Int.add_right_neg, Int.add_zero] at h2
  rw [Int.add_assoc (cD + cJ), Int.add_right_neg, Int.add_zero] at h2
  exact h2

/-! ## Integer quadratic forms and numerical examples -/

theorem sheet_gram_20_thirds_sos_int (x1 x2 x3 : Int) :
    3 * (4 * (x1 * x1 + x2 * x2 + x3 * x3)) - 4 * ((x1 + x2 + x3) * (x1 + x2 + x3)) =
      4 * ((x1 - x2) * (x1 - x2) + (x2 - x3) * (x2 - x3) + (x3 - x1) * (x3 - x1)) := by
  have hsq3 : (x1 + x2 + x3) * (x1 + x2 + x3) =
      x1 * x1 + x2 * x2 + x3 * x3 + 2 * (x1 * x2) + 2 * (x2 * x3) + 2 * (x1 * x3) := by
    rw [int_sq_add2 (x1 + x2) x3, int_sq_add2 x1 x2]
    rw [Int.add_mul x1 x2 x3, Int.mul_add 2]
    ac_rfl
  rw [hsq3, int_sq_expand_sub x1 x2, int_sq_expand_sub x2 x3, int_sq_expand_sub x3 x1]
  rw [Int.mul_assoc 2 x1 x2, Int.mul_assoc 2 x2 x3, Int.mul_assoc 2 x3 x1, Int.mul_comm x3 x1]
  have h12 : ∀ u : Int, 3 * (4 * u) = 4 * u + 4 * u + 4 * u := fun u => by
    have h : (3 : Int) = 1 + 1 + 1 := rfl
    rw [h, Int.add_mul, Int.add_mul, Int.one_mul]
  rw [Int.mul_add 4, Int.mul_add 4, Int.mul_add 3, Int.mul_add 3]
  rw [h12 (x1 * x1), h12 (x2 * x2), h12 (x3 * x3)]
  rw [Int.mul_add 4, Int.mul_add 4, Int.mul_add 4, Int.mul_add 4, Int.mul_add 4]
  rw [Int.mul_add 4, Int.mul_add 4]
  rw [Int.mul_sub 4, Int.mul_sub 4, Int.mul_sub 4]
  rw [Int.mul_add 4, Int.mul_add 4, Int.mul_add 4]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add]
  have hc1 : 4 * (x1 * x1) + -(4 * (x1 * x1)) = 0 := Int.add_right_neg _
  have hc2 : 4 * (x2 * x2) + -(4 * (x2 * x2)) = 0 := Int.add_right_neg _
  have hc3 : 4 * (x3 * x3) + -(4 * (x3 * x3)) = 0 := Int.add_right_neg _
  calc
    4 * (x1 * x1) + 4 * (x1 * x1) + 4 * (x1 * x1) +
        (4 * (x2 * x2) + 4 * (x2 * x2) + 4 * (x2 * x2)) +
        (4 * (x3 * x3) + 4 * (x3 * x3) + 4 * (x3 * x3)) +
        (-(4 * (x1 * x1)) + -(4 * (x2 * x2)) + -(4 * (x3 * x3)) +
          -(4 * (2 * (x1 * x2))) + -(4 * (2 * (x2 * x3))) + -(4 * (2 * (x1 * x3))))
        = (4 * (x1 * x1) + -(4 * (x1 * x1))) +
          (4 * (x2 * x2) + -(4 * (x2 * x2))) +
          (4 * (x3 * x3) + -(4 * (x3 * x3))) +
          (4 * (x1 * x1) + 4 * (x2 * x2) + -(4 * (2 * (x1 * x2))) +
            (4 * (x2 * x2) + 4 * (x3 * x3) + -(4 * (2 * (x2 * x3)))) +
            (4 * (x3 * x3) + 4 * (x1 * x1) + -(4 * (2 * (x1 * x3))))) := by ac_rfl
    _ = 0 + 0 + 0 +
          (4 * (x1 * x1) + 4 * (x2 * x2) + -(4 * (2 * (x1 * x2))) +
            (4 * (x2 * x2) + 4 * (x3 * x3) + -(4 * (2 * (x2 * x3)))) +
            (4 * (x3 * x3) + 4 * (x1 * x1) + -(4 * (2 * (x1 * x3))))) := by
          rw [hc1, hc2, hc3]
    _ = 4 * (x1 * x1) + 4 * (x2 * x2) + -(4 * (2 * (x1 * x2))) +
          (4 * (x2 * x2) + 4 * (x3 * x3) + -(4 * (2 * (x2 * x3)))) +
          (4 * (x3 * x3) + 4 * (x1 * x1) + -(4 * (2 * (x1 * x3)))) := by
          rw [Int.zero_add, Int.zero_add, Int.zero_add]

/-- Nonnegativity of the `20/3` sheet Gram quadratic form (`[]` axioms). -/
theorem sheet_gram_20_thirds_nonneg (x1 x2 x3 : Int) :
    0 ≤ 3 * (4 * (x1 * x1 + x2 * x2 + x3 * x3)) - 4 * ((x1 + x2 + x3) * (x1 + x2 + x3)) := by
  rw [sheet_gram_20_thirds_sos_int]
  have hsq : ∀ u : Int, 0 ≤ u * u := fun u =>
    match Int.le_total 0 u with
    | .inl h => Int.mul_nonneg h h
    | .inr h => by
        have hn : 0 ≤ -u := Int.neg_nonneg_of_nonpos h
        have hm := Int.mul_nonneg hn hn
        rw [Int.neg_mul_neg] at hm
        exact hm
  have hsum := Int.add_nonneg (Int.add_nonneg (hsq (x1 - x2)) (hsq (x2 - x3))) (hsq (x3 - x1))
  exact Int.mul_nonneg (by decide) hsum

/-- Three numerical checks. The second compares offsets 5 and 2. -/
theorem residual_negative_controls (lam : Int) :
    ((79 - 96) * ((-2) + (-2) + (-2)) * ((-2) + (-2) + (-2)) + 48 * ((-2)*(-2) + (-2)*(-2) + (-2)*(-2)) = -36) ∧
    (1 * 1 + 2 * 2 - 3 * 3 - 0 * 0 = -4 ∧ -4 + 5 = 1 ∧ -4 + 2 = -2) ∧
    (lam * (1 + (-1) + 0) * (1 + (-1) + 0) - 2 * (1 + (-1) + 0) * (1 + (-1) + 0) -
      2 * (1 * 1 + (-1) * (-1) + 0 * 0) = -4) := by
  refine ⟨by decide, by decide, ?_⟩
  change lam * 0 * 0 - 2 * 0 * 0 - 4 = -4
  rw [Int.mul_zero]
  rfl

/-- A polynomial identity for integers whose product is one. -/
theorem cubic_shift_identity (X Y Z : Int) (hXYZ : X * Y * Z = 1) :
    (X - 1) * (X - 1) * (X - 1) =
      X * X * (X + Y + Z - 3) - X * (Y * Z + X * Z + X * Y - 3) := by
  have h1 : X * (Y * Z) = 1 := by
    rw [← Int.mul_assoc, hXYZ]
  have hL : (X - 1) * (X - 1) * (X - 1) = X * X * X + -(3 * (X * X)) + 3 * X + -1 := by
    rw [int_sq_expand_sub X 1, Int.mul_one, Int.mul_one]
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.add_mul, Int.one_mul]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have h3 : ∀ u : Int, 3 * u = u + 2 * u := fun u => by
      have h : (3 : Int) = 1 + 2 := rfl
      rw [h, Int.add_mul, Int.one_mul]
    rw [h3 (X * X), h3 X, Int.neg_add]
    rw [Int.mul_assoc 2 X X]
    ac_rfl
  rw [hL]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  rw [h1, Int.mul_comm (X * X) 3, Int.mul_comm X 3]
  rw [← Int.mul_assoc X X Z, ← Int.mul_assoc X X Y]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
  have hcY : X * X * Y + -(X * X * Y) = 0 := Int.add_right_neg _
  have hcZ : X * X * Z + -(X * X * Z) = 0 := Int.add_right_neg _
  calc
    X * X * X + -(3 * (X * X)) + 3 * X + -1
        = 0 + 0 + (X * X * X + -(3 * (X * X)) + -1 + 3 * X) := by
          rw [Int.zero_add, Int.zero_add]; ac_rfl
    _ = (X * X * Y + -(X * X * Y)) + (X * X * Z + -(X * X * Z)) +
          (X * X * X + -(3 * (X * X)) + -1 + 3 * X) := by rw [hcY, hcZ]
    _ = X * X * X + X * X * Y + X * X * Z + -(3 * (X * X)) +
          (-1 + -(X * X * Z) + -(X * X * Y) + 3 * X) := by ac_rfl

/-- Numerical equalities only. No curve or group occurs in this statement. -/
theorem numerical_partition_example :
    (96 - 12 = 84 ∧ 24 + 36 + 24 = 84 ∧ 12 * 2 = 24) ∧
    ((-4 : Int) * (-4) ≤ 4 * 7) ∧
    ((3 - 1 : Int) * (3 - 1) < 4 * 3) ∧
    (12 + 3 + 9 = 24 ∧ (1 : Int) * 1 + 1 * 1 + 1 * 1 + 3 * 3 = 12) := by
  decide

/-! ## 5. `(ℤ/4)[u]/(u^2+u+1)` Joint Frobenius-Jet Overlap Witnesses (`[]` axioms) -/

/-- Exact arithmetic in `R = (ℤ/4)[u]/(u^2 + u + 1)` represented by `(x, y) : Nat × Nat`
for `x + y * u` (`u^2 = 3 + 3*u` mod 4). -/
private def z4uAdd (p q : Nat × Nat) : Nat × Nat :=
  ((p.1 + q.1) % 4, (p.2 + q.2) % 4)

private def z4uSub (p q : Nat × Nat) : Nat × Nat :=
  ((p.1 + 4 - q.1) % 4, (p.2 + 4 - q.2) % 4)

private def z4uMul (p q : Nat × Nat) : Nat × Nat :=
  let a := p.1; let b := p.2; let c := q.1; let d := q.2
  ((a * c + 3 * b * d) % 4, (a * d + b * c + 3 * b * d) % 4)

/-- Frobenius lift `σ(x + y*u) = x + y*u^2 = (x + 3y) + 3y*u` mod 4. -/
private def z4uFrob (p : Nat × Nat) : Nat × Nat :=
  ((p.1 + 3 * p.2) % 4, (3 * p.2) % 4)

/-- Evaluate `f(X) = a + b X + c X^2` at `x ∈ R`. -/
private def evalPolyZ4u (a b c : Nat) (x : Nat × Nat) : Nat × Nat :=
  let x2 := z4uMul x x
  z4uAdd (a % 4, 0) (z4uAdd (z4uMul (b % 4, 0) x) (z4uMul (c % 4, 0) x2))

/-- Frobenius difference `D(f) = f(u) - σ(f(u))` and first jet `J(f) = f(u + 2) - f(u)`. -/
private def obsD (a b c : Nat) : Nat × Nat :=
  let fu := evalPolyZ4u a b c (0, 1)
  z4uSub fu (z4uFrob fu)

private def obsJ (a b c : Nat) : Nat × Nat :=
  let fu := evalPolyZ4u a b c (0, 1)
  let fu2 := evalPolyZ4u a b c (2, 1)
  z4uSub fu2 fu

private def countDistinct {α : Type} [BEq α] (xs : List α) : Nat :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).length

private def srcC0 : List (Nat × Nat × Nat) :=
  [0, 1, 2, 3].flatMap (fun a => [0, 1, 2, 3].map (fun b => (a, b, 0)))

private def srcA0 : List (Nat × Nat × Nat) :=
  [0, 1, 2, 3].flatMap (fun b => [0, 1, 2, 3].map (fun c => (0, b, c)))

/-- The two lists have the same marginal image sizes but different joint image sizes. -/
theorem mod4_frob_jet_overlap_witnesses :
    (srcC0.length = 16 ∧ srcA0.length = 16) ∧
    (countDistinct (srcC0.map fun (a, b, c) => obsD a b c) = 4 ∧
     countDistinct (srcC0.map fun (a, b, c) => obsJ a b c) = 2 ∧
     countDistinct (srcC0.map fun (a, b, c) => (obsD a b c, obsJ a b c)) = 4) ∧
    (countDistinct (srcA0.map fun (a, b, c) => obsD a b c) = 4 ∧
     countDistinct (srcA0.map fun (a, b, c) => obsJ a b c) = 2 ∧
     countDistinct (srcA0.map fun (a, b, c) => (obsD a b c, obsJ a b c)) = 8) := by
  decide

/-! ## Inverse matrices, fixed point counts and group identities -/

private def cR_entry (i j : Nat) : Int :=
  if i == j then 1 else if i == 3 && j == 1 then -1 else 0

private def cRinv_entry (i j : Nat) : Int :=
  if i == j then 1 else if i == 3 && j == 1 then 1 else 0

private def mat4ProdEntry (f g : Nat → Nat → Int) (i j : Nat) : Int :=
  f i 0 * g 0 j + f i 1 * g 1 j + f i 2 * g 2 j + f i 3 * g 3 j

theorem inverse_matrix_entries :
    (mat4ProdEntry cR_entry cRinv_entry 0 0 = 1 ∧ mat4ProdEntry cR_entry cRinv_entry 0 1 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 0 2 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 0 3 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 1 0 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 1 1 = 1 ∧
     mat4ProdEntry cR_entry cRinv_entry 1 2 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 1 3 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 2 0 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 2 1 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 2 2 = 1 ∧ mat4ProdEntry cR_entry cRinv_entry 2 3 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 3 0 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 3 1 = 0 ∧
     mat4ProdEntry cR_entry cRinv_entry 3 2 = 0 ∧ mat4ProdEntry cR_entry cRinv_entry 3 3 = 1) ∧
    (mat4ProdEntry cRinv_entry cR_entry 0 0 = 1 ∧ mat4ProdEntry cRinv_entry cR_entry 0 1 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 0 2 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 0 3 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 1 0 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 1 1 = 1 ∧
     mat4ProdEntry cRinv_entry cR_entry 1 2 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 1 3 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 2 0 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 2 1 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 2 2 = 1 ∧ mat4ProdEntry cRinv_entry cR_entry 2 3 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 3 0 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 3 1 = 0 ∧
     mat4ProdEntry cRinv_entry cR_entry 3 2 = 0 ∧ mat4ProdEntry cRinv_entry cR_entry 3 3 = 1) := by
  decide

/-- A table for squaring nonzero elements of the eight-element field. -/
private def gf8Sq (x : Nat) : Nat :=
  match x with
  | 1 => 1   -- 1 -> 1 (1-cycle)
  | 2 => 4   -- t -> t^2
  | 4 => 6   -- t^2 -> t^4 = t^2 + t (6)
  | 6 => 2   -- t^2 + t -> t^4 + t^2 = t (2) (3-cycle: 2 -> 4 -> 6 -> 2)
  | 3 => 5   -- t + 1 -> t^2 + 1 (5)
  | 5 => 7   -- t^2 + 1 -> t^2 + t + 1 (7)
  | 7 => 3   -- t^2 + t + 1 -> t + 1 (3) (3-cycle: 3 -> 5 -> 7 -> 3)
  | _ => 0

private def gf8Pow (k x : Nat) : Nat :=
  match k with
  | 0 => x
  | n + 1 => gf8Sq (gf8Pow n x)

private def gf8Fixed (k : Nat) : Nat :=
  ([1, 2, 3, 4, 5, 6, 7].filter (fun x => gf8Pow k x == x)).length

theorem six_fixed_point_counts_and_divisor_sums :
    (gf8Fixed 1 = 1 ∧ gf8Fixed 2 = 1 ∧ gf8Fixed 3 = 7 ∧
     gf8Fixed 4 = 1 ∧ gf8Fixed 5 = 1 ∧ gf8Fixed 6 = 7) ∧
    -- Big Witt necklace counts M_2(d) = (1/d) ∑_{k|d} μ(d/k)(2^k - 1):
    -- M_2(1)=1, M_2(2)=1, M_2(3)=2, M_2(4)=3, M_2(5)=6, M_2(6)=9
    (1 * 1 = 2^1 - 1 ∧
     1 * 1 + 2 * 1 = 2^2 - 1 ∧
     1 * 1 + 3 * 2 = 2^3 - 1 ∧
     1 * 1 + 2 * 1 + 4 * 3 = 2^4 - 1 ∧
     1 * 1 + 5 * 6 = 2^5 - 1 ∧
     1 * 1 + 2 * 1 + 3 * 2 + 6 * 9 = 2^6 - 1) := by
  decide

/-- Group laws in additive notation. -/
structure AdditiveGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  neg_add : ∀ x, add (neg x) x = zero

theorem schur_block_kernel_transport {E F : Type}
    (GE : AdditiveGroup E) (GF : AdditiveGroup F)
    (A Ainv : E → E) (B : F → E) (C : E → F) (P : F → F)
    (hAA : ∀ e, A (Ainv e) = e) (hAiA : ∀ e, Ainv (A e) = e)
    (hA_neg : ∀ e, A (GE.neg e) = GE.neg (A e))
    (hAi_add : ∀ e1 e2, Ainv (GE.add e1 e2) = GE.add (Ainv e1) (Ainv e2))
    (hAi_zero : Ainv GE.zero = GE.zero)
    (hC_neg : ∀ e, C (GE.neg e) = GF.neg (C e))
    (x : E) (y : F) :
    (GE.add (A x) (B y) = GE.zero ∧ GF.add (C x) (P y) = GF.zero) ↔
      (x = GE.neg (Ainv (B y)) ∧ GF.add (GF.neg (C (Ainv (B y)))) (P y) = GF.zero) := by
  constructor
  · intro ⟨h1, h2⟩
    have hx : x = GE.neg (Ainv (B y)) := by
      have h3 : Ainv (GE.add (A x) (B y)) = Ainv GE.zero := congrArg Ainv h1
      rw [hAi_add, hAiA, hAi_zero] at h3
      calc
        x = GE.add x GE.zero := (GE.add_zero x).symm
        _ = GE.add x (GE.add (Ainv (B y)) (GE.neg (Ainv (B y)))) := by rw [GE.add_neg]
        _ = GE.add (GE.add x (Ainv (B y))) (GE.neg (Ainv (B y))) := (GE.add_assoc _ _ _).symm
        _ = GE.add GE.zero (GE.neg (Ainv (B y))) := by rw [h3]
        _ = GE.neg (Ainv (B y)) := GE.zero_add _
    refine ⟨hx, ?_⟩
    rw [hx, hC_neg] at h2
    exact h2
  · intro ⟨hx, hS⟩
    refine ⟨?_, ?_⟩
    · rw [hx, hA_neg, hAA, GE.neg_add]
    · rw [hx, hC_neg]
      exact hS

/-- An alternating bracket on a triple with zero sum. -/
theorem triple_bracket_equality {G : Type} (AG : AdditiveGroup G)
    (beta : G → G → G)
    (hAddL : ∀ x y z, beta (AG.add x y) z = AG.add (beta x z) (beta y z))
    (hAddR : ∀ x y z, beta x (AG.add y z) = AG.add (beta x y) (beta x z))
    (hNegL : ∀ x y, beta (AG.neg x) y = AG.neg (beta x y))
    (hNegR : ∀ x y, beta x (AG.neg y) = AG.neg (beta x y))
    (hAnti : ∀ x y, beta y x = AG.neg (beta x y))
    (hSelf : ∀ x, beta x x = AG.zero)
    (hNegNeg : ∀ x, AG.neg (AG.neg x) = x)
    (hNegAdd : ∀ x y, AG.neg (AG.add x y) = AG.add (AG.neg x) (AG.neg y))
    (a b c : G) (hSum : AG.add (AG.add a b) c = AG.zero) :
    beta a b = beta b c ∧ beta b c = beta c a := by
  have hc : c = AG.neg (AG.add a b) := by
    have h1 : AG.add (AG.neg (AG.add a b)) (AG.add (AG.add a b) c) =
        AG.add (AG.neg (AG.add a b)) AG.zero := congrArg (AG.add (AG.neg (AG.add a b))) hSum
    rw [← AG.add_assoc, AG.neg_add, AG.zero_add, AG.add_zero] at h1
    exact h1
  have hneg0 : AG.neg AG.zero = AG.zero := by
    calc
      AG.neg AG.zero = AG.add (AG.neg AG.zero) AG.zero := (AG.add_zero _).symm
      _ = AG.zero := AG.neg_add AG.zero
  have hab_bc : beta a b = beta b c := by
    rw [hc, hNegAdd, hAddR, hNegR, hNegR, hAnti a b, hNegNeg, hSelf b, hneg0, AG.add_zero]
  have hbc_ca : beta b c = beta c a := by
    rw [← hab_bc, hc, hNegAdd, hAddL, hNegL, hNegL, hSelf a, hneg0, AG.zero_add, hAnti a b, hNegNeg]
  exact ⟨hab_bc, hbc_ca⟩

/-- Count solutions of two linear equations modulo five. -/
private def kerMod5CountNat (a b c d : Nat) : Nat :=
  let pts := [0, 1, 2, 3, 4].flatMap (fun x => [0, 1, 2, 3, 4].map (fun y => (x, y)))
  (pts.filter (fun (x, y) =>
    ((a * x + b * y) % 5 == 0) && ((c * x + d * y) % 5 == 0))).length

theorem p5_gram_index_null :
    let a11 : Int := 5; let a12 : Int := 0; let a21 : Int := 0; let a22 : Int := 5
    let b11 : Int := 3; let b12 : Int := -4; let b21 : Int := 4; let b22 : Int := 3
    -- Identical Gram A^T A = B^T B = 25 I_2
    (a11 * a11 + a21 * a21 = 25 ∧ a11 * a12 + a21 * a22 = 0 ∧ a12 * a12 + a22 * a22 = 25) ∧
    (b11 * b11 + b21 * b21 = 25 ∧ b11 * b12 + b21 * b22 = 0 ∧ b12 * b12 + b22 * b22 = 25) ∧
    -- Identical determinant det A = det B = 25
    (a11 * a22 - a12 * a21 = 25 ∧ b11 * b22 - b12 * b21 = 25) ∧
    -- Mod-5 congruence -4 + 5 = 1 and distinct mod-5 kernel sizes: 25 vs 5!
    (b12 + 5 = 1 ∧ kerMod5CountNat 0 0 0 0 = 25 ∧ kerMod5CountNat 3 1 4 3 = 5) := by
  decide

end ResidualEqualizer
end BareDefinition
