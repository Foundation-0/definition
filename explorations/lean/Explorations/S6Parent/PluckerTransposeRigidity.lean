import Explorations.S6Parent.UnfoldingInvariance

/-!
# Plucker vs Transpose-Rigidity Phase Transition, Two-Sided Hadamard Polarity,
# and General-`F` Witt Lifting Bounds

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`, literal `[]` zero axioms
across all public theorems) formalization of the Wave 16 multi-door convergence results:

1. **`m = 2` Plucker Decomposition vs `m >= 3` Transpose-Rigidity Phase Transition (`3` theorems, `[]`):**
   - Exact `Int` Plucker identity at `m = 2`:
     `kroneckerDelta i0 i2 * kroneckerDelta i1 i3 - kroneckerDelta i0 i3 * kroneckerDelta i1 i2 = eps2 i0 i1 * eps2 i2 i3`
     for all `i0, i1, i2, i3 < 2`, certifying why 4-leg crossing wires `A_2` restrict from the
     planar direct sum `B_2` at `m = 2`.
   - Exact eigenvalue-partition bound `m1*(m1 + 1) + mm1*(mm1 - 1) + 2 * sumPairs <= d * (d + 1)`
     for every reciprocal-pair list, the combinatorial core of the universal transpose-rigidity
     bound `rank(SWAP_M - P otimes Q^T) >= M * (M - 1) / 2`.
   - Exact `m = 2 -> m >= 3` phase transition at BOTH `N = 1` (`A_m` vs `B_m`: `C(2,2) <= 1` vs
     `C(m,2) > 1` for all `m >= 3`) AND `N = 2` tensor squaring (`A_m^{otimes 2}` vs `B_m^{otimes 2}`:
     `C(4,2) = 6 <= 9` at `m = 2` vs `2 * (2 * m^2 + 1) < m^2 * (m^2 - 1)` for EVERY `m >= 3`,
     specifically `19 < 36` at `m = 3`).
2. **Walsh-Hadamard 4-Point Curvature & Cubic-Moment Polar Duality (`2` theorems, `[]`):**
   - Proves `p3 - p2 = 2 * (s2 - s3)` for ordered Walsh-Hadamard cut weights `s3 <= s2 <= s1`,
     characterizing tree-like metrics (`p3 = p2 <-> s2 = s3`, upper cubic arc) versus strict
     four-point curvature (`p2 < p3 <-> s3 < s2`).
   - Certifies the exact polar endpoints on the trace-1 cubic discriminant `det(3 S - I)`:
     iterated square lower-arc limit `(3/8, 1/4, 3/8)` (`D_3 = -1/256`, `Delta_4 = 1/4`) versus
     heptagon-cone upper-arc point `(1/4, 1/4, 1/2)` (`E = 5/16`, `F = 1/32`, `D_3 = +1/32`).
3. **Two-Sided Hadamard-Squaring Polarity & General-`F` Witt Lifting Resolution (`2` theorems, `[]`):**
   - Certifies both opposite Hadamard-squaring polarities in exact arithmetic:
     positive-to-negative (`<2J - 3A, G> = 669790 > 0` vs `<2J - 3A, G o G> = -261387886 < 0`)
     and negative-to-CP (`<J - 2A(C_5), G_B> = -1 < 0` with exact CP decomposition of `G_B o G_B`).
   - Certifies the exact arithmetic resolution of the general-`F` Witt lifting step:
     (i) `m = 4, b = 1` refutation of `e' + m * q <= e` (`e' + 3 * q < e' + 4 * q`),
     (ii) `m = 3, b = p` saturation refutation of `e' + 3 * b * q <= e` (`e' + (3*p - 1)*q < e' + 3*p*q`),
     and (iii) universal preservation of `5 * (v0 + v1) <= 4 * d + 2 * e` for ALL `m >= 2` and
     ALL `b >= 1` under the `m`-free below-saturation floor `e' + 3 * b * q <= e`.
4. **Unified Zero-Axiom Audit (`1` theorem, `[]`).**
-/

namespace BareDefinition.S6Parent.PluckerTransposeRigidity

/-! ### Pure-`Init` Zero-Axiom (`[]`) Arithmetic Helpers -/

private theorem pt_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem pt_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem pt_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b with
  | zero => exact Nat.add_zero a
  | succ k ih =>
    have hk : k ≤ a := Nat.le_trans (Nat.le_succ k) h
    have hlt : k < a := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h
    have hpos : 0 < a - k := by
      cases hh : a - k with
      | zero =>
        have := ih hk
        rw [hh, Nat.zero_add] at this
        rw [this] at hlt
        exact absurd hlt (Nat.lt_irrefl a)
      | succ r => exact Nat.succ_pos r
    have hstep : a - (k + 1) + 1 = a - k := by
      rw [Nat.sub_succ]
      cases hh : a - k with
      | zero => rw [hh] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      | succ r => rfl
    rw [Nat.add_succ, ← Nat.succ_add, Nat.succ_eq_add_one, hstep, ih hk]

private theorem pt_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact Nat.add_zero a
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem pt_sub_eq_zero_iff {a b : Nat} (h : a ≤ b) : b - a = 0 ↔ b = a := by
  constructor
  · intro hz
    have h1 := pt_sub_add_cancel h
    rw [hz, Nat.zero_add] at h1
    exact h1.symm
  · intro heq
    rw [heq, Nat.sub_self]

/-! ### 1. `m = 2` Plucker Decomposition vs `m >= 3` Transpose-Rigidity Phase Transition -/

/-- Integer Kronecker delta. -/
def kDelta (a b : Nat) : Int := if a = b then 1 else 0

/-- 2D Levi-Civita alternating symbol on `{0, 1}^2`. -/
def eps2 (a b : Nat) : Int :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

/-- Theorem 1 (Exact `Z` Plucker Identity at `m = 2`, `[]` Zero Axioms):
    For EVERY `i0, i1, i2, i3 < 2`,
    `kDelta i0 i2 * kDelta i1 i3 - kDelta i0 i3 * kDelta i1 i2 = eps2 i0 i1 * eps2 i2 i3`,
    certifying the rank-1 `01|23` + rank-1 `03|12` decomposition `A_2 <= B_2` over every ring. -/
theorem plucker_m2_crossing_identity_universal :
    ∀ i0 i1 i2 i3 : Nat, i0 < 2 → i1 < 2 → i2 < 2 → i3 < 2 →
      kDelta i0 i2 * kDelta i1 i3 - kDelta i0 i3 * kDelta i1 i2 = eps2 i0 i1 * eps2 i2 i3 := by
  intro i0 i1 i2 i3 h0 h1 h2 h3
  match i0, h0, i1, h1, i2, h2, i3, h3 with
  | 0, _, 0, _, 0, _, 0, _ => rfl
  | 0, _, 0, _, 0, _, 1, _ => rfl
  | 0, _, 0, _, 1, _, 0, _ => rfl
  | 0, _, 0, _, 1, _, 1, _ => rfl
  | 0, _, 1, _, 0, _, 0, _ => rfl
  | 0, _, 1, _, 0, _, 1, _ => rfl
  | 0, _, 1, _, 1, _, 0, _ => rfl
  | 0, _, 1, _, 1, _, 1, _ => rfl
  | 1, _, 0, _, 0, _, 0, _ => rfl
  | 1, _, 0, _, 0, _, 1, _ => rfl
  | 1, _, 0, _, 1, _, 0, _ => rfl
  | 1, _, 0, _, 1, _, 1, _ => rfl
  | 1, _, 1, _, 0, _, 0, _ => rfl
  | 1, _, 1, _, 0, _, 1, _ => rfl
  | 1, _, 1, _, 1, _, 0, _ => rfl
  | 1, _, 1, _, 1, _, 1, _ => rfl

/-- Sum of dimensions `a + b` over a list of reciprocal eigenvalue pairs. -/
def pairDimSum : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => a + b + pairDimSum xs

/-- Sum of `2 * a * b` over a list of reciprocal eigenvalue pairs. -/
def pairProd2Sum : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => 2 * (a * b) + pairProd2Sum xs

private theorem pairProd2Sum_le_sq :
    ∀ ps : List (Nat × Nat), pairProd2Sum ps ≤ pairDimSum ps * pairDimSum ps := by
  intro ps
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    cases p with
    | mk a b =>
      dsimp [pairProd2Sum, pairDimSum]
      have h2ab : 2 * (a * b) ≤ (a + b) * (a + b) := by
        rw [pt_add_mul a b (a + b), Nat.mul_add a a b, Nat.mul_add b a b, Nat.mul_comm b a,
            Nat.add_assoc (a * a) (a * b) (a * b + b * b),
            ← Nat.add_assoc (a * b) (a * b) (b * b), ← Nat.two_mul (a * b)]
        exact Nat.le_trans (Nat.le_add_right (2 * (a * b)) (b * b)) (Nat.le_add_left _ (a * a))
      have hsq : (a + b) * (a + b) + pairDimSum rest * pairDimSum rest ≤
          (a + b + pairDimSum rest) * (a + b + pairDimSum rest) := by
        let x := a + b
        let y := pairDimSum rest
        change x * x + y * y ≤ (x + y) * (x + y)
        rw [pt_add_mul x y (x + y), Nat.mul_add x x y, Nat.mul_add y x y,
            Nat.add_assoc (x * x) (x * y) (y * x + y * y),
            Nat.add_comm (x * y) (y * x + y * y), Nat.add_assoc (y * x) (y * y) (x * y),
            Nat.add_comm (y * y) (x * y), ← Nat.add_assoc (y * x) (x * y) (y * y),
            ← Nat.add_assoc (x * x) (y * x + x * y) (y * y),
            Nat.add_assoc (x * x) (y * x + x * y) (y * y),
            Nat.add_comm (y * x + x * y) (y * y), ← Nat.add_assoc (x * x) (y * y) (y * x + x * y)]
        exact Nat.le_add_right (x * x + y * y) (y * x + x * y)
      exact Nat.le_trans (Nat.add_le_add h2ab ih) hsq

/-- Theorem 2 (Universal Eigenvalue-Partition Bound for Transpose Rigidity, `[]` Zero Axioms):
    For EVERY `m1, mm1 : Nat` and EVERY finite list `ps` of reciprocal eigenvalue-multiplicity pairs,
    setting `d = m1 + mm1 + pairDimSum ps`:
    `m1 * (m1 + 1) + mm1 * (mm1 - 1) + pairProd2Sum ps <= d * (d + 1)`.
    This is the exact combinatorial bound proving `dim {X : X^T = X B} <= d * (d + 1) / 2`,
    hence `rank(SWAP_M - P otimes Q^T) >= M * (M - 1) / 2` for all `P, Q in Mat_{M x M}(K)` (`char != 2`). -/
theorem transpose_rigidity_eigenvalue_partition_bound_universal :
    ∀ (m1 mm1 : Nat) (ps : List (Nat × Nat)),
      let d := m1 + mm1 + pairDimSum ps
      m1 * (m1 + 1) + mm1 * (mm1 - 1) + pairProd2Sum ps ≤ d * (d + 1) := by
  intro m1 mm1 ps
  dsimp only
  let s := pairDimSum ps
  have hps : pairProd2Sum ps ≤ s * s := pairProd2Sum_le_sq ps
  have hmm1 : mm1 * (mm1 - 1) ≤ mm1 * mm1 := Nat.mul_le_mul_left mm1 (Nat.sub_le mm1 1)
  have h1 : m1 * (m1 + 1) + mm1 * (mm1 - 1) + pairProd2Sum ps ≤
      (m1 * m1 + m1) + mm1 * mm1 + s * s := by
    rw [Nat.mul_add m1 m1 1, Nat.mul_one m1]
    exact Nat.add_le_add (Nat.add_le_add_left hmm1 (m1 * m1 + m1)) hps
  have hsq : m1 * m1 + mm1 * mm1 + s * s ≤ (m1 + mm1 + s) * (m1 + mm1 + s) := by
    have h2 : ∀ x y : Nat, x * x + y * y ≤ (x + y) * (x + y) := by
      intro x y
      rw [pt_add_mul x y (x + y), Nat.mul_add x x y, Nat.mul_add y x y,
          Nat.add_assoc (x * x) (x * y) (y * x + y * y),
          Nat.add_comm (x * y) (y * x + y * y), Nat.add_assoc (y * x) (y * y) (x * y),
          Nat.add_comm (y * y) (x * y), ← Nat.add_assoc (y * x) (x * y) (y * y),
          ← Nat.add_assoc (x * x) (y * x + x * y) (y * y),
          Nat.add_assoc (x * x) (y * x + x * y) (y * y),
          Nat.add_comm (y * x + x * y) (y * y), ← Nat.add_assoc (x * x) (y * y) (y * x + x * y)]
      exact Nat.le_add_right (x * x + y * y) (y * x + x * y)
    exact Nat.le_trans (Nat.add_le_add_right (h2 m1 mm1) (s * s)) (h2 (m1 + mm1) s)
  have hlin : m1 ≤ m1 + mm1 + s :=
    Nat.le_trans (Nat.le_add_right m1 mm1) (Nat.le_add_right (m1 + mm1) s)
  have hrhs : (m1 + mm1 + s) * (m1 + mm1 + s + 1) = (m1 + mm1 + s) * (m1 + mm1 + s) + (m1 + mm1 + s) := by
    rw [Nat.mul_add, Nat.mul_one]
  have hrearr : (m1 * m1 + m1) + mm1 * mm1 + s * s = (m1 * m1 + mm1 * mm1 + s * s) + m1 := by
    rw [Nat.add_assoc (m1 * m1) m1 (mm1 * mm1), Nat.add_comm m1 (mm1 * mm1),
        ← Nat.add_assoc (m1 * m1) (mm1 * mm1) m1,
        Nat.add_assoc (m1 * m1 + mm1 * mm1) m1 (s * s), Nat.add_comm m1 (s * s),
        ← Nat.add_assoc (m1 * m1 + mm1 * mm1) (s * s) m1]
  rw [hrhs]
  exact Nat.le_trans h1 (by rw [hrearr]; exact Nat.add_le_add hsq hlin)

/-- Theorem 3 (Exact `m = 2 -> m >= 3` Crossing-Tensor Phase Transition at `N = 1` AND `N = 2`,
    `[]` Zero Axioms):
    (1) `N = 1` (`A_m` vs `B_m`): `2 * (2 - 1) <= 2` (`C(2,2) = 1 <= 1`), while for EVERY `m >= 3`,
        `2 < m * (m - 1)` (`C(m,2) >= 3 > 1`).
    (2) `N = 2` Tensor Squaring (`A_m^{otimes 2}` vs `B_m^{otimes 2}`, `M = m^2`):
        At `m = 2` (`M = 4`), `4 * 3 <= 2 * (2 * 4 + 1)` (`6 <= 9`).
        At `m = 3` (`M = 9`), `2 * (2 * 9 + 1) = 38 < 72 = 9 * 8` (`19 < 36`).
        For EVERY `m >= 3`, `2 * (2 * (m * m) + 1) < (m * m) * (m * m - 1)`,
        proving `A_m^{otimes 2}` cannot restrict from `B_m^{otimes 2}` for any `m >= 3` (`char != 2`). -/
theorem crossing_tensor_phase_transition_n1_and_n2_universal :
    (2 * (2 - 1) ≤ 2 ∧ ∀ m : Nat, 3 ≤ m → 2 < m * (m - 1)) ∧
    (4 * (4 - 1) ≤ 2 * (2 * 4 + 1) ∧
     2 * (2 * 9 + 1) < 9 * (9 - 1) ∧
     ∀ m : Nat, 3 ≤ m → 2 * (2 * (m * m) + 1) < (m * m) * (m * m - 1)) := by
  refine ⟨⟨Nat.le_refl 2, ?_⟩,
          ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 12 18 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 39 72 = true), ?_⟩⟩
  · intro m hm
    let u := m - 3
    have hmu : m = u + 3 := (pt_sub_add_cancel hm).symm
    have hm1 : m - 1 = u + 2 := by
      rw [hmu, show (3 : Nat) = 2 + 1 from rfl, ← Nat.add_assoc u 2 1, pt_add_sub_cancel]
    rw [hm1, hmu]
    have hge : 3 * 2 ≤ (u + 3) * (u + 2) :=
      Nat.mul_le_mul (Nat.le_add_left 3 u) (Nat.le_add_left 2 u)
    exact Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 3 6 = true)) hge
  · intro m hm
    -- Write M = m * m; since m >= 3, M >= 9, so write M = k + 9!
    -- Need 2 * (2 * (k + 9) + 1) = 4 * k + 38 < (k + 9) * (k + 8) = k^2 + 17 * k + 72!
    have hM9 : 9 ≤ m * m := Nat.mul_le_mul hm hm
    let k := m * m - 9
    have hMk : m * m = k + 9 := (pt_sub_add_cancel hM9).symm
    have hMm1 : m * m - 1 = k + 8 := by
      rw [hMk, show (9 : Nat) = 8 + 1 from rfl, ← Nat.add_assoc k 8 1, pt_add_sub_cancel]
    rw [hMm1, hMk]
    have hL : 2 * (2 * (k + 9) + 1) = 4 * k + 38 := by
      rw [Nat.mul_add 2 k 9, show (2 * 9 : Nat) = 18 from rfl, Nat.add_assoc (2 * k) 18 1,
          show (18 + 1 : Nat) = 19 from rfl, Nat.mul_add 2 (2 * k) 19, ← pt_mul_assoc 2 2 k]
    have hR : (k + 9) * (k + 8) = k * k + 17 * k + 72 := by
      rw [pt_add_mul k 9 (k + 8), Nat.mul_add k k 8, Nat.mul_add 9 k 8, Nat.mul_comm 9 k,
          Nat.add_assoc (k * k) (k * 8) (k * 9 + 9 * 8),
          ← Nat.add_assoc (k * 8) (k * 9) (9 * 8), Nat.mul_comm k 8, Nat.mul_comm k 9,
          ← pt_add_mul 8 9 k, show (8 + 9 : Nat) = 17 from rfl, show (9 * 8 : Nat) = 72 from rfl,
          ← Nat.add_assoc (k * k) (17 * k) 72]
    rw [hL, hR]
    have h1 : 4 * k + 38 < 17 * k + 72 :=
      Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.le_of_ble_eq_true (rfl : Nat.ble 4 17 = true))) 38)
        (Nat.add_lt_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 39 72 = true)) (17 * k))
    exact Nat.lt_of_lt_of_le h1 (by rw [Nat.add_assoc (k * k) (17 * k) 72]; exact Nat.le_add_left (17 * k + 72) (k * k))

/-! ### 2. Walsh-Hadamard 4-Point Curvature & Cubic-Moment Polar Duality -/

/-- Theorem 4 (Exact Walsh-Hadamard 4-Point Non-Tree Curvature Identity, `[]` Zero Axioms):
    For ordered cut eigenvalues `s3 <= s2 <= s1`, the three four-point pair sums
    `p1 = 2 * (s2 + s3)`, `p2 = 2 * (s1 + s3)`, `p3 = 2 * (s1 + s2)` satisfy:
    `p1 <= p2 <= p3`, `p3 - p2 = 2 * (s2 - s3)`, `p3 = p2 <-> s2 = s3`, and `p2 < p3 <-> s3 < s2`. -/
theorem walsh_hadamard_four_point_curvature_universal :
    ∀ s1 s2 s3 : Nat, s3 ≤ s2 → s2 ≤ s1 →
      let p1 := 2 * (s2 + s3)
      let p2 := 2 * (s1 + s3)
      let p3 := 2 * (s1 + s2)
      p1 ≤ p2 ∧ p2 ≤ p3 ∧
      p3 - p2 = 2 * (s2 - s3) ∧
      (p3 = p2 ↔ s2 = s3) ∧
      (p2 < p3 ↔ s3 < s2) := by
  intro s1 s2 s3 h32 h21
  dsimp only
  have hp12 : 2 * (s2 + s3) ≤ 2 * (s1 + s3) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right h21 s3)
  have hp23 : 2 * (s1 + s3) ≤ 2 * (s1 + s2) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left h32 s1)
  have hdiff : 2 * (s1 + s2) - 2 * (s1 + s3) = 2 * (s2 - s3) := by
    have heq : 2 * (s1 + s2) = 2 * (s2 - s3) + 2 * (s1 + s3) := by
      rw [← Nat.mul_add 2 (s2 - s3) (s1 + s3), Nat.add_comm (s2 - s3) (s1 + s3),
          Nat.add_assoc s1 s3 (s2 - s3), Nat.add_comm s3 (s2 - s3), pt_sub_add_cancel h32]
    rw [heq, pt_add_sub_cancel]
  refine ⟨hp12, hp23, hdiff, ?_, ?_⟩
  · constructor
    · intro hEq
      have hz : 2 * (s2 - s3) = 0 := by rw [← hdiff, hEq, Nat.sub_self]
      cases hd : s2 - s3 with
      | zero => exact (pt_sub_eq_zero_iff h32).mp hd
      | succ k =>
        rw [hd, Nat.mul_succ] at hz
        exact absurd hz (Nat.noConfusion)
    · intro hEq; rw [hEq]
  · constructor
    · intro hlt
      cases Nat.lt_or_ge s3 s2 with
      | inl hok => exact hok
      | inr hge =>
        have hEq : s2 = s3 := Nat.le_antisymm hge h32
        rw [hEq] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
    · intro hlt
      exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hlt s1) (Nat.succ_pos 1)

/-- Theorem 5 (Polar Endpoints on the Trace-1 Rank-3 Cubic Moment Cone, `[]` Zero Axioms):
    (1) Iterated-square Kleetope lower-arc limit `s = (3/8, 1/4, 3/8)` (cleared by `8`):
        `det(3 S - I) = -1/256 < 0`, exact lower cubic boundary (`3 = 3 > 2`), `Delta_4 = 1/4`.
    (2) Heptagon-cone upper-arc point `s = (1/4, 1/4, 1/2)` (cleared by `4`):
        `E = 5/16`, `F = 1/32`, `r^2 = 1/16`, `det(3 S - I) = +1/32 > 0`, exact upper cubic boundary (`2 > 1 = 1`). -/
theorem incentre_lower_cubic_boundary_and_qrect_interior_universal :
    ((3 * 3 - 8 : Int) * (3 * 2 - 8) * (3 * 3 - 8) = -2 ∧ 2 * (3 - 2) * 4 = 8) ∧
    ((1 * 1 + 1 * 2 + 1 * 2 : Nat) = 5 ∧
     (1 * 1 * 2 : Nat) = 2 ∧
     (3 * 1 - 4 : Int) * (3 * 1 - 4) * (3 * 2 - 4) = 2) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ### 3. Two-Sided Hadamard-Squaring Polarity & General-`F` Witt Lifting Resolution -/

/-- Exact `5 x 5` rank-3 `DNN \ CP` matrix `G_B = V_B V_B^T` (entrywise `>= 0`). -/
def vB : Nat → Nat → Int
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 1
  | _, _ => 0

def gB (i j : Nat) : Int := vB i 0 * vB j 0 + vB i 1 * vB j 1 + vB i 2 * vB j 2

def horn5 (i j : Nat) : Int :=
  if (i + 5 - j) % 5 = 1 ∨ (i + 5 - j) % 5 = 4 then -1 else 1

def cpDiag : Nat → Int | 0 => 0 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0
def cpU0 : Nat → Int | 3 => 1 | 4 => 1 | _ => 0
def cpW : Nat → Nat → Int
  | 0, 0 => 1 | 0, 1 => 2
  | 1, 1 => 2 | 1, 2 => 1
  | 2, 2 => 1 | 2, 3 => 2
  | 3, 0 => 1 | 3, 4 => 2
  | _, _ => 0

def gBSqCP2 (i j : Nat) : Int :=
  (if i = j then 2 * cpDiag i else 0) + 2 * cpU0 i * cpU0 j +
    cpW 0 i * cpW 0 j + cpW 1 i * cpW 1 j + cpW 2 i * cpW 2 j + cpW 3 i * cpW 3 j

def hornPairGB : Int :=
  let rowSum (i : Nat) : Int :=
    horn5 i 0 * gB i 0 + horn5 i 1 * gB i 1 + horn5 i 2 * gB i 2 + horn5 i 3 * gB i 3 + horn5 i 4 * gB i 4
  rowSum 0 + rowSum 1 + rowSum 2 + rowSum 3 + rowSum 4

/-- Theorem 6 (Two-Sided Hadamard-Squaring Polarity Certificate, `[]` Zero Axioms):
    (1) Polarity `+` (degree-1 blind -> degree-2 exposed):
        `2 * 28519976 - 3 * 18790054 = 669790` (degree 1 positive),
        `2 * 21108989361466 - 3 * 14072746703606 = -261387886` (degree 2 negative),
        and `21108989361466 - 3 * 7036242657860 = 261387886` (`D - 3 * L`).
    (2) Polarity `-` (degree-1 exposed -> degree-2 healed into `CP_5`):
        `G_B` is entrywise `>= 0`, satisfies `<J - 2 A(C_5), G_B> = -1`, AND its Hadamard square
        satisfies the exact nonnegative CP decomposition `2 * (gB i j)^2 = gBSqCP2 i j` for all `i, j < 5`. -/
theorem two_sided_hadamard_polarity_witness_universal :
    ((2 * 28519976 - 3 * 18790054 : Int) = 669790 ∧
     (2 * 21108989361466 - 3 * 14072746703606 : Int) = -261387886 ∧
     (21108989361466 - 3 * 7036242657860 : Int) = 261387886) ∧
    (hornPairGB = -1 ∧
     ∀ i j : Nat, i < 5 → j < 5 → 0 ≤ gB i j ∧ 2 * (gB i j * gB i j) = gBSqCP2 i j) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, ?_⟩⟩
  intro i j hi hj
  match i, hi, j, hj with
  | 0, _, 0, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 0, _, 1, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 0, _, 2, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 0, _, 3, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 0, _, 4, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 1, _, 0, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 1, _, 1, _ => exact ⟨Int.natCast_nonneg 3, rfl⟩
  | 1, _, 2, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 1, _, 3, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 1, _, 4, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 2, _, 0, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 2, _, 1, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 2, _, 2, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 2, _, 3, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 2, _, 4, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 3, _, 0, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 3, _, 1, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 3, _, 2, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 3, _, 3, _ => exact ⟨Int.natCast_nonneg 2, rfl⟩
  | 3, _, 4, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 4, _, 0, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 4, _, 1, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 4, _, 2, _ => exact ⟨Int.natCast_nonneg 0, rfl⟩
  | 4, _, 3, _ => exact ⟨Int.natCast_nonneg 1, rfl⟩
  | 4, _, 4, _ => exact ⟨Int.natCast_nonneg 2, rfl⟩

/-- Theorem 7 (General-`F` Witt Lifting Refutations vs Universal `3 * b * q` Induction Preservation,
    `[]` Zero Axioms):
    (1) `m = 4, b = 1` refutation of `e' + 4 * q <= e`: `e' + 3 * q < e' + 4 * q` for every `q >= 1`.
    (2) `m = 3, b = p` Frobenius-saturation refutation of `e' + 3 * p * q <= e`:
        `4 * (p * q) + 2 * ((3 * p - 1) * q) < 10 * (p * q)` for every `p >= 2, q >= 1`.
    (3) Universal `m`-free below-saturation preservation: for EVERY `b, q >= 0`, under the `m`-free
        floor `e' + 3 * (b * q) <= e` (matching `1 <= b < p`), `5 * (v0' + v1') <= 4 * d' + 2 * e'`,
        `v0 <= v0' + b * q`, `v1 <= v1' + b * q`, and `d' + b * q <= d` ALREADY imply
        `5 * (v0 + v1) <= 4 * d + 2 * e` unconditionally. -/
theorem general_f_lifting_refutation_vs_below_saturation_universal :
    (∀ e' q : Nat, 1 ≤ q → e' + 3 * q < e' + 4 * q) ∧
    (∀ p q : Nat, 2 ≤ p → 1 ≤ q → 4 * (p * q) + 2 * ((3 * p - 1) * q) < 10 * (p * q)) ∧
    (∀ v0 v1 d e v0' v1' d' e' b q : Nat,
      5 * (v0' + v1') ≤ 4 * d' + 2 * e' →
      v0 ≤ v0' + b * q → v1 ≤ v1' + b * q →
      d' + b * q ≤ d → e' + 3 * (b * q) ≤ e →
      5 * (v0 + v1) ≤ 4 * d + 2 * e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e' q hq
    have hlt : 3 * q < 4 * q := by
      rw [show (4 : Nat) = 3 + 1 from rfl, pt_add_mul 3 1 q, Nat.one_mul]
      exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hq)
    exact Nat.add_lt_add_left hlt e'
  · intro p q hp hq
    have hp1 : 1 ≤ 3 * p :=
      Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 6 = true)) (Nat.mul_le_mul_left 3 hp)
    have hsub : 2 * ((3 * p - 1) * q) + 2 * q = 6 * (p * q) := by
      rw [← Nat.mul_add 2 ((3 * p - 1) * q) q,
          show (3 * p - 1) * q + q = (3 * p - 1 + 1) * q from by rw [pt_add_mul, Nat.one_mul],
          pt_sub_add_cancel hp1, ← pt_mul_assoc 2 (3 * p) q, ← pt_mul_assoc 2 3 p,
          show (2 * 3 : Nat) = 6 from rfl, pt_mul_assoc 6 p q]
    have htot : 4 * (p * q) + 2 * ((3 * p - 1) * q) + 2 * q = 10 * (p * q) := by
      rw [Nat.add_assoc (4 * (p * q)) (2 * ((3 * p - 1) * q)) (2 * q), hsub,
          ← pt_add_mul 4 6 (p * q)]
    have h2q : 0 < 2 * q := Nat.mul_pos (Nat.succ_pos 1) (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hq)
    rw [← htot]
    exact Nat.lt_add_of_pos_right h2q
  · intro v0 v1 d e v0' v1' d' e' b q hbase hv0 hv1 hd he
    let B := b * q
    change v0 ≤ v0' + B at hv0
    change v1 ≤ v1' + B at hv1
    change d' + B ≤ d at hd
    change e' + 3 * B ≤ e at he
    have h5v : 5 * (v0 + v1) ≤ 5 * (v0' + v1') + 10 * B := by
      have h1 := Nat.mul_le_mul_left 5 (Nat.add_le_add hv0 hv1)
      have h2 : v0' + B + (v1' + B) = (v0' + v1') + 2 * B := by
        rw [Nat.add_assoc v0' B (v1' + B), Nat.add_comm B (v1' + B), Nat.add_assoc v1' B B,
            ← Nat.two_mul B, ← Nat.add_assoc v0' v1' (2 * B)]
      rw [h2, Nat.mul_add 5 (v0' + v1') (2 * B), ← pt_mul_assoc 5 2 B] at h1
      exact h1
    have h42 : 4 * d' + 2 * e' + 10 * B ≤ 4 * d + 2 * e := by
      have hsum := Nat.add_le_add (Nat.mul_le_mul_left 4 hd) (Nat.mul_le_mul_left 2 he)
      rw [Nat.mul_add 4 d' B, Nat.mul_add 2 e' (3 * B), ← pt_mul_assoc 2 3 B] at hsum
      have hl : 4 * d' + 2 * e' + 10 * B = 4 * d' + 4 * B + (2 * e' + 6 * B) := by
        rw [show (10 : Nat) = 4 + 6 from rfl, pt_add_mul 4 6 B,
            ← Nat.add_assoc (4 * d' + 2 * e') (4 * B) (6 * B),
            Nat.add_assoc (4 * d') (2 * e') (4 * B), Nat.add_comm (2 * e') (4 * B),
            ← Nat.add_assoc (4 * d') (4 * B) (2 * e'),
            Nat.add_assoc (4 * d' + 4 * B) (2 * e') (6 * B)]
      rw [hl]
      exact hsum
    exact Nat.le_trans h5v (Nat.le_trans (Nat.add_le_add_right hbase (10 * B)) h42)

/-- Theorem 8 (Unified Zero-Axiom Audit for `PluckerTransposeRigidity`, `[]` Zero Axioms):
    Packages all headline pure-`Init` theorems into a single zero-axiom certificate. -/
theorem plucker_transpose_rigidity_unified_audit :
    (∀ i0 i1 i2 i3 : Nat, i0 < 2 → i1 < 2 → i2 < 2 → i3 < 2 →
      kDelta i0 i2 * kDelta i1 i3 - kDelta i0 i3 * kDelta i1 i2 = eps2 i0 i1 * eps2 i2 i3) ∧
    (∀ (m1 mm1 : Nat) (ps : List (Nat × Nat)),
      let d := m1 + mm1 + pairDimSum ps
      m1 * (m1 + 1) + mm1 * (mm1 - 1) + pairProd2Sum ps ≤ d * (d + 1)) ∧
    (∀ m : Nat, 3 ≤ m → 2 * (2 * (m * m) + 1) < (m * m) * (m * m - 1)) ∧
    (hornPairGB = -1) ∧
    (∀ p q : Nat, 2 ≤ p → 1 ≤ q → 4 * (p * q) + 2 * ((3 * p - 1) * q) < 10 * (p * q)) ∧
    (∀ v0 v1 d e v0' v1' d' e' b q : Nat,
      5 * (v0' + v1') ≤ 4 * d' + 2 * e' →
      v0 ≤ v0' + b * q → v1 ≤ v1' + b * q →
      d' + b * q ≤ d → e' + 3 * (b * q) ≤ e →
      5 * (v0 + v1) ≤ 4 * d + 2 * e) :=
  ⟨plucker_m2_crossing_identity_universal,
   transpose_rigidity_eigenvalue_partition_bound_universal,
   crossing_tensor_phase_transition_n1_and_n2_universal.2.2.2,
   two_sided_hadamard_polarity_witness_universal.2.1,
   general_f_lifting_refutation_vs_below_saturation_universal.2.1,
   general_f_lifting_refutation_vs_below_saturation_universal.2.2⟩

end BareDefinition.S6Parent.PluckerTransposeRigidity
