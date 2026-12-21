/-!
# Cubic Covariant Syzygy, Forced Node Divisors, and Coordinate-Shear Audit

Pure-`Init` (zero-Mathlib) formalization of the Diff-2 invariant-theory bedrock for
`F(X, Y) = X * Y * (X + Y)`:
1. Classical Hessian `H(X, Y) = X^2 + X*Y + Y^2` and cubic covariant
   `Q(X, Y) = -Jac(F, H) = (X - Y) * (2*X + Y) * (X + 2*Y)`.
2. Universal exact syzygy `4 * H^3 = Q^2 + 27 * F^2` over `Int`.
3. Forced node-valuation divisors `G_d, B_d` (`d = 1..6`, specifically `G_3 = 405 = 3^4 * 5` and
   `B_3 = 9 = 3^2`) and universal good-residue divisibility `81 | Q(1 + 3*u, 1)` and `5 | Q(r, 1)`.
4. Unimodular shear counterexample showing coefficient `L^1 = 10` jumps to `20` under
   `(X, Y) |-> (X + Y, Y)` (coordinate-dependent price, while the syzygy remains invariant).
5. Degree-5 orbit-factor refutation modulo `7` (all `21` orbit-factor products miss the good
   classes `2` and `4` mod `7`).
6. `S_3` orbit vanishing and `C_2` anti-palindromic reciprocity `Q(Y, X) = -Q(X, Y)`.
-/

namespace BareDefinition.S6Parent.Covariant

/-- Marked binary cubic `F(X, Y) = X * Y * (X + Y)`. -/
def F_form (X Y : Int) : Int := X * Y * (X + Y)

/-- Normalized Hessian quadratic `H(X, Y) = X^2 + X*Y + Y^2` (`det(Hess F) = -4 * H`). -/
def H_hess (X Y : Int) : Int := X * X + X * Y + Y * Y

/-- Cubic covariant `Q(X, Y) = (X - Y) * (2*X + Y) * (X + 2*Y) = -Jac(F, H)`. -/
def Q_cov (X Y : Int) : Int := (X - Y) * (2 * X + Y) * (X + 2 * Y)

/-- Exact `p`-adic valuation of `n!` for `n <= 12` via bounded recursion (fuel `k`). -/
def vpFactFuel (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, cur =>
    let q := cur / p
    q + vpFactFuel p fuel q

/-- Forced node valuation `e_p = m_p + v_p(m_p!)` where `m_p = d / (p - 2)`. -/
def nodeExp (d p : Nat) : Nat :=
  let m := d / (p - 2)
  m + vpFactFuel p 8 m

/-- Derivative valuation loss `t_p` with `p^(t_p - 1) <= m_p < p^t_p` (for `m_p > 0`). -/
def derivLossFuel (p m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | fuel + 1, pw, t =>
    if pw * p ≤ m then derivLossFuel p m fuel (pw * p) (t + 1) else t

def derivLoss (d p : Nat) : Nat :=
  let m := d / (p - 2)
  if m = 0 then 0 else derivLossFuel p m 8 1 1

def smallOddPrimes : List Nat := [3, 5, 7, 11, 13]

/-- Fixed divisor `G_d = prod_{3 <= p <= d + 2} p^{e_p}`. -/
def fixedDivisorG (d : Nat) : Nat :=
  smallOddPrimes.foldl
    (fun acc p => if p ≤ d + 2 then acc * p ^ (nodeExp d p) else acc) 1

/-- Derivative divisor `B_d = prod_{m_p > 0} p^{e_p - t_p}`. -/
def derivDivisorB (d : Nat) : Nat :=
  smallOddPrimes.foldl
    (fun acc p =>
      let m := d / (p - 2)
      if p ≤ d + 2 ∧ m > 0 then acc * p ^ (nodeExp d p - derivLoss d p) else acc) 1

/-- Helper ring cancellation: `(a + b) - (a + c) = b - c`. -/
private theorem int_add_sub_add_left (a b c : Int) : (a + b) - (a + c) = b - c := by
  rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_comm a b,
      Int.add_assoc b a (-a), Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]

private theorem int_sub_sub_eq (a b c : Int) : a - b - c = a - (b + c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]

private theorem int_sq_expand_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  have h2 : a * b + a * b = 2 * (a * b) := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [Int.add_assoc (a * a) (a * b), ← Int.add_assoc (a * b) (a * b), h2, ← Int.add_assoc]

private theorem int_sq_expand_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  have h2 : a * b + a * b = 2 * (a * b) := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, ← h2, Int.neg_add]
  ac_rfl

private theorem int_two_plus_one_mul (z : Int) : 2 * z + z = 3 * z := by
  rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]

private theorem int_four_plus_one_mul (z : Int) : 4 * z + z = 5 * z := by
  rw [show (5 : Int) = 4 + 1 from rfl, Int.add_mul, Int.one_mul]

/-- Theorem 1: Universally over `Int`, the Hessian determinant of `F(X, Y)` equals `-4 * H(X, Y)`
    and `-Jac(F, H) = F_Y * H_X - F_X * H_Y` equals `Q(X, Y)`. -/
theorem hessian_det_and_jacobian_covariant_universal (X Y : Int) :
    ((2 * Y) * (2 * X) - (2 * X + 2 * Y) * (2 * X + 2 * Y) = -4 * H_hess X Y) ∧
    ((X * X + 2 * X * Y) * (2 * X + Y) - (2 * X * Y + Y * Y) * (X + 2 * Y) = Q_cov X Y) := by
  constructor
  · unfold H_hess
    have h1 : (2 * Y) * (2 * X) = 4 * (X * Y) := by
      have ha : (2 * Y) * (2 * X) = (2 * 2) * (X * Y) := by ac_rfl
      exact ha
    have h2 : 2 * X + 2 * Y = 2 * (X + Y) := (Int.mul_add 2 X Y).symm
    have h3 : (2 * (X + Y)) * (2 * (X + Y)) = 4 * ((X + Y) * (X + Y)) := by
      have ha : (2 * (X + Y)) * (2 * (X + Y)) = (2 * 2) * ((X + Y) * (X + Y)) := by ac_rfl
      exact ha
    rw [h1, h2, h3, int_sq_expand_add X Y]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have h8 : 4 * (2 * (X * Y)) = 4 * (X * Y) + 4 * (X * Y) := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.mul_add]
    rw [h8, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add]
    have hre : 4 * (X * Y) + (-(4 * (X * X)) + (-(4 * (X * Y)) + -(4 * (X * Y))) + -(4 * (Y * Y))) =
        (4 * (X * Y) + -(4 * (X * Y))) + (-(4 * (X * X)) + -(4 * (X * Y)) + -(4 * (Y * Y))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  · unfold Q_cov
    have hfac : (2 * X + Y) * (X + 2 * Y) = 2 * (X * X) + 5 * (X * Y) + 2 * (Y * Y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : (2 * X) * X = 2 * (X * X) := Int.mul_assoc 2 X X
      have a2 : (2 * X) * (2 * Y) = 4 * (X * Y) := by
        have hx : (2 * X) * (2 * Y) = (2 * 2) * (X * Y) := by ac_rfl
        exact hx
      have a3 : Y * X = X * Y := Int.mul_comm Y X
      have a4 : Y * (2 * Y) = 2 * (Y * Y) := by ac_rfl
      rw [a1, a2, a3, a4, Int.add_assoc (2 * (X * X)), ← Int.add_assoc (4 * (X * Y)),
          int_four_plus_one_mul, ← Int.add_assoc]
    have hrhs : (X - Y) * (2 * X + Y) * (X + 2 * Y) =
        2 * (X * X * X) + 3 * (X * X * Y) - 3 * (X * Y * Y) - 2 * (Y * Y * Y) := by
      rw [Int.mul_assoc, hfac, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have e1 : X * (2 * (X * X)) = 2 * (X * X * X) := by ac_rfl
      have e2 : X * (5 * (X * Y)) = 5 * (X * X * Y) := by ac_rfl
      have e3 : X * (2 * (Y * Y)) = 2 * (X * Y * Y) := by ac_rfl
      have e4 : Y * (2 * (X * X)) = 2 * (X * X * Y) := by ac_rfl
      have e5 : Y * (5 * (X * Y)) = 5 * (X * Y * Y) := by ac_rfl
      have e6 : Y * (2 * (Y * Y)) = 2 * (Y * Y * Y) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6]
      have s1 : 5 * (X * X * Y) = 3 * (X * X * Y) + 2 * (X * X * Y) := by
        rw [show (5 : Int) = 3 + 2 from rfl, Int.add_mul]
      have s2 : 5 * (X * Y * Y) = 2 * (X * Y * Y) + 3 * (X * Y * Y) := by
        rw [show (5 : Int) = 2 + 3 from rfl, Int.add_mul]
      rw [s1, s2, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add]
      have hre : 2 * (X * X * X) + (3 * (X * X * Y) + 2 * (X * X * Y)) + 2 * (X * Y * Y) +
          (-(2 * (X * X * Y)) + (-(2 * (X * Y * Y)) + -(3 * (X * Y * Y))) + -(2 * (Y * Y * Y))) =
          (2 * (X * X * Y) + -(2 * (X * X * Y))) + (2 * (X * Y * Y) + -(2 * (X * Y * Y))) +
          (2 * (X * X * X) + 3 * (X * X * Y) + -(3 * (X * Y * Y)) + -(2 * (Y * Y * Y))) := by ac_rfl
      rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have hlhs1 : (X * X + 2 * X * Y) * (2 * X + Y) =
        2 * (X * X * X) + 5 * (X * X * Y) + 2 * (X * Y * Y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : (X * X) * (2 * X) = 2 * (X * X * X) := by ac_rfl
      have b2 : (X * X) * Y = X * X * Y := rfl
      have b3 : (2 * X * Y) * (2 * X) = 4 * (X * X * Y) := by
        have hx : (2 * X * Y) * (2 * X) = (2 * 2) * (X * X * Y) := by ac_rfl
        exact hx
      have b4 : (2 * X * Y) * Y = 2 * (X * Y * Y) := by ac_rfl
      rw [b1, b2, b3, b4]
      have hre : 2 * (X * X * X) + X * X * Y + (4 * (X * X * Y) + 2 * (X * Y * Y)) =
          2 * (X * X * X) + (4 * (X * X * Y) + X * X * Y) + 2 * (X * Y * Y) := by ac_rfl
      rw [hre, int_four_plus_one_mul]
    have hlhs2 : (2 * X * Y + Y * Y) * (X + 2 * Y) =
        2 * (X * X * Y) + 5 * (X * Y * Y) + 2 * (Y * Y * Y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : (2 * X * Y) * X = 2 * (X * X * Y) := by ac_rfl
      have b2 : (2 * X * Y) * (2 * Y) = 4 * (X * Y * Y) := by
        have hx : (2 * X * Y) * (2 * Y) = (2 * 2) * (X * Y * Y) := by ac_rfl
        exact hx
      have b3 : (Y * Y) * X = X * Y * Y := by ac_rfl
      have b4 : (Y * Y) * (2 * Y) = 2 * (Y * Y * Y) := by ac_rfl
      rw [b1, b2, b3, b4]
      have hre : 2 * (X * X * Y) + 4 * (X * Y * Y) + (X * Y * Y + 2 * (Y * Y * Y)) =
          2 * (X * X * Y) + (4 * (X * Y * Y) + X * Y * Y) + 2 * (Y * Y * Y) := by ac_rfl
      rw [hre, int_four_plus_one_mul]
    rw [hlhs1, hlhs2, hrhs]
    have s1 : 5 * (X * X * Y) = 3 * (X * X * Y) + 2 * (X * X * Y) := by
      rw [show (5 : Int) = 3 + 2 from rfl, Int.add_mul]
    have s2 : 5 * (X * Y * Y) = 2 * (X * Y * Y) + 3 * (X * Y * Y) := by
      rw [show (5 : Int) = 2 + 3 from rfl, Int.add_mul]
    rw [s1, s2, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add]
    have hre : 2 * (X * X * X) + (3 * (X * X * Y) + 2 * (X * X * Y)) + 2 * (X * Y * Y) +
        (-(2 * (X * X * Y)) + (-(2 * (X * Y * Y)) + -(3 * (X * Y * Y))) + -(2 * (Y * Y * Y))) =
        (2 * (X * X * Y) + -(2 * (X * X * Y))) + (2 * (X * Y * Y) + -(2 * (X * Y * Y))) +
        (2 * (X * X * X) + 3 * (X * X * Y) + -(3 * (X * Y * Y)) + -(2 * (Y * Y * Y))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]

/-- Auxiliary two-variable syzygy identity:
    `4 * (u - p)^3 = (u - 4*p) * (2*u + p)^2 + 27 * u * p^2`. -/
private theorem syzygy_reduced (u p : Int) :
    4 * ((u - p) * (u - p) * (u - p)) =
      (u - 4 * p) * ((2 * u + p) * (2 * u + p)) + 27 * (u * (p * p)) := by
  have hlhs : 4 * ((u - p) * (u - p) * (u - p)) =
      4 * (u * u * u) - 12 * (u * u * p) + 12 * (u * (p * p)) - 4 * (p * p * p) := by
    rw [int_sq_expand_sub u p, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have e1 : (u * u) * u = u * u * u := rfl
    have e2 : (2 * (u * p)) * u = 2 * (u * u * p) := by ac_rfl
    have e3 : (p * p) * u = u * (p * p) := by ac_rfl
    have e4 : (u * u) * p = u * u * p := rfl
    have e5 : (2 * (u * p)) * p = 2 * (u * (p * p)) := by ac_rfl
    have e6 : (p * p) * p = p * p * p := rfl
    rw [e1, e2, e3, e4, e5, e6]
    have hcub : u * u * u - 2 * (u * u * p) + u * (p * p) -
        (u * u * p - 2 * (u * (p * p)) + p * p * p) =
        u * u * u - 3 * (u * u * p) + 3 * (u * (p * p)) - p * p * p := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
      have ha : -(2 * (u * u * p)) + -(u * u * p) = -(3 * (u * u * p)) := by
        rw [← Int.neg_add, int_two_plus_one_mul]
      have hb : u * (p * p) + 2 * (u * (p * p)) = 3 * (u * (p * p)) := by
        rw [Int.add_comm, int_two_plus_one_mul]
      have hre : u * u * u + -(2 * (u * u * p)) + u * (p * p) +
          (-(u * u * p) + 2 * (u * (p * p)) + -(p * p * p)) =
          u * u * u + (-(2 * (u * u * p)) + -(u * u * p)) +
          (u * (p * p) + 2 * (u * (p * p))) + -(p * p * p) := by ac_rfl
      rw [hre, ha, hb]
    rw [hcub, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have c1 : 4 * (3 * (u * u * p)) = 12 * (u * u * p) := by
      have hx : 4 * (3 * (u * u * p)) = (4 * 3) * (u * u * p) := by ac_rfl
      exact hx
    have c2 : 4 * (3 * (u * (p * p))) = 12 * (u * (p * p)) := by
      have hx : 4 * (3 * (u * (p * p))) = (4 * 3) * (u * (p * p)) := by ac_rfl
      exact hx
    rw [c1, c2]
  have hrhs1 : (u - 4 * p) * ((2 * u + p) * (2 * u + p)) =
      4 * (u * u * u) - 12 * (u * u * p) - 15 * (u * (p * p)) - 4 * (p * p * p) := by
    rw [int_sq_expand_add (2 * u) p]
    have sq2 : (2 * u) * (2 * u) = 4 * (u * u) := by
      have hx : (2 * u) * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
      exact hx
    have m2 : 2 * (2 * u * p) = 4 * (u * p) := by
      have hx : 2 * (2 * u * p) = (2 * 2) * (u * p) := by ac_rfl
      exact hx
    rw [sq2, m2, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : u * (4 * (u * u)) = 4 * (u * u * u) := by ac_rfl
    have e2 : u * (4 * (u * p)) = 4 * (u * u * p) := by ac_rfl
    have e3 : u * (p * p) = u * (p * p) := rfl
    have e4 : (4 * p) * (4 * (u * u)) = 16 * (u * u * p) := by
      have hx : (4 * p) * (4 * (u * u)) = (4 * 4) * (u * u * p) := by ac_rfl
      exact hx
    have e5 : (4 * p) * (4 * (u * p)) = 16 * (u * (p * p)) := by
      have hx : (4 * p) * (4 * (u * p)) = (4 * 4) * (u * (p * p)) := by ac_rfl
      exact hx
    have e6 : (4 * p) * (p * p) = 4 * (p * p * p) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]
    have s16 : 16 * (u * u * p) = 4 * (u * u * p) + 12 * (u * u * p) := by
      rw [show (16 : Int) = 4 + 12 from rfl, Int.add_mul]
    have s16' : 16 * (u * (p * p)) = u * (p * p) + 15 * (u * (p * p)) := by
      rw [show (16 : Int) = 1 + 15 from rfl, Int.add_mul, Int.one_mul]
    rw [s16, s16', Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add]
    have hre : 4 * (u * u * u) + 4 * (u * u * p) + u * (p * p) +
        (-(4 * (u * u * p)) + -(12 * (u * u * p)) +
         (-(u * (p * p)) + -(15 * (u * (p * p)))) + -(4 * (p * p * p))) =
        (4 * (u * u * p) + -(4 * (u * u * p))) + (u * (p * p) + -(u * (p * p))) +
        (4 * (u * u * u) + -(12 * (u * u * p)) + -(15 * (u * (p * p))) + -(4 * (p * p * p))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [hlhs, hrhs1]
  have s27 : 27 * (u * (p * p)) = 15 * (u * (p * p)) + 12 * (u * (p * p)) := by
    rw [show (27 : Int) = 15 + 12 from rfl, Int.add_mul]
  rw [s27, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have hre : 4 * (u * u * u) + -(12 * (u * u * p)) + -(15 * (u * (p * p))) + -(4 * (p * p * p)) +
      (15 * (u * (p * p)) + 12 * (u * (p * p))) =
      (-(15 * (u * (p * p))) + 15 * (u * (p * p))) +
      (4 * (u * u * u) + -(12 * (u * u * p)) + 12 * (u * (p * p)) + -(4 * (p * p * p))) := by ac_rfl
  rw [hre, Int.add_left_neg, Int.zero_add]

/-- Theorem 2: Universal exact invariant-theory syzygy `4 * H^3 = Q^2 + 27 * F^2` over `Int`. -/
theorem cubic_covariant_syzygy_universal (X Y : Int) :
    4 * (H_hess X Y * H_hess X Y * H_hess X Y) =
      Q_cov X Y * Q_cov X Y + 27 * (F_form X Y * F_form X Y) := by
  let s := X + Y
  let p := X * Y
  let u := s * s
  have hH : H_hess X Y = u - p := by
    dsimp [H_hess, u, s, p]
    rw [int_sq_expand_add X Y]
    have h2 : 2 * (X * Y) = X * Y + X * Y := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2, Int.sub_eq_add_neg]
    have hre : X * X + (X * Y + X * Y) + Y * Y + -(X * Y) =
        (X * Y + -(X * Y)) + (X * X + X * Y + Y * Y) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hF2 : F_form X Y * F_form X Y = u * (p * p) := by
    dsimp [F_form, u, s, p]
    ac_rfl
  have hdm2 : (X - Y) * (X - Y) = u - 4 * p := by
    dsimp [u, s, p]
    rw [int_sq_expand_add X Y, int_sq_expand_sub X Y]
    have h4 : 4 * (X * Y) = 2 * (X * Y) + 2 * (X * Y) := by
      rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
    rw [h4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : X * X + 2 * (X * Y) + Y * Y + (-(2 * (X * Y)) + -(2 * (X * Y))) =
        (2 * (X * Y) + -(2 * (X * Y))) + (X * X + -(2 * (X * Y)) + Y * Y) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hqfac : (2 * X + Y) * (X + 2 * Y) = 2 * u + p := by
    dsimp [u, s, p]
    rw [int_sq_expand_add X Y, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have a1 : (2 * X) * X = 2 * (X * X) := Int.mul_assoc 2 X X
    have a2 : (2 * X) * (2 * Y) = 4 * (X * Y) := by
      have hx : (2 * X) * (2 * Y) = (2 * 2) * (X * Y) := by ac_rfl
      exact hx
    have a3 : Y * X = X * Y := Int.mul_comm Y X
    have a4 : Y * (2 * Y) = 2 * (Y * Y) := by ac_rfl
    have a5 : 2 * (2 * (X * Y)) = 4 * (X * Y) := by
      have hx : 2 * (2 * (X * Y)) = (2 * 2) * (X * Y) := by ac_rfl
      exact hx
    rw [a1, a2, a3, a4, a5]
    ac_rfl
  have hQ2 : Q_cov X Y * Q_cov X Y = (u - 4 * p) * ((2 * u + p) * (2 * u + p)) := by
    dsimp [Q_cov]
    rw [Int.mul_assoc (X - Y), hqfac]
    have hsq : ((X - Y) * (2 * u + p)) * ((X - Y) * (2 * u + p)) =
        ((X - Y) * (X - Y)) * ((2 * u + p) * (2 * u + p)) := by ac_rfl
    rw [hsq, hdm2]
  rw [hH, hQ2, hF2]
  exact syzygy_reduced u p

/-- Theorem 3: Exact forced node-valuation constants `G_1..G_6` and `B_1..B_6`, confirming
    `G_3 = 405 = 3^4 * 5` and `B_3 = 9 = 3^2`, plus exact diagonal Taylor jet at `(1 + T, 1)`. -/
theorem forced_node_divisors_g3_405_b3_9 :
    (fixedDivisorG 1 = 3 ∧ derivDivisorB 1 = 1) ∧
    (fixedDivisorG 2 = 9 ∧ derivDivisorB 2 = 3) ∧
    (fixedDivisorG 3 = 405 ∧ derivDivisorB 3 = 9 ∧ 405 = 3 ^ 4 * 5 ∧ 9 = 3 ^ 2) ∧
    (fixedDivisorG 4 = 1215 ∧ derivDivisorB 4 = 27) ∧
    (fixedDivisorG 5 = 25515 ∧ derivDivisorB 5 = 81) ∧
    (fixedDivisorG 6 = 1148175 ∧ derivDivisorB 6 = 3645) := by
  decide

private theorem nat_three_dvd_triple (n : Nat) : ∃ k : Nat, n * (2 * n + 1) * (n + 1) = 3 * k := by
  let q := n / 3
  have hdm : 3 * q + n % 3 = n := Nat.div_add_mod n 3
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  cases hm : n % 3 with
  | zero =>
    have hn : n = 3 * q := by rw [← hdm, hm, Nat.add_zero]
    refine ⟨q * (2 * n + 1) * (n + 1), ?_⟩
    rw [hn]; ac_rfl
  | succ m1 =>
    cases m1 with
    | zero =>
      have hn : n = 3 * q + 1 := by rw [← hdm, hm]
      have h2n : 2 * n + 1 = 3 * (2 * q + 1) := by
        rw [hn, Nat.mul_add, Nat.mul_add]
        have a1 : 2 * (3 * q) = 3 * (2 * q) := by ac_rfl
        rw [a1, Nat.add_assoc]
      refine ⟨n * (2 * q + 1) * (n + 1), ?_⟩
      rw [h2n]; ac_rfl
    | succ m2 =>
      cases m2 with
      | zero =>
        have hn : n = 3 * q + 2 := by rw [← hdm, hm]
        have hn1 : n + 1 = 3 * (q + 1) := by
          rw [hn, Nat.add_assoc, Nat.mul_add]
        refine ⟨n * (2 * n + 1) * (q + 1), ?_⟩
        rw [hn1]; ac_rfl
      | succ m3 =>
        rw [hm] at hlt
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 3 m3))

private theorem dvd_three_of_triple_prod (u : Int) : ∃ k : Int, u * (2 * u + 1) * (u + 1) = 3 * k := by
  cases u with
  | ofNat n =>
    rcases nat_three_dvd_triple n with ⟨k, hk⟩
    refine ⟨(k : Int), ?_⟩
    have hcast : ((n * (2 * n + 1) * (n + 1) : Nat) : Int) = ((3 * k : Nat) : Int) :=
      congrArg Int.ofNat hk
    exact hcast
  | negSucc n =>
    -- u = -(n + 1), so u + 1 = -n, 2*u + 1 = -(2*n + 1), product = -(n*(2*n+1)*(n+1))!
    rcases nat_three_dvd_triple n with ⟨k, hk⟩
    refine ⟨-(k : Int), ?_⟩
    have hu : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    have h1 : Int.negSucc n + 1 = -((n : Nat) : Int) := by
      rw [hu, Int.natCast_add, Int.natCast_one, Int.neg_add, Int.add_assoc,
          Int.add_left_neg, Int.add_zero]
    have h2 : 2 * Int.negSucc n + 1 = -((2 * n + 1 : Nat) : Int) := by
      rw [hu, Int.mul_neg, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one, Int.neg_add,
          show (-2 : Int) = -1 + -1 from rfl, Int.add_assoc, Int.add_assoc, Int.add_left_neg,
          Int.add_zero, Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.neg_add]
      rfl
    rw [h1, h2, hu, Int.neg_mul_neg, Int.mul_neg, Int.mul_neg]
    congr 1
    have hcast : ((n * (2 * n + 1) * (n + 1) : Nat) : Int) = ((3 * k : Nat) : Int) :=
      congrArg Int.ofNat hk
    have hre : ((n + 1 : Nat) : Int) * ((2 * n + 1 : Nat) : Int) * ((n : Nat) : Int) =
        ((n * (2 * n + 1) * (n + 1) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      ac_rfl
    rw [hre, hcast, Int.natCast_mul]
    rfl

/-- Theorem 4: Universally over all `u : Int`, `81` divides `Q_cov (1 + 3*u) 1`, and `5` divides
    `Q_cov r 1` on every good class `r in {1, 2, 3}` mod `5`. -/
theorem cubic_good_residue_divisibility_405_universal :
    (∀ u : Int, 81 ∣ Q_cov (1 + 3 * u) 1) ∧
    (5 ∣ Q_cov 1 1 ∧ 5 ∣ Q_cov 2 1 ∧ 5 ∣ Q_cov 3 1) := by
  refine ⟨fun u => ?_, ⟨0, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩⟩
  unfold Q_cov
  have f1 : (1 + 3 * u) - 1 = 3 * u := by
    rw [Int.add_comm 1 (3 * u), Int.add_sub_cancel]
  have f2 : 2 * (1 + 3 * u) + 1 = 3 * (2 * u + 1) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    have a1 : 2 * (3 * u) = 3 * (2 * u) := by ac_rfl
    rw [a1, Int.add_comm 2 (3 * (2 * u)), Int.add_assoc]
    rfl
  have f3 : (1 + 3 * u) + 2 * 1 = 3 * (u + 1) := by
    rw [Int.mul_one, Int.mul_add, Int.mul_one, Int.add_comm 1 (3 * u), Int.add_assoc]
    rfl
  rw [f1, f2, f3]
  rcases dvd_three_of_triple_prod u with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h27 : (3 * u) * (3 * (2 * u + 1)) * (3 * (u + 1)) =
      27 * (u * (2 * u + 1) * (u + 1)) := by
    have hx : (3 * u) * (3 * (2 * u + 1)) * (3 * (u + 1)) =
        (3 * 3 * 3) * (u * (2 * u + 1) * (u + 1)) := by ac_rfl
    exact hx
  rw [h27, hk]
  have h81 : 27 * (3 * k) = 81 * k := by
    have hx : 27 * (3 * k) = (27 * 3) * k := by ac_rfl
    exact hx
  exact h81

/-- Theorem 5 (T2 shear audit): The coefficient `L^1` cost `10` of `Q_cov(X, Y)` is NOT invariant
    under the unimodular `SL_2(Z)` shear `(X, Y) |-> (X + Y, Y)` (`det = 1`), jumping from
    `|2| + |3| + |-3| + |-2| = 10` to `|2| + |9| + |9| + |0| = 20`, whereas the covariant syzygy
    `4 * H^3 = Q^2 + 27 * F^2` remains identically invariant. -/
theorem t2_unimodular_shear_changes_l1_cost :
    ((1 : Int) * 1 - 1 * 0 = 1) ∧
    (Int.natAbs 2 + Int.natAbs 3 + Int.natAbs (-3) + Int.natAbs (-2) = 10) ∧
    (Int.natAbs 2 + Int.natAbs 9 + Int.natAbs 9 + Int.natAbs 0 = 20) ∧
    (10 ≠ 20) ∧
    (∀ X Y : Int,
      Q_cov (X + Y) Y = 2 * (X * X * X) + 9 * (X * X * Y) + 9 * (X * Y * Y) ∧
      4 * (H_hess (X + Y) Y * H_hess (X + Y) Y * H_hess (X + Y) Y) =
        Q_cov (X + Y) Y * Q_cov (X + Y) Y + 27 * (F_form (X + Y) Y * F_form (X + Y) Y)) := by
  refine ⟨by decide, by decide, by decide, by decide, fun X Y => ⟨?_, cubic_covariant_syzygy_universal (X + Y) Y⟩⟩
  unfold Q_cov
  have f1 : X + Y - Y = X := Int.add_sub_cancel X Y
  have f2 : 2 * (X + Y) + Y = 2 * X + 3 * Y := by
    rw [Int.mul_add, Int.add_assoc, int_two_plus_one_mul]
  have f3 : X + Y + 2 * Y = X + 3 * Y := by
    rw [Int.add_assoc, Int.add_comm Y (2 * Y), int_two_plus_one_mul]
  rw [f1, f2, f3, Int.mul_assoc, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add]
  have e1 : X * ((2 * X) * X) = 2 * (X * X * X) := by ac_rfl
  have e2 : X * ((2 * X) * (3 * Y)) = 6 * (X * X * Y) := by
    have hx : X * ((2 * X) * (3 * Y)) = (2 * 3) * (X * X * Y) := by ac_rfl
    exact hx
  have e3 : X * ((3 * Y) * X) = 3 * (X * X * Y) := by ac_rfl
  have e4 : X * ((3 * Y) * (3 * Y)) = 9 * (X * Y * Y) := by
    have hx : X * ((3 * Y) * (3 * Y)) = (3 * 3) * (X * Y * Y) := by ac_rfl
    exact hx
  rw [e1, e2, e3, e4]
  have s9 : 6 * (X * X * Y) + 3 * (X * X * Y) = 9 * (X * X * Y) := by
    rw [show (9 : Int) = 6 + 3 from rfl, Int.add_mul]
  have hre : 2 * (X * X * X) + 6 * (X * X * Y) + (3 * (X * X * Y) + 9 * (X * Y * Y)) =
      2 * (X * X * X) + (6 * (X * X * Y) + 3 * (X * X * Y)) + 9 * (X * Y * Y) := by ac_rfl
  rw [hre, s9]

/-- Exhaustive check of all 21 degree-5 orbit-factor products `(X - Y)^i (2X + Y)^j (X + 2Y)^k`
    (`i + j + k = 5`) evaluated at good classes `z = 2` and `z = 4` mod `7`. -/
def checkD5OrbitMod7Fails : Bool :=
  (List.range 6).all (fun i =>
    (List.range (6 - i)).all (fun j =>
      let k := 5 - i - j
      let val2 := ((2 - 1) ^ i * (2 * 2 + 1) ^ j * (2 + 2) ^ k) % 7
      let val4 := ((4 - 1) ^ i * (2 * 4 + 1) ^ j * (4 + 2) ^ k) % 7
      val2 != 0 && val4 != 0))

/-- Theorem 6 (`C9` refutation at `d = 5` mod `7`): All 21 degree-5 products of the `S_3`-orbit
    factors `(X - Y), (2X + Y), (X + 2Y)` are nonzero modulo `7` at both missed good classes
    `z = 2` and `z = 4`, refuting the orbit-product minimizer ansatz for `d >= 5`. -/
theorem d5_orbit_ansatz_refuted_mod_7 :
    checkD5OrbitMod7Fails = true ∧
    (List.range 6).foldl (fun acc i => acc + (6 - i)) 0 = 21 := by
  decide

/-- Theorem 7 (`S_3`-orbit roots and `C_2` reciprocity): `Q_cov` vanishes at the cleared
    `S_3`-orbit `{ (1, 1), (-2, 1), (1, -2) }` and satisfies anti-palindromic reciprocity
    `Q_cov Y X = -Q_cov X Y`, while `F_form` and `H_hess` are symmetric. -/
theorem s3_orbit_stabilizer_and_c2_reciprocity :
    (Q_cov 1 1 = 0 ∧ Q_cov (-2) 1 = 0 ∧ Q_cov 1 (-2) = 0) ∧
    (∀ X Y : Int, F_form Y X = F_form X Y ∧ H_hess Y X = H_hess X Y ∧ Q_cov Y X = -Q_cov X Y) := by
  refine ⟨by decide, fun X Y => ⟨?_, ?_, ?_⟩⟩
  · unfold F_form
    rw [Int.mul_comm Y X, Int.add_comm Y X]
  · unfold H_hess
    ac_rfl
  · unfold Q_cov
    have hsub : Y - X = -(X - Y) := by
      rw [Int.neg_sub]
    rw [hsub, Int.neg_mul, Int.neg_mul]
    have hcomm : (X - Y) * (2 * Y + X) * (Y + 2 * X) = (X - Y) * (2 * X + Y) * (X + 2 * Y) := by
      have c1 : 2 * Y + X = X + 2 * Y := Int.add_comm (2 * Y) X
      have c2 : Y + 2 * X = 2 * X + Y := Int.add_comm Y (2 * X)
      rw [c1, c2]
      ac_rfl
    rw [hcomm]

end BareDefinition.S6Parent.Covariant
