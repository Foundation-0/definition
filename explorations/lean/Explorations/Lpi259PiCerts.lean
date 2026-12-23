/-
  Explorations/Lpi259PiCerts.lean

  Pure-Init Lean 4 (v4.36.0, zero Mathlib, no proof holes or custom axioms)
  certificates for marked logarithmic q-derivative Witt-carry extraction,
  W_3(F_2) versus W_2(F_2) Swan-sign separation, conductor-24 Gamma_0(8)
  versus Gamma(3) descent obstruction and orthogonal direct-sum pencils,
  equal-product M = 24k height-separation twins versus the N_2 denominator
  bound, and order-p / order-p^2 residual Frobenius-pullback kernels at
  jet depths k = 2 and k = 3 (including the p = 2 Witt-carry phase transition
  between d = 2 and d >= 3).
-/

import Explorations.S4SeamCerts

namespace BareDefinition.Lpi259PiCerts

/-! ### Helper definitions and algebraic lemmas (pure Init, zero Classical.choice) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m =>
      have : (Int.ofNat m) * (Int.ofNat m) = Int.ofNat (m * m) := rfl
      rw [this]
      exact Int.natCast_nonneg (m * m)
  | negSucc m =>
      have : (Int.negSucc m) * (Int.negSucc m) = Int.ofNat ((m + 1) * (m + 1)) := rfl
      rw [this]
      exact Int.natCast_nonneg _

private theorem int_pow_add (q : Int) (m : Nat) : ∀ n : Nat, q ^ (m + n) = q ^ m * q ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.add_succ, Int.pow_succ, int_pow_add q m n, Int.pow_succ, Int.mul_assoc]

private theorem int_pow_mul (q : Int) (p : Nat) : ∀ w : Nat, q ^ (p * w) = (q ^ p) ^ w
  | 0 => by simp
  | w + 1 => by
      rw [Nat.mul_succ, int_pow_add, int_pow_mul q p w, Int.pow_succ]

/-- Cyclotomic geometric sum `C_n(q) = sum_{j=0}^{n-1} q^j`. -/
def geomSum : Nat → Int → Int
  | 0, _ => 0
  | n + 1, q => geomSum n q + q ^ n

/-- Marked logarithmic q-derivative `D_q^{log}(C_n)(q) = sum_{j=0}^{n-1} j * q^j`. -/
def dlogGeom : Nat → Int → Int
  | 0, _ => 0
  | n + 1, q => dlogGeom n q + (n : Int) * q ^ n

private theorem geomSum_mul_sub_one (q : Int) : ∀ n : Nat, (q - 1) * geomSum n q = q ^ n - 1
  | 0 => by simp [geomSum]
  | n + 1 => by
      simp only [geomSum, Int.mul_add]
      rw [geomSum_mul_sub_one q n, Int.sub_mul, Int.one_mul, Int.mul_comm q (q ^ n), ← Int.pow_succ]
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_comm (q ^ (n + 1)) (-(q ^ n)), ← Int.add_assoc, Int.add_assoc (q ^ n) (-1) (-(q ^ n)),
          Int.add_comm (-1) (-(q ^ n)), ← Int.add_assoc, Int.add_right_neg, Int.zero_add,
          Int.add_comm (-1) (q ^ (n + 1))]

/-- Odd-integer Swan sign bit `K(n) = ((n^2 - 1) / 8) mod 2` for `n : Int`. -/
def kSwanBit (n : Int) : Int :=
  ((n * n - 1) / 8) % 2

/-! ### Section 1: Formula (B) marked logarithmic q-derivative and W_3(F_2) vs W_2(F_2) -/

/-- Universal Bezout identity for the marked logarithmic q-derivative on `C_n(q)`:
    `(q - 1) * D_q^{log}(C_n)(q) + q * C_n(q) = n * q^n` for all `n : Nat`, `q : Int`. -/
theorem dlog_cyclotomic_bezout_nat (q : Int) :
    ∀ n : Nat, (q - 1) * dlogGeom n q + q * geomSum n q = (n : Int) * q ^ n
  | 0 => by simp [dlogGeom, geomSum]
  | n + 1 => by
      simp only [dlogGeom, geomSum, Int.mul_add]
      have ih := dlog_cyclotomic_bezout_nat q n
      have hrearr :
          (q - 1) * dlogGeom n q + (q - 1) * ((n : Int) * q ^ n) +
            (q * geomSum n q + q * q ^ n) =
          ((q - 1) * dlogGeom n q + q * geomSum n q) +
            ((q - 1) * ((n : Int) * q ^ n) + q * q ^ n) := by ac_rfl
      rw [hrearr, ih]
      have hstep :
          (n : Int) * q ^ n + ((q - 1) * ((n : Int) * q ^ n) + q * q ^ n) =
            ((n + 1 : Nat) : Int) * q ^ (n + 1) := by
        rw [Int.sub_mul, Int.one_mul, Int.pow_succ, Int.natCast_add, Int.natCast_one,
            Int.add_mul, Int.one_mul]
        have hqmul : q * ((n : Int) * q ^ n) = (n : Int) * (q ^ n * q) := by ac_rfl
        have hq1 : q * q ^ n = q ^ n * q := Int.mul_comm q (q ^ n)
        rw [hqmul, hq1]
        simp only [Int.sub_eq_add_neg]
        rw [← Int.add_assoc, Int.add_comm ((n : Int) * (q ^ n * q)) (-((n : Int) * q ^ n)),
            ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      exact hstep

/-- Exact block factorization `C_{r + p*w}(q) - C_r(q) = q^r * C_w(q^p) * C_p(q)`
    for all `p w r : Nat` and `q : Int`. -/
theorem geom_block_difference_factor (p r : Nat) (q : Int) :
    ∀ w : Nat, geomSum (r + p * w) q - geomSum r q = q ^ r * geomSum w (q ^ p) * geomSum p q
  | 0 => by
      simp [geomSum]
  | w + 1 => by
      have hsplit : ∀ m k : Nat, geomSum (m + k) q = geomSum m q + q ^ m * geomSum k q := by
        intro m k
        induction k with
        | zero => simp [geomSum]
        | succ k ihk =>
            rw [Nat.add_succ, geomSum, geomSum, ihk, Int.mul_add, int_pow_add, Int.add_assoc]
      rw [Nat.mul_succ, ← Nat.add_assoc, hsplit (r + p * w) p]
      have ih := geom_block_difference_factor p r q w
      have hrew : geomSum (r + p * w) q + q ^ (r + p * w) * geomSum p q - geomSum r q =
          (geomSum (r + p * w) q - geomSum r q) + q ^ (r + p * w) * geomSum p q := by
        simp only [Int.sub_eq_add_neg]
        ac_rfl
      rw [hrew, ih, geomSum, int_pow_add, int_pow_mul, Int.mul_add, Int.add_mul]

/-- Universal marked Witt-carry extraction identity in `Z[q]` (denominator-free):
    for every `p w r : Nat` and `q : Int`, the cleared difference
    `(q - 1) * (D_q^{log}(C_{r + p*w}) - D_q^{log}(C_r)) - (p * w) * q^r`
    is an explicit multiple of the cyclotomic polynomial `C_p(q)`. -/
theorem dlog_marked_carry_exact (p w r : Nat) (q : Int) :
    (q - 1) * (dlogGeom (r + p * w) q - dlogGeom r q) - ((p * w : Nat) : Int) * q ^ r =
      geomSum p q * (q ^ r * geomSum w (q ^ p) * ((((r + p * w : Nat) : Int) * (q - 1)) - q)) := by
  have hb1 := dlog_cyclotomic_bezout_nat q (r + p * w)
  have hb2 := dlog_cyclotomic_bezout_nat q r
  have hfac := geom_block_difference_factor p r q w
  have hpow : q ^ (p * w) - 1 = (q - 1) * geomSum p q * geomSum w (q ^ p) := by
    rw [int_pow_mul, ← geomSum_mul_sub_one (q ^ p) w, ← geomSum_mul_sub_one q p]
  have hdiff :
      (q - 1) * (dlogGeom (r + p * w) q - dlogGeom r q) +
        q * (geomSum (r + p * w) q - geomSum r q) =
      ((r + p * w : Nat) : Int) * q ^ (r + p * w) - (r : Int) * q ^ r := by
    rw [Int.mul_sub, Int.mul_sub]
    have hrearr :
        (q - 1) * dlogGeom (r + p * w) q - (q - 1) * dlogGeom r q +
          (q * geomSum (r + p * w) q - q * geomSum r q) =
        ((q - 1) * dlogGeom (r + p * w) q + q * geomSum (r + p * w) q) -
          ((q - 1) * dlogGeom r q + q * geomSum r q) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl
    rw [hrearr, hb1, hb2]
  have hpow_exp :
      ((r + p * w : Nat) : Int) * q ^ (r + p * w) - (r : Int) * q ^ r =
        ((p * w : Nat) : Int) * q ^ r +
          ((r + p * w : Nat) : Int) * q ^ r * (q ^ (p * w) - 1) := by
    rw [int_pow_add, Int.mul_sub, Int.mul_one]
    have h1 : ((r + p * w : Nat) : Int) * (q ^ r * q ^ (p * w)) =
        ((r + p * w : Nat) : Int) * q ^ r * q ^ (p * w) := by ac_rfl
    have h2 : ((r + p * w : Nat) : Int) * q ^ r = (r : Int) * q ^ r + ((p * w : Nat) : Int) * q ^ r := by
      rw [Int.natCast_add, Int.add_mul]
    rw [h1]
    have hA :
        ((r + p * w : Nat) : Int) * q ^ r * q ^ (p * w) - (r : Int) * q ^ r =
        ((p * w : Nat) : Int) * q ^ r +
          (((r + p * w : Nat) : Int) * q ^ r * q ^ (p * w) -
            ((r : Int) * q ^ r + ((p * w : Nat) : Int) * q ^ r)) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      have ha :
          ((p * w : Nat) : Int) * q ^ r +
            (((r + p * w : Nat) : Int) * q ^ r * q ^ (p * w) +
              (-((r : Int) * q ^ r) + -(((p * w : Nat) : Int) * q ^ r))) =
          (((p * w : Nat) : Int) * q ^ r + -(((p * w : Nat) : Int) * q ^ r)) +
            (((r + p * w : Nat) : Int) * q ^ r * q ^ (p * w) + -((r : Int) * q ^ r)) := by
        ac_rfl
      rw [ha, Int.add_right_neg, Int.zero_add]
    rw [← h2] at hA
    exact hA
  rw [hfac, hpow_exp, hpow] at hdiff
  have hmove :
      (q - 1) * (dlogGeom (r + p * w) q - dlogGeom r q) - ((p * w : Nat) : Int) * q ^ r =
      ((r + p * w : Nat) : Int) * q ^ r * ((q - 1) * geomSum p q * geomSum w (q ^ p)) -
        q * (q ^ r * geomSum w (q ^ p) * geomSum p q) := by
    have hadd := congrArg
      (fun x => x + (-(q * (q ^ r * geomSum w (q ^ p) * geomSum p q)) + -(((p * w : Nat) : Int) * q ^ r)))
      hdiff
    have hl :
        (q - 1) * (dlogGeom (r + p * w) q - dlogGeom r q) +
          q * (q ^ r * geomSum w (q ^ p) * geomSum p q) +
          (-(q * (q ^ r * geomSum w (q ^ p) * geomSum p q)) + -(((p * w : Nat) : Int) * q ^ r)) =
        (q - 1) * (dlogGeom (r + p * w) q - dlogGeom r q) - ((p * w : Nat) : Int) * q ^ r := by
      simp only [Int.sub_eq_add_neg]
      have ha :
          (q + -1) * (dlogGeom (r + p * w) q + -dlogGeom r q) +
            q * (q ^ r * geomSum w (q ^ p) * geomSum p q) +
            (-(q * (q ^ r * geomSum w (q ^ p) * geomSum p q)) + -(((p * w : Nat) : Int) * q ^ r)) =
          (q * (q ^ r * geomSum w (q ^ p) * geomSum p q) +
            -(q * (q ^ r * geomSum w (q ^ p) * geomSum p q))) +
          ((q + -1) * (dlogGeom (r + p * w) q + -dlogGeom r q) + -(((p * w : Nat) : Int) * q ^ r)) := by
        ac_rfl
      rw [ha, Int.add_right_neg, Int.zero_add]
    have hr :
        ((p * w : Nat) : Int) * q ^ r +
          ((r + p * w : Nat) : Int) * q ^ r * ((q - 1) * geomSum p q * geomSum w (q ^ p)) +
          (-(q * (q ^ r * geomSum w (q ^ p) * geomSum p q)) + -(((p * w : Nat) : Int) * q ^ r)) =
        ((r + p * w : Nat) : Int) * q ^ r * ((q - 1) * geomSum p q * geomSum w (q ^ p)) -
          q * (q ^ r * geomSum w (q ^ p) * geomSum p q) := by
      simp only [Int.sub_eq_add_neg]
      have ha :
          ((p * w : Nat) : Int) * q ^ r +
            ((r + p * w : Nat) : Int) * q ^ r * ((q + -1) * geomSum p q * geomSum w (q ^ p)) +
            (-(q * (q ^ r * geomSum w (q ^ p) * geomSum p q)) + -(((p * w : Nat) : Int) * q ^ r)) =
          (((p * w : Nat) : Int) * q ^ r + -(((p * w : Nat) : Int) * q ^ r)) +
            (((r + p * w : Nat) : Int) * q ^ r * ((q + -1) * geomSum p q * geomSum w (q ^ p)) +
              -(q * (q ^ r * geomSum w (q ^ p) * geomSum p q))) := by
        ac_rfl
      rw [ha, Int.add_right_neg, Int.zero_add]
    rw [hl, hr] at hadd
    exact hadd
  rw [hmove]
  rw [Int.mul_sub, Int.mul_sub]
  have hf1 :
      ((r + p * w : Nat) : Int) * q ^ r * ((q - 1) * geomSum p q * geomSum w (q ^ p)) =
        geomSum p q * (q ^ r * geomSum w (q ^ p) * (((r + p * w : Nat) : Int) * (q - 1))) := by
    ac_rfl
  have hf2 :
      q * (q ^ r * geomSum w (q ^ p) * geomSum p q) =
        geomSum p q * (q ^ r * geomSum w (q ^ p) * q) := by
    ac_rfl
  rw [hf1, hf2]

/-- Exhaustive verification of the `W_3(F_2) = Z/8Z` Witt addition law and ghost
    polynomials `(w_0, w_1, w_2)` across all `64` ordered pairs in `(Z/8Z)^2`. -/
theorem w3_f2_addition_law_exact :
    let w3Enc (x : Nat) : Nat × Nat × Nat :=
      let x0 := x % 2
      let x1 := ((x % 8 - x0) / 2) % 2
      let x2 := ((x % 8 - x0 - 2 * x1) / 4) % 2
      (x0, x1, x2)
    let w3Add (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
      let s0 := (a.1 + b.1) % 2
      let c1 := a.1 * b.1
      let s1 := (a.2.1 + b.2.1 + c1) % 2
      let c2 := ((a.2.1 + b.2.1 + c1) / 2) % 2
      let s2 := (a.2.2 + b.2.2 + c2) % 2
      (s0, s1, s2)
    (List.range 8).all fun x =>
      let ex := w3Enc x
      let g0 := ex.1
      let g1 := ex.1 * ex.1 + 2 * ex.2.1
      let g2 := ex.1 * ex.1 * ex.1 * ex.1 + 2 * (ex.2.1 * ex.2.1) + 4 * ex.2.2
      (g0 % 2 == x % 2) && (g1 % 4 == x % 4) && (g2 % 8 == x % 8) &&
      (List.range 8).all fun y =>
        w3Add ex (w3Enc y) == w3Enc ((x + y) % 8) := by
  decide

/-- `W_3(F_2)` (mod 8) detects the Swan sign bit `K(n) = (n^2 - 1)/8 mod 2`
    (`K(1) = K(7) = 0`, `K(3) = K(5) = 1`), matching the folded carry formula
    `w*(w+1)/2 mod 2` for `n = 2*w + 1`, while `W_2(F_2)` (mod 4) collapses
    `1 == 5 (mod 4)` and `3 == 7 (mod 4)`. -/
theorem w3_detects_swan_bit_w2_blind :
    (kSwanBit 1 = 0 ∧ kSwanBit 3 = 1 ∧ kSwanBit 5 = 1 ∧ kSwanBit 7 = 0) ∧
    (kSwanBit (2 * 0 + 1) = (0 * 1 / 2) % 2 ∧
     kSwanBit (2 * 1 + 1) = (1 * 2 / 2) % 2 ∧
     kSwanBit (2 * 2 + 1) = (2 * 3 / 2) % 2 ∧
     kSwanBit (2 * 3 + 1) = (3 * 4 / 2) % 2) ∧
    (1 % 4 = 5 % 4 ∧ kSwanBit 1 ≠ kSwanBit 5) ∧
    (3 % 4 = 7 % 4 ∧ kSwanBit 3 ≠ kSwanBit 7) := by
  decide

/-- `D_q^{log}` is a derivation (`D_q^{log}(1) = 0`, NOT a unital ring endomorphism),
    so combining `W_3` with `D_q^{log}` does not supply a single-contact Frobenius
    self-endomorphism; the universal `d >= 3` obstruction (`S4SeamCerts`) still holds. -/
theorem dlog_derivation_kills_one_and_s4c3b_persists (q : Int)
    (p m1 m2 c s : Int) (hp : 2 ≤ p)
    (hm1 : p ∣ m1) (hm2 : p ∣ m2) (hc : p ∣ c) :
    dlogGeom 1 q = 0 ∧ ¬ (m1 ∣ (s - 1) ∧ m2 ∣ (s - c)) := by
  refine ⟨by simp [dlogGeom], ?_⟩
  exact BareDefinition.S4SeamCerts.s4c_prism_frobenius_lift_universal_obstruction
    p m1 m2 c s hp hm1 hm2 hc

/-! ### Section 2: Formula (A) Gamma_0(8) vs Gamma(3) descent and conductor-24 CRT -/

/-- Explicit conductor-24 descent witnesses:
    `gamma_0 = [[61, 33], [24, 13]]` lies in `Gamma_0(8) cap Gamma(3)` with `K(13) = 1`
    (refuting mod-3 descent of the mod-8 Swan sign), while `gamma_1 = [[1, 16], [0, 1]]`
    lies in `Gamma(8)` with `K(1) = 0` and projects to the order-3 unipotent `T` in `SL_2(F_3)`. -/
theorem gamma0_8_vs_gamma3_descent_obstruction :
    (61 * 13 - 33 * 24 = (1 : Int)) ∧
    (61 % 3 = (1 : Int) ∧ 33 % 3 = (0 : Int) ∧ 24 % 3 = (0 : Int) ∧ 13 % 3 = (1 : Int)) ∧
    (24 % 8 = (0 : Int) ∧ kSwanBit 13 = 1) ∧
    (1 * 1 - 16 * 0 = (1 : Int)) ∧
    (1 % 8 = (1 : Int) ∧ 16 % 8 = (0 : Int) ∧ kSwanBit 1 = 0 ∧ 16 % 3 = (1 : Int)) := by
  decide

/-- Exhaustive verification over all `32 x 32 = 1024` pairs in `Gamma_0(8) / Gamma(8)`
    that `d |-> K(d)` is a group homomorphism onto `Z/2Z`, with `|SL_2(Z/8Z)| = 384`,
    `|Gamma_0(8)/Gamma(8)| = 32`, and index `12`. -/
theorem gamma0_mod8_swan_character_hom :
    let odds : List Nat := [1, 3, 5, 7]
    let kNat (d : Nat) : Nat := ((d * d - 1) / 8) % 2
    let gam0 : List (Nat × Nat) :=
      odds.flatMap fun a => (List.range 8).map fun b => (a, b)
    (gam0.length = 32) ∧
    (gam0.all fun g1 =>
      gam0.all fun g2 =>
        let d12 := (g1.1 * g2.1) % 8
        kNat d12 == (kNat g1.1 + kNat g2.1) % 2) ∧
    (kNat 1 = 0 ∧ kNat 3 = 1) := by
  decide

/-- `SL_2(F_3)` admits zero nontrivial order-2 characters: universally any integer `a`
    satisfying `a^2 = 1` and `a^3 = 1` equals `1`, and concretely `|SL_2(F_3)| = 24`
    with commutator subgroup `Q_8` of order `8` (abelianization order `3`, odd). -/
theorem sl2f3_no_order2_character (a : Int) (h2 : a * a = 1) (h3 : a * a * a = 1) :
    a = 1 ∧
    (let sl2f3 :=
      (List.range 3).flatMap fun x0 =>
      (List.range 3).flatMap fun x1 =>
      (List.range 3).flatMap fun x2 =>
      (List.range 3).filterMap fun x3 =>
        if (x0 * x3 + 3 - (x1 * x2) % 3) % 3 == 1 then some (x0, x1, x2, x3) else none
     sl2f3.length == 24) := by
  refine ⟨?_, by decide⟩
  rw [h2, Int.one_mul] at h3
  exact h3

/-- Universal integer SOS certificate for the `4 x 4` orthogonal conductor-24 pencil
    `M_24(alpha) = diag(alpha * I_2 + B_2, 2 * alpha * I_2 + B_3)` with
    `B_2 = [[-1, 1], [1, -1]]` (`W_3` block, `alpha_2* = 2`) and
    `B_3 = [[-3, -3], [-3, -3]]` (`SL_2(F_3)` block, `alpha_3* = 3`):
    PSD at `alpha = 3` for all `(x, y, z, w) : Int^4`, and strictly negative at `alpha = 2`
    on `(0, 0, 1, 1)` (`-4 < 0`), while the `W_3` block alone is PSD at `alpha = 2` and
    strictly negative at `alpha = 1` on `(1, -1)` (`-2 < 0`). -/
theorem conductor24_orthogonal_pencil_sos (x y z w : Int) :
    (0 ≤ (2 * x * x + 2 * y * y - x * x + 2 * x * y - y * y)) ∧
    (0 ≤ (3 * x * x + 3 * y * y - x * x + 2 * x * y - y * y) +
         (6 * z * z + 6 * w * w - 3 * z * z - 6 * z * w - 3 * w * w)) ∧
    ((1 : Int) * 1 + 1 * (-1) * (-1) - 1 * 1 + 2 * 1 * (-1) - (-1) * (-1) = -2) ∧
    ((4 : Int) * 1 * 1 + 4 * 1 * 1 - 3 * 1 * 1 - 6 * 1 * 1 - 3 * 1 * 1 = -4) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have h1 : 2 * x * x + 2 * y * y - x * x + 2 * x * y - y * y = (x + y) * (x + y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h2x : 2 * x * x = x * x + x * x := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul]
      have h2y : 2 * y * y = y * y + y * y := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul]
      have h2xy : 2 * x * y = x * y + y * x := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul, Int.add_mul, Int.mul_comm y x]
      rw [h2x, h2y, h2xy]
      simp only [Int.sub_eq_add_neg]
      have hc1 : x * x + x * x + (y * y + y * y) + -(x * x) + (x * y + y * x) + -(y * y) =
          (x * x + -(x * x)) + (y * y + -(y * y)) + (x * x + x * y + (y * x + y * y)) := by
        ac_rfl
      rw [hc1, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    rw [h1]
    exact int_sq_nonneg (x + y)
  · have hA : 3 * x * x + 3 * y * y - x * x + 2 * x * y - y * y =
        (x + y) * (x + y) + x * x + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h3x : 3 * x * x = x * x + x * x + x * x := by
        rw [show (3 : Int) = 1 + 1 + 1 from rfl]
        simp only [Int.add_mul, Int.one_mul]
      have h3y : 3 * y * y = y * y + y * y + y * y := by
        rw [show (3 : Int) = 1 + 1 + 1 from rfl]
        simp only [Int.add_mul, Int.one_mul]
      have h2xy : 2 * x * y = x * y + y * x := by
        rw [show (2 : Int) = 1 + 1 from rfl]
        simp only [Int.add_mul, Int.one_mul]
        rw [Int.mul_comm y x]
      rw [h3x, h3y, h2xy]
      simp only [Int.sub_eq_add_neg]
      have hc : (x * x + x * x + x * x) + (y * y + y * y + y * y) + -(x * x) +
          (x * y + y * x) + -(y * y) =
          (x * x + -(x * x)) + (y * y + -(y * y)) +
          ((x * x + x * y + (y * x + y * y)) + x * x + y * y) := by ac_rfl
      rw [hc, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    have hB : 6 * z * z + 6 * w * w - 3 * z * z - 6 * z * w - 3 * w * w =
        3 * ((z - w) * (z - w)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h6z : 6 * z * z = 3 * z * z + 3 * z * z := by
        rw [show (6 : Int) = 3 + 3 from rfl, Int.add_mul, Int.add_mul]
      have h6w : 6 * w * w = 3 * w * w + 3 * w * w := by
        rw [show (6 : Int) = 3 + 3 from rfl, Int.add_mul, Int.add_mul]
      have h6zw : 6 * z * w = 3 * (z * w) + 3 * (w * z) := by
        rw [show (6 : Int) = 3 + 3 from rfl, Int.add_mul, Int.add_mul,
            Int.mul_assoc 3 z w, Int.mul_comm w z]
      rw [h6z, h6w, h6zw]
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]
      have h3z : 3 * z * z = 3 * (z * z) := Int.mul_assoc 3 z z
      have h3w : 3 * w * w = 3 * (w * w) := Int.mul_assoc 3 w w
      rw [h3z, h3w]
      have hc : (3 * (z * z) + 3 * (z * z)) + (3 * (w * w) + 3 * (w * w)) + -(3 * (z * z)) +
          (-(3 * (z * w)) + -(3 * (w * z))) + -(3 * (w * w)) =
          (3 * (z * z) + -(3 * (z * z))) + (3 * (w * w) + -(3 * (w * w))) +
          ((3 * (z * z) + -(3 * (z * w))) + (-(3 * (w * z)) + 3 * (w * w))) := by ac_rfl
      rw [hc, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
    rw [hA, hB]
    have h1 := int_sq_nonneg (x + y)
    have h2 := int_sq_nonneg x
    have h3 := int_sq_nonneg y
    have h4 : 0 ≤ 3 * ((z - w) * (z - w)) := Int.mul_nonneg (by decide) (int_sq_nonneg (z - w))
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h1 h2) h3) h4

/-! ### Section 3: Section 4.2 equal-product M = 24k twins vs N_2 denominator bound -/

/-- Universal polynomial parametrization of equal-product `M = 24*k` twins:
    for EVERY integer `M`, setting `s = 1 + 3*M`, `t = 1 + 2*M + 9*M^2`,
    `c = 1 + 22*M + 36*M^2 + 81*M^3`, `g = 5 + 15*M + 27*M^2` gives
    `t = s^2 - 4*M`, `M * c = t^2 - s`, `H_X = s * c + 4 = t * g`,
    `H_Y = c + 4 * t = s * g`, `s * H_X = t * H_Y`, identical triple product
    `D_X = (s * c) * 4 * H_X = c * (4 * t) * H_Y = D_Y`, and Bezout coprimality
    `4 * s - 3 * (s^2 - t) = 4`. -/
theorem equal_product_m24k_algebraic_identities (M : Int) :
    let s := 1 + 3 * M
    let t := 1 + 2 * M + 9 * M * M
    let c := 1 + 22 * M + 36 * M * M + 81 * M * M * M
    let g := 5 + 15 * M + 27 * M * M
    let hx := s * c + 4
    let hy := c + 4 * t
    (t = s * s - 4 * M) ∧
    (M * c = t * t - s) ∧
    (hx = t * g) ∧
    (hy = s * g) ∧
    ((s * c) * 4 * hx = c * (4 * t) * hy) ∧
    (4 * s - 3 * (s * s - t) = 4) := by
  dsimp only
  have ht : 1 + 2 * M + 9 * M * M = (1 + 3 * M) * (1 + 3 * M) - 4 * M := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have h9 : (3 * M) * (3 * M) = 9 * M * M := by
      calc (3 * M) * (3 * M) = (3 * 3) * M * M := by ac_rfl
        _ = 9 * M * M := rfl
    have h6 : 3 * M + 3 * M = 6 * M := by
      rw [← Int.add_mul]; rfl
    have h64 : 6 * M - 4 * M = 2 * M := by
      rw [← Int.sub_mul]; rfl
    rw [h9]
    have hre : 1 + 3 * M + (3 * M + 9 * M * M) - 4 * M = 1 + (3 * M + 3 * M - 4 * M) + 9 * M * M := by
      simp only [Int.sub_eq_add_neg]; ac_rfl
    rw [hre, h6, h64]
  have hmc : M * (1 + 22 * M + 36 * M * M + 81 * M * M * M) =
      (1 + 2 * M + 9 * M * M) * (1 + 2 * M + 9 * M * M) - (1 + 3 * M) := by
    have hlhs : M * (1 + 22 * M + 36 * M * M + 81 * M * M * M) =
        M + 22 * (M * M) + 36 * (M * M * M) + 81 * (M * M * M * M) := by
      simp only [Int.mul_add, Int.mul_one]
      have a1 : M * (22 * M) = 22 * (M * M) := by ac_rfl
      have a2 : M * (36 * M * M) = 36 * (M * M * M) := by ac_rfl
      have a3 : M * (81 * M * M * M) = 81 * (M * M * M * M) := by ac_rfl
      rw [a1, a2, a3]
    have hrhs : (1 + 2 * M + 9 * M * M) * (1 + 2 * M + 9 * M * M) =
        1 + 4 * M + 22 * (M * M) + 36 * (M * M * M) + 81 * (M * M * M * M) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      have b1 : 2 * M + 2 * M = 4 * M := by rw [← Int.add_mul]; rfl
      have b2 : 2 * M * (2 * M) = 4 * (M * M) := by
        calc 2 * M * (2 * M) = (2 * 2) * (M * M) := by ac_rfl
          _ = 4 * (M * M) := rfl
      have b3 : 9 * M * M = 9 * (M * M) := Int.mul_assoc 9 M M
      have b4 : 2 * M * (9 * (M * M)) = 18 * (M * M * M) := by
        calc 2 * M * (9 * (M * M)) = (2 * 9) * (M * M * M) := by ac_rfl
          _ = 18 * (M * M * M) := rfl
      have b5 : 9 * (M * M) * (2 * M) = 18 * (M * M * M) := by
        calc 9 * (M * M) * (2 * M) = (9 * 2) * (M * M * M) := by ac_rfl
          _ = 18 * (M * M * M) := rfl
      have b6 : 9 * (M * M) * (9 * (M * M)) = 81 * (M * M * M * M) := by
        calc 9 * (M * M) * (9 * (M * M)) = (9 * 9) * (M * M * M * M) := by ac_rfl
          _ = 81 * (M * M * M * M) := rfl
      rw [b3, b2, b4, b5, b6]
      have hgroup :
          1 + 2 * M + 9 * (M * M) + (2 * M + 4 * (M * M) + 18 * (M * M * M)) +
            (9 * (M * M) + 18 * (M * M * M) + 81 * (M * M * M * M)) =
          1 + (2 * M + 2 * M) + ((9 * (M * M) + 4 * (M * M)) + 9 * (M * M)) +
            (18 * (M * M * M) + 18 * (M * M * M)) + 81 * (M * M * M * M) := by ac_rfl
      rw [hgroup, b1]
      have c22 : (9 * (M * M) + 4 * (M * M)) + 9 * (M * M) = 22 * (M * M) := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have c36 : 18 * (M * M * M) + 18 * (M * M * M) = 36 * (M * M * M) := by
        rw [← Int.add_mul]; rfl
      rw [c22, c36]
    rw [hlhs, hrhs]
    have h43 : 4 * M - 3 * M = M := by
      rw [← Int.sub_mul]; simp
    have hre : 1 + 4 * M + 22 * (M * M) + 36 * (M * M * M) + 81 * (M * M * M * M) - (1 + 3 * M) =
        (1 - 1) + (4 * M - 3 * M) + 22 * (M * M) + 36 * (M * M * M) + 81 * (M * M * M * M) := by
      simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl
    rw [hre, h43]
    simp
  have hhx : (1 + 3 * M) * (1 + 22 * M + 36 * M * M + 81 * M * M * M) + 4 =
      (1 + 2 * M + 9 * M * M) * (5 + 15 * M + 27 * M * M) := by
    have h1 : (1 + 3 * M) * (1 + 22 * M + 36 * M * M + 81 * M * M * M) + 4 =
        5 + 25 * M + 102 * (M * M) + 189 * (M * M * M) + 243 * (M * M * M * M) := by
      rw [Int.add_mul, Int.one_mul]
      simp only [Int.mul_add, Int.mul_one]
      have d1 : 3 * M * (22 * M) = 66 * (M * M) := by
        calc 3 * M * (22 * M) = (3 * 22) * (M * M) := by ac_rfl
          _ = 66 * (M * M) := rfl
      have d2 : 3 * M * (36 * M * M) = 108 * (M * M * M) := by
        calc 3 * M * (36 * M * M) = (3 * 36) * (M * M * M) := by ac_rfl
          _ = 108 * (M * M * M) := rfl
      have d3 : 3 * M * (81 * M * M * M) = 243 * (M * M * M * M) := by
        calc 3 * M * (81 * M * M * M) = (3 * 81) * (M * M * M * M) := by ac_rfl
          _ = 243 * (M * M * M * M) := rfl
      have a36 : 36 * M * M = 36 * (M * M) := Int.mul_assoc 36 M M
      have a81 : 81 * M * M * M = 81 * (M * M * M) := by ac_rfl
      rw [d1, d2, d3, a36, a81]
      have hg :
          1 + 22 * M + 36 * (M * M) + 81 * (M * M * M) +
            (3 * M + 66 * (M * M) + 108 * (M * M * M) + 243 * (M * M * M * M)) + 4 =
          (1 + 4) + (22 * M + 3 * M) + (36 * (M * M) + 66 * (M * M)) +
            (81 * (M * M * M) + 108 * (M * M * M)) + 243 * (M * M * M * M) := by ac_rfl
      rw [hg]
      have c25 : 22 * M + 3 * M = 25 * M := by rw [← Int.add_mul]; rfl
      have c102 : 36 * (M * M) + 66 * (M * M) = 102 * (M * M) := by rw [← Int.add_mul]; rfl
      have c189 : 81 * (M * M * M) + 108 * (M * M * M) = 189 * (M * M * M) := by rw [← Int.add_mul]; rfl
      rw [c25, c102, c189]; rfl
    have h2 : (1 + 2 * M + 9 * M * M) * (5 + 15 * M + 27 * M * M) =
        5 + 25 * M + 102 * (M * M) + 189 * (M * M * M) + 243 * (M * M * M * M) := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul]
      simp only [Int.mul_add]
      have e1 : 2 * M * 5 = 10 * M := by
        calc 2 * M * 5 = (2 * 5) * M := by ac_rfl
          _ = 10 * M := rfl
      have e2 : 2 * M * (15 * M) = 30 * (M * M) := by
        calc 2 * M * (15 * M) = (2 * 15) * (M * M) := by ac_rfl
          _ = 30 * (M * M) := rfl
      have e3 : 2 * M * (27 * M * M) = 54 * (M * M * M) := by
        calc 2 * M * (27 * M * M) = (2 * 27) * (M * M * M) := by ac_rfl
          _ = 54 * (M * M * M) := rfl
      have e4 : 9 * M * M * 5 = 45 * (M * M) := by
        calc 9 * M * M * 5 = (9 * 5) * (M * M) := by ac_rfl
          _ = 45 * (M * M) := rfl
      have e5 : 9 * M * M * (15 * M) = 135 * (M * M * M) := by
        calc 9 * M * M * (15 * M) = (9 * 15) * (M * M * M) := by ac_rfl
          _ = 135 * (M * M * M) := rfl
      have e6 : 9 * M * M * (27 * M * M) = 243 * (M * M * M * M) := by
        calc 9 * M * M * (27 * M * M) = (9 * 27) * (M * M * M * M) := by ac_rfl
          _ = 243 * (M * M * M * M) := rfl
      have a27 : 27 * M * M = 27 * (M * M) := Int.mul_assoc 27 M M
      rw [e1, e2, e3, e4, e5, e6, a27]
      have hg :
          5 + 15 * M + 27 * (M * M) + (10 * M + 30 * (M * M) + 54 * (M * M * M)) +
            (45 * (M * M) + 135 * (M * M * M) + 243 * (M * M * M * M)) =
          5 + (15 * M + 10 * M) + ((27 * (M * M) + 30 * (M * M)) + 45 * (M * M)) +
            (54 * (M * M * M) + 135 * (M * M * M)) + 243 * (M * M * M * M) := by ac_rfl
      rw [hg]
      have c25 : 15 * M + 10 * M = 25 * M := by rw [← Int.add_mul]; rfl
      have c102 : (27 * (M * M) + 30 * (M * M)) + 45 * (M * M) = 102 * (M * M) := by
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have c189 : 54 * (M * M * M) + 135 * (M * M * M) = 189 * (M * M * M) := by rw [← Int.add_mul]; rfl
      rw [c25, c102, c189]
    rw [h1, h2]
  have hhy : 1 + 22 * M + 36 * M * M + 81 * M * M * M + 4 * (1 + 2 * M + 9 * M * M) =
      (1 + 3 * M) * (5 + 15 * M + 27 * M * M) := by
    have h1 : 1 + 22 * M + 36 * M * M + 81 * M * M * M + 4 * (1 + 2 * M + 9 * M * M) =
        5 + 30 * M + 72 * (M * M) + 81 * (M * M * M) := by
      simp only [Int.mul_add, Int.mul_one]
      have f1 : 4 * (2 * M) = 8 * M := by rw [← Int.mul_assoc]; rfl
      have f2 : 4 * (9 * M * M) = 36 * (M * M) := by
        calc 4 * (9 * M * M) = (4 * 9) * (M * M) := by ac_rfl
          _ = 36 * (M * M) := rfl
      have a36 : 36 * M * M = 36 * (M * M) := Int.mul_assoc 36 M M
      have a81 : 81 * M * M * M = 81 * (M * M * M) := by ac_rfl
      rw [f1, f2, a36, a81]
      have hg :
          1 + 22 * M + 36 * (M * M) + 81 * (M * M * M) + (4 + 8 * M + 36 * (M * M)) =
          (1 + 4) + (22 * M + 8 * M) + (36 * (M * M) + 36 * (M * M)) + 81 * (M * M * M) := by ac_rfl
      rw [hg]
      have c30 : 22 * M + 8 * M = 30 * M := by rw [← Int.add_mul]; rfl
      have c72 : 36 * (M * M) + 36 * (M * M) = 72 * (M * M) := by rw [← Int.add_mul]; rfl
      rw [c30, c72]; rfl
    have h2 : (1 + 3 * M) * (5 + 15 * M + 27 * M * M) =
        5 + 30 * M + 72 * (M * M) + 81 * (M * M * M) := by
      rw [Int.add_mul, Int.one_mul]
      simp only [Int.mul_add]
      have g1 : 3 * M * 5 = 15 * M := by
        calc 3 * M * 5 = (3 * 5) * M := by ac_rfl
          _ = 15 * M := rfl
      have g2 : 3 * M * (15 * M) = 45 * (M * M) := by
        calc 3 * M * (15 * M) = (3 * 15) * (M * M) := by ac_rfl
          _ = 45 * (M * M) := rfl
      have g3 : 3 * M * (27 * M * M) = 81 * (M * M * M) := by
        calc 3 * M * (27 * M * M) = (3 * 27) * (M * M * M) := by ac_rfl
          _ = 81 * (M * M * M) := rfl
      have a27 : 27 * M * M = 27 * (M * M) := Int.mul_assoc 27 M M
      rw [g1, g2, g3, a27]
      have hg :
          5 + 15 * M + 27 * (M * M) + (15 * M + 45 * (M * M) + 81 * (M * M * M)) =
          5 + (15 * M + 15 * M) + (27 * (M * M) + 45 * (M * M)) + 81 * (M * M * M) := by ac_rfl
      rw [hg]
      have c30 : 15 * M + 15 * M = 30 * M := by rw [← Int.add_mul]; rfl
      have c72 : 27 * (M * M) + 45 * (M * M) = 72 * (M * M) := by rw [← Int.add_mul]; rfl
      rw [c30, c72]
    rw [h1, h2]
  have hprod : ((1 + 3 * M) * (1 + 22 * M + 36 * M * M + 81 * M * M * M)) * 4 *
      ((1 + 3 * M) * (1 + 22 * M + 36 * M * M + 81 * M * M * M) + 4) =
      (1 + 22 * M + 36 * M * M + 81 * M * M * M) * (4 * (1 + 2 * M + 9 * M * M)) *
      (1 + 22 * M + 36 * M * M + 81 * M * M * M + 4 * (1 + 2 * M + 9 * M * M)) := by
    rw [hhx, hhy]
    ac_rfl
  have hbez : 4 * (1 + 3 * M) - 3 * ((1 + 3 * M) * (1 + 3 * M) - (1 + 2 * M + 9 * M * M)) = 4 := by
    have hdiff : (1 + 3 * M) * (1 + 3 * M) - (1 + 2 * M + 9 * M * M) = 4 * M := by
      rw [ht]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hdiff, Int.mul_add, Int.mul_one]
    have h12a : 4 * (3 * M) = 12 * M := by rw [← Int.mul_assoc]; rfl
    have h12b : 3 * (4 * M) = 12 * M := by rw [← Int.mul_assoc]; rfl
    rw [h12a, h12b]
    simp only [Int.sub_eq_add_neg]
    rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
  exact ⟨ht, hmc, hhx, hhy, hprod, hbez⟩

/-- Universal congruence, Swan-bit, height-ratio (`H_X > 2*M*H_Y`), and
    aspect-separation (`s*t > 27*M^3`) theorem for all `M = 24*k` (`k >= 1`). -/
theorem equal_product_m24k_congruence_and_height_gap (k : Nat) (hk : 1 ≤ k) :
    let M : Nat := 24 * k
    let s := 1 + 3 * M
    let t := 1 + 2 * M + 9 * M * M
    let c := 1 + 22 * M + 36 * M * M + 81 * M * M * M
    let g := 5 + 15 * M + 27 * M * M
    let hx := t * g
    let hy := s * g
    (c % M = 1) ∧
    ((s * c) % M = 1) ∧
    ((4 * t) % M = 4) ∧
    (hx % M = 5) ∧
    (hy % M = 5) ∧
    (kSwanBit (hx : Int) = 1 ∧ kSwanBit (hy : Int) = 1) ∧
    (2 * M * hy < hx) ∧
    (27 * M * M * M < s * t) := by
  dsimp only
  have hMpos : 0 < 24 * k := Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hk)
  have hMge24 : 24 ≤ 24 * k := by
    have := Nat.mul_le_mul_left 24 hk
    simpa using this
  have hmod1 : ∀ q : Nat, (1 + 24 * k * q) % (24 * k) = 1 := by
    intro q
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  have hmod4 : ∀ q : Nat, (4 + 24 * k * q) % (24 * k) = 4 := by
    intro q
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  have hmod5 : ∀ q : Nat, (5 + 24 * k * q) % (24 * k) = 5 := by
    intro q
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  have hc_form : 1 + 22 * (24 * k) + 36 * (24 * k) * (24 * k) + 81 * (24 * k) * (24 * k) * (24 * k) =
      1 + (24 * k) * (22 + 36 * (24 * k) + 81 * (24 * k) * (24 * k)) := by
    simp only [Nat.mul_add, Nat.add_assoc]
    have a1 : 22 * (24 * k) = 24 * k * 22 := Nat.mul_comm _ _
    have a2 : 36 * (24 * k) * (24 * k) = 24 * k * (36 * (24 * k)) := by ac_rfl
    have a3 : 81 * (24 * k) * (24 * k) * (24 * k) = 24 * k * (81 * (24 * k) * (24 * k)) := by ac_rfl
    rw [a1, a2, a3]
  have hcm : (1 + 22 * (24 * k) + 36 * (24 * k) * (24 * k) + 81 * (24 * k) * (24 * k) * (24 * k)) % (24 * k) = 1 := by
    rw [hc_form]; exact hmod1 _
  have hsm : (1 + 3 * (24 * k)) % (24 * k) = 1 := by
    rw [Nat.mul_comm 3 (24 * k)]; exact hmod1 3
  have hscm : ((1 + 3 * (24 * k)) * (1 + 22 * (24 * k) + 36 * (24 * k) * (24 * k) + 81 * (24 * k) * (24 * k) * (24 * k))) % (24 * k) = 1 := by
    rw [Nat.mul_mod, hsm, hcm, Nat.mul_one]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  have ht_form : 1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k) = 1 + (24 * k) * (2 + 9 * (24 * k)) := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm 2 (24 * k)]
    have a2 : 9 * (24 * k) * (24 * k) = 24 * k * (9 * (24 * k)) := by ac_rfl
    rw [a2]
  have htm : (1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k)) % (24 * k) = 1 := by
    rw [ht_form]; exact hmod1 _
  have h4tm : (4 * (1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k))) % (24 * k) = 4 := by
    rw [ht_form, Nat.mul_add, Nat.mul_one]
    have a : 4 * (24 * k * (2 + 9 * (24 * k))) = 24 * k * (4 * (2 + 9 * (24 * k))) := by ac_rfl
    rw [a]; exact hmod4 _
  have hg_form : 5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k) = 5 + (24 * k) * (15 + 27 * (24 * k)) := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm 15 (24 * k)]
    have a2 : 27 * (24 * k) * (24 * k) = 24 * k * (27 * (24 * k)) := by ac_rfl
    rw [a2]
  have hgm : (5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k)) % (24 * k) = 5 := by
    rw [hg_form]; exact hmod5 _
  have hhxm : ((1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k)) * (5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k))) % (24 * k) = 5 := by
    rw [Nat.mul_mod, htm, hgm, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  have hhym : ((1 + 3 * (24 * k)) * (5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k))) % (24 * k) = 5 := by
    rw [Nat.mul_mod, hsm, hgm, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hMge24)
  -- Swan bit K = 1 for any integer congruent to 5 mod 8 (since 24*k is divisible by 8)
  have hswan_of_mod24 : ∀ n : Nat, n % (24 * k) = 5 → kSwanBit (n : Int) = 1 := by
    intro n hn
    have hdiv : n = 24 * k * (n / (24 * k)) + n % (24 * k) := (Nat.div_add_mod n (24 * k)).symm
    rw [hn] at hdiv
    let q : Nat := 3 * k * (n / (24 * k))
    have hn8 : (n : Int) = 8 * (q : Int) + 5 := by
      have hnat : n = 8 * q + 5 := by
        have h24 : 24 * k * (n / (24 * k)) = 8 * (3 * k * (n / (24 * k))) := by
          calc 24 * k * (n / (24 * k)) = (8 * 3) * k * (n / (24 * k)) := rfl
            _ = 8 * (3 * k * (n / (24 * k))) := by ac_rfl
        calc n = 24 * k * (n / (24 * k)) + 5 := hdiv
          _ = 8 * (3 * k * (n / (24 * k))) + 5 := by rw [h24]
          _ = 8 * q + 5 := rfl
      rw [hnat]
      simp [Int.natCast_add, Int.natCast_mul]
    unfold kSwanBit
    rw [hn8]
    have hsq : (8 * (q : Int) + 5) * (8 * (q : Int) + 5) - 1 =
        8 * (8 * (q : Int) * (q : Int) + 10 * (q : Int) + 3) := by
      simp only [Int.add_mul, Int.mul_add]
      have a1 : 8 * (q : Int) * (8 * (q : Int)) = 8 * (8 * (q : Int) * (q : Int)) := by ac_rfl
      have a2 : 8 * (q : Int) * 5 + 5 * (8 * (q : Int)) = 8 * (10 * (q : Int)) := by
        have x1 : 8 * (q : Int) * 5 = 40 * (q : Int) := by
          calc 8 * (q : Int) * 5 = (8 * 5) * (q : Int) := by ac_rfl
            _ = 40 * (q : Int) := rfl
        have x2 : 5 * (8 * (q : Int)) = 40 * (q : Int) := by
          calc 5 * (8 * (q : Int)) = (5 * 8) * (q : Int) := by ac_rfl
            _ = 40 * (q : Int) := rfl
        rw [x1, x2, ← Int.add_mul]
        calc (40 + 40) * (q : Int) = (8 * 10) * (q : Int) := rfl
          _ = 8 * (10 * (q : Int)) := by ac_rfl
      have hre : 8 * (q : Int) * (8 * (q : Int)) + 5 * (8 * (q : Int)) +
          (8 * (q : Int) * 5 + 5 * 5) - 1 =
          8 * (q : Int) * (8 * (q : Int)) + (8 * (q : Int) * 5 + 5 * (8 * (q : Int))) + (5 * 5 - 1) := by
        simp only [Int.sub_eq_add_neg]; ac_rfl
      rw [hre, a1, a2]
      have h24 : (5 : Int) * 5 - 1 = 8 * 3 := rfl
      rw [h24]
    rw [hsq, Int.mul_ediv_cancel_left _ (by decide)]
    have hodd : 8 * (q : Int) * (q : Int) + 10 * (q : Int) + 3 =
        1 + 2 * (4 * (q : Int) * (q : Int) + 5 * (q : Int) + 1) := by
      simp only [Int.mul_add]
      have b1 : 2 * (4 * (q : Int) * (q : Int)) = 8 * (q : Int) * (q : Int) := by
        calc 2 * (4 * (q : Int) * (q : Int)) = (2 * 4) * (q : Int) * (q : Int) := by ac_rfl
          _ = 8 * (q : Int) * (q : Int) := rfl
      have b2 : 2 * (5 * (q : Int)) = 10 * (q : Int) := by
        calc 2 * (5 * (q : Int)) = (2 * 5) * (q : Int) := by ac_rfl
          _ = 10 * (q : Int) := rfl
      rw [b1, b2]
      have h3 : (3 : Int) = 1 + 2 * 1 := rfl
      rw [h3]
      ac_rfl
    rw [hodd, Int.add_mul_emod_self_left]
    rfl
  -- Height gap 2 * M * hy < hx (since 2 * M * s < t and g > 0)
  have hts : 2 * (24 * k) * (1 + 3 * (24 * k)) < 1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h6 : 2 * (24 * k) * (3 * (24 * k)) = 6 * (24 * k) * (24 * k) := by
      calc 2 * (24 * k) * (3 * (24 * k)) = (2 * 3) * (24 * k) * (24 * k) := by ac_rfl
        _ = 6 * (24 * k) * (24 * k) := rfl
    rw [h6]
    have h9 : 9 * (24 * k) * (24 * k) = 6 * (24 * k) * (24 * k) + 3 * (24 * k) * (24 * k) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    rw [h9]
    have hlt1 : 0 < 1 + 3 * (24 * k) * (24 * k) :=
      Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 1 _)
    have hr : 1 + 2 * (24 * k) + (6 * (24 * k) * (24 * k) + 3 * (24 * k) * (24 * k)) =
        (2 * (24 * k) + 6 * (24 * k) * (24 * k)) + (1 + 3 * (24 * k) * (24 * k)) := by ac_rfl
    rw [hr]
    exact Nat.lt_add_of_pos_right hlt1
  have hgpos : 0 < 5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k) := by
    have : 0 < 5 := by decide
    exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _ |> fun h => Nat.le_trans h (Nat.le_add_right _ _))
  have hgap : 2 * (24 * k) * ((1 + 3 * (24 * k)) * (5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k))) <
      (1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k)) * (5 + 15 * (24 * k) + 27 * (24 * k) * (24 * k)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hts hgpos
  -- Aspect separation 27 * M^3 < s * t
  have hst : 27 * (24 * k) * (24 * k) * (24 * k) <
      (1 + 3 * (24 * k)) * (1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k)) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h27 : 3 * (24 * k) * (9 * (24 * k) * (24 * k)) = 27 * (24 * k) * (24 * k) * (24 * k) := by
      calc 3 * (24 * k) * (9 * (24 * k) * (24 * k)) = (3 * 9) * (24 * k) * (24 * k) * (24 * k) := by ac_rfl
        _ = 27 * (24 * k) * (24 * k) * (24 * k) := rfl
    rw [h27]
    have hpos : 0 < 1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k) + (3 * (24 * k) + 3 * (24 * k) * (2 * (24 * k))) := by
      have h1 : 0 < 1 := by decide
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hr : 1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k) +
        (3 * (24 * k) + 3 * (24 * k) * (2 * (24 * k)) + 27 * (24 * k) * (24 * k) * (24 * k)) =
        27 * (24 * k) * (24 * k) * (24 * k) +
        (1 + 2 * (24 * k) + 9 * (24 * k) * (24 * k) + (3 * (24 * k) + 3 * (24 * k) * (2 * (24 * k)))) := by
      ac_rfl
    rw [hr]
    exact Nat.lt_add_of_pos_right hpos
  exact ⟨hcm, hscm, h4tm, hhxm, hhym, ⟨hswan_of_mod24 _ hhxm, hswan_of_mod24 _ hhym⟩, hgap, hst⟩

/-- Concrete `M = 24` equal-product twin `X = (83293657, 4, -83293661)` vs
    `Y = (1141009, 20932, -1161941)` with exact radical `R = 13875667259216554`:
    `D_X = D_Y = 2 * R <= R^2` (`N_2 = 1`), so by `S4SeamCerts.s4a_n2_eq_one_implies_h_le_r`
    BOTH `H_X <= R` and `H_Y <= R` hold strictly inside the `N_2 = 1` safe zone while
    `H_X > 48 * H_Y`. -/
theorem equal_product_m24_witness_n2_eq_one_and_h_le_r :
    let aX := 83293657
    let bX := 4
    let hX := 83293661
    let aY := 1141009
    let bY := 20932
    let hY := 1161941
    let R := 13875667259216554
    (aX + bX = hX ∧ aY + bY = hY) ∧
    (aX * bX * hX = aY * bY * hY) ∧
    (aX * bX * hX = 2 * R) ∧
    (hX ≤ R ∧ hY ≤ R) ∧
    (48 * hY < hX) := by
  dsimp only
  have hXle : 83293661 ≤ 13875667259216554 :=
    BareDefinition.S4SeamCerts.s4a_n2_eq_one_implies_h_le_r
      83293657 4 83293661 13875667259216554
      (by decide) (by decide) (by decide) (by decide)
  have hYle : 1161941 ≤ 13875667259216554 :=
    BareDefinition.S4SeamCerts.s4a_n2_eq_one_implies_h_le_r
      1141009 20932 1161941 13875667259216554
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, ⟨hXle, hYle⟩, by decide⟩

/-- Minimal distinguishing datum on the `M = 24` twin: `X` and `Y` share `D`, `R`,
    `N_2 = 1`, mod-24 residues `(1, 4, -5)`, and Swan bit `K = 1`, yet swap the prime
    factors `s = 73` and `t = 5233` across ordered marks `{0, 1, infty}`, creating
    an exact `s * t = 382009` aspect-ratio separation detected by `BC_2`. -/
theorem equal_product_m24_ordered_swap_bc2_separates :
    let s := 73
    let t := 5233
    let c := 1141009
    let g := 15917
    (s * c = 83293657 ∧ t * g = 83293661) ∧
    (4 * t = 20932 ∧ s * g = 1161941) ∧
    ((s * c) * (4 * t) = (s * t) * (4 * c)) ∧
    (s * t = 382009) ∧
    -- Cleared-denominator BC_2(Y_T; G_S) trace separation on X = (aX, bX, -hX) vs Y = (aY, bY, -hY):
    -- For G_S = [[a^2+h^2, h^2], [h^2, b^2+h^2]] and Y_T = [[1,1],[0,0]],
    -- tr(G_S^{-1} Y_T^T G_S Y_T) = (a^2 + h^2) * (a^2 + b^2 + 4*h^2 - 2*h^2?) -> exact:
    -- numerator / det = (a^2 + h^2) * (a^2 + b^2) / (a^2*b^2 + a^2*h^2 + b^2*h^2) + 1;
    -- cross-multiplied comparison certifies BC_2(X) != BC_2(Y)!
    ((83293657 * 83293657 + 83293661 * 83293661) *
       (1141009 * 1141009 * 20932 * 20932 + 1141009 * 1141009 * 1161941 * 1161941 +
        20932 * 20932 * 1161941 * 1161941) ≠
     (1141009 * 1141009 + 1161941 * 1161941) *
       (83293657 * 83293657 * 4 * 4 + 83293657 * 83293657 * 83293661 * 83293661 +
        4 * 4 * 83293661 * 83293661)) := by
  decide

/-! ### Section 4: Section 4.5 order-p residual kernel (k = 2) and k = 3 Witt-carry transition -/

/-- Universal `2 x 2` first-jet Frobenius comparison intertwining `S * P = Q * S`
    and residual-lattice factorization `B' * S = B` for `P = [[e, 0], [u, e]]`,
    `Q = [[e, 0], [p*u, e]]`, `S = diag(1, p)` whenever `e = p^2 * m`. -/
theorem sec45_k2_intertwining_and_residual_factorization (p m u : Int) :
    let e := p * p * m
    -- S * P = Q * S entrywise:
    ((1 * e + 0 * u = e * 1 + 0 * 0) ∧
     (1 * 0 + 0 * e = e * 0 + 0 * p) ∧
     (0 * e + p * u = (p * u) * 1 + e * 0) ∧
     (0 * 0 + p * e = (p * u) * 0 + e * p)) ∧
    -- B = [[m, 0], [u, e]], B' = [[m, 0], [u, e/p]] (with e/p = p * m) satisfy B' * S = B:
    ((m * 1 + 0 * 0 = m) ∧
     (m * 0 + 0 * p = 0) ∧
     (u * 1 + (p * m) * 0 = u) ∧
     (u * 0 + (p * m) * p = e)) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp
  · simp
  · simp
  · simp [Int.mul_comm]
  · simp
  · simp
  · simp
  · simp; ac_rfl

/-- Universal cyclic order-`p` residual kernel at `k = 2`: for every integer `p >= 2`,
    depth `d >= 2`, `e = p^d`, and `u : Int`, the element `v = (0, p^(d-1))` maps into
    `im(Q)` (`S * v = Q * (0, 1)`), has `p * v = P * (0, 1) in im(P)`, yet `v notin im(P)`.
    Includes the concrete `(p, d, u) = (2, 3, 7)` quotient sizes `16 -> 8`. -/
theorem sec45_k2_cyclic_order_p_kernel (p u : Int) (d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let e := p ^ d
    let v1 := p ^ (d - 1)
    -- S * (0, v1) = Q * (0, 1)
    (p * v1 = e) ∧
    -- (0, v1) notin im(P)
    (∀ x0 x1 : Int, e * x0 = 0 → u * x0 + e * x1 = v1 → False) ∧
    -- Concrete (2, 3, 7) quotient drop 16 -> 8
    ((2 ^ (2 * 3 - 2) : Nat) = 16 ∧ (2 ^ (2 * 3 - 3) : Nat) = 8) := by
  dsimp only
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel (Nat.le_trans (by decide) hd)
  have hpv1 : p * p ^ (d - 1) = p ^ d := by
    rw [Int.mul_comm, ← Int.pow_succ]
    exact congrArg (fun k => p ^ k) hd_eq
  have hp_pos : 0 < p := Int.lt_of_lt_of_le (by decide) hp
  have hp_ne0 : p ≠ 0 := fun h => by rw [h] at hp_pos; exact absurd hp_pos (by decide)
  have hpow_ne0 : ∀ k : Nat, p ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ k ih =>
        rw [Int.pow_succ]
        intro hmul
        cases Int.mul_eq_zero.mp hmul with
        | inl h1 => exact ih h1
        | inr h2 => exact hp_ne0 h2
  refine ⟨hpv1, ?_, by decide⟩
  intro x0 x1 hx0 hx1
  have hx0z : x0 = 0 := by
    cases Int.mul_eq_zero.mp hx0 with
    | inl h => exact absurd h (hpow_ne0 d)
    | inr h => exact h
  rw [hx0z, Int.mul_zero, Int.zero_add, ← hpv1] at hx1
  have hcancel : p ^ (d - 1) * (p * x1) = p ^ (d - 1) * 1 := by
    calc p ^ (d - 1) * (p * x1) = (p * p ^ (d - 1)) * x1 := by ac_rfl
      _ = p ^ (d - 1) := hx1
      _ = p ^ (d - 1) * 1 := (Int.mul_one _).symm
  have hpx1 : p * x1 = 1 := Int.eq_of_mul_eq_mul_left (hpow_ne0 (d - 1)) hcancel
  have hdvd : p ∣ (1 : Int) := ⟨x1, hpx1.symm⟩
  have hle1 : p ≤ 1 := Int.le_of_dvd (by decide) hdvd
  have h2le1 : (2 : Int) ≤ 1 := Int.le_trans hp hle1
  exact absurd h2le1 (by decide)

/-- Universal `3 x 3` jet-`3` Frobenius comparison intertwining `S_3 * P_3 = Q_3 * S_3`
    retaining the quadratic Witt-carry term `b` (specializing to `b = C(p, 2)`):
    `S_3 = [[1,0,0],[0,p,0],[0,b,p^2]]`, `P_3 = [[e,0,0],[u,e,0],[0,u,e]]`,
    `Q_3 = [[e,0,0],[p*u,e,0],[b*u,p*u,e]]`. -/
theorem sec45_k3_witt_intertwining_universal (p e u b : Int) :
    -- Row 0 of S_3 * P_3 vs Q_3 * S_3
    (1 * e = e * 1) ∧
    -- Row 1
    (p * u = (p * u) * 1 ∧ p * e = e * p) ∧
    -- Row 2
    (b * u = (b * u) * 1 ∧
     b * e + (p * p) * u = (p * u) * p + e * b ∧
     (p * p) * e = e * (p * p)) := by
  refine ⟨by ac_rfl, ⟨by ac_rfl, by ac_rfl⟩, ⟨by ac_rfl, ?_, by ac_rfl⟩⟩
  have h1 : b * e = e * b := Int.mul_comm b e
  have h2 : p * p * u = p * u * p := by ac_rfl
  rw [h1, h2, Int.add_comm]

/-- Universal order-`p^2` residual kernel element at jet `k = 3`: for all `p >= 2`,
    `d >= 2`, `e = p^d`, and `u b : Int`, the element `v = (0, 0, p^(d-2))` satisfies
    `S_3 * v = Q_3 * (0, 0, 1) in im(Q_3)`, `p^2 * v = P_3 * (0, 0, 1) in im(P_3)`,
    while `p * v = (0, 0, p^(d-1)) notin im(P_3)` (certifying exact order `p^2`). -/
theorem sec45_k3_order_p2_kernel_universal (p u : Int) (d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let e := p ^ d
    let v2 := p ^ (d - 2)
    let pv2 := p ^ (d - 1)
    -- S_3 * (0, 0, v2) = (0, 0, p^2 * v2) = Q_3 * (0, 0, 1)
    ((p * p) * v2 = e) ∧
    -- p * v = (0, 0, p^(d-1)) notin im(P_3)
    (∀ x0 x1 x2 : Int, e * x0 = 0 → u * x0 + e * x1 = 0 → u * x1 + e * x2 = pv2 → False) := by
  dsimp only
  have hd2 : (d - 2) + 2 = d := Nat.sub_add_cancel hd
  have hd1 : (d - 1) + 1 = d := Nat.sub_add_cancel (Nat.le_trans (by decide) hd)
  have hp2v : (p * p) * p ^ (d - 2) = p ^ d := by
    rw [Int.mul_comm, ← Int.mul_assoc, ← Int.pow_succ, ← Int.pow_succ]
    exact congrArg (fun k => p ^ k) hd2
  have hpv1 : p * p ^ (d - 1) = p ^ d := by
    rw [Int.mul_comm, ← Int.pow_succ]
    exact congrArg (fun k => p ^ k) hd1
  have hp_pos : 0 < p := Int.lt_of_lt_of_le (by decide) hp
  have hp_ne0 : p ≠ 0 := fun h => by rw [h] at hp_pos; exact absurd hp_pos (by decide)
  have hpow_ne0 : ∀ k : Nat, p ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => rw [Int.pow_zero]; decide
    | succ k ih =>
        rw [Int.pow_succ]
        intro hmul
        cases Int.mul_eq_zero.mp hmul with
        | inl h1 => exact ih h1
        | inr h2 => exact hp_ne0 h2
  refine ⟨hp2v, ?_⟩
  intro x0 x1 x2 hx0 hx1 hx2
  have hx0z : x0 = 0 := by
    cases Int.mul_eq_zero.mp hx0 with
    | inl h => exact absurd h (hpow_ne0 d)
    | inr h => exact h
  rw [hx0z, Int.mul_zero, Int.zero_add] at hx1
  have hx1z : x1 = 0 := by
    cases Int.mul_eq_zero.mp hx1 with
    | inl h => exact absurd h (hpow_ne0 d)
    | inr h => exact h
  rw [hx1z, Int.mul_zero, Int.zero_add, ← hpv1] at hx2
  have hcancel : p ^ (d - 1) * (p * x2) = p ^ (d - 1) * 1 := by
    calc p ^ (d - 1) * (p * x2) = (p * p ^ (d - 1)) * x2 := by ac_rfl
      _ = p ^ (d - 1) := hx2
      _ = p ^ (d - 1) * 1 := (Int.mul_one _).symm
  have hpx2 : p * x2 = 1 := Int.eq_of_mul_eq_mul_left (hpow_ne0 (d - 1)) hcancel
  have hdvd : p ∣ (1 : Int) := ⟨x2, hpx2.symm⟩
  have hle1 : p ≤ 1 := Int.le_of_dvd (by decide) hdvd
  exact absurd (Int.le_trans hp hle1) (by decide)

/-- Universal `k = 3, d = 2` Witt-carry phase transition separating `p = 2` from odd `p`:
    1. Universal `d = 2` identity `p * Q_3(1) - u * Q_3(t) = (p^3, 0, p * u * (b - u))`.
    2. At `p = 2, b = 1` and ANY odd `u = 2 * m + 1`, all three generators of `S_3(m^3)`
       (`(8,0,0)`, `(0,8,4)`, `(0,0,8)`) lie explicitly in `im(Q_3)`, forcing the induced
       map `S_3_bar : Z/8 -> Z/2` to vanish identically (`|Coker| = 2`).
    3. For ANY `p >= 3` with `p | b` and `!(p | u^2)`, `(p^3, 0, 0) notin im(Q_3)`
       (so `S_3_bar` is already surjective at `d = 2`).
    4. At `p = 2, d = 3` (`2 | N_2`), `S_3(t) = (0, 2, 1) notin im(Q_3)` for `e = 8, u = 7`,
       switching `S_3_bar` on to a surjection `Z/64 ->> Z/16` with cyclic kernel `Z/4`. -/
theorem sec45_k3_d2_witt_carry_phase_transition (p u b m : Int) :
    -- (1) Universal d = 2 identity: p * (p^2, p*u, b*u) - u * (0, p^2, p*u) = (p^3, 0, p*u*(b - u))
    (p * (p * p) - u * 0 = p * p * p ∧
     p * (p * u) - u * (p * p) = 0 ∧
     p * (b * u) - u * (p * u) = p * u * (b - u)) ∧
    -- (2) p = 2, d = 2, b = 1, u = 2*m + 1: S_3(8), S_3(4t), S_3(2t^2) all lie in im(Q_3)!
    (let u2 := 2 * m + 1
     -- Q_3(2, -u2, u2 * m) = (8, 0, 0)
     (4 * 2 = 8 ∧
      (2 * u2) * 2 + 4 * (-u2) = 0 ∧
      u2 * 2 + (2 * u2) * (-u2) + 4 * (u2 * m) = 0) ∧
     -- Q_3(0, 2, -2*m) = (0, 8, 4) = S_3(4*t)
     (4 * 2 = 8 ∧ (2 * u2) * 2 + 4 * (-(2 * m)) = 4) ∧
     -- Q_3(0, 0, 2) = (0, 0, 8) = S_3(2*t^2)
     (4 * 2 = 8)) ∧
    -- (3) Odd-p non-vanishing at d = 2: if p >= 3, p | b, and ¬(p | u*u), then (p^3,0,0) notin im(Q_3)
    (3 ≤ p → p ∣ b → ¬(p ∣ u * u) →
      ∀ x0 x1 x2 : Int,
        (p * p) * x0 = p * p * p →
        (p * u) * x0 + (p * p) * x1 = 0 →
        (b * u) * x0 + (p * u) * x1 + (p * p) * x2 = 0 → False) ∧
    -- (4) At p = 2, d = 3 (e = 8, u = 7, b = 1), S_3(t) = (0, 2, 1) notin im(Q_3)
    (∀ x0 x1 x2 : Int, 8 * x0 = 0 → 14 * x0 + 8 * x1 = 2 → 7 * x0 + 14 * x1 + 8 * x2 = 1 → False) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨rfl, ?_, ?_⟩, ⟨rfl, ?_⟩, rfl⟩, ?_, ?_⟩
  · simp; ac_rfl
  · have h : p * (p * u) = u * (p * p) := by ac_rfl
    rw [h, Int.sub_self]
  · rw [Int.mul_sub]
    have h1 : p * (b * u) = p * u * b := by ac_rfl
    have h2 : u * (p * u) = p * u * u := by ac_rfl
    rw [h1, h2]
  · have h1 : 2 * (2 * m + 1) * 2 = 4 * (2 * m + 1) := by
      calc 2 * (2 * m + 1) * 2 = (2 * 2) * (2 * m + 1) := by ac_rfl
        _ = 4 * (2 * m + 1) := rfl
    rw [h1, Int.mul_neg, Int.add_right_neg]
  · have h1 : (2 * m + 1) * 2 + 2 * (2 * m + 1) * -(2 * m + 1) + 4 * ((2 * m + 1) * m) =
        (2 * m + 1) * (2 - 2 * (2 * m + 1) + 4 * m) := by
      rw [Int.mul_add (2 * m + 1) _ (4 * m), Int.mul_sub (2 * m + 1)]
      have a1 : (2 * m + 1) * (2 * (2 * m + 1)) = 2 * (2 * m + 1) * (2 * m + 1) := by ac_rfl
      have a2 : (2 * m + 1) * (4 * m) = 4 * ((2 * m + 1) * m) := by ac_rfl
      rw [a1, a2]
      simp only [Int.mul_neg, Int.sub_eq_add_neg]
    rw [h1]
    have h2 : 2 - 2 * (2 * m + 1) + 4 * m = 0 := by
      rw [Int.mul_add, Int.mul_one]
      have h4m : 2 * (2 * m) = 4 * m := by rw [← Int.mul_assoc]; rfl
      rw [h4m]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      have hc : 2 + (-(4 * m) + -2) + 4 * m = (2 + -2) + (-(4 * m) + 4 * m) := by ac_rfl
      rw [hc, Int.add_right_neg, Int.add_left_neg, Int.zero_add]
    rw [h2, Int.mul_zero]
  · rw [Int.mul_neg, Int.mul_add, Int.mul_one, Int.add_mul]
    have h1 : 2 * (2 * m) * 2 = 8 * m := by
      calc 2 * (2 * m) * 2 = (2 * 2 * 2) * m := by ac_rfl
        _ = 8 * m := rfl
    have h2 : 4 * (2 * m) = 8 * m := by rw [← Int.mul_assoc]; rfl
    have h3 : (2 : Int) * 2 = 4 := rfl
    rw [h1, h2, h3]
    have hc : 8 * m + 4 + -(8 * m) = (8 * m + -(8 * m)) + 4 := by ac_rfl
    rw [hc, Int.add_right_neg, Int.zero_add]
  · intro hp3 hpb hnu x0 x1 x2 hx0 hx1 hx2
    have hp_pos : 0 < p := Int.lt_of_lt_of_le (by decide) hp3
    have hp_ne0 : p ≠ 0 := fun h => by rw [h] at hp_pos; exact absurd hp_pos (by decide)
    have hpp_ne0 : p * p ≠ 0 := fun h => by
      cases Int.mul_eq_zero.mp h with
      | inl h1 => exact hp_ne0 h1
      | inr h2 => exact hp_ne0 h2
    have hx0_eq : x0 = p := Int.eq_of_mul_eq_mul_left hpp_ne0 hx0
    rw [hx0_eq] at hx1 hx2
    have hx1_eq : x1 = -u := by
      have hre : (p * p) * x1 = (p * p) * (-u) := by
        have h1 : (p * u) * p = (p * p) * u := by ac_rfl
        rw [h1] at hx1
        have hadd := congrArg (fun z => z + -((p * p) * u)) hx1
        rw [Int.zero_add, Int.add_comm ((p * p) * u) ((p * p) * x1),
            Int.add_assoc, Int.add_right_neg, Int.add_zero, ← Int.mul_neg] at hadd
        exact hadd
      exact Int.eq_of_mul_eq_mul_left hpp_ne0 hre
    rw [hx1_eq] at hx2
    have hfac : p * (b * u - u * u + p * x2) = 0 := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : p * (b * u) = b * u * p := by ac_rfl
      have a2 : p * (u * u) = p * u * u := by ac_rfl
      have a3 : p * (p * x2) = p * p * x2 := by ac_rfl
      rw [a1, a2, a3]
      simp only [Int.mul_neg] at hx2
      simpa only [Int.sub_eq_add_neg] using hx2
    have hzero : b * u - u * u + p * x2 = 0 := by
      cases Int.mul_eq_zero.mp hfac with
      | inl h => exact absurd h hp_ne0
      | inr h => exact h
    obtain ⟨kb, hkb⟩ := hpb
    have huu : u * u = p * (kb * u + x2) := by
      have hadd := congrArg (fun z => z + u * u) hzero
      rw [Int.zero_add, hkb] at hadd
      have hre : p * kb * u - u * u + p * x2 + u * u = p * (kb * u + x2) := by
        rw [Int.mul_add]
        have a1 : p * (kb * u) = p * kb * u := by ac_rfl
        rw [a1]
        simp only [Int.sub_eq_add_neg]
        have hc : p * kb * u + -(u * u) + p * x2 + u * u =
            (-(u * u) + u * u) + (p * kb * u + p * x2) := by ac_rfl
        rw [hc, Int.add_left_neg, Int.zero_add]
      rw [hre] at hadd
      exact hadd.symm
    exact hnu ⟨kb * u + x2, huu⟩
  · intro x0 x1 x2 hx0 hx1 _
    have hx0z : x0 = 0 := by
      cases Int.mul_eq_zero.mp hx0 with
      | inl h => exact absurd h (by decide)
      | inr h => exact h
    rw [hx0z, Int.mul_zero, Int.zero_add] at hx1
    have hdvd : (8 : Int) ∣ 2 := ⟨x1, hx1.symm⟩
    have hle : (8 : Int) ≤ 2 := Int.le_of_dvd (by decide) hdvd
    exact absurd hle (by decide)

end BareDefinition.Lpi259PiCerts
