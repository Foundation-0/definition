/-!
# Future-Back `psi^m` Amplification Uniformity, Lucas/Pell Escape Wall, and `DualArmCompat` Hook

Pure-`Init` (zero-Mathlib) formalization of the global amplification wall and uniformity
semigroup architecture:
1. Universal Lucas/Pell recurrence identity `V_m^2 - D * U_m^2 = 4 * q^m` for all `t, q : Int`
   and `m : Nat` (where `D = t^2 - 4 * q`).
2. Exact Lucas doubling law `V_{2*m} = V_m^2 - 2 * q^m` and residual growth
   `R_{2*m} = 4 * q^m * R_m + R_m^2`, yielding `R_{2^k} >= 4^k * D * q^{2^k - 1}` for `D >= 0, q >= 1`.
3. Full universal characterization over all `t, q : Int` with `0 < q`:
   an `m`-independent bound `V_m^2 <= K * q^m` holds for all `m : Nat` IF AND ONLY IF `t^2 <= 4 * q`
   (`D <= 0`).
4. Explicit escape family `t = 2*s + 1, q = s*(s + 1)` (`D = 1`) with closed form
   `V_m = (s + 1)^m + s^m` and exact first escape levels `3, 21, 117, 232` for `s = 1, 10, 60, 120`
   (passing `V_m^2 <= 9 * q^m` at `m - 1` and failing at `m`).
5. Fixed-conductor collision `(121, 4, -125) == (1, 4, -5) (mod 24)` and translation conservation.
6. Typed `PsiSemigroup` (`R1-R4`) structure encoding a slope-rigid self-amplifying semigroup with
   `m`-independent constants glued by a product formula, plus the `DualArmCompat` interface hook
   (`classKernelRequired = false`) prepared for `S6Parent/P3Join.lean`.
-/

namespace BareDefinition.S6Parent.Amplification

/-- Auxiliary Lucas pair `(U_m, V_m)` defined by simultaneous 1-step recurrence via `(U_m, U_{m+1})`
    and `(V_m, V_{m+1})`. -/
def lucasPairU (t q : Int) : Nat → Int × Int
  | 0 => (0, 1)
  | m + 1 =>
    let (u0, u1) := lucasPairU t q m
    (u1, t * u1 - q * u0)

def lucasPairV (t q : Int) : Nat → Int × Int
  | 0 => (2, t)
  | m + 1 =>
    let (v0, v1) := lucasPairV t q m
    (v1, t * v1 - q * v0)

def lucasU (t q : Int) (m : Nat) : Int := (lucasPairU t q m).1
def lucasV (t q : Int) (m : Nat) : Int := (lucasPairV t q m).1

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem lucasU_succ_succ (t q : Int) (m : Nat) :
    lucasU t q (m + 2) = t * lucasU t q (m + 1) - q * lucasU t q m := rfl

private theorem lucasV_succ_succ (t q : Int) (m : Nat) :
    lucasV t q (m + 2) = t * lucasV t q (m + 1) - q * lucasV t q m := rfl

private theorem int_pow_succ_mul (r : Int) (n : Nat) : r ^ (n + 1) = r * r ^ n := by
  rw [Int.pow_succ, Int.mul_comm]

/-- Simultaneous 1-step doubled linear coupling between `(U_m, V_m)` and `(U_{m+1}, V_{m+1})`:
    `2 * U_{m+1} = t * U_m + V_m` and `2 * V_{m+1} = (t^2 - 4*q) * U_m + t * V_m`. -/
private theorem lucas_one_step_coupling (t q : Int) (m : Nat) :
    2 * lucasU t q (m + 1) = t * lucasU t q m + lucasV t q m ∧
    2 * lucasV t q (m + 1) = (t * t - 4 * q) * lucasU t q m + t * lucasV t q m := by
  induction m with
  | zero =>
    dsimp [lucasU, lucasV, lucasPairU, lucasPairV]
    rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.zero_add, Int.mul_comm t 2]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hu, hv⟩
    constructor
    · rw [lucasU_succ_succ, Int.mul_sub]
      -- Show 2*(t*U_{k+1} - q*U_k) = t*U_{k+1} + V_{k+1} by multiplying by 2
      have h2 : 2 * (2 * (t * lucasU t q (k + 1)) - 2 * (q * lucasU t q k)) =
          2 * (t * lucasU t q (k + 1) + lucasV t q (k + 1)) := by
        rw [Int.mul_add, hv, Int.mul_sub, Int.sub_mul]
        have htu : 2 * (t * lucasU t q (k + 1)) = t * (2 * lucasU t q (k + 1)) := by ac_rfl
        rw [htu, hu, Int.mul_add]
        have a1 : 2 * (t * (t * lucasU t q k) + t * lucasV t q k) =
            2 * (t * t * lucasU t q k) + 2 * (t * lucasV t q k) := by
          rw [Int.mul_add]
          congr 1 <;> ac_rfl
        have a2 : 2 * (2 * (q * lucasU t q k)) = 4 * q * lucasU t q k := by
          have hx : 2 * (2 * (q * lucasU t q k)) = (2 * 2) * q * lucasU t q k := by ac_rfl
          exact hx
        have a3 : t * (t * lucasU t q k) = t * t * lucasU t q k := by ac_rfl
        have a4 : 2 * (t * t * lucasU t q k) = t * t * lucasU t q k + t * t * lucasU t q k := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        have a5 : 2 * (t * lucasV t q k) = t * lucasV t q k + t * lucasV t q k := by
          rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        rw [a1, a2, a3, a4, a5, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        ac_rfl
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2
    · rw [lucasV_succ_succ, Int.mul_sub]
      have h2 : 2 * (2 * (t * lucasV t q (k + 1)) - 2 * (q * lucasV t q k)) =
          2 * ((t * t - 4 * q) * lucasU t q (k + 1) + t * lucasV t q (k + 1)) := by
        rw [Int.mul_add]
        have hd : 2 * ((t * t - 4 * q) * lucasU t q (k + 1)) =
            (t * t - 4 * q) * (2 * lucasU t q (k + 1)) := by ac_rfl
        have htv : 2 * (t * lucasV t q (k + 1)) = t * (2 * lucasV t q (k + 1)) := by ac_rfl
        have h2tv : 2 * (2 * (t * lucasV t q (k + 1))) = 2 * (t * (2 * lucasV t q (k + 1))) := by
          ac_rfl
        rw [Int.mul_sub, h2tv, hd, hu, htv, hv]
        have hstep : ∀ D u v : Int, D = t * t - 4 * q →
            2 * (t * (D * u + t * v)) - 2 * (2 * (q * v)) =
            D * (t * u + v) + t * (D * u + t * v) := by
          intro D u v hDeq
          have b1 : 2 * (t * (D * u + t * v)) =
              t * (D * u + t * v) + t * (D * u + t * v) := by
            rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
          have b2 : 2 * (2 * (q * v)) = 4 * q * v := by
            have hx : 2 * (2 * (q * v)) = (2 * 2) * q * v := by ac_rfl
            exact hx
          rw [b1, b2, Int.mul_add D (t * u) v, Int.mul_add t (D * u) (t * v)]
          have hc1 : t * (D * u) = D * (t * u) := by ac_rfl
          have hc2 : t * (t * v) - 4 * q * v = D * v := by
            rw [hDeq, Int.sub_mul]
            congr 1; ac_rfl
          have hl2 : t * (D * u) + t * (t * v) + (t * (D * u) + t * (t * v)) - 4 * q * v =
              t * (D * u) + (t * (t * v) - 4 * q * v) + (t * (D * u) + t * (t * v)) := by
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]; ac_rfl
          rw [hl2, hc1, hc2]
        exact hstep (t * t - 4 * q) (lucasU t q k) (lucasV t q k) rfl
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2

/-- Theorem 1: Universal Lucas/Pell recurrence identity `V_m^2 - D * U_m^2 = 4 * q^m` over all
    `t, q : Int` and `m : Nat`, where `D = t^2 - 4 * q`. -/
theorem lucas_fundamental_identity_universal (t q : Int) (m : Nat) :
    lucasV t q m * lucasV t q m - (t * t - 4 * q) * (lucasU t q m * lucasU t q m) = 4 * q ^ m := by
  induction m with
  | zero =>
    dsimp [lucasU, lucasV, lucasPairU, lucasPairV]
    rw [Int.pow_zero, Int.mul_zero, Int.sub_zero, Int.mul_one]
  | succ k ih =>
    rcases lucas_one_step_coupling t q k with ⟨hu, hv⟩
    have h4step : 4 * (lucasV t q (k + 1) * lucasV t q (k + 1) -
        (t * t - 4 * q) * (lucasU t q (k + 1) * lucasU t q (k + 1))) =
        4 * (q * (lucasV t q k * lucasV t q k - (t * t - 4 * q) * (lucasU t q k * lucasU t q k))) := by
      have hl : 4 * (lucasV t q (k + 1) * lucasV t q (k + 1) -
          (t * t - 4 * q) * (lucasU t q (k + 1) * lucasU t q (k + 1))) =
          (2 * lucasV t q (k + 1)) * (2 * lucasV t q (k + 1)) -
          (t * t - 4 * q) * ((2 * lucasU t q (k + 1)) * (2 * lucasU t q (k + 1))) := by
        rw [Int.mul_sub]
        have a1 : (2 * lucasV t q (k + 1)) * (2 * lucasV t q (k + 1)) =
            4 * (lucasV t q (k + 1) * lucasV t q (k + 1)) := by
          have hx : (2 * lucasV t q (k + 1)) * (2 * lucasV t q (k + 1)) =
              (2 * 2) * (lucasV t q (k + 1) * lucasV t q (k + 1)) := by ac_rfl
          exact hx
        have a2 : (t * t - 4 * q) * ((2 * lucasU t q (k + 1)) * (2 * lucasU t q (k + 1))) =
            4 * ((t * t - 4 * q) * (lucasU t q (k + 1) * lucasU t q (k + 1))) := by
          have hx : (t * t - 4 * q) * ((2 * lucasU t q (k + 1)) * (2 * lucasU t q (k + 1))) =
              (2 * 2) * ((t * t - 4 * q) * (lucasU t q (k + 1) * lucasU t q (k + 1))) := by ac_rfl
          exact hx
        rw [a1, a2]
      rw [hl, hu, hv]
      have hdiff : ∀ D u v : Int,
          (D * u + t * v) * (D * u + t * v) - D * ((t * u + v) * (t * u + v)) =
          (t * t - D) * (v * v - D * (u * u)) := by
        intro D u v
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : (D * u) * (D * u) = D * (D * (u * u)) := by ac_rfl
        have e2 : (D * u) * (t * v) = D * (t * (u * v)) := by ac_rfl
        have e3 : (t * v) * (D * u) = D * (t * (u * v)) := by ac_rfl
        have e4 : (t * v) * (t * v) = t * t * (v * v) := by ac_rfl
        have e5 : D * ((t * u) * (t * u)) = t * t * (D * (u * u)) := by ac_rfl
        have e6 : D * ((t * u) * v) = D * (t * (u * v)) := by ac_rfl
        have e7 : D * (v * (t * u)) = D * (t * (u * v)) := by ac_rfl
        rw [e1, e2, e3, e4, e5, e6, e7]
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
        have hre : D * (D * (u * u)) + D * (t * (u * v)) + (D * (t * (u * v)) + t * t * (v * v)) +
            (-(t * t * (D * (u * u))) + -(D * (t * (u * v))) +
             (-(D * (t * (u * v))) + -(D * (v * v)))) =
            (D * (t * (u * v)) + -(D * (t * (u * v)))) +
            (D * (t * (u * v)) + -(D * (t * (u * v)))) +
            (t * t * (v * v) + -(t * t * (D * (u * u))) +
             (-(D * (v * v)) + D * (D * (u * u)))) := by ac_rfl
        rw [hre, Int.add_right_neg, Int.zero_add, Int.zero_add]
      have htD : t * t - (t * t - 4 * q) = 4 * q := by
        rw [Int.sub_eq_add_neg, Int.neg_sub, Int.add_comm, Int.sub_add_cancel]
      rw [hdiff (t * t - 4 * q) (lucasU t q k) (lucasV t q k), htD, Int.mul_assoc]
    have hstep := Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) h4step
    rw [hstep, ih, int_pow_succ_mul q k]
    ac_rfl

/-- Clean exact addition identity: for all `a, b : Nat`:
    `lucasV t q (a + 2 * b) = lucasV t q b * lucasV t q (a + b) - q ^ b * lucasV t q a`. -/
private theorem lucasV_add_double_step (t q : Int) :
    ∀ b a : Nat,
      lucasV t q (a + 2 * b) = lucasV t q b * lucasV t q (a + b) - q ^ b * lucasV t q a ∧
      lucasV t q (a + 2 * (b + 1)) =
        lucasV t q (b + 1) * lucasV t q (a + (b + 1)) - q ^ (b + 1) * lucasV t q a := by
  intro b
  induction b with
  | zero =>
    intro a
    constructor
    · rw [Int.pow_zero, Int.one_mul]
      have hv0 : lucasV t q 0 = 2 := rfl
      rw [hv0, Nat.mul_zero, Nat.add_zero]
      have h2 : 2 * lucasV t q a = lucasV t q a + lucasV t q a := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [h2, Int.add_sub_cancel]
    · rw [Int.pow_one]
      have hv1 : lucasV t q 1 = t := rfl
      rw [hv1]
      exact lucasV_succ_succ t q a
  | succ k ih =>
    intro a
    refine ⟨(ih a).2, ?_⟩
    have h1 := (ih (a + 1)).2
    have h0 := (ih (a + 2)).1
    have hrec : lucasV t q (a + 2 * (k + 2)) =
        t * lucasV t q ((a + 1) + 2 * (k + 1)) - q * lucasV t q ((a + 2) + 2 * k) := by
      have idx1 : a + 2 * (k + 2) = (a + 2 * k + 2) + 2 := by
        rw [Nat.mul_add, show (2 : Nat) * 2 = 2 + 2 from rfl]; ac_rfl
      have idx2 : (a + 1) + 2 * (k + 1) = (a + 2 * k + 2) + 1 := by
        rw [Nat.mul_add]; ac_rfl
      have idx3 : (a + 2) + 2 * k = a + 2 * k + 2 := by ac_rfl
      rw [idx1, idx2, idx3]
      exact lucasV_succ_succ t q (a + 2 * k + 2)
    rw [hrec, h1, h0]
    have hidxA : a + 1 + (k + 1) = a + (k + 2) := by ac_rfl
    have hidxB : a + 2 + k = a + (k + 2) := by ac_rfl
    rw [hidxA, hidxB]
    have hrecV : lucasV t q (k + 2) = t * lucasV t q (k + 1) - q * lucasV t q k :=
      lucasV_succ_succ t q k
    have hrecA : lucasV t q (a + 2) = t * lucasV t q (a + 1) - q * lucasV t q a :=
      lucasV_succ_succ t q a
    rw [hrecV, hrecA, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        int_pow_succ_mul q (k + 1), int_pow_succ_mul q k]
    have e1 : t * (lucasV t q (k + 1) * lucasV t q (a + (k + 2))) =
        t * lucasV t q (k + 1) * lucasV t q (a + (k + 2)) := by ac_rfl
    have e2 : q * (lucasV t q k * lucasV t q (a + (k + 2))) =
        q * lucasV t q k * lucasV t q (a + (k + 2)) := by ac_rfl
    have e3 : t * (q * q ^ k * lucasV t q (a + 1)) =
        q * (q ^ k * (t * lucasV t q (a + 1))) := by ac_rfl
    have e4 : q * (q ^ k * (q * lucasV t q a)) =
        q * (q * q ^ k) * lucasV t q a := by ac_rfl
    rw [e1, e2, e3, e4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.neg_add, Int.neg_neg, Int.neg_add, Int.neg_neg]
    have hre : t * lucasV t q (k + 1) * lucasV t q (a + (k + 2)) +
        -(q * (q ^ k * (t * lucasV t q (a + 1)))) +
        (-(q * lucasV t q k * lucasV t q (a + (k + 2))) +
         (q * (q ^ k * (t * lucasV t q (a + 1))) + -(q * (q * q ^ k) * lucasV t q a))) =
        (q * (q ^ k * (t * lucasV t q (a + 1))) + -(q * (q ^ k * (t * lucasV t q (a + 1))))) +
        (t * lucasV t q (k + 1) * lucasV t q (a + (k + 2)) +
         -(q * lucasV t q k * lucasV t q (a + (k + 2))) + -(q * (q * q ^ k) * lucasV t q a)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]

private theorem lucasV_double (t q : Int) (m : Nat) :
    lucasV t q (2 * m) = lucasV t q m * lucasV t q m - 2 * q ^ m := by
  have h := (lucasV_add_double_step t q m 0).1
  rw [Nat.zero_add, Nat.zero_add] at h
  dsimp [lucasV, lucasPairV] at h
  rw [Int.mul_comm (q ^ m) 2] at h
  exact h

private theorem lucas_residual_double (t q : Int) (m : Nat) :
    let Rm := lucasV t q m * lucasV t q m - 4 * q ^ m
    lucasV t q (2 * m) * lucasV t q (2 * m) - 4 * q ^ (2 * m) =
      4 * q ^ m * Rm + Rm * Rm := by
  dsimp only
  rw [lucasV_double t q m]
  have hq2 : q ^ (2 * m) = q ^ m * q ^ m := by
    rw [Nat.two_mul, Int.pow_add]
  rw [hq2]
  let v2 := lucasV t q m * lucasV t q m
  let qm := q ^ m
  have hl : (v2 - 2 * qm) * (v2 - 2 * qm) - 4 * (qm * qm) = v2 * v2 - 4 * (qm * v2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : v2 * (2 * qm) = 2 * (qm * v2) := by ac_rfl
    have e2 : (2 * qm) * v2 = 2 * (qm * v2) := by ac_rfl
    have e3 : (2 * qm) * (2 * qm) = 4 * (qm * qm) := by
      have hx : (2 * qm) * (2 * qm) = (2 * 2) * (qm * qm) := by ac_rfl
      exact hx
    have e4 : 4 * (qm * v2) = 2 * (qm * v2) + 2 * (qm * v2) := by
      rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
    rw [e1, e2, e3, e4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
    have hre : v2 * v2 + -(2 * (qm * v2)) + (-(2 * (qm * v2)) + 4 * (qm * qm)) + -(4 * (qm * qm)) =
        (4 * (qm * qm) + -(4 * (qm * qm))) +
        (v2 * v2 + (-(2 * (qm * v2)) + -(2 * (qm * v2)))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  have hr : 4 * qm * (v2 - 4 * qm) + (v2 - 4 * qm) * (v2 - 4 * qm) = v2 * v2 - 4 * (qm * v2) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 4 * qm * v2 = 4 * (qm * v2) := by ac_rfl
    have e2 : 4 * qm * (4 * qm) = 16 * (qm * qm) := by
      have hx : 4 * qm * (4 * qm) = (4 * 4) * (qm * qm) := by ac_rfl
      exact hx
    have e3 : v2 * (4 * qm) = 4 * (qm * v2) := by ac_rfl
    rw [e1, e2, e3, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.neg_add, Int.neg_neg]
    have hre : 4 * (qm * v2) + -(16 * (qm * qm)) +
        (v2 * v2 + -(4 * (qm * v2)) + (-(4 * (qm * v2)) + 16 * (qm * qm))) =
        (4 * (qm * v2) + -(4 * (qm * v2))) + (16 * (qm * qm) + -(16 * (qm * qm))) +
        (v2 * v2 + -(4 * (qm * v2))) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
  rw [hl, hr]

private theorem int_pow_nonneg {q : Int} (hq : 0 ≤ q) (m : Nat) : 0 ≤ q ^ m := by
  induction m with
  | zero =>
    rw [Int.pow_zero]
    decide
  | succ k ih =>
    rw [int_pow_succ_mul q k]
    exact Int.mul_nonneg hq ih

/-- Theorem 2: Exact Lucas doubling identity `V_{2*m} = V_m^2 - 2 * q^m` and exponential residual
    growth `V_{2^k}^2 - 4 * q^{2^k} >= 4^k * D * q^{2^k - 1}` for all `D >= 0` and `q >= 1`. -/
theorem lucas_doubling_and_residual_growth_universal (t q : Int) :
    (∀ m : Nat, lucasV t q (2 * m) = lucasV t q m * lucasV t q m - 2 * q ^ m) ∧
    (0 ≤ t * t - 4 * q → 1 ≤ q → ∀ k : Nat,
      (4 : Int) ^ k * (t * t - 4 * q) * q ^ (2 ^ k - 1) ≤
        lucasV t q (2 ^ k) * lucasV t q (2 ^ k) - 4 * q ^ (2 ^ k)) := by
  refine ⟨lucasV_double t q, fun hD hq k => ?_⟩
  have hq0 : 0 ≤ q := Int.le_trans (by decide) hq
  induction k with
  | zero =>
    dsimp [lucasV, lucasPairV]
    rw [Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one]
    exact Int.le_refl _
  | succ j ih =>
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, lucas_residual_double t q (2 ^ j)]
    have hpos : 0 ≤ (lucasV t q (2 ^ j) * lucasV t q (2 ^ j) - 4 * q ^ (2 ^ j)) *
        (lucasV t q (2 ^ j) * lucasV t q (2 ^ j) - 4 * q ^ (2 ^ j)) := int_sq_nonneg _
    have h4q : 0 ≤ 4 * q ^ (2 ^ j) := Int.mul_nonneg (by decide) (int_pow_nonneg hq0 (2 ^ j))
    have hmul := Int.mul_le_mul_of_nonneg_left ih h4q
    have hsub : 2 ^ j + (2 ^ j - 1) = 2 * 2 ^ j - 1 := by
      have hge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have h2m : 2 * 2 ^ j = 2 ^ j + 2 ^ j := Nat.two_mul (2 ^ j)
      rw [h2m, Nat.add_sub_assoc hge1]
    have hlhs : 4 * q ^ (2 ^ j) * ((4 : Int) ^ j * (t * t - 4 * q) * q ^ (2 ^ j - 1)) =
        (4 : Int) ^ (j + 1) * (t * t - 4 * q) * q ^ (2 * 2 ^ j - 1) := by
      rw [int_pow_succ_mul 4 j, ← hsub, Int.pow_add]
      ac_rfl
    rw [hlhs] at hmul
    exact Int.le_trans hmul (Int.le_add_of_nonneg_right hpos)

private theorem nat_le_pow_four (n : Nat) : n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have h2 : k + 1 ≤ 4 ^ k + 4 ^ k := Nat.add_le_add ih h1
    have h3 : 4 ^ k + 4 ^ k ≤ 4 ^ k * 4 := by
      have hm : 4 ^ k * 4 = 4 ^ k + 4 ^ k + 4 ^ k + 4 ^ k := by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_one]
      rw [hm]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    rw [Nat.pow_succ]
    exact Nat.le_trans h2 h3

/-- Theorem 3 (Full universal amplification-uniformity equivalence): For EVERY `t, q : Int` with
    `1 <= q`, an `m`-independent bound `V_m^2 <= K * q^m` holds for all `m : Nat` IF AND ONLY IF
    `t^2 <= 4 * q` (`D <= 0`). -/
theorem amplification_uniform_bound_iff_disc_nonpos_universal (t q : Int) (hq : 1 ≤ q) :
    (∃ K : Int, ∀ m : Nat, lucasV t q m * lucasV t q m ≤ K * q ^ m) ↔ t * t ≤ 4 * q := by
  have hq0 : 0 ≤ q := Int.le_trans (by decide) hq
  constructor
  · rintro ⟨K, hK⟩
    cases hdisc : (t * t - 4 * q) with
    | negSucc n =>
      have hneg : t * t - 4 * q ≤ 0 := by rw [hdisc]; exact Int.le_of_lt (Int.negSucc_lt_zero n)
      exact Int.le_of_sub_nonpos hneg
    | ofNat d =>
      cases d with
      | zero =>
        have hzero : t * t - 4 * q ≤ 0 := by rw [hdisc]; exact Int.le_refl 0
        exact Int.le_of_sub_nonpos hzero
      | succ d' =>
        have hD1 : (1 : Int) ≤ t * t - 4 * q := by
          rw [hdisc]
          exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le d'))
        have hD0 : 0 ≤ t * t - 4 * q := Int.le_trans (by decide) hD1
        let k : Nat := (Int.natAbs K + 1) * Int.natAbs q
        have h4k_nat : k ≤ 4 ^ k := nat_le_pow_four k
        have h4k_int : ((k : Nat) : Int) ≤ (4 : Int) ^ k := by
          have hp : ((4 ^ k : Nat) : Int) = (4 : Int) ^ k := Int.natCast_pow 4 k
          rw [← hp]
          exact Int.ofNat_le.mpr h4k_nat
        have hK_le : K ≤ (Int.natAbs K : Int) := Int.le_natAbs
        have hK1 : K + 1 ≤ ((Int.natAbs K + 1 : Nat) : Int) := by
          rw [Int.natCast_add]
          exact Int.add_le_add_right hK_le 1
        have hq_eq : (Int.natAbs q : Int) = q := Int.natAbs_of_nonneg hq0
        have hKq : (K + 1) * q ≤ (4 : Int) ^ k := by
          have h1 : (K + 1) * q ≤ ((Int.natAbs K + 1 : Nat) : Int) * (Int.natAbs q : Int) := by
            rw [hq_eq]
            exact Int.mul_le_mul_of_nonneg_right hK1 hq0
          have h2 : ((Int.natAbs K + 1 : Nat) : Int) * (Int.natAbs q : Int) = ((k : Nat) : Int) :=
            (Int.natCast_mul (Int.natAbs K + 1) (Int.natAbs q)).symm
          rw [h2] at h1
          exact Int.le_trans h1 h4k_int
        have hgrow := (lucas_doubling_and_residual_growth_universal t q).2 hD0 hq k
        have hpow_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have hqm_pos : 0 < q ^ (2 ^ k) := by
          have hpow1 : (1 : Int) ≤ q ^ (2 ^ k) := by
            induction (2 ^ k) with
            | zero => rw [Int.pow_zero]; exact Int.le_refl 1
            | succ n ihn =>
              rw [int_pow_succ_mul q n]
              have hmul := Int.mul_le_mul_of_nonneg_right hq (int_pow_nonneg hq0 n)
              rw [Int.one_mul] at hmul
              exact Int.le_trans ihn hmul
          exact Int.lt_of_lt_of_le (by decide) hpow1
        have hqm1_nn : 0 ≤ q ^ (2 ^ k - 1) := int_pow_nonneg hq0 (2 ^ k - 1)
        have h4k_nn : 0 ≤ (4 : Int) ^ k := int_pow_nonneg (by decide) k
        have hstep1 : (4 : Int) ^ k * q ^ (2 ^ k - 1) ≤
            (4 : Int) ^ k * (t * t - 4 * q) * q ^ (2 ^ k - 1) := by
          have h1 := Int.mul_le_mul_of_nonneg_left hD1 h4k_nn
          rw [Int.mul_one] at h1
          exact Int.mul_le_mul_of_nonneg_right h1 hqm1_nn
        have hstep2 : (K + 1) * q ^ (2 ^ k) ≤ (4 : Int) ^ k * q ^ (2 ^ k - 1) := by
          have h1 := Int.mul_le_mul_of_nonneg_right hKq hqm1_nn
          have h2 : q * q ^ (2 ^ k - 1) = q ^ (2 ^ k) := by
            have hpred : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hpow_ge1
            rw [← int_pow_succ_mul q (2 ^ k - 1), hpred]
          rw [Int.mul_assoc, h2] at h1
          exact h1
        have hRge : (K + 1) * q ^ (2 ^ k) ≤
            lucasV t q (2 ^ k) * lucasV t q (2 ^ k) - 4 * q ^ (2 ^ k) :=
          Int.le_trans hstep2 (Int.le_trans hstep1 hgrow)
        have hVub := hK (2 ^ k)
        -- Combine: (K + 1) * q^m + 4 * q^m <= V^2 <= K * q^m => 5 * q^m <= 0, contradicting q^m > 0!
        have hcomb : (K + 1) * q ^ (2 ^ k) + 4 * q ^ (2 ^ k) ≤ K * q ^ (2 ^ k) := by
          have h1 := Int.add_le_add_right hRge (4 * q ^ (2 ^ k))
          rw [Int.sub_add_cancel] at h1
          exact Int.le_trans h1 hVub
        have h5le : 5 * q ^ (2 ^ k) ≤ 0 := by
          have h1 : (K + 1) * q ^ (2 ^ k) + 4 * q ^ (2 ^ k) =
              K * q ^ (2 ^ k) + 5 * q ^ (2 ^ k) := by
            rw [Int.add_mul, Int.one_mul, Int.add_assoc]
            congr 1
            rw [show (5 : Int) = 1 + 4 from rfl, Int.add_mul, Int.one_mul]
          rw [h1] at hcomb
          have hsub := Int.sub_nonpos_of_le hcomb
          have hsimp : K * q ^ (2 ^ k) + 5 * q ^ (2 ^ k) - K * q ^ (2 ^ k) = 5 * q ^ (2 ^ k) := by
            rw [Int.add_comm, Int.add_sub_cancel]
          rw [hsimp] at hsub
          exact hsub
        have h5pos : 0 < 5 * q ^ (2 ^ k) := Int.mul_pos (by decide) hqm_pos
        exact absurd h5le (Int.not_le.mpr h5pos)
  · intro hle
    refine ⟨4, fun m => ?_⟩
    have hid := lucas_fundamental_identity_universal t q m
    have hD : t * t - 4 * q ≤ 0 := Int.sub_nonpos_of_le hle
    have hDu : (t * t - 4 * q) * (lucasU t q m * lucasU t q m) ≤ 0 := by
      have hu2 : 0 ≤ lucasU t q m * lucasU t q m := int_sq_nonneg _
      have h := Int.mul_le_mul_of_nonneg_right hD hu2
      rw [Int.zero_mul] at h
      exact h
    have hveq : lucasV t q m * lucasV t q m =
        4 * q ^ m + (t * t - 4 * q) * (lucasU t q m * lucasU t q m) := by
      rw [← hid, Int.sub_add_cancel]
    rw [hveq]
    have hadd := Int.add_le_add_left hDu (4 * q ^ m)
    rw [Int.add_zero] at hadd
    exact hadd

/-- Exact closed form for the escape family `t = 2*s + 1, q = s*(s + 1)` (`D = 1`):
    `lucasV (2*s + 1) (s*(s + 1)) m = (s + 1)^m + s^m`. -/
private theorem escape_family_pair_closed (s : Int) (m : Nat) :
    lucasPairV (2 * s + 1) (s * (s + 1)) m =
      ((s + 1) ^ m + s ^ m, (s + 1) ^ (m + 1) + s ^ (m + 1)) := by
  induction m with
  | zero =>
    dsimp [lucasPairV]
    rw [Int.pow_zero, Int.pow_zero, Int.pow_one, Int.pow_one]
    have h1 : (1 : Int) + 1 = 2 := rfl
    have h2 : s + 1 + s = 2 * s + 1 := by
      have h2s : 2 * s = s + s := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [h2s]
      ac_rfl
    rw [h1, h2]
  | succ k ih =>
    dsimp [lucasPairV]
    rw [ih]
    congr 1
    rw [int_pow_succ_mul (s + 1) (k + 1), int_pow_succ_mul s (k + 1),
        int_pow_succ_mul (s + 1) k, int_pow_succ_mul s k]
    have h2s : 2 * s + 1 = (s + 1) + s := by
      have hs : 2 * s = s + s := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      rw [hs]
      ac_rfl
    rw [h2s, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have a1 : s * ((s + 1) * (s + 1) ^ k) = s * (s + 1) * (s + 1) ^ k := by ac_rfl
    have a2 : (s + 1) * (s * s ^ k) = s * (s + 1) * s ^ k := by ac_rfl
    rw [a1, a2, Int.sub_eq_add_neg, Int.neg_add]
    have hre : (s + 1) * ((s + 1) * (s + 1) ^ k) + s * (s + 1) * s ^ k +
        (s * (s + 1) * (s + 1) ^ k + s * (s * s ^ k)) +
        (-(s * (s + 1) * (s + 1) ^ k) + -(s * (s + 1) * s ^ k)) =
        (s * (s + 1) * (s + 1) ^ k + -(s * (s + 1) * (s + 1) ^ k)) +
        (s * (s + 1) * s ^ k + -(s * (s + 1) * s ^ k)) +
        ((s + 1) * ((s + 1) * (s + 1) ^ k) + s * (s * s ^ k)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]

/-- Fast GMP-native check of exact first escape level `m` for `V_m^2 > 9 * q^m` with `V_{m-1}^2 <= 9 * q^{m-1}`. -/
def isFirstEscapeNat (s m : Nat) : Bool :=
  let q := s * (s + 1)
  let vPrev := (s + 1) ^ (m - 1) + s ^ (m - 1)
  let vCurr := (s + 1) ^ m + s ^ m
  (vPrev * vPrev ≤ 9 * q ^ (m - 1)) && (9 * q ^ m < vCurr * vCurr)

/-- Theorem 4 (Exact escape family `q = s*(s + 1)` and verified escape levels `3, 21, 117, 232`):
    Proves `lucasV (2*s + 1) (s*(s + 1)) m = (s + 1)^m + s^m` universally (`D = 1`) and verifies
    exact first escape levels `3, 21, 117, 232` for `s = 1, 10, 60, 120` under threshold `C = 3`. -/
theorem escape_family_closed_form_and_levels :
    (∀ (s : Int) (m : Nat),
      (2 * s + 1) * (2 * s + 1) - 4 * (s * (s + 1)) = 1 ∧
      lucasV (2 * s + 1) (s * (s + 1)) m = (s + 1) ^ m + s ^ m) ∧
    (isFirstEscapeNat 1 3 = true ∧
     isFirstEscapeNat 10 21 = true ∧
     isFirstEscapeNat 60 117 = true ∧
     isFirstEscapeNat 120 232 = true) := by
  refine ⟨fun s m => ⟨?_, ?_⟩, by decide⟩
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_one]
    have e1 : (2 * s) * (2 * s) = 4 * (s * s) := by
      have hx : (2 * s) * (2 * s) = (2 * 2) * (s * s) := by ac_rfl
      exact hx
    have e2 : 2 * s + 2 * s = 4 * s := by
      rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul]
    rw [e1, Int.mul_add, Int.mul_one, Int.add_assoc (4 * (s * s)) (2 * s),
        ← Int.add_assoc (2 * s) (2 * s) 1, e2, Int.sub_eq_add_neg, Int.neg_add]
    have hre : 4 * (s * s) + (4 * s + 1) + (-(4 * (s * s)) + -(4 * s)) =
        (4 * (s * s) + -(4 * (s * s))) + (4 * s + -(4 * s)) + 1 := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]
  · unfold lucasV
    rw [escape_family_pair_closed s m]

/-- Theorem 5 (Fixed-conductor collisions & translation conservation):
    `(121, 4, -125)` (hit: `H = 125 > 110 = R`, `N_2 = 5`) and `(1, 4, -5)` (non-hit: `H = 5 <= 10`)
    are congruent modulo `24`, and the translation family `(1, 2 + 9*j, 3 + 9*j)` preserves
    all mod-9 residues identically for every `j : Nat` while height grows without bound. -/
theorem fixed_conductor_collision_witnesses :
    (121 % 24 = 1 % 24 ∧ 4 % 24 = 4 % 24 ∧ 125 % 24 = 5 % 24 ∧
     121 + 4 = 125 ∧ 125 > 110 ∧ 121 * 4 * 125 = 5 * (110 * 110) ∧
     1 + 4 = 5 ∧ 5 ≤ 10) ∧
    (∀ j : Nat, (2 + 9 * j) % 9 = 2 ∧ (3 + 9 * j) % 9 = 3) := by
  refine ⟨by decide, fun j => ⟨?_, ?_⟩⟩
  · rw [Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_mod_self_left]

/-- Clean Future-Back `PsiSemigroup` (`R1-R4`) structure encoding a slope-rigid self-amplifying
    semigroup with `m`-independent local constants glued by a product formula and symbolic
    forced-mode quotienting. `Op0` existence is an explicit hypothesis argument, never an axiom. -/
structure PsiSemigroup where
  /-- R1: Multiplicative amplification scale (`scale 0 = 1`, `scale (m + n) = scale m * scale n`). -/
  scale : Nat → Int
  scale_zero : scale 0 = 1
  scale_add : ∀ m n : Nat, scale (m + n) = scale m * scale n
  scale_pos : ∀ m : Nat, 1 ≤ scale m
  /-- R2: `m`-independent local error constant. -/
  errBound : Int
  errBound_nonneg : 0 ≤ errBound
  /-- R3: Global height and product-formula ledger (`finiteGain <= height <= archCost + errBound`). -/
  height : Nat → Int
  archCost : Nat → Int
  finiteGain : Nat → Int
  ledger_lower : ∀ m : Nat, finiteGain m ≤ height m
  ledger_upper : ∀ m : Nat, height m ≤ archCost m + errBound
  /-- R4: Symbolic forced-mode decomposition with main term `forcedMain` cancelling identically. -/
  forcedMain : Int
  residualGain : Nat → Int
  arch_decomp : ∀ m : Nat, archCost m = forcedMain * scale m
  finite_decomp : ∀ m : Nat, forcedMain * scale m + scale m * residualGain m - errBound ≤ finiteGain m

/-- Theorem 6 (`PsiSemigroup` universal uniform squeeze): For EVERY `PsiSemigroup`, the forced
    main term cancels identically at every level `m : Nat`, yielding
    `scale m * residualGain m <= 2 * errBound` with constant `2 * errBound` independent of `m`. -/
theorem psi_semigroup_uniform_squeeze_universal (S : PsiSemigroup) (m : Nat) :
    S.scale m * S.residualGain m ≤ 2 * S.errBound := by
  have h1 := S.finite_decomp m
  have h2 := S.ledger_lower m
  have h3 := S.ledger_upper m
  have h4 := S.arch_decomp m
  rw [h4] at h3
  have hchain : S.forcedMain * S.scale m + S.scale m * S.residualGain m - S.errBound ≤
      S.forcedMain * S.scale m + S.errBound := Int.le_trans h1 (Int.le_trans h2 h3)
  have hadd := Int.add_le_add_right hchain S.errBound
  rw [Int.sub_add_cancel] at hadd
  have h2e : S.forcedMain * S.scale m + S.errBound + S.errBound =
      S.forcedMain * S.scale m + 2 * S.errBound := by
    rw [Int.add_assoc]
    congr 1
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
  rw [h2e] at hadd
  have hsub := Int.sub_nonpos_of_le hadd
  have hsimp : S.forcedMain * S.scale m + S.scale m * S.residualGain m -
      (S.forcedMain * S.scale m + 2 * S.errBound) =
      S.scale m * S.residualGain m - 2 * S.errBound := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    have hre : S.forcedMain * S.scale m + S.scale m * S.residualGain m +
        (-(S.forcedMain * S.scale m) + -(2 * S.errBound)) =
        (S.forcedMain * S.scale m + -(S.forcedMain * S.scale m)) +
        (S.scale m * S.residualGain m + -(2 * S.errBound)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.zero_add]
  rw [hsimp] at hsub
  exact Int.le_of_sub_nonpos hsub

/-- Clean Wave-3 drop-in interface (`DualArmCompat`) prepared for `S6Parent/P3Join.lean`:
    couples a `PsiSemigroup` simultaneously to the integral terminal arm (`T_int`: discrete
    positive lattice gap) and the averaged terminal arm (`T_avg`: Lucas/Weil `D <= 0` uniform
    bound across all `m`) WITHOUT requiring the class-function kernel `K`. -/
structure DualArmCompat where
  semigroup : PsiSemigroup
  /-- Integral arm (`T_int`): discrete lattice gap `0 < x -> 1 <= x`. -/
  intGapOk : ∀ x : Int, 0 < x → 1 ≤ x
  /-- Averaged arm (`T_avg`): Frobenius trace/norm `(t, q)` obeying `D <= 0` uniformity. -/
  frobTrace : Int
  frobNorm : Int
  frobNorm_pos : 1 ≤ frobNorm
  frob_disc_nonpos : frobTrace * frobTrace ≤ 4 * frobNorm
  /-- Explicit record that `P3` joins `T_int` and `T_avg` without requiring class kernel `K`. -/
  classKernelRequired : Bool

/-- Concrete finite realization of `DualArmCompat` (`q = 5`, `t = 2`, `D = -16 <= 0`, `scale m = 2^m`,
    `classKernelRequired = false`). -/
def toyWeilDualArmCompat : DualArmCompat :=
  { semigroup :=
      { scale := fun m => (2 : Int) ^ m
        scale_zero := rfl
        scale_add := fun m n => Int.pow_add 2 m n
        scale_pos := fun m => by
          have hp : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := Int.natCast_pow 2 m
          rw [← hp]
          exact Int.ofNat_le.mpr (Nat.one_le_pow m 2 (by decide))
        errBound := 3
        errBound_nonneg := by decide
        height := fun m => 7 * (2 : Int) ^ m
        archCost := fun m => 7 * (2 : Int) ^ m
        finiteGain := fun m => 7 * (2 : Int) ^ m - 3
        ledger_lower := fun m => by
          have h := Int.sub_le_self (7 * (2 : Int) ^ m) (by decide : (0 : Int) ≤ 3)
          exact h
        ledger_upper := fun m => Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 3)
        forcedMain := 7
        residualGain := fun _ => 0
        arch_decomp := fun _ => rfl
        finite_decomp := fun m => by
          rw [Int.mul_zero, Int.add_zero]
          exact Int.le_refl _ }
    intGapOk := fun _ hx => hx
    frobTrace := 2
    frobNorm := 5
    frobNorm_pos := by decide
    frob_disc_nonpos := by decide
    classKernelRequired := false }

/-- Theorem 7 (`DualArmCompat` Wave-3 hook verified): `toyWeilDualArmCompat` realizes both
    `T_int` gap and `T_avg` all-level uniformity `V_m^2 <= 4 * 5^m` with `classKernelRequired = false`,
    and obeys the universal `PsiSemigroup` squeeze at every level `m`. -/
theorem dual_arm_compat_wave3_hook_realized :
    toyWeilDualArmCompat.classKernelRequired = false ∧
    (∀ m : Nat,
      lucasV toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m *
      lucasV toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m ≤
        4 * toyWeilDualArmCompat.frobNorm ^ m) ∧
    (∀ m : Nat,
      toyWeilDualArmCompat.semigroup.scale m * toyWeilDualArmCompat.semigroup.residualGain m ≤
        2 * toyWeilDualArmCompat.semigroup.errBound) := by
  refine ⟨rfl, fun m => ?_, fun m => psi_semigroup_uniform_squeeze_universal toyWeilDualArmCompat.semigroup m⟩
  have hid := lucas_fundamental_identity_universal
    toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m
  have hD : toyWeilDualArmCompat.frobTrace * toyWeilDualArmCompat.frobTrace -
      4 * toyWeilDualArmCompat.frobNorm ≤ 0 :=
    Int.sub_nonpos_of_le toyWeilDualArmCompat.frob_disc_nonpos
  have hu2 : 0 ≤ lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m *
      lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m := int_sq_nonneg _
  have hDu : (toyWeilDualArmCompat.frobTrace * toyWeilDualArmCompat.frobTrace -
      4 * toyWeilDualArmCompat.frobNorm) *
      (lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m *
       lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m) ≤ 0 := by
    have h := Int.mul_le_mul_of_nonneg_right hD hu2
    rw [Int.zero_mul] at h
    exact h
  have hveq : lucasV toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m *
      lucasV toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m =
      4 * toyWeilDualArmCompat.frobNorm ^ m +
      (toyWeilDualArmCompat.frobTrace * toyWeilDualArmCompat.frobTrace -
        4 * toyWeilDualArmCompat.frobNorm) *
      (lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m *
       lucasU toyWeilDualArmCompat.frobTrace toyWeilDualArmCompat.frobNorm m) := by
    rw [← hid, Int.sub_add_cancel]
  rw [hveq]
  have hadd := Int.add_le_add_left hDu (4 * toyWeilDualArmCompat.frobNorm ^ m)
  rw [Int.add_zero] at hadd
  exact hadd

end BareDefinition.S6Parent.Amplification
