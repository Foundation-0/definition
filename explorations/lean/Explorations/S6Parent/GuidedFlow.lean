import Explorations.S6Parent.OrdaRefinements

/-!
# Guided-Flow Invariance, Single-Point Room Collapse, Star Budget, Growth Transfer,
# and Exact `F_5` `IsAuxiliary` Rank-Collapse Certificates

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`) formalization covering
four tightly linked structural frontiers on the parent carrier:

1. **Unified Pell / Wave-Packet Conservation (`3` theorems):**
   - Proves the exact algebraic conservation identity
     `(2 * a + P * b)^2 - 4 * (a^2 + P * a * b + Q * b^2) = (P^2 - 4 * Q) * b^2`, connecting
     linear wave-packet observables directly to `Amplification.lucas_fundamental_identity_universal`
     and proving strict failure of the intrinsic cone `W^2 <= 4 * N` whenever `D = P^2 - 4 * Q > 0`
     and `b != 0`.
   - Proves for negative discriminant `D < 0` that `0 <= N`, `N = 0 <-> W = 0 /\ b = 0`, and
     `W != 0 \/ b != 0 -> 1 <= N` (no free-lunch norm annihilation), contrasted with the split
     `D > 0` `(3, 2)` exception where `b = 1` yet `N = 0`.
   - Proves linear packets commute with Adams index multiplication and reproduce `(a, b) = (0, 1)`
     modulo `X^2 - P * X + Q`, while explicitly falsifying Frobenius-lift status (`2 * X - X^2`
     fails `X^3` mod `3` and multiplicativity).
2. **Single-Point `room525` Equivalence, Mixed-Level `235/21` Floor, & Exact `r_min` Coupling (`4` theorems):**
   - Collapses the 63-value period window of `TowerObstruction.room_period63_exact_equivalence_universal`
     to the SINGLE point `a = 525`: `(forall a >= 512, roomLHS d a <= u * a) <-> 1712 * d + 45 <= 21 * u`.
   - Extends the necessary binary-log slope `235 * t + 387 <= 21 * e` universally to arbitrary
     mixed-level integers `2^h <= m < 2^(h + 1)` by monotonic dyadic projection.
   - Proves the exact universal `r_min` ceiling coupling equivalence
     `(512 <= r /\ (r * j + 48 * (D + j) + 2) * (t + 2) <= r * D) <-> rMin <= r` whenever
     `(t + 2) * j < D`, plus unconditional infeasibility when `D <= (t + 2) * j`, verified sharply
     at row 0 (`rMin = 2194`, `r = 2193` fails, `r = 2194` passes).
3. **Schur-Complement Star-Budget Floor (`B * R >= 4`) & `GrowthTransfer` Bridge (`4` theorems):**
   - Proves `4 * a * b <= (a + b)^2` with exact equality iff `a = b`, plus the grounded-star
     unit-product counterexample `(q, q, q^(-2))` whose resistance `R < 2 / q` tends to `0`.
   - Proves the `GrowthTransfer` polynomial-threshold bridge from explicit `GrowthInput` (and
     provenance-aware `GrowthInputRealized` carrying `realizedAt m x`), together with a negative
     control proving uniformly degree-bounded families cannot satisfy `GrowthInput`.
   - Certifies the `s = 10` shaped-star counterfactual factor `40 / 121` shifts the `t = 0`
     intercept from `75` to `73` ONLY, leaving the leading binary-log slope `235/21` invariant.
4. **Certified Exact `F_5` `IsAuxiliary` Rank-Collapse Witness (`p = 5, m = 1, D = 1, M = 2`, `3` theorems):**
   - Encodes the exact `30 x 18` `F_5` joint centre-0 + centre-1 `IsAuxiliary` linear system on
     the `18` weight-`<= 10` monomials of `F_5[x_0, x_1]`, proving both the minimal RREF witness
     and the explicit Witt polynomial `(x^2 - x)_1` are nonzero kernel solutions annihilating all
     `30` equations mod `5`.
   - Certifies exact `rank = 9` and `ker_dim = 9` (`21`-row rank deficit `30 - 9 = 21`) via a
     9-row RREF basis spanning all `30` equations, an explicit `F_5`-invertible `4 x 4` subblock
     with `5` unit centre-0 rows giving `rank >= 9`, and `9` linearly independent kernel basis
     vectors spanning `w_vec = 2*K[1] + 3*K[3] + K[5] + 2*K[8] (mod 5)`.
   - Connects this finite-field rank-collapse witness to `OrdaRefinements.ParentFourPillarModel`
     (`IV_rate`) while keeping global analytic realization obligations explicitly open.
-/

namespace BareDefinition.S6Parent.GuidedFlow

open BareDefinition.S6Parent.Amplification
open BareDefinition.S6Parent.TowerObstruction
open BareDefinition.S6Parent.TriadIndependence
open BareDefinition.S6Parent.OrdaRefinements

/-! ### Pure-`Init` Arithmetic Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

private theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.mul_le_mul_left k hge) (Nat.not_le_of_gt h)

private theorem nat_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) :
    a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
    have hlt_mul : k * b < k * a := by
      have hm := Nat.mul_le_mul_left k (hlt : b + 1 ≤ a)
      rw [Nat.mul_succ] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hm
    exact absurd h (Nat.not_le_of_gt hlt_mul)

private theorem nat_pow_lt_pow_left_succ {a b : Nat} (h : b < a) (k : Nat) :
    b ^ (k + 1) < a ^ (k + 1) := by
  have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) h
  induction k with
  | zero =>
    rw [Nat.pow_one, Nat.pow_one]
    exact h
  | succ m ih =>
    rw [Nat.pow_succ b (m + 1), Nat.pow_succ a (m + 1)]
    have h1 : b ^ (m + 1) * b ≤ b ^ (m + 1) * a := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
    have h2 : b ^ (m + 1) * a < a ^ (m + 1) * a := Nat.mul_lt_mul_of_pos_right ih ha_pos
    exact Nat.lt_of_le_of_lt h1 h2

private theorem nat_le_of_pow_le_pow_left {q a b : Nat} (hq : 1 ≤ q) (h : a ^ q ≤ b ^ q) :
    a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
    have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
    rw [hq_eq] at h
    exact absurd h (Nat.not_le_of_gt (nat_pow_lt_pow_left_succ hlt (q - 1)))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hx
    | succ k =>
      change (0 : Int) < Int.ofNat ((k + 1) * (k + 1))
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc k =>
    change (0 : Int) < Int.ofNat ((k + 1) * (k + 1))
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))

private theorem int_mul_pos_of_pos_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | negSucc k => exact absurd (Int.lt_trans ha (Int.negSucc_lt_zero k)) (Int.lt_irrefl 0)
  | ofNat m =>
    cases m with
    | zero => exact absurd ha (by decide)
    | succ m' =>
      cases b with
      | negSucc k => exact absurd (Int.lt_trans hb (Int.negSucc_lt_zero k)) (Int.lt_irrefl 0)
      | ofNat n =>
        cases n with
        | zero => exact absurd hb (by decide)
        | succ n' =>
          change (0 : Int) < Int.ofNat ((m' + 1) * (n' + 1))
          exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos n'))

private theorem int_mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases a with
  | negSucc k => exact absurd (Int.lt_of_le_of_lt ha (Int.negSucc_lt_zero k)) (Int.lt_irrefl 0)
  | ofNat m =>
    cases b with
    | negSucc k => exact absurd (Int.lt_of_le_of_lt hb (Int.negSucc_lt_zero k)) (Int.lt_irrefl 0)
    | ofNat n =>
      change (0 : Int) ≤ Int.ofNat (m * n)
      exact Int.natCast_nonneg (m * n)

private theorem int_sq_eq_pow2 (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem int_pos_of_four_mul_pos {N : Int} (h : 0 < 4 * N) : 1 ≤ N := by
  cases N with
  | negSucc k =>
    have hle : 4 * Int.negSucc k ≤ 0 := by
      have h1 : 4 * Int.negSucc k = -(Int.ofNat (4 * (k + 1))) := by
        change (4 : Int) * -((k + 1 : Nat) : Int) = -(((4 * (k + 1) : Nat) : Int))
        rw [Int.mul_neg]
        rfl
      rw [h1]
      exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    exact absurd (Int.lt_of_lt_of_le h hle) (Int.lt_irrefl 0)
  | ofNat n =>
    cases n with
    | zero => exact absurd h (by decide)
    | succ k => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))

private theorem int_nonneg_of_four_mul_nonneg {N : Int} (h : 0 ≤ 4 * N) : 0 ≤ N := by
  cases N with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc k =>
    have hlt : 4 * Int.negSucc k < 0 := by
      have h1 : 4 * Int.negSucc k = -(Int.ofNat (4 * (k + 1))) := by
        change (4 : Int) * -((k + 1 : Nat) : Int) = -(((4 * (k + 1) : Nat) : Int))
        rw [Int.mul_neg]
        rfl
      rw [h1]
      have hp : (0 : Int) < Int.ofNat (4 * (k + 1)) :=
        Int.ofNat_lt.mpr (Nat.mul_pos (by decide : 0 < 4) (Nat.succ_pos k))
      have hneg := Int.add_lt_add_right hp (-(Int.ofNat (4 * (k + 1))))
      rw [Int.zero_add, Int.add_right_neg] at hneg
      exact hneg
    exact absurd (Int.lt_of_le_of_lt h hlt) (Int.lt_irrefl 0)

/-! ### 1. Unified Pell / Wave-Packet Conservation -/

/-- Wave-packet conservation statement: `W^2 - 4 * N = D * b^2`. -/
def PacketIdentityStatement : Prop :=
  ∀ P Q a b : Int,
    (2 * a + P * b) ^ 2 - 4 * (a * a + P * a * b + Q * b * b) = (P * P - 4 * Q) * b ^ 2

private theorem wave_packet_identity_core (P Q a b : Int) :
    (2 * a + P * b) * (2 * a + P * b) - 4 * (a * a + P * a * b + Q * b * b) =
    (P * P - 4 * Q) * (b * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul]
  have e1 : (2 * a) * (2 * a) = 4 * (a * a) := by
    have h4 : (2 : Int) * 2 = 4 := rfl
    have hre : (2 * a) * (2 * a) = (2 * 2) * (a * a) := by ac_rfl
    rw [hre, h4]
  have e2 : (2 * a) * (P * b) + (P * b) * (2 * a) = 4 * (P * a * b) := by
    have h1 : (2 * a) * (P * b) = 2 * (P * a * b) := by ac_rfl
    have h2 : (P * b) * (2 * a) = 2 * (P * a * b) := by ac_rfl
    rw [h1, h2, ← Int.add_mul]
    rfl
  have e3 : (P * b) * (P * b) = P * P * (b * b) := by ac_rfl
  have e4 : 4 * (Q * b * b) = 4 * Q * (b * b) := by ac_rfl
  rw [e1, e3, e4]
  have hgrp :
      4 * (a * a) + (2 * a) * (P * b) + ((P * b) * (2 * a) + P * P * (b * b)) =
      (4 * (a * a) + ((2 * a) * (P * b) + (P * b) * (2 * a))) + P * P * (b * b) := by ac_rfl
  rw [hgrp, e2]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add]
  have hre :
      4 * (a * a) + 4 * (P * a * b) + P * P * (b * b) +
        (-(4 * (a * a)) + -(4 * (P * a * b)) + -(4 * Q * (b * b))) =
      (4 * (a * a) + -(4 * (a * a))) + (4 * (P * a * b) + -(4 * (P * a * b))) +
        (P * P * (b * b) + -(4 * Q * (b * b))) := by ac_rfl
  rw [hre, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add]

/-- Theorem 1 (Unified Pell / Wave-Packet Conservation & Positive-Discriminant Cone Obstruction):
    (1) Proves `PacketIdentityStatement` universally for all `P, Q, a, b : Int`.
    (2) Connects directly to `Amplification.lucas_fundamental_identity_universal`: every Lucas
        level `(V_m, U_m)` satisfies `V_m^2 - (P^2 - 4 * Q) * U_m^2 = 4 * Q^m`, and setting
        `a = -Q * U_m`, `b = U_{m+1}` gives `2 * a + P * b = V_{m+1}` and `a^2 + P*a*b + Q*b^2 = Q^(m+1)`.
    (3) For any `P, Q` with positive discriminant `P^2 - 4 * Q > 0` and any nonzero signal `b != 0`,
        the intrinsic cone `W^2 <= 4 * N` FAILS strictly (`4 * N < W^2`). -/
theorem unified_pell_and_wave_packet_conservation_universal :
    PacketIdentityStatement ∧
    (∀ (P Q : Int) (m : Nat),
      lucasV P Q m * lucasV P Q m - (P * P - 4 * Q) * (lucasU P Q m * lucasU P Q m) =
        4 * Q ^ m) ∧
    (∀ P Q a b : Int,
      0 < P * P - 4 * Q → b ≠ 0 →
      4 * (a * a + P * a * b + Q * b * b) < (2 * a + P * b) ^ 2) := by
  refine ⟨fun P Q a b => ?_, lucas_fundamental_identity_universal, fun P Q a b hD hb => ?_⟩
  · rw [int_sq_eq_pow2, int_sq_eq_pow2]
    exact wave_packet_identity_core P Q a b
  · rw [int_sq_eq_pow2]
    have hcons := wave_packet_identity_core P Q a b
    have hpos : 0 < (P * P - 4 * Q) * (b * b) :=
      int_mul_pos_of_pos_pos hD (int_sq_pos_of_ne_zero hb)
    rw [← hcons] at hpos
    have hadd := Int.add_lt_add_right hpos (4 * (a * a + P * a * b + Q * b * b))
    rw [Int.zero_add, Int.sub_add_cancel] at hadd
    exact hadd

/-- Theorem 2 (Negative-Discriminant Norm Floor, Exact Annihilation Iff, & Split-Regime Exception):
    (1) Whenever `P^2 - 4 * Q < 0` (`D < 0` cone), for ALL `a, b : Int` with `W = 2 * a + P * b`
        and `N = a^2 + P * a * b + Q * b^2`:
        - `0 <= N`,
        - `N = 0 <-> (W = 0 /\ b = 0)` (no free-lunch cancellation),
        - `(W != 0 \/ b != 0) -> 1 <= N` (strict positive integer norm floor).
    (2) Split positive-discriminant exception at `(P, Q) = (3, 2)`: `(a, b) = (-2, 1)` gives
        nonzero signal `b = 1` yet norm `N = 0` (`X^2 - 2 * X` modulo `X^2 - 3 * X + 2`). -/
theorem negative_disc_norm_floor_and_annihilation_iff_universal :
    (∀ P Q a b : Int, P * P - 4 * Q < 0 →
      let W := 2 * a + P * b
      let N := a * a + P * a * b + Q * b * b
      0 ≤ N ∧
      (N = 0 ↔ W = 0 ∧ b = 0) ∧
      ((W ≠ 0 ∨ b ≠ 0) → 1 ≤ N)) ∧
    ((3 : Int) * 3 - 4 * 2 = 1 ∧
     (-2 : Int) * (-2) + 3 * (-2) * 1 + 2 * 1 * 1 = 0 ∧ (1 : Int) ≠ 0) := by
  refine ⟨fun P Q a b hD => ?_, by decide⟩
  have hcons := wave_packet_identity_core P Q a b
  have hnegD : 0 < 4 * Q - P * P := by
    have h1 := Int.add_lt_add_right hD (-(P * P - 4 * Q))
    rw [Int.add_right_neg, Int.zero_add, Int.neg_sub] at h1
    exact h1
  have h4N : 4 * (a * a + P * a * b + Q * b * b) =
      (2 * a + P * b) * (2 * a + P * b) + (4 * Q - P * P) * (b * b) := by
    have h1 : (P * P - 4 * Q) * (b * b) = -((4 * Q - P * P) * (b * b)) := by
      rw [← Int.neg_mul, Int.neg_sub]
    rw [h1] at hcons
    have h2 := congrArg (fun z => z + 4 * (a * a + P * a * b + Q * b * b) + (4 * Q - P * P) * (b * b)) hcons
    rw [Int.sub_add_cancel] at h2
    have hr : -((4 * Q - P * P) * (b * b)) + 4 * (a * a + P * a * b + Q * b * b) +
        (4 * Q - P * P) * (b * b) =
        4 * (a * a + P * a * b + Q * b * b) +
        ((4 * Q - P * P) * (b * b) + -((4 * Q - P * P) * (b * b))) := by ac_rfl
    rw [hr, Int.add_right_neg, Int.add_zero] at h2
    exact h2.symm
  have hWnn : 0 ≤ (2 * a + P * b) * (2 * a + P * b) := int_sq_nonneg _
  have hBnn : 0 ≤ (4 * Q - P * P) * (b * b) :=
    int_mul_nonneg_of_nonneg (Int.le_of_lt hnegD) (int_sq_nonneg b)
  have h4Nnn : 0 ≤ 4 * (a * a + P * a * b + Q * b * b) := by
    rw [h4N]
    exact Int.add_nonneg hWnn hBnn
  have hNnn : 0 ≤ a * a + P * a * b + Q * b * b := int_nonneg_of_four_mul_nonneg h4Nnn
  have hfloor : (2 * a + P * b ≠ 0 ∨ b ≠ 0) → 1 ≤ a * a + P * a * b + Q * b * b := by
    intro hne
    apply int_pos_of_four_mul_pos
    rw [h4N]
    cases hne with
    | inl hW =>
      have hp : 0 < (2 * a + P * b) * (2 * a + P * b) := int_sq_pos_of_ne_zero hW
      exact Int.lt_of_lt_of_le hp (by
        have ha := Int.add_le_add_left hBnn ((2 * a + P * b) * (2 * a + P * b))
        rw [Int.add_zero] at ha
        exact ha)
    | inr hb =>
      have hp : 0 < (4 * Q - P * P) * (b * b) :=
        int_mul_pos_of_pos_pos hnegD (int_sq_pos_of_ne_zero hb)
      exact Int.lt_of_lt_of_le hp (by
        have ha := Int.add_le_add_right hWnn ((4 * Q - P * P) * (b * b))
        rw [Int.zero_add] at ha
        exact ha)
  refine ⟨hNnn, ⟨?_, ?_⟩, hfloor⟩
  · intro hN0
    have hW0 : 2 * a + P * b = 0 := by
      cases hdec : decide (2 * a + P * b = 0) with
      | true => exact of_decide_eq_true hdec
      | false =>
        have h1 := hfloor (Or.inl (of_decide_eq_false hdec))
        rw [hN0] at h1
        exact absurd h1 (by decide)
    have hb0 : b = 0 := by
      cases hdec : decide (b = 0) with
      | true => exact of_decide_eq_true hdec
      | false =>
        have h1 := hfloor (Or.inr (of_decide_eq_false hdec))
        rw [hN0] at h1
        exact absurd h1 (by decide)
    exact ⟨hW0, hb0⟩
  · rintro ⟨hW0, hb0⟩
    have h4N0 : 4 * (a * a + P * a * b + Q * b * b) = 0 := by
      rw [h4N, hW0, hb0, Int.mul_zero, Int.mul_zero, Int.add_zero]
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) (by rw [Int.mul_zero]; exact h4N0)

/-- Remainder `(a, b)` of a linear combination of `X^k` modulo `X^2 - P * X + Q`:
    since `X^k = U_k * X - Q * U_{k-1}`, `a = -Q * sum c_k U_{k-1}` and `b = sum c_k U_k`. -/
def packetRem (P Q : Int) (coeffs : List (Int × Nat)) : Int × Int :=
  coeffs.foldl (fun acc ck =>
    let (a, b) := acc
    let (c, k) := ck
    match k with
    | 0 => (a + c, b)
    | k' + 1 => (a - c * Q * lucasU P Q k', b + c * lucasU P Q (k' + 1))) (0, 0)

/-- Theorem 3 (Wave-Packet Commutativity with Adams vs Frobenius-Lift Falsification):
    (1) Any polynomial packet `f(X) = X + (X^2 - P * X + Q)` has exact quotient remainder `(0, 1)`
        (matching `X` at both roots, so signal `b = 1`, trace `W = P`, norm `N = Q` universally!).
    (2) Linear combinations of Adams power indices commute with `psi^q` by index commutativity
        `k * q = q * k`.
    (3) Linear packets are NOT Frobenius lifts or ring homomorphisms: `T(X) = 2 * X - X^2` preserves
        `T(1) = 1` yet fails `T(X) == X^3 (mod 3)` at `X = 2` (`0 != 2 (mod 3)`) and fails
        multiplicativity `T(2 * 2) != T(2) * T(2)` (`-8 != 0`). -/
theorem wave_packet_commutes_with_adams_not_frob_lift :
    (∀ P Q : Int,
      packetRem P Q [(1, 2), (-P, 1), (Q, 0), (1, 1)] = (0, 1)) ∧
    (∀ (k q : Nat) (x : Int), (x ^ k) ^ q = (x ^ q) ^ k) ∧
    (let T := fun x : Int => 2 * x - x * x
     T 1 = 1 ∧ (T 2) % 3 ≠ (2 ^ 3 : Int) % 3 ∧ T (2 * 2) ≠ T 2 * T 2) := by
  refine ⟨fun P Q => ?_, fun k q x => ?_, by decide⟩
  · dsimp [packetRem, List.foldl, lucasU, lucasPairU]
    rw [Int.mul_zero, Int.mul_zero, Int.mul_one, Int.mul_one, Int.mul_one,
        Int.zero_sub, Int.sub_zero, Int.sub_zero, Int.zero_add, Int.one_mul, Int.one_mul]
    have ha : -Q + Q = 0 := by rw [Int.add_comm]; exact Int.add_right_neg Q
    have hb : P + -P + 1 = 1 := by rw [Int.add_right_neg, Int.zero_add]
    rw [Int.mul_zero, Int.sub_zero, ha, hb]
  · rw [← Int.pow_mul, ← Int.pow_mul, Nat.mul_comm]

/-! ### 2. Single-Point `room525`, Ray-Independent Mixed-Level `235/21` Floor, & `r_min` Coupling -/

/-- Single-point `a = 525` characterization of the unbounded room inequality. -/
def Room525Statement : Prop :=
  ∀ d u : Nat,
    (∀ a : Nat, 512 ≤ a → roomLHS d a ≤ u * a) ↔ 1712 * d + 45 ≤ 21 * u

/-- Theorem 4 (Single-Point `room525` Exact Equivalence):
    Pure-`Init` proof collapsing the entire unbounded room inequality `forall a >= 512, roomLHS d a <= u * a`
    (and the 63-value period window of `TowerObstruction.room_period63_exact_equivalence_universal`)
    to the single linear inequality `1712 * d + 45 <= 21 * u`, equivalent to the SINGLE test point
    `a = 525`! -/
theorem room525_single_point_exact_equivalence_universal :
    Room525Statement ∧
    (∀ d u : Nat, roomLHS d 525 ≤ u * 525 ↔ 1712 * d + 45 ≤ 21 * u) := by
  have h525_eval : ∀ d : Nat, roomLHS d 525 = 25 * (1712 * d) + 1116 := by
    intro d
    unfold roomLHS
    have hdiv : 33 * d * 525 / 63 = 275 * d := by
      have hmul : 33 * d * 525 = 63 * (275 * d) := by
        have h1 : 33 * d * 525 = (33 * 525) * d := by ac_rfl
        have h2 : 63 * (275 * d) = (63 * 275) * d := by ac_rfl
        rw [h1, h2]
      rw [hmul, Nat.mul_div_right _ (by decide : 0 < 63)]
    rw [hdiv, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have e1 : 48 * d * 525 = 25200 * d := by
      have h1 : 48 * d * 525 = (48 * 525) * d := by ac_rfl
      exact h1
    have e2 : 64 * (275 * d) = 17600 * d := by
      have h1 : 64 * (275 * d) = (64 * 275) * d := by ac_rfl
      exact h1
    have e3 : 25200 * d + 17600 * d = 25 * (1712 * d) := by
      rw [← Nat.add_mul]
      have h1 : 25 * (1712 * d) = (25 * 1712) * d := by ac_rfl
      rw [h1]
    rw [e1, e2]
    have hre : 25200 * d + 2 * 525 + 2 + (17600 * d + 64) =
        (25200 * d + 17600 * d) + (2 * 525 + 2 + 64) := by ac_rfl
    rw [hre, e3]
  have h525_iff : ∀ d u : Nat, roomLHS d 525 ≤ u * 525 ↔ 1712 * d + 45 ≤ 21 * u := by
    intro d u
    rw [h525_eval d]
    have hrhs : u * 525 = 25 * (21 * u) := by
      have h1 : u * 525 = (25 * 21) * u := by ac_rfl
      rw [h1, Nat.mul_assoc]
    rw [hrhs]
    constructor
    · intro hle
      have hlt : 25 * (1712 * d + 44) < 25 * (21 * u) := by
        have hstep : 25 * (1712 * d + 44) < 25 * (1712 * d) + 1116 := by
          rw [Nat.mul_add]
          exact Nat.add_lt_add_left (by decide : 25 * 44 < 1116) _
        exact Nat.lt_of_lt_of_le hstep hle
      exact nat_lt_of_mul_lt_mul_left hlt
    · intro hle
      have hm := Nat.mul_le_mul_left 25 hle
      rw [Nat.mul_add] at hm
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 1116 ≤ 25 * 45) _) hm
  refine ⟨fun d u => ?_, h525_iff⟩
  constructor
  · intro hall
    exact (h525_iff d u).mp (hall 525 (by decide))
  · intro h a ha
    apply nat_le_of_mul_le_mul_left (by decide : 0 < 63)
    have h1 : 63 * roomLHS d a ≤ 5136 * d * a + 126 * a + 4158 := by
      unfold roomLHS
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hdiv_le : 63 * (33 * d * a / 63) ≤ 33 * d * a := Nat.mul_div_le (33 * d * a) 63
      have h64 : 63 * (64 * (33 * d * a / 63)) ≤ 2112 * d * a := by
        have hre1 : 63 * (64 * (33 * d * a / 63)) = 64 * (63 * (33 * d * a / 63)) := by ac_rfl
        have hre2 : 64 * (33 * d * a) = 2112 * d * a := by
          have hx : 64 * (33 * d * a) = (64 * 33) * d * a := by ac_rfl
          exact hx
        rw [hre1, ← hre2]
        exact Nat.mul_le_mul_left 64 hdiv_le
      have h48 : 63 * ((48 * d + 2) * a) = 3024 * d * a + 126 * a := by
        rw [Nat.add_mul, Nat.mul_add]
        have hx1 : 63 * (48 * d * a) = (63 * 48) * d * a := by ac_rfl
        have hx2 : 63 * (2 * a) = (63 * 2) * a := by ac_rfl
        rw [hx1, hx2]
      rw [h48]
      have hcomb := Nat.add_le_add_left h64 (3024 * d * a + 126 * a + 63 * 2)
      have hcomb2 := Nat.add_le_add_right hcomb (63 * 64)
      have hl_re :
          3024 * d * a + 126 * a + 63 * 2 + (63 * (64 * (33 * d * a / 63)) + 63 * 64) =
          3024 * d * a + 126 * a + 63 * 2 + 63 * (64 * (33 * d * a / 63)) + 63 * 64 := by
        ac_rfl
      have hr_re :
          3024 * d * a + 126 * a + 63 * 2 + 2112 * d * a + 63 * 64 =
          ((3024 * d * a + 2112 * d * a) + 126 * a) + (63 * 2 + 63 * 64) := by ac_rfl
      have h5136 : 3024 * d * a + 2112 * d * a = 5136 * d * a := by
        have hx1 : 3024 * d * a + 2112 * d * a = (3024 + 2112) * d * a := by
          rw [Nat.add_mul, Nat.add_mul]
        exact hx1
      rw [hl_re]
      exact Nat.le_trans hcomb2 (by rw [hr_re, h5136]; exact Nat.le_refl _)
    have h9a : 4158 ≤ 9 * a :=
      Nat.le_trans (by decide : 4158 ≤ 9 * 512) (Nat.mul_le_mul_left 9 ha)
    have h2 : 5136 * d * a + 126 * a + 4158 ≤ (3 * (1712 * d + 45)) * a := by
      have hadd := Nat.add_le_add_left h9a (5136 * d * a + 126 * a)
      have heq : 5136 * d * a + 126 * a + 9 * a = (3 * (1712 * d + 45)) * a := by
        rw [Nat.mul_add, Nat.add_mul]
        have hx1 : 3 * (1712 * d) * a = (3 * 1712) * d * a := by ac_rfl
        have hx2 : 126 * a + 9 * a = (126 + 9) * a := (Nat.add_mul 126 9 a).symm
        rw [hx1, Nat.add_assoc, hx2]
      rw [heq] at hadd
      exact hadd
    have h3 : (3 * (1712 * d + 45)) * a ≤ 63 * (u * a) := by
      have hm := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 3 h)
      have hr : 3 * (21 * u) * a = 63 * (u * a) := by
        have hx : 3 * (21 * u) * a = (3 * 21) * (u * a) := by ac_rfl
        exact hx
      rw [hr] at hm
      exact hm
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Ray-independent mixed-level binary-log slope statement for any `2^h <= m < 2^(h + 1)`. -/
def MixedLowerStatement : Prop :=
  ∀ t d u b h m n e : Nat,
    let D := certD d h
    let j := certJ d u
    let r := b * D
    1 ≤ d → 1 ≤ b → 1 ≤ n →
    2 ^ h ≤ m → m < 2 ^ (h + 1) →
    1712 * d + 45 ≤ 21 * u →
    (t + 2) * (r * j + 48 * (D + j) + 2) ≤ r * D →
    n * (2 * m + 7) * certK * r * (m + 1) ≤ 2 ^ e →
    235 * t + 387 ≤ 21 * e

/-- Theorem 5 (Ray-Independent Mixed-Level `235/21` Binary-Log Floor):
    For ANY mixed-level integer `m` with `2^h <= m < 2^(h + 1)`, monotonic dyadic projection
    `2^h <= m` forces `certProd d b h n <= 2^e` and `235 * t + 387 <= 21 * e` identically,
    proving the `235/21` slope floor is independent of the choice of prime path or step order. -/
theorem mixed_ray_independent_235_over_21_floor_universal :
    MixedLowerStatement ∧
    (∀ d b h m n e : Nat,
      2 ^ h ≤ m →
      n * (2 * m + 7) * certK * certR b d h * (m + 1) ≤ 2 ^ e →
      certProd d b h n ≤ 2 ^ e) := by
  have hproj : ∀ d b h m n e : Nat,
      2 ^ h ≤ m →
      n * (2 * m + 7) * certK * certR b d h * (m + 1) ≤ 2 ^ e →
      certProd d b h n ≤ 2 ^ e := by
    intro d b h m n e hm hp
    unfold certProd
    have hf1 : 2 * 2 ^ h + 7 ≤ 2 * m + 7 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 7
    have hf2 : 2 ^ h + 1 ≤ m + 1 := Nat.add_le_add_right hm 1
    have hstep1 := Nat.mul_le_mul_left n hf1
    have hstep2 := Nat.mul_le_mul_right certK hstep1
    have hstep3 := Nat.mul_le_mul_right (certR b d h) hstep2
    have hstep4 := Nat.mul_le_mul hstep3 hf2
    exact Nat.le_trans hstep4 hp
  refine ⟨?_, hproj⟩
  intro t d u b h m n e D j r hd hb hn hm _ hroom21 hslope hprod
  have hroom63 : 5136 * d + 126 ≤ 63 * u := by
    have hm3 := Nat.mul_le_mul_left 3 hroom21
    have hl : 3 * (1712 * d + 45) = 5136 * d + 135 := by
      rw [Nat.mul_add]
      have hx : 3 * (1712 * d) = (3 * 1712) * d := by ac_rfl
      rw [hx]
    have hr : 3 * (21 * u) = 63 * u := by
      have hx : 3 * (21 * u) = (3 * 21) * u := by ac_rfl
      exact hx
    rw [hl, hr] at hm3
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 126 ≤ 135) (5136 * d)) hm3
  have hbase : certProd d b h n ≤ 2 ^ e := hproj d b h m n e hm hprod
  have hslope' : (certR b d h * certJ d u + 48 * (certD d h + certJ d u) + 2) * (t + 2) ≤
      certR b d h * certD d h := by
    rw [Nat.mul_comm]
    exact hslope
  exact (necessary_binary_log_slope_235_over_21_universal t d u b h n e
    hd hb hn hroom63 hslope' hbase).2.2.1

/-- Exact ceiling threshold `r_min(t, D, j)` for the slope inequality with `512 <= r`. -/
def rMinBound (t D j : Nat) : Nat :=
  let den := D - (t + 2) * j
  let num := (t + 2) * (48 * (D + j) + 2)
  let rCeil := (num + den - 1) / den
  if 512 ≤ rCeil then rCeil else 512

private theorem nat_ceil_div_le_iff {num den r : Nat} (hden : 1 ≤ den) :
    (num + den - 1) / den ≤ r ↔ num ≤ r * den := by
  have hden_pos : 0 < den := Nat.lt_of_lt_of_le (by decide : 0 < 1) hden
  have hsub_add : num + (den - 1) = num + den - 1 := (Nat.add_sub_assoc hden num).symm
  constructor
  · intro hle
    let q := (num + den - 1) / den
    let rem := (num + den - 1) % den
    have hdm : den * q + rem = num + den - 1 := Nat.div_add_mod (num + den - 1) den
    have hrem : rem ≤ den - 1 := by
      have hlt : rem < (den - 1) + 1 := by
        rw [Nat.sub_add_cancel hden]
        exact Nat.mod_lt (num + den - 1) hden_pos
      exact Nat.le_of_lt_succ hlt
    have hstep : num + (den - 1) ≤ den * r + (den - 1) := by
      rw [hsub_add, ← hdm]
      exact Nat.add_le_add (Nat.mul_le_mul_left den hle) hrem
    have hres := Nat.le_of_add_le_add_right hstep
    rw [Nat.mul_comm] at hres
    exact hres
  · intro hle
    have hlt : num + den - 1 < den * (r + 1) := by
      rw [← hsub_add, Nat.mul_succ, Nat.mul_comm den r]
      have h1 : num + (den - 1) ≤ r * den + (den - 1) := Nat.add_le_add_right hle (den - 1)
      have h2 : den - 1 < den := Nat.sub_lt hden_pos (by decide : 0 < 1)
      exact Nat.lt_of_le_of_lt h1 (Nat.add_lt_add_left h2 (r * den))
    have hmul : den * ((num + den - 1) / den) < den * (r + 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_div_le (num + den - 1) den) hlt
    exact Nat.le_of_lt_succ (nat_lt_of_mul_lt_mul_left hmul)

/-- Theorem 6 (Exact Universal `r_min` Ceiling Coupling & Infeasibility Wall):
    For EVERY `t, D, j : Nat`:
    (1) If `D <= (t + 2) * j`, NO `r : Nat` satisfies `(r * j + 48 * (D + j) + 2) * (t + 2) <= r * D`.
    (2) If `(t + 2) * j < D`, then for EVERY `r : Nat`:
        `(512 <= r /\ (r * j + 48 * (D + j) + 2) * (t + 2) <= r * D) <-> rMinBound t D j <= r`. -/
theorem r_min_exact_ceiling_coupling_iff_universal (t D j : Nat) :
    (D ≤ (t + 2) * j →
      ∀ r : Nat, ¬ ((r * j + 48 * (D + j) + 2) * (t + 2) ≤ r * D)) ∧
    ((t + 2) * j < D →
      ∀ r : Nat,
        (512 ≤ r ∧ (r * j + 48 * (D + j) + 2) * (t + 2) ≤ r * D) ↔
        rMinBound t D j ≤ r) := by
  have hexp : ∀ r : Nat,
      (r * j + 48 * (D + j) + 2) * (t + 2) =
      r * ((t + 2) * j) + (t + 2) * (48 * (D + j) + 2) := by
    intro r
    rw [Nat.add_assoc (r * j), Nat.add_mul]
    congr 1 <;> ac_rfl
  constructor
  · intro hDle r hslope
    rw [hexp r] at hslope
    have hpos : 0 < (t + 2) * (48 * (D + j) + 2) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h1 : r * D ≤ r * ((t + 2) * j) := Nat.mul_le_mul_left r hDle
    have h2 : r * D < r * ((t + 2) * j) + (t + 2) * (48 * (D + j) + 2) :=
      Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right hpos)
    exact absurd hslope (Nat.not_le_of_gt h2)
  · intro hDlt r
    have hden_ge1 : 1 ≤ D - (t + 2) * j := by
      have h1 : (t + 2) * j + 1 ≤ D := hDlt
      have h2 := Nat.sub_le_sub_right h1 ((t + 2) * j)
      rw [Nat.add_sub_cancel_left] at h2
      exact h2
    have hD_split : D = (t + 2) * j + (D - (t + 2) * j) :=
      (Nat.add_sub_of_le (Nat.le_of_lt hDlt)).symm
    have hslope_iff :
        (r * j + 48 * (D + j) + 2) * (t + 2) ≤ r * D ↔
        (t + 2) * (48 * (D + j) + 2) ≤ r * (D - (t + 2) * j) := by
      rw [hexp r]
      have hmul : r * D = r * ((t + 2) * j) + r * (D - (t + 2) * j) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hDlt)]
      rw [hmul]
      exact ⟨Nat.le_of_add_le_add_left, fun h => Nat.add_le_add_left h (r * ((t + 2) * j))⟩
    rw [hslope_iff, ← nat_ceil_div_le_iff hden_ge1]
    unfold rMinBound
    dsimp only
    cases hcmp : decide (512 ≤ ((t + 2) * (48 * (D + j) + 2) + (D - (t + 2) * j) - 1) / (D - (t + 2) * j)) with
    | true =>
      have hge := of_decide_eq_true hcmp
      rw [ite_eq_left hge]
      exact ⟨fun h => h.2, fun h => ⟨Nat.le_trans hge h, h⟩⟩
    | false =>
      have hnot := of_decide_eq_false hcmp
      have hlt : ((t + 2) * (48 * (D + j) + 2) + (D - (t + 2) * j) - 1) / (D - (t + 2) * j) ≤ 512 :=
        Nat.le_of_lt (Nat.lt_of_not_le hnot)
      rw [ite_eq_right hnot]
      exact ⟨fun h => h.1, fun h => ⟨h, Nat.le_trans hlt h⟩⟩

/-- Theorem 7 (Exact Row-0 Sharpness `rMin = 2194` & Infeasible Boundary Control):
    At row 0 `(t = 0, D = 2304, j = 1078)`: `rMinBound 0 2304 1078 = 2194 <= 2304`, `r = 2193`
    fails the slope inequality while `r = 2194` passes; at the boundary `D = 2156 = 2 * 1078`,
    no `r : Nat` is feasible. -/
theorem r_min_row0_sharp_and_infeasible_witnesses :
    rMinBound 0 2304 1078 = 2194 ∧
    2194 ≤ 2304 ∧
    ¬ ((2193 * 1078 + 48 * (2304 + 1078) + 2) * 2 ≤ 2193 * 2304) ∧
    ((2194 * 1078 + 48 * (2304 + 1078) + 2) * 2 ≤ 2194 * 2304) ∧
    (∀ r : Nat, ¬ ((r * 1078 + 48 * (2156 + 1078) + 2) * 2 ≤ r * 2156)) :=
  ⟨by decide, by decide, by decide, by decide,
    (r_min_exact_ceiling_coupling_iff_universal 0 2156 1078).1 (by decide)⟩

/-! ### 3. Schur-Complement Star-Budget Floor (`B * R >= 4`) & `GrowthTransfer` Bridge -/

/-- Cleared-denominator Schur-complement star-budget floor `B * R >= 4`. -/
def StarBudgetStatement : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → 4 * a * b ≤ (a + b) ^ 2

private theorem nat_sum_sq_eq_four_mul_add_diff_sq {x y : Nat} (h : x ≤ y) :
    (x + y) ^ 2 = 4 * x * y + (y - x) ^ 2 := by
  have hstep : ∀ z : Nat, (x + (x + z)) ^ 2 = 4 * x * (x + z) + z ^ 2 := by
    intro z
    rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add (4 * x)]
    have e4x : 4 * x * x = x * x + x * x + (x * x + x * x) := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul]
    have e4z : 4 * x * z = x * z + x * z + (x * z + x * z) := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul]
    have ezx : z * x = x * z := Nat.mul_comm z x
    rw [e4x, e4z, ezx]
    ac_rfl
  have hz := hstep (y - x)
  rw [Nat.add_sub_of_le h] at hz
  exact hz

/-- Theorem 8 (Schur-Complement Star-Budget Floor `B * R >= 4`, Sharp Equality Iff `a = b`, &
    Grounded-Star Unit-Product Divergence):
    (1) `StarBudgetStatement`: for ALL `a, b > 0`, `4 * a * b <= (a + b)^2` (attaining `B * R = 4`
        at the uniform aggregate split `a = b`).
    (2) Exact equality characterization: `(a + b)^2 = 4 * a * b <-> a = b`.
    (3) Unit-product topology divergence: with `s = 2` grounded leaves `(a, g1, g2) = (q, q, 1 / q^2)`
        (`a * g1 * g2 = 1`), the exact resistance `R = 1/q + 1/(q + 1/q^2) = (2*q^3 + 1)/(q*(q^3 + 1))`
        satisfies `q * R < 2` (`2 * q^3 + 1 < 2 * (q^3 + 1)`) for EVERY `q >= 1` (`inf R = 0`)! -/
theorem schur_star_budget_floor_four_and_equality_iff_universal :
    StarBudgetStatement ∧
    (∀ a b : Nat, (a + b) ^ 2 = 4 * a * b ↔ a = b) ∧
    (∀ q : Nat, 1 ≤ q → 2 * q ^ 3 + 1 < 2 * (q ^ 3 + 1)) := by
  have hle : ∀ a b : Nat, 4 * a * b ≤ (a + b) ^ 2 := by
    intro a b
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      rw [nat_sum_sq_eq_four_mul_add_diff_sq (Nat.le_of_lt hlt)]
      exact Nat.le_add_right _ _
    | inr hge =>
      rw [Nat.add_comm a b, Nat.mul_right_comm 4 a b, nat_sum_sq_eq_four_mul_add_diff_sq hge]
      exact Nat.le_add_right _ _
  refine ⟨fun a b _ _ => hle a b, fun a b => ?_, fun q _ => ?_⟩
  · constructor
    · intro heq
      cases Nat.lt_or_ge a b with
      | inl hlt =>
        rw [nat_sum_sq_eq_four_mul_add_diff_sq (Nat.le_of_lt hlt)] at heq
        have hz : (b - a) ^ 2 = 0 := by
          have h1 : 4 * a * b + (b - a) ^ 2 = 4 * a * b + 0 := by rw [Nat.add_zero]; exact heq
          exact Nat.add_left_cancel h1
        have hpos : 0 < b - a := Nat.sub_pos_of_lt hlt
        rw [Nat.pow_two] at hz
        exact absurd hz (Nat.mul_ne_zero (Nat.ne_of_gt hpos) (Nat.ne_of_gt hpos))
      | inr hge =>
        cases Nat.lt_or_eq_of_le hge with
        | inr hba => exact hba.symm
        | inl hlt =>
          rw [Nat.add_comm a b, Nat.mul_right_comm 4 a b,
              nat_sum_sq_eq_four_mul_add_diff_sq (Nat.le_of_lt hlt)] at heq
          have hz : (a - b) ^ 2 = 0 := by
            have h1 : 4 * b * a + (a - b) ^ 2 = 4 * b * a + 0 := by rw [Nat.add_zero]; exact heq
            exact Nat.add_left_cancel h1
          have hpos : 0 < a - b := Nat.sub_pos_of_lt hlt
          rw [Nat.pow_two] at hz
          exact absurd hz (Nat.mul_ne_zero (Nat.ne_of_gt hpos) (Nat.ne_of_gt hpos))
    · intro hab
      rw [hab, Nat.pow_two, Nat.add_mul, Nat.mul_add]
      have h4 : 4 * b * b = b * b + b * b + (b * b + b * b) := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul]
      rw [h4]
  · rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left (by decide : 1 < 2) (2 * q ^ 3)

/-- Priced numerical certificate row `(D, j, b, bill)` with positivity & range floor `512 <= b * D`. -/
structure PricedRow where
  D : Nat
  j : Nat
  b : Nat
  bill : Nat
  hj : 1 ≤ j
  hb : 1 ≤ b
  hz : 1 ≤ bill
  hr : 512 ≤ b * D

/-- Full slope clearing predicate at target `T = t + 2`, including both `48*(D + j)` and `+ 2`. -/
def Clears (x : PricedRow) (T : Nat) : Prop :=
  let r := x.b * x.D
  T * (r * x.j + 48 * (x.D + x.j) + 2) ≤ r * x.D

/-- Existence of a valid priced row clearing `T` within total threshold `X`. -/
def Hit (valid : PricedRow → Prop) (X T : Nat) : Prop :=
  ∃ x : PricedRow, valid x ∧ x.bill ≤ X ∧ Clears x T

/-- Polynomial-threshold degree-growth hypothesis at the numerical interface. -/
def GrowthInput (valid : PricedRow → Prop) (C k q m0 : Nat) : Prop :=
  ∀ m : Nat, m0 ≤ m →
    ∃ x : PricedRow, valid x ∧ x.bill ≤ C * m ^ k ∧ (x.j + 97) ^ q * m ≤ x.D ^ q

/-- Provenance-aware strengthening requiring the witness `x` to be realized at the SAME index `m`. -/
def GrowthInputRealized (realizedAt : Nat → PricedRow → Prop) (C k q m0 : Nat) : Prop :=
  ∀ m : Nat, m0 ≤ m →
    ∃ x : PricedRow, realizedAt m x ∧ x.bill ≤ C * m ^ k ∧ (x.j + 97) ^ q * m ≤ x.D ^ q

/-- Polynomial-threshold transfer statement from `GrowthInput`. -/
def GrowthTransferStatement : Prop :=
  ∀ (valid : PricedRow → Prop) (C k q m0 : Nat),
    1 ≤ C → 1 ≤ k → 1 ≤ q → GrowthInput valid C k q m0 →
    ∀ T : Nat, 2 ≤ T → m0 ≤ T ^ q →
      Hit valid (C * T ^ (q * k)) T

/-- Theorem 9 (Pure-`Init` `GrowthTransfer` Polynomial-Threshold Bridge & Provenance-Aware Variant):
    Proves `GrowthTransferStatement` cleanly with zero `Classical.choice` and zero `Quot.sound`,
    plus the exact provenance-aware corollary under `GrowthInputRealized`. -/
theorem growth_transfer_bridge_universal :
    GrowthTransferStatement ∧
    (∀ (realizedAt : Nat → PricedRow → Prop) (C k q m0 : Nat),
      1 ≤ C → 1 ≤ k → 1 ≤ q → GrowthInputRealized realizedAt C k q m0 →
      ∀ T : Nat, 2 ≤ T → m0 ≤ T ^ q →
        Hit (fun x => realizedAt (T ^ q) x) (C * T ^ (q * k)) T) := by
  have hcore : ∀ (P : PricedRow → Prop) (C k q T : Nat),
      1 ≤ q → 2 ≤ T →
      (∃ x : PricedRow, P x ∧ x.bill ≤ C * (T ^ q) ^ k ∧ (x.j + 97) ^ q * T ^ q ≤ x.D ^ q) →
      Hit P (C * T ^ (q * k)) T := by
    intro P C k q T hq hT hex
    rcases hex with ⟨x, hx, hc, hg⟩
    rw [← Nat.pow_mul] at hc
    refine ⟨x, hx, hc, ?_⟩
    rw [← Nat.mul_pow] at hg
    have hD : (x.j + 97) * T ≤ x.D := nat_le_of_pow_le_pow_left hq hg
    have hj_le_D : x.j ≤ x.D := by
      have h1 : x.j * 1 ≤ (x.j + 97) * T :=
        Nat.mul_le_mul (Nat.le_add_right x.j 97) (Nat.le_trans (by decide : 1 ≤ 2) hT)
      rw [Nat.mul_one] at h1
      exact Nat.le_trans h1 hD
    have h2_le_D : 2 ≤ x.D := by
      have h1 : 2 ≤ (x.j + 97) * T :=
        Nat.le_trans (by decide : 2 ≤ 97 * 2) (Nat.mul_le_mul (Nat.le_add_left 97 x.j) hT)
      exact Nat.le_trans h1 hD
    have hr_ge_D : x.D ≤ x.b * x.D := by
      have h := Nat.mul_le_mul_right x.D x.hb
      rw [Nat.one_mul] at h
      exact h
    have hcost : 48 * (x.D + x.j) + 2 ≤ (x.b * x.D) * 97 := by
      have hsum : x.D + x.j ≤ x.D + x.D := Nat.add_le_add_left hj_le_D x.D
      have h48 : 48 * (x.D + x.j) + 2 ≤ 48 * (x.D + x.D) + x.D :=
        Nat.add_le_add (Nat.mul_le_mul_left 48 hsum) h2_le_D
      have h97 : 48 * (x.D + x.D) + x.D = 97 * x.D := by
        rw [Nat.mul_add]
        have hx : 48 * x.D + 48 * x.D + x.D = (48 + 48 + 1) * x.D := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        exact hx
      rw [h97] at h48
      have hmul := Nat.mul_le_mul_left 97 hr_ge_D
      rw [Nat.mul_comm 97 (x.b * x.D)] at hmul
      exact Nat.le_trans h48 hmul
    unfold Clears
    dsimp only
    have hstep1 : (x.b * x.D) * x.j + 48 * (x.D + x.j) + 2 ≤
        (x.b * x.D) * x.j + (x.b * x.D) * 97 := by
      rw [Nat.add_assoc ((x.b * x.D) * x.j)]
      exact Nat.add_le_add_left hcost _
    have hstep2 := Nat.mul_le_mul_left T hstep1
    have hre : T * ((x.b * x.D) * x.j + (x.b * x.D) * 97) =
        (x.b * x.D) * ((x.j + 97) * T) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [hre] at hstep2
    exact Nat.le_trans hstep2 (Nat.mul_le_mul_left (x.b * x.D) hD)
  refine ⟨fun valid C k q m0 _ _ hq inp T hT hm => ?_,
          fun realizedAt C k q m0 _ _ hq inp T hT hm => ?_⟩
  · exact hcore valid C k q T hq hT (inp (T ^ q) hm)
  · exact hcore (fun x => realizedAt (T ^ q) x) C k q T hq hT (inp (T ^ q) hm)

/-- Theorem 10 (Negative Control: Uniformly Degree-Bounded Families Cannot Trigger `GrowthTransfer`):
    For ANY `valid : PricedRow -> Prop` with a uniform degree cap `forall x, valid x -> x.D <= Dmax`,
    NO constants `C, k, q, m0` with `1 <= q` can satisfy `GrowthInput valid C k q m0`. -/
theorem constant_degree_cannot_trigger_growth_transfer (valid : PricedRow → Prop)
    (Dmax C k q m0 : Nat) (_hq : 1 ≤ q)
    (hcap : ∀ x : PricedRow, valid x → x.D ≤ Dmax) :
    ¬ GrowthInput valid C k q m0 := by
  intro hinp
  let m := m0 + Dmax ^ q + 1
  have hm : m0 ≤ m := Nat.le_trans (Nat.le_add_right m0 (Dmax ^ q)) (Nat.le_add_right _ 1)
  rcases hinp m hm with ⟨x, hx, _, hgrow⟩
  have hDx : x.D ^ q ≤ Dmax ^ q := Nat.pow_le_pow_left (hcap x hx) q
  have hbase : 1 ≤ (x.j + 97) ^ q :=
    Nat.one_le_pow q (x.j + 97) (Nat.lt_of_lt_of_le (by decide : 0 < 97) (Nat.le_add_left 97 x.j))
  have hm_le : m ≤ (x.j + 97) ^ q * m := by
    have h := Nat.mul_le_mul_right m hbase
    rw [Nat.one_mul] at h
    exact h
  have hlt : Dmax ^ q < m :=
    Nat.lt_of_le_of_lt (Nat.le_add_left (Dmax ^ q) m0) (Nat.lt_succ_self (m0 + Dmax ^ q))
  have hbad := Nat.lt_of_lt_of_le hlt (Nat.le_trans hm_le (Nat.le_trans hgrow hDx))
  exact Nat.lt_irrefl _ hbad

/-- Theorem 11 (Shaped-Star `s = 10` Counterfactual `40 / 121`: Intercept `75 -> 73` ONLY, Slope Unchanged):
    (1) Feeding the `s = 10` shaped-star ratio `40 / 121` into the `t = 0` threshold lowers the
        row-0 product from `(2^74, 2^75)` into `(2^72, 2^73)` (intercept `75 -> 73`).
    (2) Universally, rescaling the threshold product by ANY fixed rational `p / q` with `p >= 1`
        and `q <= 2^s` (`p * certProd <= q * 2^e`) lowers `e` by at most `s` (`235 * t + 387 <= 21 * (e + s)`),
        leaving the leading binary-log slope `235/21` completely invariant! -/
theorem shaped_star_intercept_shift_vs_unchanged_slope :
    (121 * 2 ^ 72 < 40 * 2 ^ 74 ∧
     40 * certProd 12 1 9 19 < 121 * 2 ^ 73 ∧
     121 * 2 ^ 72 < 40 * certProd 12 1 9 19) ∧
    (∀ t d u b l n e p q s : Nat,
      1 ≤ d → 1 ≤ b → 1 ≤ n → 1 ≤ p → q ≤ 2 ^ s →
      5136 * d + 126 ≤ 63 * u →
      (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * (t + 2) ≤
        certR b d l * certD d l →
      p * certProd d b l n ≤ q * 2 ^ e →
      235 * t + 387 ≤ 21 * (e + s)) := by
  refine ⟨by decide, fun t d u b l n e p q s hd hb hn hp hqs hroom hslope hscaled => ?_⟩
  have hthresh : certProd d b l n ≤ 2 ^ (e + s) := by
    have h1 : certProd d b l n ≤ p * certProd d b l n := by
      have h := Nat.mul_le_mul_right (certProd d b l n) hp
      rw [Nat.one_mul] at h
      exact h
    have h2 : q * 2 ^ e ≤ 2 ^ s * 2 ^ e := Nat.mul_le_mul_right (2 ^ e) hqs
    have hpow : 2 ^ s * 2 ^ e = 2 ^ (e + s) := by
      rw [Nat.mul_comm, ← Nat.pow_add]
    rw [hpow] at h2
    exact Nat.le_trans h1 (Nat.le_trans hscaled h2)
  exact (necessary_binary_log_slope_235_over_21_universal t d u b l n (e + s)
    hd hb hn hroom hslope hthresh).2.2.1

/-! ### 4. Certified Exact `F_5` `IsAuxiliary` Rank-Collapse Witness (`p = 5, m = 1, D = 1, M = 2`) -/

/-- Exact 18 monomials `(a0, a1)` of weight `a0 + 5 * a1 <= 10` in `F_5[x_0, x_1]`. -/
def f5Monoms : List (Nat × Nat) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1), (6, 0), (1, 1),
   (7, 0), (2, 1), (8, 0), (3, 1), (9, 0), (4, 1), (10, 0), (5, 1), (0, 2)]

/-- Exact 15 sparse centre-0 equations of `IsAuxiliary` over `F_5` (`m = 1, D = 1, M = 2`). -/
def f5M0 : List (List (Nat × Nat)) :=
  [[(0, 1)], [(0, 1)], [(0, 1)],
   [(1, 1)], [(1, 1)], [(1, 1)],
   [(2, 1)], [(2, 1)], [(2, 1)],
   [(3, 1)], [(3, 1)],
   [(17, 1)], [(17, 4)], [(17, 4)], [(17, 1)]]

/-- Exact 15 sparse centre-1 equations of `IsAuxiliary` over `F_5` (`m = 1, D = 1, M = 2`). -/
def f5M1 : List (List (Nat × Nat)) :=
  let rA := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (9, 1), (11, 1), (13, 1), (15, 1)]
  let rB := [(1, 1), (2, 2), (3, 3), (4, 4), (6, 4), (7, 1), (8, 4), (9, 2), (10, 4), (11, 3), (12, 4), (13, 4), (14, 4), (16, 4)]
  let rC := [(2, 1), (3, 3), (4, 1), (6, 3), (8, 2), (9, 1), (10, 1), (11, 3), (13, 1), (14, 4), (16, 3), (17, 1)]
  let rD := [(3, 1), (4, 4), (6, 3), (8, 1), (10, 3), (11, 1), (12, 4), (13, 4), (14, 4), (16, 3), (17, 4)]
  [rA, rA, rA, rB, rB, rB, rC, rC, rC, rD, rD, [(17, 1)], [(17, 4)], [(17, 4)], [(17, 1)]]

/-- Full 30-equation joint system `f5MJ = f5M0 ++ f5M1` (`30` equations in `18` unknowns over `F_5`). -/
def f5MJ : List (List (Nat × Nat)) := f5M0 ++ f5M1

/-- Lookup `j`-th coordinate of a dense vector (0 if out of bounds). -/
def vecAt (v : List Nat) (j : Nat) : Nat :=
  match v, j with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => vecAt xs k

/-- Lookup `j`-th coefficient of a sparse row mod 5. -/
def sparseAt (row : List (Nat × Nat)) (j : Nat) : Nat :=
  (row.foldl (fun acc kv => if kv.1 = j then acc + kv.2 else acc) 0) % 5

/-- Sparse dot product mod 5. -/
def sparseDotMod5 (row : List (Nat × Nat)) (v : List Nat) : Nat :=
  (row.foldl (fun acc kv => acc + kv.2 * vecAt v kv.1) 0) % 5

/-- Checks that `v` annihilates every sparse equation in `rows` mod 5. -/
def inKernelMod5 (rows : List (List (Nat × Nat))) (v : List Nat) : Bool :=
  rows.all (fun row => sparseDotMod5 row v = 0)

/-- Minimal RREF kernel witness `x_ker` (`x_ker[8] = 1`, only 4 nonzero terms). -/
def f5Ker0 : List Nat :=
  [0, 0, 0, 0, 2, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Explicit Witt polynomial `(x^2 - x)_1 mod 5 = 2*x0^5*x1 + 4*x1 + x0^9 + 3*x0^8 + 2*x0^7 + 4*x0^6`. -/
def f5WittVec : List Nat :=
  [0, 0, 0, 0, 0, 0, 4, 4, 0, 2, 0, 3, 0, 1, 0, 0, 2, 0]

/-- Exact 9 pivot columns of `f5MJ` over `F_5`. -/
def f5PivCols : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 17]

/-- Exact 9 free columns of `f5MJ` over `F_5`. -/
def f5FreeCols : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- Exact 9-row RREF basis spanning all 30 equations of `f5MJ` over `F_5`. -/
def f5RREF9 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 3, 3, 4, 1, 3, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 4, 2, 1, 0, 3, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 3, 1, 4, 4, 4, 0, 3, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 1, 0, 2, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Exact 9 linearly independent kernel basis vectors corresponding to `f5FreeCols`. -/
def f5KerBasis : List (List Nat) :=
  [[0, 0, 0, 0, 2, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 2, 3, 4, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 1, 1, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 4, 3, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 2, 4, 1, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 2, 2, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- All 18 column indices `[0..17]`. -/
def cols18 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

/-- Checks that every row of `f5MJ` equals `sum_{k=0}^8 row[piv_k] * f5RREF9[k] (mod 5)`. -/
def allRowsInRREF9Span : Bool :=
  f5MJ.all (fun row =>
    cols18.all (fun j =>
      let recon :=
        (f5PivCols.zip f5RREF9).foldl
          (fun acc pr => acc + sparseAt row pr.1 * vecAt pr.2 j) 0 % 5
      recon = sparseAt row j))

/-- Checks that `mat` restricts to the `k x k` identity matrix on `cols`. -/
def isIdentityOnCols (mat : List (List Nat)) (cols : List Nat) : Bool :=
  let n := cols.length
  let idxs := List.range n
  idxs.all (fun i =>
    idxs.all (fun j =>
      let row := mat.getD i []
      let col := cols.getD j 0
      vecAt row col % 5 = (if i = j then 1 else 0)))

/-- The `4 x 4` block of centre-1 rows `[0, 3, 6, 9]` on columns `[4, 5, 6, 7]` and its `F_5` inverse. -/
def f5Block4 : List (List Nat) :=
  [[1, 1, 0, 1], [4, 0, 4, 1], [1, 0, 3, 0], [4, 0, 3, 0]]

def f5Block4Inv : List (List Nat) :=
  [[0, 0, 3, 2], [1, 4, 3, 0], [0, 0, 1, 1], [0, 1, 4, 3]]

def checkBlock4InvMod5 : Bool :=
  let idxs := [0, 1, 2, 3]
  idxs.all (fun i =>
    idxs.all (fun j =>
      let s := (idxs.foldl (fun acc k =>
        acc + vecAt (f5Block4Inv.getD i []) k * vecAt (f5Block4.getD k []) j) 0) % 5
      s = (if i = j then 1 else 0)))

/-- Checks that `f5Block4` matches the actual entries of `f5M1` rows `[0, 3, 6, 9]` on `[4, 5, 6, 7]`. -/
def checkBlock4MatchesM1 : Bool :=
  let rIdxs := [0, 3, 6, 9]
  let cIdxs := [4, 5, 6, 7]
  (rIdxs.zip f5Block4).all (fun pr =>
    let rowM1 := f5M1.getD pr.1 []
    (cIdxs.zip pr.2).all (fun cv => sparseAt rowM1 cv.1 = cv.2))

/-- Checks that `f5WittVec = 2*K[1] + 3*K[3] + K[5] + 2*K[8] (mod 5)`. -/
def checkWittInKerBasis : Bool :=
  cols18.all (fun j =>
    let comb :=
      (2 * vecAt (f5KerBasis.getD 1 []) j +
       3 * vecAt (f5KerBasis.getD 3 []) j +
       1 * vecAt (f5KerBasis.getD 5 []) j +
       2 * vecAt (f5KerBasis.getD 8 []) j) % 5
    comb = vecAt f5WittVec j % 5)

/-- Theorem 12 (Certified Nonzero `F_5` `IsAuxiliary` Kernel Witnesses at `p = 5, m = 1, D = 1, M = 2`):
    Proves by exact kernel evaluation (`[]` axioms) that on the `18` weight-`<= 10` monomials
    of `F_5[x_0, x_1]`, the `30`-equation joint system `f5MJ` (`30 > 18`) admits BOTH:
    (1) the minimal 4-term RREF kernel vector `f5Ker0` (`f5Ker0[8] = 1 != 0`), AND
    (2) the explicit Witt polynomial `(x^2 - x)_1` vector `f5WittVec` (`f5WittVec[16] = 2 != 0`),
    each annihilating ALL `30` centre-0 and centre-1 equations identically mod `5`. -/
theorem f5_isAuxiliary_nonzero_kernel_witnesses :
    f5Monoms.length = 18 ∧
    f5M0.length = 15 ∧
    f5M1.length = 15 ∧
    f5MJ.length = 30 ∧
    18 < f5MJ.length ∧
    f5Monoms.all (fun ab => ab.1 + 5 * ab.2 ≤ 10) = true ∧
    vecAt f5Ker0 8 = 1 ∧
    inKernelMod5 f5MJ f5Ker0 = true ∧
    vecAt f5WittVec 16 = 2 ∧
    inKernelMod5 f5MJ f5WittVec = true := by
  decide

/-- Theorem 13 (Certified Exact `F_5` Rank Collapse `rkJ = 9` of `30` Equations, `kerJ = 9`):
    Certifies BOTH upper and lower rank bounds over `F_5` (`[]` axioms):
    - `rank <= 9`: all `30` equations lie in the `F_5`-span of the `9` rows of `f5RREF9`
      (`allRowsInRREF9Span = true`),
    - `rank >= 9`: the `5` unit centre-0 rows `e_0, e_1, e_2, e_3, e_17` together with centre-1
      rows `[0, 3, 6, 9]` form a block-triangular `9 x 9` submatrix whose `[4, 5, 6, 7]` block
      `f5Block4` has exact `F_5`-inverse `f5Block4Inv` (`checkBlock4MatchesM1 = true` and
      `checkBlock4InvMod5 = true`),
    - `ker_dim = 9`: all `9` vectors of `f5KerBasis` restrict to `I_9` on `f5FreeCols = [8..16]`
      and annihilate all `30` equations mod `5`, with `f5WittVec = 2*K[1] + 3*K[3] + K[5] + 2*K[8]`. -/
theorem f5_isAuxiliary_exact_rank_collapse_9_of_30 :
    f5RREF9.length = 9 ∧
    isIdentityOnCols f5RREF9 f5PivCols = true ∧
    allRowsInRREF9Span = true ∧
    checkBlock4MatchesM1 = true ∧
    checkBlock4InvMod5 = true ∧
    f5KerBasis.length = 9 ∧
    isIdentityOnCols f5KerBasis f5FreeCols = true ∧
    f5KerBasis.all (fun v => inKernelMod5 f5MJ v) = true ∧
    checkWittInKerBasis = true ∧
    f5MJ.length - f5RREF9.length = 21 := by
  decide

/-- Explicit finite-field rank-collapse certificate record feeding the 4th-pillar rate slot. -/
structure F5RankCollapseCert where
  prime : Nat
  nVar : Nat
  nEq0 : Nat
  nEqJ : Nat
  rk0 : Nat
  rkJ : Nat
  kerJ : Nat
  overdetermined : nVar < nEqJ
  rank_deficit : rkJ < nVar
  rank_nullity : rkJ + kerJ = nVar

/-- Canonical `p = 5, m = 1, D = 1, M = 2` certificate instance (`rk0 = 5, rkJ = 9, kerJ = 9`). -/
def f5RankCollapseCertInstance : F5RankCollapseCert where
  prime := 5
  nVar := f5Monoms.length
  nEq0 := f5M0.length
  nEqJ := f5MJ.length
  rk0 := 5
  rkJ := f5RREF9.length
  kerJ := f5KerBasis.length
  overdetermined := by decide
  rank_deficit := by decide
  rank_nullity := by decide

/-- Theorem 14 (`F_5` Rank Collapse Bridges to 4th-Pillar `IV_rate` Slot):
    Packages `f5RankCollapseCertInstance` alongside `OrdaRefinements.ParentFourPillarModel`:
    naive equation counting (`30 > 18`) fails to annihilate the auxiliary kernel (`kerJ = 9`),
    confirming count lossiness on the concrete `F_5` instance while `IV_rate` (`modelLogRate` vs
    `modelFlatRate`) remains independent of algebraic invariants and global analytic realization
    remains an explicit open obligation. -/
theorem f5_rank_collapse_bridges_to_fourth_pillar_slot :
    f5RankCollapseCertInstance.nEqJ = 30 ∧
    f5RankCollapseCertInstance.nVar = 18 ∧
    f5RankCollapseCertInstance.rkJ = 9 ∧
    f5RankCollapseCertInstance.kerJ = 9 ∧
    inKernelMod5 f5MJ f5WittVec = true ∧
    modelLogRate.t = modelFlatRate.t ∧
    modelLogRate.q = modelFlatRate.q ∧
    modelLogRate.kappa 1 ≠ modelFlatRate.kappa 1 :=
  ⟨rfl, rfl, rfl, rfl,
    f5_isAuxiliary_nonzero_kernel_witnesses.2.2.2.2.2.2.2.2.2,
    fourth_pillar_rate_independence_from_I_nondeg_and_III.1,
    fourth_pillar_rate_independence_from_I_nondeg_and_III.2.1,
    fourth_pillar_rate_independence_from_I_nondeg_and_III.2.2.2.2.2.1⟩

end BareDefinition.S6Parent.GuidedFlow
