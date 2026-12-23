import Explorations.S6Parent.P3Join

/-!
# Integer bounds for a family of numerical certificates

The parameter restrictions in these statements matter. A lower bound for
this family need not apply to other ways of bounding heights.
-/

namespace BareDefinition.S6Parent.TowerObstruction

open BareDefinition.S6Parent.Amplification
open BareDefinition.S6Parent.P3Join

/-! ### 1. Exact Period-63 Room Reduction & `235/21` Necessary Slope -/

/-- Left-hand side of the room inequality at integer parameter `a`. -/
def roomLHS (d a : Nat) : Nat :=
  (48 * d + 2) * a + 2 + 64 * (33 * d * a / 63 + 1)

/-- Auxiliary degree `D = 16 * d * (l + 3)`. -/
def certD (d l : Nat) : Nat := 16 * d * (l + 3)

/-- Effective jet-slack degree `j = u + 8 * d + 1`. -/
def certJ (d u : Nat) : Nat := u + 8 * d + 1

/-- Range parameter `r = b * D`. -/
def certR (b d l : Nat) : Nat := b * certD d l

/-- Fixed gluing/range constant `K = 211815584 * 4000`. -/
def certK : Nat := 211815584 * 4000

/-- Threshold product `P = n * (2 * 2^l + 7) * K * r * (2^l + 1)`. -/
def certProd (d b l n : Nat) : Nat :=
  n * (2 * 2 ^ l + 7) * certK * certR b d l * (2 ^ l + 1)

private theorem roomLHS_step63 (d a : Nat) :
    roomLHS d (a + 63) = roomLHS d a + (5136 * d + 126) := by
  unfold roomLHS
  have hmul : 33 * d * (a + 63) = 33 * d * a + 33 * d * 63 := Nat.mul_add (33 * d) a 63
  have hdiv : (33 * d * a + 33 * d * 63) / 63 = 33 * d * a / 63 + 33 * d :=
    Nat.add_mul_div_right (33 * d * a) (33 * d) (by decide : 0 < 63)
  rw [hmul, hdiv, Nat.mul_add (48 * d + 2) a 63]
  have h1 : (48 * d + 2) * 63 = 3024 * d + 126 := by
    rw [Nat.add_mul]
    have h48 : 48 * d * 63 = (48 * 63) * d := by ac_rfl
    rw [h48]
  have h2 : 64 * (33 * d * a / 63 + 33 * d + 1) =
      64 * (33 * d * a / 63 + 1) + 2112 * d := by
    have hre : 33 * d * a / 63 + 33 * d + 1 = (33 * d * a / 63 + 1) + 33 * d := by ac_rfl
    rw [hre, Nat.mul_add, ← Nat.mul_assoc]
  have h3 : 3024 * d + 2112 * d = 5136 * d := by
    rw [← Nat.add_mul]
  rw [h1, h2]
  have hre :
      (48 * d + 2) * a + (3024 * d + 126) + 2 + (64 * (33 * d * a / 63 + 1) + 2112 * d) =
      ((48 * d + 2) * a + 2 + 64 * (33 * d * a / 63 + 1)) + ((3024 * d + 2112 * d) + 126) := by
    ac_rfl
  rw [hre, h3]

private theorem roomLHS_iter63 (d a q : Nat) :
    roomLHS d (a + 63 * q) = roomLHS d a + (5136 * d + 126) * q := by
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    have hidx : a + 63 * (k + 1) = (a + 63 * k) + 63 := by
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [hidx, roomLHS_step63, ih, Nat.mul_succ, Nat.add_assoc]

/-- Theorem 1 (Exact Period-63 Room Reduction Equivalence):
    For EVERY `d, u : Nat`, the unbounded room inequality `forall a >= 512, roomLHS d a <= u * a`
    holds IF AND ONLY IF the asymptotic floor `5136 * d + 126 <= 63 * u` holds AND the 63
    consecutive values `a = 512 + k` (`k < 63`) satisfy `roomLHS d (512 + k) <= u * (512 + k)`. -/
theorem room_period63_exact_equivalence (d u : Nat) :
    (∀ a : Nat, 512 ≤ a → roomLHS d a ≤ u * a) ↔
    (5136 * d + 126 ≤ 63 * u ∧ ∀ k : Nat, k < 63 → roomLHS d (512 + k) ≤ u * (512 + k)) := by
  constructor
  · intro hall
    refine ⟨?_, fun k _ => hall (512 + k) (Nat.le_add_right 512 k)⟩
    cases Nat.lt_or_ge (63 * u) (5136 * d + 126) with
    | inr hle => exact hle
    | inl hgt =>
      -- If 63 * u < 5136 * d + 126, then after q = u * 512 + 1 steps of +63, LHS > RHS.
      let q : Nat := u * 512 + 1
      have hstep : 63 * u + 1 ≤ 5136 * d + 126 := hgt
      have hbad := hall (512 + 63 * q) (Nat.le_add_right 512 (63 * q))
      rw [roomLHS_iter63] at hbad
      have hrhs : u * (512 + 63 * q) = u * 512 + (63 * u) * q := by
        rw [Nat.mul_add]
        congr 1
        ac_rfl
      rw [hrhs] at hbad
      have hmul : (63 * u) * q + q ≤ (5136 * d + 126) * q := by
        have hm := Nat.mul_le_mul_right q hstep
        rw [Nat.add_mul, Nat.one_mul] at hm
        exact hm
      have hgt2 : u * 512 + (63 * u) * q < roomLHS d 512 + (5136 * d + 126) * q := by
        have hlt1 : u * 512 < q := Nat.lt_succ_self (u * 512)
        have hlt2 : u * 512 + (63 * u) * q < (63 * u) * q + q := by
          rw [Nat.add_comm (u * 512)]
          exact Nat.add_lt_add_left hlt1 ((63 * u) * q)
        have hle3 : (63 * u) * q + q ≤ (5136 * d + 126) * q := hmul
        have hle4 : (5136 * d + 126) * q ≤ roomLHS d 512 + (5136 * d + 126) * q :=
          Nat.le_add_left _ _
        exact Nat.lt_of_lt_of_le hlt2 (Nat.le_trans hle3 hle4)
      exact absurd hbad (Nat.not_le_of_gt hgt2)
  · rintro ⟨hfloor, hwin⟩ a ha
    let s : Nat := a - 512
    have hsplit : a = (512 + s % 63) + 63 * (s / 63) := by
      have hdm : s % 63 + 63 * (s / 63) = s := by
        rw [Nat.add_comm]
        exact Nat.div_add_mod s 63
      have haeq : 512 + s = a := Nat.add_sub_of_le ha
      rw [Nat.add_assoc, hdm, haeq]
    rw [hsplit, roomLHS_iter63]
    have hbase := hwin (s % 63) (Nat.mod_lt s (by decide : 0 < 63))
    have hmul := Nat.mul_le_mul_right (s / 63) hfloor
    have hcomb := Nat.add_le_add hbase hmul
    have hrhs : u * (512 + s % 63) + 63 * u * (s / 63) =
        u * ((512 + s % 63) + 63 * (s / 63)) := by
      rw [Nat.mul_comm 63 u, Nat.mul_assoc, ← Nat.mul_add]
    rw [hrhs] at hcomb
    exact hcomb

private theorem nat_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.mul_le_mul_left k hge) (Nat.not_le_of_gt h)

private theorem nat_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
    have hlt_mul : k * b < k * a := by
      have hsub : b + 1 ≤ a := hlt
      have hm := Nat.mul_le_mul_left k hsub
      rw [Nat.mul_succ] at hm
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hm
    exact absurd h (Nat.not_le_of_gt hlt_mul)

/-- Theorem 2 (Exact `235/42` necessary lower bound on `l + 3` and `l`):
    From `1 <= d`, `1 <= b`, the room floor `5136*d + 126 <= 63*u`, and the slope inequality
    `(r*j + 48*(D + j) + 2)*(t + 2) <= r*D`, proves universally:
    (1) `5640*d + 189 <= 63*j`,
    (2) `(t + 2)*j < D`,
    (3) `235*(t + 2) < 42*(l + 3)` (cleared-denominator `l + 3 > (235/42)*(t + 2)`), and
    (4) `235*t + 345 <= 42*l`. -/
theorem slope_and_room_force_235_over_42_l_bound (t d u b l : Nat)
    (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hroom : 5136 * d + 126 ≤ 63 * u)
    (hslope : (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * (t + 2) ≤
      certR b d l * certD d l) :
    5640 * d + 189 ≤ 63 * certJ d u ∧
    (t + 2) * certJ d u < certD d l ∧
    235 * (t + 2) < 42 * (l + 3) ∧
    235 * t + 345 ≤ 42 * l := by
  have hjfloor : 5640 * d + 189 ≤ 63 * certJ d u := by
    unfold certJ
    have h1 : 63 * (u + 8 * d + 1) = 63 * u + 504 * d + 63 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have h2 := Nat.add_le_add_right hroom (504 * d + 63)
    have hl : 5136 * d + 126 + (504 * d + 63) = 5640 * d + 189 := by
      have hre : 5136 * d + 126 + (504 * d + 63) = (5136 * d + 504 * d) + (126 + 63) := by ac_rfl
      rw [hre, ← Nat.add_mul]
    have hr : 63 * u + (504 * d + 63) = 63 * u + 504 * d + 63 := by ac_rfl
    rw [h1, ← hr, ← hl]
    exact h2
  have hDpos : 0 < certD d l := by
    unfold certD
    have h1 : 1 ≤ 16 * d := Nat.mul_le_mul (by decide : 1 ≤ 16) hd
    have h2 : 1 ≤ l + 3 := Nat.le_add_left 1 (l + 2)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.mul_le_mul h1 h2)
  have hRpos : 0 < certR b d l := by
    unfold certR
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hb) hDpos
  have hltRD : certR b d l * ((t + 2) * certJ d u) < certR b d l * certD d l := by
    have hpos : 0 < (48 * (certD d l + certJ d u) + 2) * (t + 2) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hstrict :
        certR b d l * certJ d u * (t + 2) <
        certR b d l * certJ d u * (t + 2) + (48 * (certD d l + certJ d u) + 2) * (t + 2) :=
      Nat.lt_add_of_pos_right hpos
    have hdist :
        (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * (t + 2) =
        certR b d l * certJ d u * (t + 2) + (48 * (certD d l + certJ d u) + 2) * (t + 2) := by
      rw [Nat.add_assoc (certR b d l * certJ d u), Nat.add_mul]
    rw [hdist] at hslope
    have hlt := Nat.lt_of_lt_of_le hstrict hslope
    have hre : certR b d l * ((t + 2) * certJ d u) = certR b d l * certJ d u * (t + 2) := by ac_rfl
    rw [hre]
    exact hlt
  have hltD : (t + 2) * certJ d u < certD d l :=
    nat_lt_of_mul_lt_mul_left hltRD
  have h63lt : (t + 2) * (5640 * d + 189) < 63 * certD d l := by
    have hm1 := Nat.mul_le_mul_left (t + 2) hjfloor
    have hm2 := Nat.mul_lt_mul_of_pos_left hltD (by decide : 0 < 63)
    have hre : (t + 2) * (63 * certJ d u) = 63 * ((t + 2) * certJ d u) := by ac_rfl
    rw [hre] at hm1
    exact Nat.lt_of_le_of_lt hm1 hm2
  have h24d : (24 * d) * (235 * (t + 2)) < (24 * d) * (42 * (l + 3)) := by
    have hdrop : (t + 2) * (5640 * d) ≤ (t + 2) * (5640 * d + 189) :=
      Nat.mul_le_mul_left (t + 2) (Nat.le_add_right _ 189)
    have hlt := Nat.lt_of_le_of_lt hdrop h63lt
    have hl : (24 * d) * (235 * (t + 2)) = (t + 2) * (5640 * d) := by
      have h5640 : 24 * 235 = 5640 := rfl
      have hre : (24 * d) * (235 * (t + 2)) = (t + 2) * ((24 * 235) * d) := by ac_rfl
      rw [hre, h5640]
    have hr : (24 * d) * (42 * (l + 3)) = 63 * certD d l := by
      unfold certD
      have hre1 : (24 * d) * (42 * (l + 3)) = (24 * 42) * d * (l + 3) := by ac_rfl
      have hre2 : 63 * (16 * d * (l + 3)) = (63 * 16) * d * (l + 3) := by ac_rfl
      rw [hre1, hre2]
    rw [hl, hr]
    exact hlt
  have h235 : 235 * (t + 2) < 42 * (l + 3) :=
    nat_lt_of_mul_lt_mul_left h24d
  have h42l : 235 * t + 345 ≤ 42 * l := by
    have hge : 235 * (t + 2) + 1 ≤ 42 * (l + 3) := h235
    have hl : 235 * (t + 2) + 1 = (235 * t + 345) + 126 := by
      rw [Nat.mul_add, Nat.add_assoc]
    have hr : 42 * (l + 3) = 42 * l + 126 := by
      rw [Nat.mul_add]
    rw [hl, hr] at hge
    exact Nat.le_of_add_le_add_right hge
  exact ⟨hjfloor, hltD, h235, h42l⟩

private theorem pow2_lt_implies_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    exact absurd hpow (Nat.not_le_of_gt h)

/-- Theorem 3 (Exact `235/21` Necessary Binary-Log Slope Theorem):
    Since the threshold product contains two factors `(2 * 2^l + 7)` and `(2^l + 1)` linear in
    `m = 2^l`, every feasible tuple with `certProd d b l n <= 2^e` satisfies `2^(2*l + 1) < certProd`,
    forcing `2*l + 2 <= e` and the exact necessary binary-log slope `235*t + 387 <= 21*e`
    (`e / t >= 235 / 21`, strictly below `23/2` and `12`). -/
theorem necessary_binary_log_slope_235_over_21 (t d u b l n e : Nat)
    (hd : 1 ≤ d) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hroom : 5136 * d + 126 ≤ 63 * u)
    (hslope : (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * (t + 2) ≤
      certR b d l * certD d l)
    (hthresh : certProd d b l n ≤ 2 ^ e) :
    2 ^ (2 * l + 1) < certProd d b l n ∧
    2 * l + 2 ≤ e ∧
    235 * t + 387 ≤ 21 * e ∧
    (235 * 2 < 23 * 21 ∧ 23 * 21 < 24 * 21) := by
  have h42l := (slope_and_room_force_235_over_42_l_bound t d u b l hd hb hroom hslope).2.2.2
  have hDge1 : 1 ≤ certD d l := by
    unfold certD
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 16) hd) (Nat.le_add_left 1 (l + 2))
  have hRge1 : 1 ≤ certR b d l := Nat.mul_le_mul hb hDge1
  have hKge1 : 1 ≤ certK := by decide
  have hf1 : 2 * 2 ^ l < 2 * 2 ^ l + 7 := Nat.lt_add_of_pos_right (by decide : 0 < 7)
  have hf2 : 2 ^ l < 2 ^ l + 1 := Nat.lt_succ_self (2 ^ l)
  have hprod_ge : (2 * 2 ^ l + 7) * (2 ^ l + 1) ≤ certProd d b l n := by
    unfold certProd
    have h1 : 1 * (2 * 2 ^ l + 7) * 1 * 1 * (2 ^ l + 1) ≤
        n * (2 * 2 ^ l + 7) * certK * certR b d l * (2 ^ l + 1) := by
      have ha := Nat.mul_le_mul_right (2 * 2 ^ l + 7) hn
      have hb1 := Nat.mul_le_mul ha hKge1
      have hc := Nat.mul_le_mul hb1 hRge1
      exact Nat.mul_le_mul_right (2 ^ l + 1) hc
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_one] at h1
    exact h1
  have hpow_eq : 2 ^ (2 * l + 1) = (2 * 2 ^ l) * 2 ^ l := by
    rw [Nat.pow_succ, Nat.two_mul, Nat.pow_add]
    ac_rfl
  have hstrict : 2 ^ (2 * l + 1) < certProd d b l n := by
    rw [hpow_eq]
    have hm1 : (2 * 2 ^ l) * 2 ^ l < (2 * 2 ^ l + 7) * (2 ^ l + 1) := by
      have hle1 : (2 * 2 ^ l) * 2 ^ l ≤ (2 * 2 ^ l) * (2 ^ l + 1) :=
        Nat.mul_le_mul_left (2 * 2 ^ l) (Nat.le_of_lt hf2)
      have hlt2 : (2 * 2 ^ l) * (2 ^ l + 1) < (2 * 2 ^ l + 7) * (2 ^ l + 1) :=
        Nat.mul_lt_mul_of_pos_right hf1 (Nat.succ_pos _)
      exact Nat.lt_of_le_of_lt hle1 hlt2
    exact Nat.lt_of_lt_of_le hm1 hprod_ge
  have he_gt : 2 * l + 1 < e := pow2_lt_implies_lt (Nat.lt_of_lt_of_le hstrict hthresh)
  have he_ge : 2 * l + 2 ≤ e := he_gt
  have h21e : 235 * t + 387 ≤ 21 * e := by
    have hm := Nat.mul_le_mul_left 21 he_ge
    have h21mul : 21 * (2 * l + 2) = 42 * l + 42 := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
    rw [h21mul] at hm
    have hadd := Nat.add_le_add_right h42l 42
    exact Nat.le_trans hadd hm
  exact ⟨hstrict, he_ge, h21e, by decide⟩

/-- Fast Bool verifier for the 63-value room window `a = 512..574`. -/
def checkRoomWindow (d u : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      let a := 512 + k
      (roomLHS d a ≤ u * a) && go k
  go 63

private theorem checkRoomWindow_sound (d u : Nat) (h : checkRoomWindow d u = true) :
    ∀ k : Nat, k < 63 → roomLHS d (512 + k) ≤ u * (512 + k) := by
  have haux : ∀ m : Nat, checkRoomWindow.go d u m = true →
      ∀ k : Nat, k < m → roomLHS d (512 + k) ≤ u * (512 + k) := by
    intro m
    induction m with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ m' ih =>
      intro hm k hk
      dsimp [checkRoomWindow.go] at hm
      cases hhead : decide (roomLHS d (512 + m') ≤ u * (512 + m')) with
      | false =>
        rw [hhead] at hm
        cases hm
      | true =>
        rw [hhead] at hm
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
        | inl hlt => exact ih hm k hlt
        | inr heq =>
          rw [heq]
          exact of_decide_eq_true hhead
  exact haux 63 h

/-- Theorem 4 (`t = 0` forces `l >= 9` universally, and row 0 `(12, 981, 1, 9, 19, 75)` satisfies
    every certificate inequality including the unbounded `forall a >= 512` room inequality): -/
theorem t0_forces_l_ge_9_and_row0_feasible :
    (∀ d u b l : Nat,
      1 ≤ d → 1 ≤ b →
      5136 * d + 126 ≤ 63 * u →
      (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * 2 ≤
        certR b d l * certD d l →
      9 ≤ l) ∧
    (∀ a : Nat, 512 ≤ a → roomLHS 12 a ≤ 981 * a) ∧
    (certD 12 9 = 2304 ∧ certJ 12 981 = 1078 ∧ certR 1 12 9 = 2304 ∧
     512 ≤ certR 1 12 9 ∧
     (certR 1 12 9 * certJ 12 981 + 48 * (certD 12 9 + certJ 12 981) + 2) * 2 ≤
       certR 1 12 9 * certD 12 9 ∧
     2 ^ 18 < 64 * (certR 1 12 9 + 2 ^ 9 + certD 12 9 + certJ 12 981) ∧
     64 * (certR 1 12 9 + 2 ^ 9 + certD 12 9 + certJ 12 981) ≤ 2 ^ 19) := by
  refine ⟨?_, ?_, by decide⟩
  · intro d u b l hd hb hroom hslope
    have h42l := (slope_and_room_force_235_over_42_l_bound 0 d u b l hd hb hroom hslope).2.2.2
    cases Nat.lt_or_ge l 9 with
    | inr hge => exact hge
    | inl hlt =>
      have hle8 : l ≤ 8 := Nat.le_of_lt_succ hlt
      have hm := Nat.mul_le_mul_left 42 hle8
      have hbad := Nat.le_trans h42l hm
      exact absurd hbad (by decide)
  · exact (room_period63_exact_equivalence 12 981).mpr
      ⟨by decide, checkRoomWindow_sound 12 981 (by decide)⟩

/-! ### 2. Exact `e(0) = 75` Sharpness Witness (`3.85%` Margin) & Global `e(0) >= 75` Proof -/

/-- Theorem 5 (Exact `e(0) = 75` sharpness witness and `3.85%` margin to `e(0) = 74`):
    Proves in pure-`Init` `Nat` arithmetic:
    `certProd 12 1 9 19 = 19616883228635332608000`,
    `2^74 < certProd < 2^75`, exact reduced ratio `74832470812360125 / 72057594037927936`,
    and exact percentage bracket `3.85% < (P / 2^74 - 1) < 3.86% < 4%`. -/
theorem e0_75_exact_sharpness_and_385_margin :
    certProd 12 1 9 19 = 19616883228635332608000 ∧
    2 ^ 74 < certProd 12 1 9 19 ∧
    certProd 12 1 9 19 < 2 ^ 75 ∧
    certProd 12 1 9 19 * 72057594037927936 = 74832470812360125 * 2 ^ 74 ∧
    100 * certProd 12 1 9 19 < 104 * 2 ^ 74 ∧
    10385 * 2 ^ 74 < 10000 * certProd 12 1 9 19 ∧
    10000 * certProd 12 1 9 19 < 10386 * 2 ^ 74 := by
  decide

private theorem certProd_mono {d1 b1 l1 n1 d2 b2 l2 n2 : Nat}
    (hr : certR b1 d1 l1 ≤ certR b2 d2 l2)
    (hl : l1 ≤ l2) (hn : n1 ≤ n2) :
    certProd d1 b1 l1 n1 ≤ certProd d2 b2 l2 n2 := by
  unfold certProd
  have hpow : 2 ^ l1 ≤ 2 ^ l2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have hf1 : 2 * 2 ^ l1 + 7 ≤ 2 * 2 ^ l2 + 7 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow) 7
  have hf2 : 2 ^ l1 + 1 ≤ 2 ^ l2 + 1 := Nat.add_le_add_right hpow 1
  have ha := Nat.mul_le_mul hn hf1
  have hb := Nat.mul_le_mul_right certK ha
  have hc := Nat.mul_le_mul hb hr
  exact Nat.mul_le_mul hc hf2

/-- Theorem 6 (Universal outside-box lower bound for `t = 0`):
    For EVERY `d, u, b, l, n : Nat` obeying `1 <= d`, `1 <= b`, `512 <= r`, `5136*d + 126 <= 63*u`,
    `64*(r + 2^l + D + j) <= 2^n`, and `9 <= l`, whenever `10 <= l` OR `13 <= b * d`
    (strictly covering all `d >= 97` or `b >= 257`), we have `2^74 < certProd d b l n`. -/
theorem t0_outside_box_global_lower_bound (d u b l n : Nat)
    (hd : 1 ≤ d) (_hb : 1 ≤ b)
    (hR512 : 512 ≤ certR b d l)
    (hroom : 5136 * d + 126 ≤ 63 * u)
    (hnBound : 64 * (certR b d l + 2 ^ l + certD d l + certJ d u) ≤ 2 ^ n)
    (hl9 : 9 ≤ l)
    (hout : 10 ≤ l ∨ 13 ≤ b * d) :
    2 ^ 74 < certProd d b l n := by
  have hj93 : 93 ≤ certJ d u := by
    have h5640 : 5640 * 1 + 189 ≤ 5640 * d + 189 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 5640 hd) 189
    have hjf : 5640 * d + 189 ≤ 63 * certJ d u := by
      unfold certJ
      have h1 : 63 * (u + 8 * d + 1) = 63 * u + 504 * d + 63 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      have h2 := Nat.add_le_add_right hroom (504 * d + 63)
      have hl : 5136 * d + 126 + (504 * d + 63) = 5640 * d + 189 := by
        have hre : 5136 * d + 126 + (504 * d + 63) = (5136 * d + 504 * d) + (126 + 63) := by ac_rfl
        rw [hre, ← Nat.add_mul]
      have hr : 63 * u + (504 * d + 63) = 63 * u + 504 * d + 63 := by ac_rfl
      rw [h1, ← hr, ← hl]
      exact h2
    have htot := Nat.le_trans h5640 hjf
    cases Nat.lt_or_ge (certJ d u) 93 with
    | inr hge => exact hge
    | inl hlt =>
      have hle92 : certJ d u ≤ 92 := Nat.le_of_lt_succ hlt
      have hm := Nat.mul_le_mul_left 63 hle92
      exact absurd (Nat.le_trans htot hm) (by decide)
  cases hout with
  | inl hl10 =>
    cases Nat.lt_or_ge l 11 with
    | inr hl11 =>
      -- Case l >= 11: m >= 2048, r >= 512 => 64*(r+m) >= 163840 > 2^17 => n >= 18
      have hpow11 : 2048 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide : 0 < 2) hl11
      have h2n : 2 ^ 17 < 2 ^ n := by
        have hsum : 512 + 2048 ≤ certR b d l + 2 ^ l + certD d l + certJ d u :=
          Nat.le_trans (Nat.add_le_add hR512 hpow11)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have hm := Nat.mul_le_mul_left 64 hsum
        exact Nat.lt_of_lt_of_le (by decide : 2 ^ 17 < 64 * (512 + 2048)) (Nat.le_trans hm hnBound)
      have hn18 : 18 ≤ n := pow2_lt_implies_lt h2n
      have hbase : 2 ^ 74 < 18 * (2 * 2 ^ 11 + 7) * certK * 512 * (2 ^ 11 + 1) := by decide
      have hmono : 18 * (2 * 2 ^ 11 + 7) * certK * 512 * (2 ^ 11 + 1) ≤ certProd d b l n := by
        unfold certProd
        have hpow : 2 ^ 11 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide : 0 < 2) hl11
        have hf1 : 2 * 2 ^ 11 + 7 ≤ 2 * 2 ^ l + 7 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow) 7
        have hf2 : 2 ^ 11 + 1 ≤ 2 ^ l + 1 := Nat.add_le_add_right hpow 1
        have ha := Nat.mul_le_mul hn18 hf1
        have hb1 := Nat.mul_le_mul_right certK ha
        have hc := Nat.mul_le_mul hb1 hR512
        exact Nat.mul_le_mul hc hf2
      exact Nat.lt_of_lt_of_le hbase hmono
    | inl hlt11 =>
      -- Case l = 10: D = 208*d, r = 208*(b*d) >= 512 => b*d >= 3 => r >= 624, n >= 17
      have hl_eq : l = 10 := Nat.le_antisymm (Nat.le_of_lt_succ hlt11) hl10
      rw [hl_eq] at hR512 hnBound ⊢
      have hD_eq : certD d 10 = 208 * d := by
        unfold certD
        have hre : 16 * d * (10 + 3) = (16 * 13) * d := by ac_rfl
        rw [hre]
      have hR_eq : certR b d 10 = 208 * (b * d) := by
        unfold certR
        rw [hD_eq]
        ac_rfl
      have hbd3 : 3 ≤ b * d := by
        cases Nat.lt_or_ge (b * d) 3 with
        | inr hge => exact hge
        | inl hlt =>
          have hle2 : b * d ≤ 2 := Nat.le_of_lt_succ hlt
          rw [hR_eq] at hR512
          have hm := Nat.mul_le_mul_left 208 hle2
          exact absurd (Nat.le_trans hR512 hm) (by decide)
      have hR624 : 624 ≤ certR b d 10 := by
        rw [hR_eq]
        exact Nat.mul_le_mul_left 208 hbd3
      have hD208 : 208 ≤ certD d 10 := by
        rw [hD_eq]
        exact Nat.mul_le_mul_left 208 hd
      have h2n : 2 ^ 16 < 2 ^ n := by
        have hsum : 624 + 2 ^ 10 + 208 + 93 ≤
            certR b d 10 + 2 ^ 10 + certD d 10 + certJ d u :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hR624 (Nat.le_refl _)) hD208) hj93
        have hm := Nat.mul_le_mul_left 64 hsum
        exact Nat.lt_of_lt_of_le (by decide : 2 ^ 16 < 64 * (624 + 2 ^ 10 + 208 + 93))
          (Nat.le_trans hm hnBound)
      have hn17 : 17 ≤ n := pow2_lt_implies_lt h2n
      have hbase : 2 ^ 74 < certProd 3 1 10 17 := by decide
      have hmono : certProd 3 1 10 17 ≤ certProd d b 10 n :=
        certProd_mono hR624 (Nat.le_refl 10) hn17
      exact Nat.lt_of_lt_of_le hbase hmono
  | inr hbd13 =>
    -- Case l >= 9 and b * d >= 13: r >= 192 * 13 = 2496, 64 * 2496 > 2^17 => n >= 18
    have hD192 : 192 * d ≤ certD d l := by
      unfold certD
      have h12 : 12 ≤ l + 3 := Nat.add_le_add_right hl9 3
      have hm := Nat.mul_le_mul_left (16 * d) h12
      have hre : 16 * d * 12 = 192 * d := by
        have h1 : 16 * d * 12 = (16 * 12) * d := by ac_rfl
        rw [h1]
      rw [hre] at hm
      exact hm
    have hR2496 : 2496 ≤ certR b d l := by
      unfold certR
      have hm1 := Nat.mul_le_mul_left b hD192
      have hre : b * (192 * d) = 192 * (b * d) := by ac_rfl
      rw [hre] at hm1
      have hm2 := Nat.mul_le_mul_left 192 hbd13
      exact Nat.le_trans hm2 hm1
    have h2n : 2 ^ 17 < 2 ^ n := by
      have hsum : 2496 ≤ certR b d l + 2 ^ l + certD d l + certJ d u :=
        Nat.le_trans hR2496
          (Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      have hm := Nat.mul_le_mul_left 64 hsum
      exact Nat.lt_of_lt_of_le (by decide : 2 ^ 17 < 64 * 2496) (Nat.le_trans hm hnBound)
    have hn18 : 18 ≤ n := pow2_lt_implies_lt h2n
    have hbase : 2 ^ 74 < certProd 13 1 9 18 := by decide
    have hmono : certProd 13 1 9 18 ≤ certProd d b l n :=
      certProd_mono hR2496 hl9 hn18
    exact Nat.lt_of_lt_of_le hbase hmono

/-- Minimum integer `j` forced by `5640 * d + 189 <= 63 * j`. -/
def minJFloor (d : Nat) : Nat := (5640 * d + 189 + 62) / 63

private theorem minJFloor_le_of_mul (d j : Nat) (h : 5640 * d + 189 ≤ 63 * j) :
    minJFloor d ≤ j := by
  unfold minJFloor
  have h1 : 5640 * d + 189 + 62 < 63 * (j + 1) := by
    rw [Nat.mul_succ]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h 62) (Nat.add_lt_add_left (by decide : 62 < 63) _)
  have h2 : (5640 * d + 189 + 62) / 63 < j + 1 := by
    cases Nat.lt_or_ge ((5640 * d + 189 + 62) / 63) (j + 1) with
    | inl hlt => exact hlt
    | inr hge =>
      have hm := Nat.mul_le_mul_left 63 hge
      have hdm : 63 * ((5640 * d + 189 + 62) / 63) ≤ 5640 * d + 189 + 62 :=
        Nat.mul_div_le (5640 * d + 189 + 62) 63
      exact absurd (Nat.le_trans hm hdm) (Nat.not_le_of_gt h1)
  exact Nat.le_of_lt_succ h2

/-- Single-pair Bool check for `t = 0, l = 9, b * d <= 12, (d, b) != (12, 1)`. -/
def lowBoxPairOk (d b : Nat) : Bool :=
  let active := decide (b * d ≤ 12) && !(decide (d = 12) && decide (b = 1))
  let D := 192 * d
  let r := b * D
  let j := minJFloor d
  (!active) || decide (r * D < (r * j + 48 * (D + j) + 2) * 2)

/-- Checks that every `(d, b)` in `[1..12] x [1..12]` satisfies `lowBoxPairOk d b`. -/
def checkLowBoxInfeasible : Bool :=
  let rec goD : Nat → Bool
    | 0 => true
    | d' + 1 =>
      let rec goB : Nat → Bool
        | 0 => true
        | b' + 1 => lowBoxPairOk (d' + 1) (b' + 1) && goB b'
      goB 12 && goD d'
  goD 12

private theorem lowBoxPairOk_sound (d b : Nat) (hok : lowBoxPairOk d b = true)
    (hbd : b * d ≤ 12) (hne : ¬ (d = 12 ∧ b = 1)) :
    let D := 192 * d
    let r := b * D
    let j := minJFloor d
    r * D < (r * j + 48 * (D + j) + 2) * 2 := by
  unfold lowBoxPairOk at hok
  have h1 : decide (b * d ≤ 12) = true := decide_eq_true hbd
  have h2 : (!(decide (d = 12) && decide (b = 1))) = true := by
    cases hd12 : decide (d = 12) with
    | false => rfl
    | true =>
      cases hb1 : decide (b = 1) with
      | false => rfl
      | true =>
        exfalso
        exact hne ⟨of_decide_eq_true hd12, of_decide_eq_true hb1⟩
  dsimp only at hok
  rw [h1, h2] at hok
  exact of_decide_eq_true hok

private theorem checkLowBoxInfeasible_sound :
    ∀ d b : Nat, 1 ≤ d → d ≤ 12 → 1 ≤ b → b ≤ 12 → b * d ≤ 12 →
      ¬ (d = 12 ∧ b = 1) →
      let D := 192 * d
      let r := b * D
      let j := minJFloor d
      r * D < (r * j + 48 * (D + j) + 2) * 2 := by
  have hcheck : checkLowBoxInfeasible = true := by decide
  have hgoB : ∀ (d' m : Nat), checkLowBoxInfeasible.goD.goB d' m = true →
      ∀ b : Nat, 1 ≤ b → b ≤ m → lowBoxPairOk (d' + 1) b = true := by
    intro d' m
    induction m with
    | zero => intro _ b hb hle; exact absurd (Nat.le_trans hb hle) (by decide)
    | succ m' ih =>
      intro hm b hb hle
      dsimp [checkLowBoxInfeasible.goD.goB] at hm
      cases hpair : lowBoxPairOk (d' + 1) (m' + 1) with
      | false => rw [hpair] at hm; cases hm
      | true =>
        rw [hpair] at hm
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact ih hm b hb (Nat.le_of_lt_succ hlt)
        | inr heq => rw [heq]; exact hpair
  have hgoD : ∀ m : Nat, checkLowBoxInfeasible.goD m = true →
      ∀ d b : Nat, 1 ≤ d → d ≤ m → 1 ≤ b → b ≤ 12 → lowBoxPairOk d b = true := by
    intro m
    induction m with
    | zero => intro _ d _ hd hle; exact absurd (Nat.le_trans hd hle) (by decide)
    | succ m' ih =>
      intro hm d b hd hle hb hb12
      dsimp [checkLowBoxInfeasible.goD] at hm
      cases hB : checkLowBoxInfeasible.goD.goB m' 12 with
      | false => rw [hB] at hm; cases hm
      | true =>
        rw [hB] at hm
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact ih hm d b hd (Nat.le_of_lt_succ hlt) hb hb12
        | inr heq => rw [heq]; exact hgoB m' 12 hB b hb hb12
  intro d b hd hd12 hb hb12 hbd hne
  exact lowBoxPairOk_sound d b (hgoD 12 hcheck d b hd hd12 hb hb12) hbd hne

/-- Theorem 7 (Unconditional Universal Global Floor `e(0) >= 75` within the Certificate System):
    For EVERY `(d, u, b, l, n, e) : Nat` satisfying the `t = 0` certificate inequalities
    (`1 <= d`, `1 <= b`, `512 <= r`, room for all `a >= 512`, slope, `64*(r + 2^l + D + j) <= 2^n`,
    and `certProd d b l n <= 2^e`), we have `2^74 < certProd d b l n` and **`75 <= e`**.
    Combined with Theorems 4 and 5, `e(0) = 75` is the exact global minimum of the certificate
    system (strictly within this numerical certificate system, not unrestricted proof methods). -/
theorem t0_global_floor_e_ge_75 (d u b l n e : Nat)
    (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hR512 : 512 ≤ certR b d l)
    (hroomAll : ∀ a : Nat, 512 ≤ a → roomLHS d a ≤ u * a)
    (hslope : (certR b d l * certJ d u + 48 * (certD d l + certJ d u) + 2) * 2 ≤
      certR b d l * certD d l)
    (hnBound : 64 * (certR b d l + 2 ^ l + certD d l + certJ d u) ≤ 2 ^ n)
    (hthresh : certProd d b l n ≤ 2 ^ e) :
    2 ^ 74 < certProd d b l n ∧ 75 ≤ e := by
  have hroom : 5136 * d + 126 ≤ 63 * u :=
    ((room_period63_exact_equivalence d u).mp hroomAll).1
  have hl9 : 9 ≤ l := t0_forces_l_ge_9_and_row0_feasible.1 d u b l hd hb hroom hslope
  have hPgt : 2 ^ 74 < certProd d b l n := by
    cases Nat.lt_or_ge l 10 with
    | inr hl10 =>
      exact t0_outside_box_global_lower_bound d u b l n hd hb hR512 hroom hnBound hl9 (Or.inl hl10)
    | inl hlt10 =>
      have hl_eq : l = 9 := Nat.le_antisymm (Nat.le_of_lt_succ hlt10) hl9
      cases Nat.lt_or_ge (b * d) 13 with
      | inr hbd13 =>
        exact t0_outside_box_global_lower_bound d u b l n hd hb hR512 hroom hnBound hl9 (Or.inr hbd13)
      | inl hbd_lt =>
        have hbd12 : b * d ≤ 12 := Nat.le_of_lt_succ hbd_lt
        have hd12 : d ≤ 12 := Nat.le_trans (by
          have h := Nat.mul_le_mul_right d hb
          rw [Nat.one_mul] at h
          exact h) hbd12
        have hb12 : b ≤ 12 := Nat.le_trans (by
          have h := Nat.mul_le_mul_left b hd
          rw [Nat.mul_one] at h
          exact h) hbd12
        have hjf := (slope_and_room_force_235_over_42_l_bound 0 d u b l hd hb hroom hslope).1
        have hjmin : minJFloor d ≤ certJ d u := minJFloor_le_of_mul d (certJ d u) hjf
        rw [hl_eq] at hslope hnBound ⊢
        have hD_eq : certD d 9 = 192 * d := by
          unfold certD
          have hre : 16 * d * (9 + 3) = (16 * 12) * d := by ac_rfl
          rw [hre]
        have hR_eq : certR b d 9 = b * (192 * d) := by
          unfold certR
          rw [hD_eq]
        -- Must have d = 12 and b = 1; every other pair fails slope even at minJFloor d.
        have hdb_eq : d = 12 ∧ b = 1 := by
          cases hdec : decide (d = 12 ∧ b = 1) with
          | true => exact of_decide_eq_true hdec
          | false =>
            have hne : ¬ (d = 12 ∧ b = 1) := of_decide_eq_false hdec
            have hfail := checkLowBoxInfeasible_sound d b hd hd12 hb hb12 hbd12 hne
            dsimp only at hfail
            rw [hD_eq, hR_eq] at hslope
            have hmono_slope :
                (b * (192 * d) * minJFloor d + 48 * (192 * d + minJFloor d) + 2) * 2 ≤
                (b * (192 * d) * certJ d u + 48 * (192 * d + certJ d u) + 2) * 2 := by
              have h1 := Nat.mul_le_mul_left (b * (192 * d)) hjmin
              have h2 := Nat.mul_le_mul_left 48 (Nat.add_le_add_left hjmin (192 * d))
              exact Nat.mul_le_mul_right 2 (Nat.add_le_add_right (Nat.add_le_add h1 h2) 2)
            exact absurd (Nat.le_trans hmono_slope hslope) (Nat.not_le_of_gt hfail)
        rcases hdb_eq with ⟨hd12_eq, hb1_eq⟩
        rw [hd12_eq] at hjmin hnBound ⊢
        rw [hb1_eq] at hnBound ⊢
        have hj1078 : 1078 ≤ certJ 12 u := hjmin
        have h2n : 2 ^ 18 < 2 ^ n := by
          have hsum : 2304 + 512 + 2304 + 1078 ≤
              certR 1 12 9 + 2 ^ 9 + certD 12 9 + certJ 12 u :=
            Nat.add_le_add_left hj1078 _
          have hm := Nat.mul_le_mul_left 64 hsum
          exact Nat.lt_of_lt_of_le (by decide : 2 ^ 18 < 64 * (2304 + 512 + 2304 + 1078))
            (Nat.le_trans hm hnBound)
        have hn19 : 19 ≤ n := pow2_lt_implies_lt h2n
        have hbase : 2 ^ 74 < certProd 12 1 9 19 := e0_75_exact_sharpness_and_385_margin.2.1
        have hmono : certProd 12 1 9 19 ≤ certProd 12 1 9 n :=
          certProd_mono (Nat.le_refl _) (Nat.le_refl 9) hn19
        exact Nat.lt_of_lt_of_le hbase hmono
  have he75 : 75 ≤ e := pow2_lt_implies_lt (Nat.lt_of_lt_of_le hPgt hthresh)
  exact ⟨hPgt, he75⟩

/-! ### 3. Ledger-vs-Rate Split (`R1` Kill Gate) & Logarithmic-vs-Polynomial Tower Dichotomy -/

/-- Decoupled amplification ledger (`R2-R4` ONLY, without `R1` multiplicativity):
    allows both geometric-in-`l` (`2^l`) and affine-in-`l` (`512*(l + 3)`) scales as instances
    of the exact same product-formula squeeze, isolating `R1` as a pure rate hypothesis. -/
structure AmplificationLedger where
  scale : Nat → Int
  errBound : Int
  height : Nat → Int
  archCost : Nat → Int
  finiteGain : Nat → Int
  ledger_lower : ∀ m : Nat, finiteGain m ≤ height m
  ledger_upper : ∀ m : Nat, height m ≤ archCost m + errBound
  forcedMain : Int
  residualGain : Nat → Int
  arch_decomp : ∀ m : Nat, archCost m = forcedMain * scale m
  finite_decomp : ∀ m : Nat,
    forcedMain * scale m + scale m * residualGain m - errBound ≤ finiteGain m

/-- Concrete `AmplificationLedger` instance modeling the upstream affine-in-`l` (`SlopeOne`)
    scale `scale l = 512 * (l + 3)` with `m`-independent constant `2996 * h` (`h >= 0`). -/
def affineSlopeOneLedger (h rad : Int) (hstep : ∀ l : Nat,
    (512 * ((l + 3 : Nat) : Int)) * (h - rad) ≤ 2996 * h) : AmplificationLedger where
  scale := fun l => 512 * ((l + 3 : Nat) : Int)
  errBound := 1498 * h
  height := fun l => 2 * (512 * ((l + 3 : Nat) : Int)) * h + 1498 * h
  archCost := fun l => 2 * h * (512 * ((l + 3 : Nat) : Int))
  finiteGain := fun l =>
    2 * h * (512 * ((l + 3 : Nat) : Int)) +
      (512 * ((l + 3 : Nat) : Int)) * (h - rad) - 1498 * h
  ledger_lower := fun l => by
    have hs := hstep l
    have h2996 : 2996 * h = 1498 * h + 1498 * h := by
      rw [show (2996 : Int) = 1498 + 1498 from rfl, Int.add_mul]
    have hadd := Int.add_le_add_left hs (2 * h * (512 * ((l + 3 : Nat) : Int)))
    have hsub := Int.add_le_add_right hadd (-(1498 * h))
    have hl : 2 * h * (512 * ((l + 3 : Nat) : Int)) +
        512 * ((l + 3 : Nat) : Int) * (h - rad) + -(1498 * h) =
        2 * h * (512 * ((l + 3 : Nat) : Int)) +
        512 * ((l + 3 : Nat) : Int) * (h - rad) - 1498 * h :=
      (@Int.sub_eq_add_neg _ (1498 * h)).symm
    have hr : 2 * h * (512 * ((l + 3 : Nat) : Int)) + 2996 * h + -(1498 * h) =
        2 * (512 * ((l + 3 : Nat) : Int)) * h + 1498 * h := by
      rw [h2996]
      have hre : 2 * h * (512 * ((l + 3 : Nat) : Int)) + (1498 * h + 1498 * h) + -(1498 * h) =
          (1498 * h + -(1498 * h)) + (2 * (512 * ((l + 3 : Nat) : Int)) * h + 1498 * h) := by
        ac_rfl
      rw [hre, Int.add_right_neg, Int.zero_add]
    rw [hl, hr] at hsub
    exact hsub
  ledger_upper := fun l => by
    have hre : 2 * (512 * ((l + 3 : Nat) : Int)) * h + 1498 * h =
        2 * h * (512 * ((l + 3 : Nat) : Int)) + 1498 * h := by ac_rfl
    rw [hre]
    exact Int.le_refl _
  forcedMain := 2 * h
  residualGain := fun _ => h - rad
  arch_decomp := fun _ => rfl
  finite_decomp := fun _ => Int.le_refl _

private theorem int_sq_eq_zero_implies_zero (a : Int) (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hmul : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [hmul] at h
      have hnat : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
      exact absurd hnat (Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.succ_ne_zero k))
  | negSucc k =>
    have hmul : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [hmul] at h
    have hnat : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
    exact absurd hnat (Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.succ_ne_zero k))

/-- Theorem 8 (`AmplificationLedger` squeeze independent of `R1`, and universal affine refutation of `R1`):
    (1) Every `AmplificationLedger` obeys `scale m * residualGain m <= 2 * errBound` for EVERY `m`,
        using ONLY `(R2-R4)` and arbitrary `scale : Nat -> Int`.
    (2) NO affine scale `scale l = a * l + b` with nonzero slope `a != 0` satisfies `R1`
        (`scale 0 = 1` and `scale (m + n) = scale m * scale n`). -/
theorem amplification_ledger_squeeze_and_affine_refutes_r1 :
    (∀ (L : AmplificationLedger) (m : Nat),
      L.scale m * L.residualGain m ≤ 2 * L.errBound) ∧
    (∀ a b : Int,
      let sc : Nat → Int := fun l => a * (l : Int) + b
      sc 0 = 1 → (∀ m n : Nat, sc (m + n) = sc m * sc n) → a = 0) := by
  constructor
  · intro L m
    have h1 := L.finite_decomp m
    have h2 := L.ledger_lower m
    have h3 := L.ledger_upper m
    rw [L.arch_decomp m] at h3
    have hchain := Int.le_trans h1 (Int.le_trans h2 h3)
    have hadd := Int.add_le_add_right hchain L.errBound
    rw [Int.sub_add_cancel] at hadd
    have h2e : L.forcedMain * L.scale m + L.errBound + L.errBound =
        L.forcedMain * L.scale m + 2 * L.errBound := by
      rw [Int.add_assoc]
      congr 1
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
    rw [h2e] at hadd
    have hsub := Int.add_le_add_left hadd (-(L.forcedMain * L.scale m))
    have hl : -(L.forcedMain * L.scale m) +
        (L.forcedMain * L.scale m + L.scale m * L.residualGain m) =
        L.scale m * L.residualGain m := by
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    have hr : -(L.forcedMain * L.scale m) +
        (L.forcedMain * L.scale m + 2 * L.errBound) = 2 * L.errBound := by
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    rw [hl, hr] at hsub
    exact hsub
  · intro a b sc h0 hmul
    dsimp only [sc] at h0 hmul
    rw [show ((0 : Nat) : Int) = 0 from rfl, Int.mul_zero, Int.zero_add] at h0
    have h2 := hmul 1 1
    rw [h0, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one] at h2
    have h2a : a * ((1 + 1 : Nat) : Int) + 1 = a + a + 1 := by
      rw [show ((1 + 1 : Nat) : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one]
    have hsq : (a + 1) * (a + 1) = a * a + (a + a + 1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_one]
      ac_rfl
    rw [h2a, hsq] at h2
    have haa : a * a = 0 := by
      have h := congrArg (fun u => u + -(a + a + 1)) h2
      have hl : a + a + 1 + -(a + a + 1) = 0 := Int.add_right_neg _
      have hr : a * a + (a + a + 1) + -(a + a + 1) = a * a := by
        rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
      rw [hl, hr] at h
      exact h.symm
    exact int_sq_eq_zero_implies_zero a haa

/-- Theorem 9 (Fixed gluing/range-constant shift preserves tower slope identically):
    Replacing a power-of-2 gluing factor `2^k1` by `2^k2` (`k2 <= k1`, `k1 - k2 < e`) shifts the
    binary ceiling exponent `e` by `k1 - k2` ONLY (`2^35 -> 2^10` shifts `e` by `-25` and cannot
    change linear slope in `t` or collapse a tower level). -/
theorem gluing_constant_shift_preserves_tower_slope
    (Q k1 k2 e : Nat) (hk : k2 ≤ k1) (he : k1 - k2 < e) :
    (2 ^ (e - 1) < 2 ^ k1 * Q ∧ 2 ^ k1 * Q ≤ 2 ^ e) ↔
    (2 ^ (e - (k1 - k2) - 1) < 2 ^ k2 * Q ∧ 2 ^ k2 * Q ≤ 2 ^ (e - (k1 - k2))) := by
  let d := k1 - k2
  have hk1 : k1 = k2 + d := (Nat.add_sub_of_le hk).symm
  have hd_pos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
  have he_eq : e = (e - d) + d := (Nat.sub_add_cancel (Nat.le_of_lt he)).symm
  have he1_eq : e - 1 = (e - d - 1) + d := by
    have hge1 : 1 ≤ e - d := Nat.le_sub_of_add_le (by
      rw [Nat.add_comm]
      exact he)
    have h1 : (e - d - 1) + d + 1 = (e - d) + d := by
      have h2 := Nat.sub_add_cancel hge1
      have hre : (e - d - 1) + d + 1 = ((e - d - 1) + 1) + d := by ac_rfl
      rw [hre, h2]
    rw [← he_eq] at h1
    have h3 : e - 1 + 1 = e := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le d) he)
    exact Nat.add_right_cancel (h3.trans h1.symm)
  have hQ_eq : 2 ^ k1 * Q = 2 ^ d * (2 ^ k2 * Q) := by
    rw [hk1, Nat.pow_add]
    ac_rfl
  have hpow_e : 2 ^ e = 2 ^ d * 2 ^ (e - d) := by
    have h1 : 2 ^ ((e - d) + d) = 2 ^ d * 2 ^ (e - d) := by rw [Nat.pow_add, Nat.mul_comm]
    rw [← he_eq] at h1
    exact h1
  have hpow_e1 : 2 ^ (e - 1) = 2 ^ d * 2 ^ (e - d - 1) := by
    have h1 : 2 ^ ((e - d - 1) + d) = 2 ^ d * 2 ^ (e - d - 1) := by rw [Nat.pow_add, Nat.mul_comm]
    rw [← he1_eq] at h1
    exact h1
  rw [hQ_eq, hpow_e, hpow_e1]
  constructor
  · rintro ⟨hlt, hle⟩
    exact ⟨nat_lt_of_mul_lt_mul_left hlt, nat_le_of_mul_le_mul_left hd_pos hle⟩
  · rintro ⟨hlt, hle⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hlt hd_pos, Nat.mul_le_mul_left (2 ^ d) hle⟩

/-- Theorem 10 (Logarithmic auxiliary degree forces exponential Witt level `m = 2^l`):
    If `D(l) = c * (l + 3)` (`c >= 1`) satisfies `rhoDen * D(l) > (t + 2) * (rhoNum * c)` with
    `rhoDen >= 1`, then `rhoDen * (l + 3) > rhoNum * (t + 2)` and hence
    `2 ^ ((rhoNum * (t + 2)) / rhoDen) <= 8 * 2 ^ l` (exponential lower bound on `m = 2^l` in `t`). -/
theorem log_degree_forces_exp_level (c rhoNum rhoDen t l : Nat)
    (_hc : 1 ≤ c) (_hrd : 1 ≤ rhoDen)
    (hsl : (t + 2) * (rhoNum * c) < rhoDen * (c * (l + 3))) :
    rhoNum * (t + 2) < rhoDen * (l + 3) ∧
    2 ^ (rhoNum * (t + 2) / rhoDen) ≤ 8 * 2 ^ l := by
  have hc_lt : c * (rhoNum * (t + 2)) < c * (rhoDen * (l + 3)) := by
    have hl : c * (rhoNum * (t + 2)) = (t + 2) * (rhoNum * c) := by ac_rfl
    have hr : c * (rhoDen * (l + 3)) = rhoDen * (c * (l + 3)) := by ac_rfl
    rw [hl, hr]
    exact hsl
  have hlt : rhoNum * (t + 2) < rhoDen * (l + 3) := nat_lt_of_mul_lt_mul_left hc_lt
  have hdiv : rhoNum * (t + 2) / rhoDen ≤ l + 3 := by
    cases Nat.lt_or_ge (l + 3) (rhoNum * (t + 2) / rhoDen) with
    | inr hle => exact hle
    | inl hgt =>
      have hm := Nat.mul_le_mul_left rhoDen (Nat.le_of_lt hgt)
      have hdm : rhoDen * (rhoNum * (t + 2) / rhoDen) ≤ rhoNum * (t + 2) :=
        Nat.mul_div_le (rhoNum * (t + 2)) rhoDen
      have hcontra := Nat.lt_of_le_of_lt (Nat.le_trans hm hdm) hlt
      exact absurd hcontra (Nat.lt_irrefl _)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hdiv
  have h8 : 2 ^ (l + 3) = 8 * 2 ^ l := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [h8] at hpow
  exact ⟨hlt, hpow⟩

private theorem sq_succ_lt_pow2_from6 (k : Nat) :
    (k + 7) * (k + 7) < 2 ^ (k + 6) := by
  induction k with
  | zero => decide
  | succ j ih =>
    have hpow : 2 ^ (j + 1 + 6) = 2 ^ (j + 6) + 2 ^ (j + 6) := by
      have hi : j + 1 + 6 = (j + 6) + 1 := by ac_rfl
      rw [hi, Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    have hdiff : (j + 1 + 7) * (j + 1 + 7) ≤ (j + 7) * (j + 7) + (j + 7) * (j + 7) := by
      have heq : j + 1 + 7 = (j + 7) + 1 := by ac_rfl
      rw [heq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      apply Nat.add_le_add_left
      have h1 : 2 * (j + 7) + 1 ≤ (j + 7) * (j + 7) := by
        have hge7 : 7 ≤ j + 7 := Nat.le_add_left 7 j
        have h3 : 3 ≤ j + 7 := Nat.le_trans (by decide : 3 ≤ 7) hge7
        have hm := Nat.mul_le_mul_right (j + 7) h3
        have h3eq : 3 * (j + 7) = 2 * (j + 7) + (j + 7) := by
          rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [h3eq] at hm
        have h1le : 1 ≤ j + 7 := Nat.le_trans (by decide : 1 ≤ 7) hge7
        exact Nat.le_trans (Nat.add_le_add_left h1le (2 * (j + 7))) hm
      have hre : j + 7 + (j + 7 + 1) = 2 * (j + 7) + 1 := by
        rw [Nat.two_mul]
        ac_rfl
      rw [hre]
      exact h1
    have hlt2 : (j + 7) * (j + 7) + (j + 7) * (j + 7) < 2 ^ (j + 6) + 2 ^ (j + 6) :=
      Nat.add_lt_add ih ih
    exact Nat.lt_of_le_of_lt hdiff hlt2

/-- Theorem 11 (Polynomial degree `D(m) >= c * m^a` achieves polynomial level `m` and collapses
    the double-exponential tower by a full exponential level):
    (1) If `D(m) >= c * m^a` (`a >= 1, c >= 1`) with error `j <= J0 * c` (`J0 >= 1`), then the
        linear/polynomial choice `m = J0 * (t + 2) + 1` universally satisfies `(t + 2) * j < D(m)`.
    (2) For EVERY `t >= 6`, `(t + 1) * (t + 1) < 2^t`; hence for EVERY `J0 >= 1` and EVERY
        `t >= max 6 J0`, the polynomial level `m_poly = J0 * (t + 2) + 1` satisfies
        `m_poly < 2^t` (dropping `2^m` from double-exponential `2^(2^t)` to single-exponential `2^(O(t))`). -/
theorem poly_degree_achieves_poly_level_and_collapses_tower :
    (∀ c a J0 t j D : Nat,
      1 ≤ c → 1 ≤ a → 1 ≤ J0 →
      j ≤ J0 * c →
      c * (J0 * (t + 2) + 1) ^ a ≤ D →
      (t + 2) * j < D) ∧
    (∀ t : Nat, 6 ≤ t → (t + 1) * (t + 1) < 2 ^ t) ∧
    (∀ J0 t : Nat, 6 ≤ t → J0 ≤ t → J0 * (t + 2) + 1 < 2 ^ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c a J0 t j D hc ha _ hj hD
    have hm_le_pow : J0 * (t + 2) + 1 ≤ (J0 * (t + 2) + 1) ^ a := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      rw [ha_eq, Nat.pow_succ]
      have hpos : 1 ≤ (J0 * (t + 2) + 1) ^ (a - 1) :=
        Nat.one_le_pow (a - 1) (J0 * (t + 2) + 1) (Nat.succ_pos _)
      have hm := Nat.mul_le_mul_right (J0 * (t + 2) + 1) hpos
      rw [Nat.one_mul] at hm
      exact hm
    have hlt1 : J0 * (t + 2) < (J0 * (t + 2) + 1) ^ a :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hm_le_pow
    have hlt2 : c * (J0 * (t + 2)) < c * (J0 * (t + 2) + 1) ^ a :=
      Nat.mul_lt_mul_of_pos_left hlt1 (Nat.lt_of_lt_of_le (by decide : 0 < 1) hc)
    have hle_j : (t + 2) * j ≤ c * (J0 * (t + 2)) := by
      have hm := Nat.mul_le_mul_left (t + 2) hj
      have hre : (t + 2) * (J0 * c) = c * (J0 * (t + 2)) := by ac_rfl
      rw [hre] at hm
      exact hm
    exact Nat.lt_of_le_of_lt hle_j (Nat.lt_of_lt_of_le hlt2 hD)
  · intro t ht
    have hsub : t = (t - 6) + 6 := (Nat.sub_add_cancel ht).symm
    rw [hsub]
    have h1 : (t - 6) + 6 + 1 = (t - 6) + 7 := Nat.add_assoc (t - 6) 6 1
    rw [h1]
    exact sq_succ_lt_pow2_from6 (t - 6)
  · intro J0 t ht6 hJt
    have hsub : t = (t - 6) + 6 := (Nat.sub_add_cancel ht6).symm
    have hsq : (t + 1) * (t + 1) < 2 ^ t := by
      rw [hsub]
      have h1 : (t - 6) + 6 + 1 = (t - 6) + 7 := Nat.add_assoc (t - 6) 6 1
      rw [h1]
      exact sq_succ_lt_pow2_from6 (t - 6)
    have hle : J0 * (t + 2) + 1 ≤ (t + 1) * (t + 1) := by
      have hm := Nat.mul_le_mul_right (t + 2) hJt
      have hadd := Nat.add_le_add_right hm 1
      have hid : t * (t + 2) + 1 = (t + 1) * (t + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_two]
        ac_rfl
      rw [hid] at hadd
      exact hadd
    exact Nat.lt_of_le_of_lt hle hsq

theorem divisibility_and_affine_bounds :
    (∀ m p : Nat, 1 ≤ m → m < p → ¬ (p ∣ m)) ∧
    (∀ (h rad : Int) (hstep : ∀ l : Nat, (512 * ((l + 3 : Nat) : Int)) * (h - rad) ≤ 2996 * h)
      (l : Nat),
        (affineSlopeOneLedger h rad hstep).scale l *
          (affineSlopeOneLedger h rad hstep).residualGain l ≤
          2 * (affineSlopeOneLedger h rad hstep).errBound) ∧
    (235 * 2 < 23 * 21 ∧ 35 - 10 = 25) := by
  refine ⟨rank_three_and_divisibility.2, ?_, by decide⟩
  intro h rad hstep l
  exact amplification_ledger_squeeze_and_affine_refutes_r1.1 (affineSlopeOneLedger h rad hstep) l

/-! ### 4. Linear-Defect Constant-Floor Saturation & Sequential-Cutoff Tower Blowup

When an additive-fiber bound has error growing linearly with the fiber count `p`
(`A >= (c_num / c_den) * p * B - err(p)` with `err(p) >= k_err * p`), dividing by `p`
leaves a positive constant floor `(c_den * k_err) / c_num` that never vanishes as `p` grows.
By contrast, a fixed or sublinear error `err(p) <= E_0` drives `B` below every `1 / N`.
Separately, breaking uniform-cutoff cancellation sequentially across `m` stages forces
tower-exponential reciprocal cutoffs `tower2 m`, which stays bounded only when `m` is fixed.
-/

/-- Base-2 exponential tower: `tower2 0 = 1`, `tower2 (m + 1) = 2 ^ tower2 m`. -/
def tower2 : Nat → Nat
  | 0 => 1
  | m + 1 => 2 ^ tower2 m

private theorem nat_lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih 1) (Nat.add_le_add_left h1 (2 ^ k))

private theorem tower2_strict_mono_step (m : Nat) : tower2 m < tower2 (m + 1) :=
  nat_lt_pow2 (tower2 m)

private theorem m_le_tower2 (m : Nat) : m < tower2 m := by
  induction m with
  | zero => decide
  | succ k ih =>
    exact Nat.lt_of_le_of_lt ih (tower2_strict_mono_step k)

/-- Theorem 12 (Linear-Defect Constant-Floor Saturation vs Sublinear-Error Squeezing):
    For cleared-denominator fiber amplification `c_num * p * b_num <= c_den * b_den * (A + err p)`
    (representing `A >= (c_num / c_den) * p * (b_num / b_den) - err p`):
    (1) Linear-defect saturation wall: if `err p >= k_err * p` for all `p`, then EVERY rational
        `b_num / b_den` below the constant floor `c_num * b_num <= c_den * b_den * k_err` satisfies
        `c_num * p * b_num <= c_den * b_den * (0 + err p)` for every `p`, so increasing `p` can
        never force `b_num / b_den` below the positive floor `(c_den * k_err) / c_num`.
    (2) Sharp equality witness: at `c_num = 1, A = 0, err p = p, b_num = c_den, b_den = 1`, the
        bound saturates identically for every `p`.
    (3) Contrast (bounded / sublinear error `err p <= E0`): at the finite fiber count
        `p0 = c_den * N * (A + E0) + 1`, `c_num * p0 * b_num <= c_den * b_den * (A + E0)` with
        `1 <= c_num` and `1 <= b_den` forces `N * b_num < b_den` (i.e. `b_num / b_den < 1 / N`),
        driving the ratio below every reciprocal `1 / N`. -/
theorem linear_error_constant_floor_saturation :
    (∀ (c_num c_den k_err b_num b_den : Nat) (err : Nat → Nat),
      (∀ p : Nat, k_err * p ≤ err p) →
      c_num * b_num ≤ c_den * b_den * k_err →
      ∀ p : Nat, c_num * p * b_num ≤ c_den * b_den * (0 + err p)) ∧
    (∀ c_den p : Nat, 1 * p * c_den = c_den * 1 * (0 + p)) ∧
    (∀ (c_num c_den A E0 b_num b_den N : Nat),
      1 ≤ c_num → 1 ≤ b_den →
      c_num * (c_den * N * (A + E0) + 1) * b_num ≤ c_den * b_den * (A + E0) →
      N * b_num < b_den) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c_num c_den k_err b_num b_den err herr hfloor p
    rw [Nat.zero_add]
    have h1 : c_num * p * b_num = p * (c_num * b_num) := by ac_rfl
    rw [h1]
    have h2 : p * (c_num * b_num) ≤ p * (c_den * b_den * k_err) := Nat.mul_le_mul_left p hfloor
    have h3 : p * (c_den * b_den * k_err) = c_den * b_den * (k_err * p) := by ac_rfl
    rw [h3] at h2
    exact Nat.le_trans h2 (Nat.mul_le_mul_left (c_den * b_den) (herr p))
  · intro c_den p
    rw [Nat.one_mul, Nat.mul_one, Nat.zero_add, Nat.mul_comm]
  · intro c_num c_den A E0 b_num b_den N hc hb hbound
    cases b_num with
    | zero =>
      rw [Nat.mul_zero]
      exact hb
    | succ bn =>
      by_cases hlt : N * (bn + 1) < b_den
      · exact hlt
      · exfalso
        have hge : b_den ≤ N * (bn + 1) := Nat.le_of_not_lt hlt
        have h1 : (c_den * N * (A + E0) + 1) * (bn + 1) ≤
            c_num * (c_den * N * (A + E0) + 1) * (bn + 1) := by
          have hm := Nat.mul_le_mul_right (c_den * N * (A + E0) + 1) hc
          rw [Nat.one_mul] at hm
          exact Nat.mul_le_mul_right (bn + 1) hm
        have h2 : c_den * b_den * (A + E0) + 1 ≤ (c_den * N * (A + E0) + 1) * (bn + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          have hmul : c_den * b_den * (A + E0) ≤ c_den * N * (A + E0) * (bn + 1) := by
            have hre : c_den * N * (A + E0) * (bn + 1) = c_den * (N * (bn + 1)) * (A + E0) := by
              ac_rfl
            rw [hre]
            exact Nat.mul_le_mul_right (A + E0) (Nat.mul_le_mul_left c_den hge)
          exact Nat.add_le_add hmul (Nat.succ_pos bn)
        exact Nat.not_le_of_gt (Nat.lt_succ_self (c_den * b_den * (A + E0)))
          (Nat.le_trans h2 (Nat.le_trans h1 hbound))

/-- Theorem 13 (Uniform-Cutoff Cancellation Trap & Sequential-Cutoff Tower Lower Bound):
    (1) Uniform cutoff trap: for every cutoff `a >= 1` and ramification `d`, `2 * d <= a + 2 * d`,
        so a scale-invariant multiplier `(a + 2 * d) / a` multiplied by `a` never drops below `2 * d`.
    (2) Sequential decoupling blowup: if reciprocal cutoffs `A : Nat -> Nat` obey `1 <= A 0` and
        `2 ^ A s <= A (s + 1)` for every `s < m`, then `tower2 m <= A m`.
    (3) Strict tower growth and domination over single exponentials: `tower2 4 = 65536`,
        `tower2 m < tower2 (m + 1)` for all `m`, and `2 ^ m < tower2 (m + 1)` for all `m`. -/
theorem sequential_cutoff_tower_lower_bound :
    (∀ a d : Nat, 2 * d ≤ a + 2 * d) ∧
    (∀ (m : Nat) (A : Nat → Nat),
      1 ≤ A 0 → (∀ s : Nat, s < m → 2 ^ A s ≤ A (s + 1)) → tower2 m ≤ A m) ∧
    (tower2 4 = 65536 ∧
      (∀ m : Nat, tower2 m < tower2 (m + 1)) ∧
      (∀ m : Nat, 2 ^ m < tower2 (m + 1))) := by
  refine ⟨fun a d => Nat.le_add_left (2 * d) a, ?_, ?_, tower2_strict_mono_step, ?_⟩
  · intro m A h0 hstep
    induction m with
    | zero => exact h0
    | succ k ih =>
      have hk : tower2 k ≤ A k := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs))
      have hpow : 2 ^ tower2 k ≤ 2 ^ A k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      exact Nat.le_trans hpow (hstep k (Nat.lt_succ_self k))
  · decide
  · intro m
    unfold tower2
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (m_le_tower2 m)

end BareDefinition.S6Parent.TowerObstruction
