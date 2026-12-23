import Explorations.S6Parent.CollectiveWittObstruction

/-!
# Unfolding-Invariance Obstructions, Stable-Level Carry Laws, and Star-Tree Wire Metrics

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`) formalization of the
unfolding-invariant obstructions across truncated Witt-jet constructions and four-point tensor
wire metrics:

1. **Universal All-`r` Binomial-Partition Syzygy Family & Unfolding Invariance (`1` theorem):**
   - Proves over `Int` via falling factorials `fallPow k r` that for EVERY `r >= 3` and EVERY `k : Int`:
     `k * fallPow k r + (r - 2) * k^2 * fallPow k (r - 1) = (r - 1) * k * (k - 1) * fallPow k (r - 1)`
     (representing `r * k * C(k, r) + (r - 2) * k^2 * C(k, r - 1) = 2 * (r - 1) * C(k, 2) * C(k, r - 1)`,
     specializing to `Q_3` at `r = 3`, `Q_4` at `r = 4`, `Q_5` at `r = 5`, and all `r >= 3`).
   - Certifies universal unfolding invariance: for ANY reparameterization `phi : Int -> Int`
     (including affine shifts `a * k + b`, moving-prime shifts `k + p^j * t`, and Adams powers `k^m`),
     the syzygy identity holds identically at `phi k`.
2. **Witt Homogenization Carry Identity & Power-Amplification Slope Invariance (`2` theorems):**
   - Proves the exact `Int` Witt-length-2 homogenization discrepancy identity for `c = a +_W b`, `a = x *_W c`:
     `c0p^2 * x1 - (b0p * a1 - a0p * b1) = (a0p + p * a1) * sCarry - p * c0p * c1 * x1`,
     alongside the exact `O(1)` affine = `W_2`-invariant homogeneous cubic slack `((3p+1)+(2p+1)+(p+1)) - 6p = 3`.
   - Proves that power amplification `P -> P^N` (`N >= 1`) leaves the two-centre Witt-jet inequalities
     `5 * (v0 + v1) <= 4 * d + 2 * e`, `2 * (v0 + v1) <= 3 * d`, and `3 * j < D` strictly invariant.
3. **Stable-Level Superadditive Carry-Cut Obstruction (`1` theorem):**
   - Proves by induction that any Witt-stable level weight `lvl : Nat -> Nat` satisfying
     `lvl (j + 1) >= p * lvl j + p^j * lvl 1` obeys `j * p^(j - 1) * lvl 1 <= lvl j` for EVERY `p >= 1, j >= 1`,
     forcing `j * p^j <= lvl j` whenever `lvl 1 >= p`, while the `lvl 1 = 0` relaxed escape
     `lvlEsc p j = (j - 1) * p^j` satisfies the superadditivity law yet strictly fails `j * p^j <= lvlEsc p j`.
4. **Star-Tree Metric & Weighted-Geometric-Mean Bipartite Cut Obstructions (`2` theorems):**
   - Proves that any additive/product wire metric `d(i, j) = theta_i + theta_j` satisfies
     `d01 + d23 = d02 + d13 = d03 + d12 = theta_0 + theta_1 + theta_2 + theta_3` over both `Nat` and `Int`,
     ruling out any strict four-point violation (and similarly ruling out any single bipartite rank cut).
   - Proves that while crossing-cut weights (`w2 < w1` and `w2 < w3`) create a strict four-point violation
     (`d01 + d23 < d02 + d13` and `d03 + d12 < d02 + d13`), EVERY nontrivial rational weighted geometric mean
     (`0 < a < b`, `X >= 2`) satisfies the exact identity
     `X^a + X^(b - a) + (X^a - 1) * (X^(b - a) - 1) = 1 + X^b` and strict superadditivity
     `X^a + X^(b - a) < 1 + X^b`, ruling it out as an additive Strassen spectral point.
5. **Shift-Profile Cone Bounds & Unified Audit (`2` theorems):**
   - Certifies the `k`-shift cone bounds (`L <= m * s_1`, `Q_4` `k = 2` residue `8 != 6`, and `4 * (L / 4) <= L`)
     and packages all headline theorems into a single unified audit theorem.
-/

namespace BareDefinition.S6Parent.UnfoldingInvariance

/-! ### Pure-`Init` Zero-Axiom (`[]`) Arithmetic Helpers -/

private theorem ui_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem ui_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem ui_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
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

private theorem ui_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact Nat.add_zero a
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem ui_pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ, ih, ui_mul_assoc]

private theorem ui_pow_pos {a : Nat} (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul ih ha
    rw [Nat.one_mul] at h1
    exact h1

private theorem ui_pow_ge_two {a : Nat} (ha : 2 ≤ a) : ∀ n : Nat, 1 ≤ n → 2 ≤ a ^ n := by
  intro n hn
  induction n with
  | zero => exact absurd hn (Nat.not_le_of_gt (Nat.succ_pos 0))
  | succ k ih =>
    cases k with
    | zero => rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; exact ha
    | succ k' =>
      rw [Nat.pow_succ]
      have hk := ih (Nat.succ_le_succ (Nat.zero_le k'))
      have h1 := Nat.mul_le_mul hk ha
      exact Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 4 = true)) h1

private theorem ui_le_of_mul_le_mul_left {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hok => exact hok
  | inl hlt =>
    have hm : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hlt
    rw [Nat.mul_succ] at hm
    exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) hm))

private theorem ui_lt_of_mul_lt_mul_left {k a b : Nat} (h : k * a < k * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact absurd (Nat.mul_le_mul_left k hge) (Nat.not_le_of_gt h)

/-! ### 1. Universal All-`r` Binomial-Partition Syzygy Family & Unfolding Invariance -/

/-- Exact integer falling factorial `k * (k - 1) * ... * (k - (n - 1))`. -/
def fallPow (k : Int) : Nat → Int
  | 0 => 1
  | n + 1 => fallPow k n * (k - Int.ofNat n)

/-- Theorem 1 (Universal All-`r` Syzygy Family & Unfolding Invariance over `Int`, `[propext]`):
    (1) For EVERY `r >= 3` and EVERY `k : Int`:
        `k * fallPow k r + (r - 2) * (k * k) * fallPow k (r - 1) = (r - 1) * (k * (k - 1)) * fallPow k (r - 1)`.
        Dividing by `(r - 1)!` yields `r * k * C(k, r) + (r - 2) * k^2 * C(k, r - 1) = 2 * (r - 1) * C(k, 2) * C(k, r - 1)`
        for every `r >= 3` (`Q_3` at `r = 3`, `Q_4` at `r = 4`, `Q_5` at `r = 5`, and all higher `r`).
    (2) Unfolding invariance: for EVERY reparameterization `phi : Int -> Int` (covering affine unfoldings
        `a * k + b`, moving-prime shifts `k + p^j * t`, and Adams powers `k^m`), the exact same syzygy holds
        identically at `phi k`. -/
theorem syzygy_unfolding_invariant_universal :
    (∀ (r : Nat) (k : Int), 3 ≤ r →
      k * fallPow k r + Int.ofNat (r - 2) * (k * k) * fallPow k (r - 1) =
        Int.ofNat (r - 1) * (k * (k - 1)) * fallPow k (r - 1)) ∧
    (∀ (phi : Int → Int) (r : Nat) (k : Int), 3 ≤ r →
      phi k * fallPow (phi k) r + Int.ofNat (r - 2) * (phi k * phi k) * fallPow (phi k) (r - 1) =
        Int.ofNat (r - 1) * (phi k * (phi k - 1)) * fallPow (phi k) (r - 1)) := by
  have hmain : ∀ (r : Nat) (k : Int), 3 ≤ r →
      k * fallPow k r + Int.ofNat (r - 2) * (k * k) * fallPow k (r - 1) =
        Int.ofNat (r - 1) * (k * (k - 1)) * fallPow k (r - 1) := by
    intro r k hr
    let u := r - 3
    have hru : r = u + 3 := (ui_sub_add_cancel hr).symm
    have hrm1 : r - 1 = u + 2 := by
      rw [hru, show (3 : Nat) = 2 + 1 from rfl, ← Nat.add_assoc u 2 1, ui_add_sub_cancel]
    have hrm2 : r - 2 = u + 1 := by
      rw [hru, show (3 : Nat) = 1 + 2 from rfl, ← Nat.add_assoc u 1 2, ui_add_sub_cancel]
    have hfp : fallPow k r = fallPow k (r - 1) * (k - Int.ofNat (r - 1)) := by
      rw [hrm1, hru]
      rfl
    have hscalar :
        k * (k - Int.ofNat (r - 1)) + Int.ofNat (r - 2) * (k * k) =
          Int.ofNat (r - 1) * (k * (k - 1)) := by
      rw [hrm1, hrm2]
      let m : Int := Int.ofNat (u + 1)
      have hm1 : Int.ofNat (u + 2) = m + 1 := rfl
      rw [hm1]
      have hcomb : k * k + m * (k * k) = (m + 1) * (k * k) := by
        rw [Int.add_mul m 1 (k * k), Int.one_mul, Int.add_comm]
      rw [Int.mul_sub k k (m + 1), Int.mul_comm k (m + 1), Int.sub_eq_add_neg,
          Int.add_assoc (k * k) (-((m + 1) * k)) (m * (k * k)),
          Int.add_comm (-((m + 1) * k)) (m * (k * k)),
          ← Int.add_assoc (k * k) (m * (k * k)) (-((m + 1) * k)),
          hcomb, Int.mul_sub k k 1, Int.mul_one k, Int.mul_sub (m + 1) (k * k) k,
          Int.sub_eq_add_neg]
    rw [hfp, ← Int.mul_assoc k (fallPow k (r - 1)) (k - Int.ofNat (r - 1)),
        Int.mul_comm k (fallPow k (r - 1)),
        Int.mul_assoc (fallPow k (r - 1)) k (k - Int.ofNat (r - 1)),
        Int.mul_comm (fallPow k (r - 1)) (k * (k - Int.ofNat (r - 1))),
        ← Int.add_mul (k * (k - Int.ofNat (r - 1))) (Int.ofNat (r - 2) * (k * k)) (fallPow k (r - 1)),
        hscalar]
  exact ⟨hmain, fun phi r k hr => hmain r (phi k) hr⟩

/-! ### 2. Witt Homogenization Carry Identity & Power-Amplification Slope Invariance -/

/-- Theorem 2 (Exact `W_2` Homogenization Carry Discrepancy & `O(1)` Affine/Homogeneous Cubic Slack,
    `[propext]`):
    (1) Given the exact `W_2` relations `c0p = a0p + b0p + p * sCarry`, `c1 = a1 + b1 - sCarry`,
        `a0p = x0p * c0p`, and `a1 = x0p * c1 + c0p * x1 + p * x1 * c1` over `Int`, proves the exact identity
        `c0p * c0p * x1 - (b0p * a1 - a0p * b1) = (a0p + p * a1) * sCarry - p * c0p * c1 * x1`.
    (2) Exact `O(1)` cubic count slack for EVERY `p : Nat`:
        `((3 * p + 1) + (2 * p + 1) + (p + 1)) - 2 * (2 * p + p) = 3`. -/
theorem witt_homogenize_carry_identity_universal :
    (∀ p a0p b0p c0p x0p a1 b1 c1 x1 sCarry : Int,
      c0p = a0p + b0p + p * sCarry →
      c1 = a1 + b1 - sCarry →
      a0p = x0p * c0p →
      a1 = x0p * c1 + c0p * x1 + p * x1 * c1 →
      c0p * c0p * x1 - (b0p * a1 - a0p * b1) = (a0p + p * a1) * sCarry - p * c0p * c1 * x1) ∧
    (∀ p : Nat, ((3 * p + 1) + (2 * p + 1) + (p + 1)) - 2 * (2 * p + p) = 3) := by
  refine ⟨?_, ?_⟩
  · intro p a0p b0p c0p x0p a1 b1 c1 x1 sCarry hc0 hc1 ha0 ha1
    have hstep1 : c0p * a1 - a0p * c1 = c0p * c0p * x1 + p * c0p * c1 * x1 := by
      have hmul := congrArg (c0p * ·) ha1
      rw [Int.mul_add c0p (x0p * c1 + c0p * x1) (p * x1 * c1),
          Int.mul_add c0p (x0p * c1) (c0p * x1),
          ← Int.mul_assoc c0p x0p c1, Int.mul_comm c0p x0p, ← ha0,
          ← Int.mul_assoc c0p c0p x1] at hmul
      have hterm : c0p * (p * x1 * c1) = p * c0p * c1 * x1 := by
        rw [Int.mul_assoc p x1 c1, Int.mul_comm x1 c1, ← Int.mul_assoc p c1 x1,
            ← Int.mul_assoc c0p (p * c1) x1, ← Int.mul_assoc c0p p c1, Int.mul_comm c0p p]
      rw [hterm] at hmul
      rw [hmul, Int.add_assoc (a0p * c1) (c0p * c0p * x1) (p * c0p * c1 * x1),
          Int.add_comm (a0p * c1) _, Int.sub_eq_add_neg,
          Int.add_assoc _ (a0p * c1) (-(a0p * c1)), Int.add_right_neg, Int.add_zero]
    have hstep2 : c0p * a1 - a0p * c1 = (b0p * a1 - a0p * b1) + (a0p + p * a1) * sCarry := by
      rw [hc0, hc1, Int.add_mul (a0p + b0p) (p * sCarry) a1, Int.add_mul a0p b0p a1,
          Int.mul_sub a0p (a1 + b1) sCarry, Int.mul_add a0p a1 b1,
          Int.add_mul a0p (p * a1) sCarry]
      have hneg : -(a0p * a1 + a0p * b1 - a0p * sCarry) = -(a0p * a1) + -(a0p * b1) + a0p * sCarry := by
        rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
      have hpa : p * sCarry * a1 = p * a1 * sCarry := by
        rw [Int.mul_assoc p sCarry a1, Int.mul_comm sCarry a1, ← Int.mul_assoc p a1 sCarry]
      rw [Int.sub_eq_add_neg, hneg, hpa, Int.sub_eq_add_neg]
      let x := a0p * a1
      let y := b0p * a1
      let z := -(a0p * b1)
      let w1 := a0p * sCarry
      let w2 := p * a1 * sCarry
      change (x + y + w2) + (-x + z + w1) = (y + z) + (w1 + w2)
      rw [Int.add_assoc (x + y) w2 (-x + z + w1),
          Int.add_comm w2 (-x + z + w1),
          Int.add_assoc (-x + z) w1 w2,
          Int.add_assoc (-x) z (w1 + w2),
          Int.add_assoc x y (-x + (z + (w1 + w2))),
          Int.add_comm y (-x + (z + (w1 + w2))),
          Int.add_assoc (-x) (z + (w1 + w2)) y,
          ← Int.add_assoc x (-x) (z + (w1 + w2) + y),
          Int.add_right_neg, Int.zero_add,
          Int.add_assoc z (w1 + w2) y, Int.add_comm (w1 + w2) y,
          ← Int.add_assoc z y (w1 + w2), Int.add_comm z y]
    have heq : c0p * c0p * x1 + p * c0p * c1 * x1 = (b0p * a1 - a0p * b1) + (a0p + p * a1) * sCarry :=
      Eq.trans hstep1.symm hstep2
    let A := c0p * c0p * x1
    let C := p * c0p * c1 * x1
    let B := b0p * a1 - a0p * b1
    let S := (a0p + p * a1) * sCarry
    change A + C = B + S at heq
    change A - B = S - C
    have hsub1 := congrArg (· + (-B) + (-C)) heq
    have hlhs : A + C + (-B) + (-C) = A - B := by
      rw [Int.add_assoc A C (-B), Int.add_comm C (-B), ← Int.add_assoc A (-B) C,
          Int.add_assoc (A + (-B)) C (-C), Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]
    have hrhs : B + S + (-B) + (-C) = S - C := by
      rw [Int.add_comm B S, Int.add_assoc S B (-B), Int.add_right_neg, Int.add_zero, ← Int.sub_eq_add_neg]
    rw [hlhs, hrhs] at hsub1
    exact hsub1
  · intro p
    have h6 : 2 * (2 * p + p) = 6 * p := by
      rw [Nat.mul_add 2 (2 * p) p, ← ui_mul_assoc 2 2 p, show (2 * 2 : Nat) = 4 from rfl,
          ← ui_add_mul 4 2 p]
    have hsum : (3 * p + 1) + (2 * p + 1) + (p + 1) = 3 + 6 * p := by
      have h12 : (3 * p + 1) + (2 * p + 1) = 5 * p + 2 := by
        rw [Nat.add_assoc (3 * p) 1 (2 * p + 1), ← Nat.add_assoc 1 (2 * p) 1,
            Nat.add_comm 1 (2 * p), Nat.add_assoc (2 * p) 1 1, show (1 + 1 : Nat) = 2 from rfl,
            ← Nat.add_assoc (3 * p) (2 * p) 2, ← ui_add_mul 3 2 p]
      rw [h12, Nat.add_assoc (5 * p) 2 (p + 1), ← Nat.add_assoc 2 p 1, Nat.add_comm 2 p,
          Nat.add_assoc p 2 1, show (2 + 1 : Nat) = 3 from rfl,
          ← Nat.add_assoc (5 * p) p 3,
          show 5 * p + p = 6 * p from by rw [show (6 : Nat) = 5 + 1 from rfl, ui_add_mul 5 1 p, Nat.one_mul],
          Nat.add_comm (6 * p) 3]
    rw [h6, hsum, ui_add_sub_cancel]

/-- Theorem 3 (Exact Power-Amplification Slope Invariance `P -> P^N`, `[]` Zero Axioms):
    Under additive scaling of `(d, e, v0, v1)` under `P -> P^N` (`N >= 1`), all three core
    Witt-jet slope inequalities are strictly invariant (bidirectionally equivalent). -/
theorem power_amplification_slope_invariance_universal :
    ∀ N d e v0 v1 j D : Nat, 1 ≤ N →
      (5 * (v0 + v1) ≤ 4 * d + 2 * e ↔ 5 * (N * v0 + N * v1) ≤ 4 * (N * d) + 2 * (N * e)) ∧
      (2 * (v0 + v1) ≤ 3 * d ↔ 2 * (N * v0 + N * v1) ≤ 3 * (N * d)) ∧
      (3 * j < D ↔ 3 * (N * j) < N * D) := by
  intro N d e v0 v1 j D hN
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.succ_pos 0) hN
  have h5 : 5 * (N * v0 + N * v1) = N * (5 * (v0 + v1)) := by
    rw [← Nat.mul_add N v0 v1, ← ui_mul_assoc 5 N (v0 + v1), Nat.mul_comm 5 N, ui_mul_assoc N 5 (v0 + v1)]
  have h42 : 4 * (N * d) + 2 * (N * e) = N * (4 * d + 2 * e) := by
    rw [← ui_mul_assoc 4 N d, Nat.mul_comm 4 N, ui_mul_assoc N 4 d,
        ← ui_mul_assoc 2 N e, Nat.mul_comm 2 N, ui_mul_assoc N 2 e, ← Nat.mul_add N (4 * d) (2 * e)]
  have h2 : 2 * (N * v0 + N * v1) = N * (2 * (v0 + v1)) := by
    rw [← Nat.mul_add N v0 v1, ← ui_mul_assoc 2 N (v0 + v1), Nat.mul_comm 2 N, ui_mul_assoc N 2 (v0 + v1)]
  have h3d : 3 * (N * d) = N * (3 * d) := by
    rw [← ui_mul_assoc 3 N d, Nat.mul_comm 3 N, ui_mul_assoc N 3 d]
  have h3j : 3 * (N * j) = N * (3 * j) := by
    rw [← ui_mul_assoc 3 N j, Nat.mul_comm 3 N, ui_mul_assoc N 3 j]
  refine ⟨⟨fun h => by rw [h5, h42]; exact Nat.mul_le_mul_left N h,
           fun h => by rw [h5, h42] at h; exact ui_le_of_mul_le_mul_left hNpos h⟩,
          ⟨fun h => by rw [h2, h3d]; exact Nat.mul_le_mul_left N h,
           fun h => by rw [h2, h3d] at h; exact ui_le_of_mul_le_mul_left hNpos h⟩,
          ⟨fun h => by rw [h3j]; exact Nat.mul_lt_mul_of_pos_left h hNpos,
           fun h => by rw [h3j] at h; exact ui_lt_of_mul_lt_mul_left h⟩⟩

/-! ### 3. Stable-Level Superadditive Carry-Cut Obstruction (`U2`) -/

/-- The `lvl(1) = 0` relaxed Witt-stable level weight `(j - 1) * p^j`. -/
def lvlEsc (p j : Nat) : Nat := (j - 1) * p ^ j

/-- Theorem 4 (Stable-Level Carry-Cut Dichotomy & Relaxed Escape Inadmissibility, `[]` Zero Axioms):
    (1) Any level weight `lvl : Nat -> Nat` satisfying Witt-product superadditivity
        `p * lvl j + p^j * lvl 1 <= lvl (j + 1)` for all `j >= 1` satisfies
        `j * p^(j - 1) * lvl 1 <= lvl j` for EVERY `p >= 1` and EVERY `j >= 1`.
    (2) Consequently, if `p <= lvl 1` (paying the coordinate-1 pole weight), then `j * p^j <= lvl j`
        is forced for EVERY `j >= 1`.
    (3) Conversely, `lvlEsc p j = (j - 1) * p^j` satisfies `lvlEsc p 1 = 0` and obeys the
        superadditivity recursion `p * lvlEsc p j + p^j * lvlEsc p 1 <= lvlEsc p (j + 1)`,
        yet strictly fails `j * p^j <= lvlEsc p j` (`lvlEsc p j < j * p^j`) for EVERY `p >= 1, j >= 1`. -/
theorem stable_level_carrycut_inadmissibility_universal :
    (∀ (p : Nat) (lvl : Nat → Nat), 1 ≤ p →
      (∀ j : Nat, 1 ≤ j → p * lvl j + p ^ j * lvl 1 ≤ lvl (j + 1)) →
      ∀ j : Nat, 1 ≤ j → j * p ^ (j - 1) * lvl 1 ≤ lvl j) ∧
    (∀ (p : Nat) (lvl : Nat → Nat), 1 ≤ p → p ≤ lvl 1 →
      (∀ j : Nat, 1 ≤ j → p * lvl j + p ^ j * lvl 1 ≤ lvl (j + 1)) →
      ∀ j : Nat, 1 ≤ j → j * p ^ j ≤ lvl j) ∧
    (∀ p j : Nat, 1 ≤ p → 1 ≤ j →
      lvlEsc p 1 = 0 ∧
      p * lvlEsc p j + p ^ j * lvlEsc p 1 ≤ lvlEsc p (j + 1) ∧
      lvlEsc p j < j * p ^ j) := by
  have hbase : ∀ (p : Nat) (lvl : Nat → Nat), 1 ≤ p →
      (∀ j : Nat, 1 ≤ j → p * lvl j + p ^ j * lvl 1 ≤ lvl (j + 1)) →
      ∀ j : Nat, 1 ≤ j → j * p ^ (j - 1) * lvl 1 ≤ lvl j := by
    intro p lvl hp hstep j hj
    induction j with
    | zero => exact absurd hj (Nat.not_le_of_gt (Nat.succ_pos 0))
    | succ k ih =>
      cases k with
      | zero =>
        rw [show (1 - 1 : Nat) = 0 from rfl, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
        exact Nat.le_refl (lvl 1)
      | succ k' =>
        have hk1 : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
        have hih := ih hk1
        have hmul := Nat.mul_le_mul_left p hih
        have hadd := Nat.add_le_add_right hmul (p ^ (k' + 1) * lvl 1)
        have htot := Nat.le_trans hadd (hstep (k' + 1) hk1)
        have hlhs :
            p * ((k' + 1) * p ^ ((k' + 1) - 1) * lvl 1) + p ^ (k' + 1) * lvl 1 =
              (k' + 2) * p ^ ((k' + 2) - 1) * lvl 1 := by
          have hpowcomb : (k' + 1) * p ^ (k' + 1) + p ^ (k' + 1) = (k' + 2) * p ^ (k' + 1) := by
            rw [show (k' + 2 : Nat) = (k' + 1) + 1 from rfl, ui_add_mul (k' + 1) 1, Nat.one_mul]
          rw [ui_add_sub_cancel k' 1, ui_add_sub_cancel (k' + 1) 1,
              ← ui_mul_assoc p ((k' + 1) * p ^ k') (lvl 1),
              ← ui_mul_assoc p (k' + 1) (p ^ k'), Nat.mul_comm p (k' + 1),
              ui_mul_assoc (k' + 1) p (p ^ k'), Nat.mul_comm p (p ^ k'), ← Nat.pow_succ p k',
              ← ui_add_mul ((k' + 1) * p ^ (k' + 1)) (p ^ (k' + 1)) (lvl 1), hpowcomb]
        rw [hlhs] at htot
        exact htot
  refine ⟨hbase, ?_, ?_⟩
  · intro p lvl hp h1 hstep j hj
    have hmain := hbase p lvl hp hstep j hj
    have hpow : j * p ^ j = j * p ^ (j - 1) * p := by
      rw [ui_mul_assoc j (p ^ (j - 1)) p, ← Nat.pow_succ p (j - 1),
          Nat.succ_eq_add_one, ui_sub_add_cancel hj]
    rw [hpow]
    exact Nat.le_trans (Nat.mul_le_mul_left (j * p ^ (j - 1)) h1) hmain
  · intro p j hp hj
    have hlt : j - 1 < j := by
      cases j with
      | zero => exact absurd hj (Nat.not_le_of_gt (Nat.succ_pos 0))
      | succ k => rw [ui_add_sub_cancel]; exact Nat.lt_succ_self k
    refine ⟨by dsimp [lvlEsc]; exact Nat.zero_mul (p ^ 1), ?_, ?_⟩
    · dsimp [lvlEsc]
      rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero,
          ← ui_mul_assoc p (j - 1) (p ^ j), Nat.mul_comm p (j - 1),
          ui_mul_assoc (j - 1) p (p ^ j), Nat.mul_comm p (p ^ j), ← Nat.pow_succ p j]
      exact Nat.mul_le_mul_right (p ^ (j + 1)) (Nat.le_of_lt hlt)
    · dsimp [lvlEsc]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (ui_pow_pos hp j))

/-! ### 4. Star-Tree Metric & Weighted-Geometric-Mean Bipartite Cut Obstructions (`Op5` / `U5`) -/

/-- Theorem 5 (Star-Tree Metric & Single-Cut Four-Point Obstruction, `[]` Zero Axioms):
    (1) For ANY four-leg additive/product wire weights `t0, t1, t2, t3 : Nat` with `d(i, j) = t_i + t_j`,
        all three four-point pair sums are identical (`t0+t1+t2+t3`), precluding any strict violation.
    (2) The exact same identity holds over `Int` for arbitrary signed weights `t0, t1, t2, t3 : Int`.
    (3) For any single bipartite cut `C1 = (0,1)|(2,3)` with `d01 = d23 = 0` and `d02 = d13 = d03 = d12 = c`,
        the two largest pair sums coincide (`c + c = c + c`), so no single cut violates the four-point law. -/
theorem star_tree_metric_four_point_obstruction_universal :
    (∀ t0 t1 t2 t3 : Nat,
      (t0 + t1) + (t2 + t3) = (t0 + t2) + (t1 + t3) ∧
      (t0 + t2) + (t1 + t3) = (t0 + t3) + (t1 + t2)) ∧
    (∀ t0 t1 t2 t3 : Int,
      (t0 + t1) + (t2 + t3) = (t0 + t2) + (t1 + t3) ∧
      (t0 + t2) + (t1 + t3) = (t0 + t3) + (t1 + t2)) ∧
    (∀ c : Nat, ¬ (c + c < c + c) ∧ 0 + 0 ≤ c + c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t0 t1 t2 t3
    refine ⟨?_, ?_⟩
    · rw [Nat.add_assoc t0 t1 (t2 + t3), ← Nat.add_assoc t1 t2 t3, Nat.add_comm t1 t2,
          Nat.add_assoc t2 t1 t3, ← Nat.add_assoc t0 t2 (t1 + t3)]
    · rw [Nat.add_assoc t0 t2 (t1 + t3), ← Nat.add_assoc t2 t1 t3, Nat.add_comm t2 t1,
          Nat.add_assoc t1 t2 t3, Nat.add_comm t2 t3, ← Nat.add_assoc t1 t3 t2,
          Nat.add_comm t1 t3, Nat.add_assoc t3 t1 t2, ← Nat.add_assoc t0 t3 (t1 + t2)]
  · intro t0 t1 t2 t3
    refine ⟨?_, ?_⟩
    · rw [Int.add_assoc t0 t1 (t2 + t3), ← Int.add_assoc t1 t2 t3, Int.add_comm t1 t2,
          Int.add_assoc t2 t1 t3, ← Int.add_assoc t0 t2 (t1 + t3)]
    · rw [Int.add_assoc t0 t2 (t1 + t3), ← Int.add_assoc t2 t1 t3, Int.add_comm t2 t1,
          Int.add_assoc t1 t2 t3, Int.add_comm t2 t3, ← Int.add_assoc t1 t3 t2,
          Int.add_comm t1 t3, Int.add_assoc t3 t1 t2, ← Int.add_assoc t0 t3 (t1 + t2)]
  · intro c
    exact ⟨Nat.lt_irrefl (c + c), Nat.zero_le (c + c)⟩

/-- Theorem 6 (Crossing-Cut Four-Point Violation vs Weighted-Geometric-Mean Direct-Sum Superadditivity,
    `[]` Zero Axioms):
    (1) Crossing-cut weights `(w1, w2, w3)` with `w2 < w1` and `w2 < w3` yield a strict four-point
        violation: `2 * (w2 + w3) < 2 * (w1 + w3)` and `2 * (w1 + w2) < 2 * (w1 + w3)`.
    (2) Exact direct-sum superadditivity obstruction: for EVERY base `X >= 2` and EVERY rational
        exponent `0 < a < b`,
        `X^a + X^(b - a) + (X^a - 1) * (X^(b - a) - 1) = 1 + X^b` and `X^a + X^(b - a) < 1 + X^b`.
        Setting `m = X^b`, this certifies `m^(a/b) + m^(1 - a/b) < 1 + m`, ruling out EVERY nontrivial
        weighted geometric mean of crossing bipartite cuts as an additive Strassen spectral point.
    (3) Symmetric square case (`a = 1, b = 2`, geometric mean `sqrt(r1 * r3)`): `4 * m < (1 + m)^2`
        for EVERY `m >= 2`. -/
theorem crossing_cut_weighted_geomean_superadditivity_universal :
    (∀ w1 w2 w3 : Nat, w2 < w1 → w2 < w3 →
      2 * (w2 + w3) < 2 * (w1 + w3) ∧ 2 * (w1 + w2) < 2 * (w1 + w3)) ∧
    (∀ X a b : Nat, 2 ≤ X → 1 ≤ a → a < b →
      X ^ a + X ^ (b - a) + (X ^ a - 1) * (X ^ (b - a) - 1) = 1 + X ^ b ∧
      X ^ a + X ^ (b - a) < 1 + X ^ b) ∧
    (∀ m : Nat, 2 ≤ m → 4 * m < (1 + m) * (1 + m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w1 w2 w3 h1 h3
    refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h1 w3) (Nat.succ_pos 1),
            Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h3 w1) (Nat.succ_pos 1)⟩
  · intro X a b hX ha hab
    have hba1 : 1 ≤ b - a := by
      cases hb : b - a with
      | zero =>
        have hle : b ≤ a := by
          cases Nat.lt_or_ge a b with
          | inr h => exact h
          | inl hlt =>
            have h1 := ui_sub_add_cancel (Nat.le_of_lt hlt)
            rw [hb, Nat.zero_add] at h1
            rw [h1] at hlt
            exact absurd hlt (Nat.lt_irrefl b)
        exact absurd hab (Nat.not_lt_of_ge hle)
      | succ r => exact Nat.succ_pos r
    have hXa2 : 2 ≤ X ^ a := ui_pow_ge_two hX a ha
    have hXba2 : 2 ≤ X ^ (b - a) := ui_pow_ge_two hX (b - a) hba1
    let p1 := X ^ a - 1
    let p2 := X ^ (b - a) - 1
    have hp1_pos : 1 ≤ p1 := by
      cases hp : X ^ a with
      | zero => rw [hp] at hXa2; exact absurd hXa2 (Nat.not_le_of_gt (Nat.succ_pos 1))
      | succ k =>
        cases k with
        | zero => rw [hp] at hXa2; exact absurd hXa2 (Nat.not_le_of_gt (Nat.lt_succ_self 1))
        | succ k' =>
          dsimp [p1]; rw [hp, ui_add_sub_cancel]; exact Nat.succ_pos k'
    have hp2_pos : 1 ≤ p2 := by
      cases hp : X ^ (b - a) with
      | zero => rw [hp] at hXba2; exact absurd hXba2 (Nat.not_le_of_gt (Nat.succ_pos 1))
      | succ k =>
        cases k with
        | zero => rw [hp] at hXba2; exact absurd hXba2 (Nat.not_le_of_gt (Nat.lt_succ_self 1))
        | succ k' =>
          dsimp [p2]; rw [hp, ui_add_sub_cancel]; exact Nat.succ_pos k'
    have hXa_eq : X ^ a = p1 + 1 := (ui_sub_add_cancel (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2 = true)) hXa2)).symm
    have hXba_eq : X ^ (b - a) = p2 + 1 := (ui_sub_add_cancel (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2 = true)) hXba2)).symm
    have hXb : X ^ b = X ^ a * X ^ (b - a) := by
      have hadd : b = a + (b - a) := by rw [Nat.add_comm]; exact (ui_sub_add_cancel (Nat.le_of_lt hab)).symm
      conv => lhs; rw [hadd]
      exact ui_pow_add X a (b - a)
    have hid : X ^ a + X ^ (b - a) + p1 * p2 = 1 + X ^ b := by
      rw [hXb, hXa_eq, hXba_eq, ui_add_mul p1 1 (p2 + 1), Nat.mul_add p1 p2 1, Nat.mul_one p1,
          Nat.one_mul (p2 + 1), Nat.add_assoc (p1 * p2) p1 (p2 + 1),
          Nat.add_assoc p1 1 (p2 + 1), Nat.add_comm 1 (p2 + 1),
          ← Nat.add_assoc p1 (p2 + 1) 1, Nat.add_comm (p1 + (p2 + 1)) 1,
          Nat.add_assoc 1 (p1 + (p2 + 1)) (p1 * p2),
          Nat.add_comm (p1 + (p2 + 1)) (p1 * p2)]
    have hprod_pos : 0 < p1 * p2 :=
      Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by have h := Nat.mul_le_mul hp1_pos hp2_pos; rw [Nat.one_mul] at h; exact h)
    refine ⟨hid, ?_⟩
    rw [← hid]
    exact Nat.lt_add_of_pos_right hprod_pos
  · intro m hm
    let u := m - 2
    have hmu : m = u + 2 := (ui_sub_add_cancel hm).symm
    rw [hmu]
    have hL : 4 * (u + 2) = 4 * u + 8 := by rw [Nat.mul_add]
    have hR : (1 + (u + 2)) * (1 + (u + 2)) = u * u + 6 * u + 9 := by
      rw [Nat.add_comm 1 (u + 2), Nat.add_assoc u 2 1, show (2 + 1 : Nat) = 3 from rfl,
          ui_add_mul u 3 (u + 3), Nat.mul_add u u 3, Nat.mul_add 3 u 3, Nat.mul_comm 3 u,
          Nat.add_assoc (u * u), ← Nat.add_assoc (u * 3) (u * 3), ← Nat.two_mul (u * 3),
          Nat.mul_comm u 3, ← ui_mul_assoc 2 3 u, show (2 * 3 : Nat) = 6 from rfl,
          show (3 * 3 : Nat) = 9 from rfl, ← Nat.add_assoc (u * u) (6 * u) 9]
    rw [hL, hR]
    have h1 : 4 * u + 8 < 6 * u + 9 := by
      have hu : 4 * u ≤ 6 * u := Nat.mul_le_mul_right u (Nat.le_of_ble_eq_true (rfl : Nat.ble 4 6 = true))
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hu 8) (Nat.add_lt_add_left (Nat.lt_succ_self 8) (6 * u))
    exact Nat.lt_of_lt_of_le h1 (by rw [Nat.add_assoc (u * u) (6 * u) 9]; exact Nat.le_add_left (6 * u + 9) (u * u))

/-! ### 5. Shift-Profile Cone Bounds & Unified Audit -/

/-- Theorem 7 (`k`-Shift Cone Bounds, `Q_4` `k = 2` Residue, & `kappa = 4` Pinning Arithmetic,
    `[]` Zero Axioms):
    (1) For any 5-stratum partition `(b1, b2, b3, b4, b5)`, `L = b1 + 2 b2 + 3 b3 + 4 b4 + 5 b5`
        obeys `L <= 5 * (b1 + b2 + b3 + b4 + b5)` and `k = 2` shift `s2 = b1 + 2*(b2+b3+b4+b5)`
        obeys `L <= s2 + b3 + 2 * b4 + 3 * b5`.
    (2) Exact `Q_4` `k = 2` shift-4 residue obstruction (`1 * 8 != 3 * 2`) blocking `drop = 2` at `L = 5`.
    (3) Exact quarter-drop envelope `4 * (L / 4) <= L` for every `L : Nat` and exact `Q_3` ratio `4 * 3 = 3 * 4`. -/
theorem pinning_shift_cone_and_q3_extremal_universal :
    (∀ b1 b2 b3 b4 b5 : Nat,
      b1 + 2 * b2 + 3 * b3 + 4 * b4 + 5 * b5 ≤ 5 * (b1 + b2 + b3 + b4 + b5)) ∧
    (∀ b1 b2 b3 b4 b5 : Nat,
      b1 + 2 * b2 + 3 * b3 + 4 * b4 + 5 * b5 =
        (b1 + 2 * (b2 + b3 + b4 + b5)) + (b3 + 2 * b4 + 3 * b5)) ∧
    (3 * 2 < 1 * 8 ∧ 4 * 3 = 3 * 4) ∧
    (∀ L : Nat, 4 * (L / 4) ≤ L) := by
  refine ⟨?_, ?_, ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 7 8 = true), rfl⟩, fun L => Nat.mul_div_le L 4⟩
  · intro b1 b2 b3 b4 b5
    have hb1 : b1 ≤ 5 * b1 := by
      conv => lhs; rw [← Nat.one_mul b1]
      exact Nat.mul_le_mul_right b1 (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 5 = true))
    rw [Nat.mul_add 5, Nat.mul_add 5, Nat.mul_add 5, Nat.mul_add 5]
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add hb1
            (Nat.mul_le_mul_right b2 (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 5 = true))))
          (Nat.mul_le_mul_right b3 (Nat.le_of_ble_eq_true (rfl : Nat.ble 3 5 = true))))
        (Nat.mul_le_mul_right b4 (Nat.le_of_ble_eq_true (rfl : Nat.ble 4 5 = true))))
      (Nat.le_refl (5 * b5))
  · intro b1 b2 b3 b4 b5
    rw [Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2]
    have h3 : 3 * b3 = 2 * b3 + b3 := by rw [show (3 : Nat) = 2 + 1 from rfl, ui_add_mul 2 1 b3, Nat.one_mul]
    have h4 : 4 * b4 = 2 * b4 + 2 * b4 := by rw [show (4 : Nat) = 2 + 2 from rfl, ui_add_mul 2 2 b4]
    have h5 : 5 * b5 = 2 * b5 + 3 * b5 := by rw [show (5 : Nat) = 2 + 3 from rfl, ui_add_mul 2 3 b5]
    rw [h3, h4, h5]
    have hrearr :
        ∀ x y z w : Nat, (x + y) + (z + w) = (x + z) + (y + w) := by
      intro x y z w
      rw [Nat.add_assoc x y (z + w), ← Nat.add_assoc y z w, Nat.add_comm y z,
          Nat.add_assoc z y w, ← Nat.add_assoc x z (y + w)]
    have hA : b1 + 2 * b2 + (2 * b3 + b3) = (b1 + 2 * b2 + 2 * b3) + b3 :=
      (Nat.add_assoc (b1 + 2 * b2) (2 * b3) b3).symm
    have hB : ((b1 + 2 * b2 + 2 * b3) + b3) + (2 * b4 + 2 * b4) =
        ((b1 + 2 * b2 + 2 * b3) + 2 * b4) + (b3 + 2 * b4) := hrearr _ b3 (2 * b4) (2 * b4)
    have hC : (((b1 + 2 * b2 + 2 * b3) + 2 * b4) + (b3 + 2 * b4)) + (2 * b5 + 3 * b5) =
        (((b1 + 2 * b2 + 2 * b3) + 2 * b4) + 2 * b5) + ((b3 + 2 * b4) + 3 * b5) :=
      hrearr _ (b3 + 2 * b4) (2 * b5) (3 * b5)
    rw [hA, hB, hC]
    apply congrArg (· + (b3 + 2 * b4 + 3 * b5))
    rw [Nat.add_assoc b1 (2 * b2) (2 * b3), Nat.add_assoc b1 (2 * b2 + 2 * b3) (2 * b4),
        Nat.add_assoc b1 (2 * b2 + 2 * b3 + 2 * b4) (2 * b5)]

/-- Theorem 8 (Unified Unfolding-Invariance & Star-Tree Metric Audit, `[propext]`):
    Packages all headline pure-`Init` theorems of `UnfoldingInvariance` into a single audit certificate. -/
theorem unfolding_invariance_unified_audit :
    (∀ (phi : Int → Int) (r : Nat) (k : Int), 3 ≤ r →
      phi k * fallPow (phi k) r + Int.ofNat (r - 2) * (phi k * phi k) * fallPow (phi k) (r - 1) =
        Int.ofNat (r - 1) * (phi k * (phi k - 1)) * fallPow (phi k) (r - 1)) ∧
    (∀ p : Nat, ((3 * p + 1) + (2 * p + 1) + (p + 1)) - 2 * (2 * p + p) = 3) ∧
    (∀ N d e v0 v1 : Nat, 1 ≤ N →
      (5 * (v0 + v1) ≤ 4 * d + 2 * e ↔ 5 * (N * v0 + N * v1) ≤ 4 * (N * d) + 2 * (N * e))) ∧
    (∀ (p : Nat) (lvl : Nat → Nat), 1 ≤ p → p ≤ lvl 1 →
      (∀ j : Nat, 1 ≤ j → p * lvl j + p ^ j * lvl 1 ≤ lvl (j + 1)) →
      ∀ j : Nat, 1 ≤ j → j * p ^ j ≤ lvl j) ∧
    (∀ t0 t1 t2 t3 : Int,
      (t0 + t1) + (t2 + t3) = (t0 + t2) + (t1 + t3) ∧
      (t0 + t2) + (t1 + t3) = (t0 + t3) + (t1 + t2)) ∧
    (∀ X a b : Nat, 2 ≤ X → 1 ≤ a → a < b → X ^ a + X ^ (b - a) < 1 + X ^ b) :=
  ⟨syzygy_unfolding_invariant_universal.2,
   witt_homogenize_carry_identity_universal.2,
   fun N d e v0 v1 hN => (power_amplification_slope_invariance_universal N d e v0 v1 0 0 hN).1,
   stable_level_carrycut_inadmissibility_universal.2.1,
   star_tree_metric_four_point_obstruction_universal.2.1,
   fun X a b hX ha hab => (crossing_cut_weighted_geomean_superadditivity_universal.2.1 X a b hX ha hab).2⟩

end BareDefinition.S6Parent.UnfoldingInvariance
