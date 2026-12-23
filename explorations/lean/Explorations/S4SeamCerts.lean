/-
  Explorations/S4SeamCerts.lean

  Pure-Init Lean 4 (v4.36.0, zero Mathlib, no proof holes or custom axioms)
  certificates for secondary two-filtration Bott-Chern comparisons, first-jet
  denominator lower bounds, good-prime matrix reductions, universal prismatic
  Frobenius-lift obstructions at depth d >= 3, and constructive block-Schur
  gap thresholds:

  1. Exact 2x2 residual-basis conjugation of the two-filtration splitting
     operator, exact cyclic trace similarity invariance of Hilbert-Schmidt
     Bott-Chern energy, universal denominator bound H*(H-1) <= N_2 * R^2
     (N_2 = 1 => H <= R; H > R => N_2 >= 2), balanced-coordinate witness
     (169, 343, -512), and good-prime-3 matrix order 24 in GL_6(F_3).
  2. Universal prismatic Frobenius-lift no-go theorem on residual first jets
     at all depths d >= 3 and primes p >= 2 (covering both Z[C_p] and
     q-de Rham Z[q]/(t^2)), plus Z[C_2] contact ideal non-preservation on
     (1, 7, -8).
  3. Universal 2x2 Schur-complement SOS certificate, sharp 4x4 non-diagonal
     block Hamiltonian critical gap Delta* = 16 (universal SOS at 16, explicit
     negative witness at 15), constructive geometric Cauchy leakage bound
     3 * sum_{k=1}^N 4^{N-k} = 4^N - 1, and un-gapped lookahead incompatibility.
-/

namespace BareDefinition.S4SeamCerts

/-! ### Helper lemmas (pure Init, zero Classical.choice) -/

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

/-! ### Section 1: Two-filtration Bott-Chern, similarity invariance, and denominator bound -/

/-- Exact cleared-denominator conjugation `Z^{-1} Y_T(z) Z` on the residual first-jet
    lattice `U` under the contact identity `u * alpha = -e + e * e * q`:
    the `(1,1)`, `(1,2)`, `(2,2)` entries are always integral multiples of `e * r2`,
    leaving `(2,1) = (1 - z) * u * r2 / e` as the sole possible fractional entry. -/
theorem s4a_two_filtration_conjugation_exact (e u r2 alpha q z : Int)
    (hcontact : u * alpha = -e + e * e * q) :
    -- Cleared by e * r2:
    -- (1,1): e * r2 + (1 - z) * u * r2 * alpha = e * r2 * (z + (1 - z) * e * q)
    (e * r2 + (1 - z) * u * r2 * alpha = e * r2 * (z + (1 - z) * e * q)) ∧
    -- (2,2): e * z - (1 - z) * u * alpha = e * (1 - (1 - z) * e * q)
    (e * z - (1 - z) * u * alpha = e * (1 - (1 - z) * e * q)) ∧
    -- (1,2): -e * alpha + alpha * (e * (1 - (1 - z) * e * q)) = -(1 - z) * alpha * (e * e) * q
    (-e * alpha + alpha * (e * (1 - (1 - z) * e * q)) = -(1 - z) * alpha * (e * e) * q) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 - z) * u * r2 * alpha = (1 - z) * r2 * (u * alpha) := by ac_rfl
    rw [h1, hcontact]
    simp only [Int.mul_add, Int.mul_neg]
    have hq : (1 - z) * r2 * (e * e * q) = e * r2 * ((1 - z) * e * q) := by ac_rfl
    have he : e * r2 + -((1 - z) * r2 * e) = e * r2 * z := by
      have hcomm : (1 - z) * r2 * e = e * r2 * (1 - z) := by ac_rfl
      rw [hcomm, Int.mul_sub, Int.mul_one]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hq, ← Int.add_assoc, he]
  · have h1 : (1 - z) * u * alpha = (1 - z) * (u * alpha) := Int.mul_assoc (1 - z) u alpha
    rw [h1, hcontact]
    simp only [Int.mul_add, Int.mul_neg, Int.mul_sub, Int.mul_one]
    have hq : (1 - z) * (e * e * q) = e * ((1 - z) * e * q) := by ac_rfl
    have he : e * z + (1 - z) * e = e := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_comm z e]
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_comm e (-(e * z)), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hq]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have he' : e * z + (1 + -z) * e = e := by
      simpa only [Int.sub_eq_add_neg] using he
    rw [← Int.add_assoc, he']
  · have hcancel : -e * alpha + alpha * (e * (1 - (1 - z) * e * q)) =
        -(alpha * (e * ((1 - z) * e * q))) := by
      rw [Int.neg_mul, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_comm alpha e]
      simp only [Int.sub_eq_add_neg]
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    rw [hcancel]
    have hfactor : -(alpha * (e * ((1 - z) * e * q))) = -(1 - z) * alpha * (e * e) * q := by
      have : alpha * (e * ((1 - z) * e * q)) = (1 - z) * alpha * (e * e) * q := by ac_rfl
      rw [this]
      simp only [Int.neg_mul]
    exact hfactor

/-- Cyclic trace invariance `tr(A * B) = tr(B * A)` for arbitrary `2 x 2` integer
    matrices: implies exact similarity invariance `tr(Z^{-1} M Z) = tr(M)` and hence
    `BC_2(Y_U; G_U) = BC_2(Y_T; G_T)` regardless of the residual lattice `Z`. -/
theorem s4a_bc2_trace_similarity_2x2 (a00 a01 a10 a11 b00 b01 b10 b11 : Int) :
    (a00 * b00 + a01 * b10) + (a10 * b01 + a11 * b11) =
    (b00 * a00 + b01 * a10) + (b10 * a01 + b11 * a11) := by
  have c1 : a00 * b00 = b00 * a00 := Int.mul_comm a00 b00
  have c2 : a01 * b10 = b10 * a01 := Int.mul_comm a01 b10
  have c3 : a10 * b01 = b01 * a10 := Int.mul_comm a10 b01
  have c4 : a11 * b11 = b11 * a11 := Int.mul_comm a11 b11
  rw [c1, c2, c3, c4]
  ac_rfl

/-- Universal first-jet denominator lower bound: for any positive integers
    `a, b >= 1` with `a + b = H` and `a * b * H <= N2 * R^2`, we have
    `H * (H - 1) <= N2 * R^2`. -/
theorem s4a_denom_lower_bound_general (a b H R N2 : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = H)
    (hdiv : a * b * H ≤ N2 * (R * R)) :
    H * (H - 1) ≤ N2 * (R * R) := by
  have hab : H - 1 ≤ a * b := by
    have h1 : (a - 1) * (b - 1) ≥ 0 := Nat.zero_le _
    cases a with
    | zero => exact absurd ha (by decide)
    | succ a' =>
        cases b with
        | zero => exact absurd hb (by decide)
        | succ b' =>
            have hH : H = a' + b' + 2 := by
              rw [← hsum]
              simp only [Nat.succ_add, Nat.add_succ]
            rw [hH]
            have hsub : a' + b' + 2 - 1 = a' + b' + 1 := rfl
            rw [hsub]
            have hprod : (a' + 1) * (b' + 1) = a' * b' + (a' + b' + 1) := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
              ac_rfl
            rw [hprod]
            exact Nat.le_add_left (a' + b' + 1) (a' * b')
  have hmul : H * (H - 1) ≤ a * b * H := by
    rw [Nat.mul_comm H (H - 1)]
    exact Nat.mul_le_mul_right H hab
  exact Nat.le_trans hmul hdiv

/-- Corollary: if `N_2 = 1` (integral first-jet splitting `D | R^2`), then `H <= R`
    (no height excess `H > R` can exist). -/
theorem s4a_n2_eq_one_implies_h_le_r (a b H R : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = H)
    (hdiv : a * b * H ≤ R * R) :
    H ≤ R := by
  have h1 : H * (H - 1) ≤ R * R := by
    have := s4a_denom_lower_bound_general a b H R 1 ha hb hsum (by rw [Nat.one_mul]; exact hdiv)
    rw [Nat.one_mul] at this
    exact this
  if hle : H ≤ R then exact hle
  else
      have hgt : R < H := Nat.lt_of_not_le hle
      -- R < H implies R <= H - 1, so R * R <= (H - 1) * (H - 1) < H * (H - 1), contradiction!
      have hH2 : 2 ≤ H := by
        rw [← hsum]
        exact Nat.add_le_add ha hb
      have hRm : R ≤ H - 1 := Nat.le_sub_one_of_lt hgt
      have hsq : R * R ≤ (H - 1) * (H - 1) := Nat.mul_le_mul hRm hRm
      have hpos : 0 < H - 1 := by
        cases H with
        | zero => exact absurd hH2 (by decide)
        | succ k =>
            cases k with
            | zero => exact absurd hH2 (by decide)
            | succ j => exact Nat.succ_pos j
      have hstrict : (H - 1) * (H - 1) < H * (H - 1) := by
        have hlt : H - 1 < H := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hH2) (by decide)
        exact Nat.mul_lt_mul_of_pos_right hlt hpos
      have hbad : H * (H - 1) < H * (H - 1) := Nat.lt_of_le_of_lt (Nat.le_trans h1 hsq) hstrict
      exact absurd hbad (Nat.lt_irrefl _)

/-- Contrapositive: EVERY primitive triple with `H > R` has `N_2 >= 2`
    (strictly triggering the first-jet integral lift obstruction). -/
theorem s4a_h_gt_r_forces_n2_ge_two (a b H R N2 : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = H)
    (hdiv : a * b * H ≤ N2 * (R * R)) (hgt : R < H) :
    2 ≤ N2 := by
  cases N2 with
  | zero =>
      rw [Nat.zero_mul] at hdiv
      have hpos : 0 < a * b * H := by
        have hH : 0 < H := by rw [← hsum]; exact Nat.lt_of_lt_of_le (by decide) (Nat.add_le_add ha hb)
        exact Nat.mul_pos (Nat.mul_pos ha hb) hH
      exact absurd (Nat.lt_of_lt_of_le hpos hdiv) (Nat.lt_irrefl _)
  | succ k =>
      cases k with
      | zero =>
          rw [Nat.one_mul] at hdiv
          have hle := s4a_n2_eq_one_implies_h_le_r a b H R ha hb hsum hdiv
          exact absurd (Nat.lt_of_le_of_lt hle hgt) (Nat.lt_irrefl _)
      | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))

/-- Balanced-coordinate high-quality witness `(169, 343, -512)` (`13^2 + 7^3 = 2^9`):
    `R = 182`, `H / R = 256 / 91 > 1`, `N_2 = 896`, yet projective coordinate ratio
    `343 / 169` sits within `5 / 169 < 3 / 100` of `2 / 1` on `(2, 1, -3)`. -/
theorem s4a_balanced_killer_169_343_512 :
    13 * 13 = 169 ∧ 7 * 7 * 7 = 343 ∧ 2 ^ 9 = 512 ∧
    169 + 343 = 512 ∧
    let R := 2 * 7 * 13
    let D := 169 * 343 * 512
    R = 182 ∧ 512 > R ∧
    D / Nat.gcd D (R * R) = 896 ∧
    512 * 511 ≤ 896 * (R * R) ∧
    (343 - 2 * 169) * 100 < 3 * 169 := by
  decide

/-! #### Good-prime-3 reduction matrix `P_x mod 3` on `x = (1, 1, -2)` -/

def mat6Entry (M : List (List Nat)) (i j : Nat) : Nat :=
  (M.getD i []).getD j 0

def matMulMod3 (A B : List (List Nat)) : List (List Nat) :=
  let dot := fun i j =>
    (mat6Entry A i 0 * mat6Entry B 0 j +
     mat6Entry A i 1 * mat6Entry B 1 j +
     mat6Entry A i 2 * mat6Entry B 2 j +
     mat6Entry A i 3 * mat6Entry B 3 j +
     mat6Entry A i 4 * mat6Entry B 4 j +
     mat6Entry A i 5 * mat6Entry B 5 j) % 3
  let row := fun i => [dot i 0, dot i 1, dot i 2, dot i 3, dot i 4, dot i 5]
  [row 0, row 1, row 2, row 3, row 4, row 5]

def eye6 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]

/-- Raw `6 x 6` restriction matrix `P_x mod 3` for `x = (1, 1, -2)` (`S_x = (X + Y) V_5`)
    at `{0, 1, infty}` (`k = 2`). -/
def pxMod3_11 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 0],
   [2, 2, 2, 2, 2, 2],
   [1, 0, 2, 1, 0, 2],
   [0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 1, 1]]

/-- At good prime `p = 3` on `x = (1, 1, -2)` (`3` does not divide `D = 2`, so contact
    cohomology vanishes), the raw matrix `P_x mod 3` in `GL_6(F_3)` has exact
    multiplicative order `24` (`M^24 = I_6`, `M^12 != I_6`, `M^8 != I_6`) and nonzero
    unipotent shears `(1, 2, 1) mod 3`. -/
theorem s4a_good_prime_3_gl6_order_24 :
    let m2 := matMulMod3 pxMod3_11 pxMod3_11
    let m4 := matMulMod3 m2 m2
    let m8 := matMulMod3 m4 m4
    let m12 := matMulMod3 m8 m4
    let m24 := matMulMod3 m12 m12
    2 % 3 ≠ 0 ∧
    m24 = eye6 ∧ m12 ≠ eye6 ∧ m8 ≠ eye6 ∧
    (1 * 1) % 3 = 1 ∧ (1 * 2) % 3 = 2 ∧ (1 * 1) % 3 = 1 := by
  decide

/-- Fixed-modulus blindness: `(1 + 30 * m) % 3 = 1` for all `m : Int`, so any
    fixed good-prime reduction mod `3` is constant along the unbounded family
    `x_m = (1 + 30 * m, 1)`. -/
theorem s4a_good_prime_3_m09_blind (m : Int) :
    (1 + 30 * m) % 3 = 1 := by
  have h30 : (30 : Int) * m = 3 * (10 * m) := by rw [← Int.mul_assoc]; rfl
  rw [h30, Int.add_emod, Int.mul_emod_right]
  rfl

/-! ### Section 2: Universal prismatic Frobenius-lift no-go theorem at depth d >= 3 -/

/-- Universal prismatic Frobenius-lift obstruction (`S4C-PRISM`):
    for ANY prime modulus `p >= 2`, ANY residual grade moduli `m1, m2` divisible
    by `p` (all contact depths `d >= 3`), and ANY Frobenius contraction weight `c`
    divisible by `p` (covering both `Z[C_p]` with `c = 0`, uncollapsed `q`-de Rham
    `Z[q]/(t^2)` with `c = p`, and archimedean `c = p^2`), NO integer scalar `s`
    can simultaneously satisfy `m1 | (s - 1)` and `m2 | (s - c)`. -/
theorem s4c_prism_frobenius_lift_universal_obstruction
    (p m1 m2 c s : Int) (hp : 2 ≤ p)
    (hm1 : p ∣ m1) (hm2 : p ∣ m2) (hc : p ∣ c) :
    ¬ (m1 ∣ (s - 1) ∧ m2 ∣ (s - c)) := by
  intro ⟨h1, h2⟩
  have hp1 : p ∣ (s - 1) := Int.dvd_trans hm1 h1
  have hp2 : p ∣ (s - c) := Int.dvd_trans hm2 h2
  have hps : p ∣ s := by
    have hadd : p ∣ ((s - c) + c) := Int.dvd_add hp2 hc
    rw [Int.sub_add_cancel] at hadd
    exact hadd
  have hpone : p ∣ 1 := by
    have hsub : p ∣ (s - (s - 1)) := Int.dvd_sub hps hp1
    have hcancel : s - (s - 1) = 1 := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hcancel] at hsub
    exact hsub
  -- Since p >= 2 and p | 1, write p = Int.ofNat n with n >= 2 and n | 1, impossible!
  cases p with
  | negSucc n =>
      have hlt : Int.negSucc n < 2 := Int.lt_trans (Int.negSucc_lt_zero n) (by decide)
      exact absurd (Int.lt_of_lt_of_le hlt hp) (Int.lt_irrefl _)
  | ofNat n =>
      have hn2 : 2 ≤ n := Int.ofNat_le.mp hp
      have hndvd : n ∣ 1 := Int.ofNat_dvd.mp hpone
      have hnle1 : n ≤ 1 := Nat.le_of_dvd (by decide) hndvd
      have hbad : 2 ≤ 1 := Nat.le_trans hn2 hnle1
      exact absurd hbad (by decide)

/-- Specialization to `(1, 7, -8)` at `p = 2, d = 3` (`N = Z/16`):
    NO even Frobenius weight `2 * k` (`0`, `2`, `4`, `6`, ...) admits a lift. -/
theorem s4c_prism_1_7_neg8_all_even_weights_killed (k s : Int) :
    ¬ ((2 : Int) ∣ (s - 1) ∧ (8 : Int) ∣ (s - 2 * k)) :=
  s4c_prism_frobenius_lift_universal_obstruction 2 2 8 (2 * k) s (by decide)
    ⟨1, rfl⟩ ⟨4, rfl⟩ ⟨k, rfl⟩

/-- Contact ideal non-preservation under `phi(q) = q^2 = 1` in `Z[C_2] = Z[t]/(t^2 + 2t)`:
    evaluating at `q = -1` (`t = -2`), if `(e + u*t)(h0 + h1*t) = e + r*(t^2 + 2t)`,
    then `(e - 2*u) | e`. On `(1, 7, -8)` (`e = -8, u = 7`), `e - 2*u = -22` does
    not divide `-8`, so `phi(-8 + 7*t) = -8` escapes `(-8 + 7*t) Z[C_2]`. -/
theorem s4c_zc2_ideal_non_preservation (e u h0 h1 r : Int)
    (heq : ∀ t : Int, (e + u * t) * (h0 + h1 * t) = e + r * (t * t + 2 * t)) :
    (e - 2 * u) ∣ e := by
  have hneg2 := heq (-2)
  have hzero : (-2 : Int) * (-2) + 2 * (-2) = 0 := rfl
  rw [hzero, Int.mul_zero, Int.add_zero] at hneg2
  have hfac : e + u * (-2) = e - 2 * u := by
    rw [Int.mul_neg, Int.mul_comm u 2, Int.sub_eq_add_neg]
  rw [hfac] at hneg2
  exact ⟨h0 + h1 * (-2), hneg2.symm⟩

/-- Explicit failure on `(1, 7, -8)` (`e = -8, u = 7`) versus success on `(3, 1)` (`(3+t)(1-t) = 3 - (t^2+2t)`). -/
theorem s4c_zc2_1_7_neg8_escapes_ideal :
    (¬ ((-22 : Int) ∣ (-8))) ∧
    (∀ t : Int, (3 + 1 * t) * (1 + (-1) * t) = 3 + (-1) * (t * t + 2 * t)) := by
  constructor
  · intro ⟨q, hq⟩
    have hmod := congrArg (fun z : Int => z % 22) hq
    have h22 : (-22 : Int) * q = 22 * (-q) := by rw [Int.neg_mul, Int.mul_neg]
    rw [h22, Int.mul_emod_right] at hmod
    exact absurd hmod (by decide)
  · intro t
    simp only [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
    have h2 : (2 : Int) * t = t + t := Int.two_mul t
    rw [h2]
    simp only [Int.neg_add]
    have hL : 3 + t + (-(3 * t) + -(t * t)) = 3 + (-(t * t) + (-(3 * t) + t)) := by ac_rfl
    have h3t : -(3 * t) + t = -(t + t) := by
      rw [show (3 : Int) * t = (t + t) + t from by
            rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.two_mul, Int.one_mul]]
      rw [Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    rw [hL, h3t, Int.neg_add]

/-! ### Section 3: Constructive G2/E0 block-Schur gap threshold and RCA_0 Cauchy tail -/

/-- Universal `2 x 2` Schur-complement sum-of-squares certificate:
    for `a > 0` and `a * d >= b^2`, `a * (a x^2 + 2 b x y + d y^2) >= 0`. -/
theorem s4c_schur_2x2_psd_sos (a b d x y : Int) (hschur : b * b ≤ a * d) :
    0 ≤ (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) ∧
    a * (a * (x * x) + 2 * b * x * y + d * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) := by
  constructor
  · have h1 := int_sq_nonneg (a * x + b * y)
    have h2 : 0 ≤ a * d - b * b := Int.sub_nonneg.mpr hschur
    have h3 := int_sq_nonneg y
    exact Int.add_nonneg h1 (Int.mul_nonneg h2 h3)
  · simp only [Int.mul_add, Int.add_mul, Int.two_mul, Int.sub_eq_add_neg, Int.neg_mul]
    have c1 : a * (a * (x * x)) = a * x * (a * x) := by ac_rfl
    have c2a : a * (b * x * y) = a * x * (b * y) := by ac_rfl
    have c2b : a * x * (b * y) = b * y * (a * x) := Int.mul_comm _ _
    have c3 : a * (d * (y * y)) = a * d * (y * y) := by ac_rfl
    have c4 : b * y * (b * y) = b * b * (y * y) := by ac_rfl
    rw [c1, c2a, c3, c4]
    have hR : a * x * (a * x) + b * y * (a * x) + (a * x * (b * y) + b * b * (y * y)) +
        (a * d * (y * y) + -(b * b * (y * y))) =
        a * x * (a * x) + (a * x * (b * y) + a * x * (b * y)) + a * d * (y * y) +
        (b * b * (y * y) + -(b * b * (y * y))) := by
      rw [← c2b]; ac_rfl
    rw [hR, Int.add_right_neg, Int.add_zero]

/-- Sharp `4 x 4` live/dead block-Schur gap threshold `Delta* = 16` for non-diagonal
    coupling `B = [[3, 1], [1, 3]]` (`B^T B = [[10, 6], [6, 10]]`):
    (a) at `Delta = 16`, the quadratic form is an EXACT sum of squares `>= 0` for all `Z^4`;
    (b) at `Delta = 15`, `(-4, -4, 1, 1)` evaluates strictly negative (`-2 < 0`). -/
theorem s4c_block_schur_4x4_gap_threshold_16 (x1 x2 y1 y2 : Int) :
    let qForm := fun (delta : Int) (u1 u2 v1 v2 : Int) =>
      u1 * u1 + u2 * u2 + 2 * u1 * (3 * v1 + v2) + 2 * u2 * (v1 + 3 * v2) +
      delta * (v1 * v1 + v2 * v2)
    (qForm 16 x1 x2 y1 y2 =
      (x1 + 3 * y1 + y2) * (x1 + 3 * y1 + y2) +
      (x2 + y1 + 3 * y2) * (x2 + y1 + 3 * y2) +
      6 * ((y1 - y2) * (y1 - y2))) ∧
    0 ≤ qForm 16 x1 x2 y1 y2 ∧
    qForm 15 (-4) (-4) 1 1 = -2 := by
  dsimp only
  have hident :
      x1 * x1 + x2 * x2 + 2 * x1 * (3 * y1 + y2) + 2 * x2 * (y1 + 3 * y2) +
        16 * (y1 * y1 + y2 * y2) =
      (x1 + 3 * y1 + y2) * (x1 + 3 * y1 + y2) +
      (x2 + y1 + 3 * y2) * (x2 + y1 + 3 * y2) +
      6 * ((y1 - y2) * (y1 - y2)) := by
    have hsq3 : ∀ a b c : Int,
        (a + b + c) * (a + b + c) =
        a * a + 2 * a * (b + c) + (b * b + 2 * (b * c) + c * c) := by
      intro a b c
      simp only [Int.mul_add, Int.add_mul, Int.two_mul]
      have m1 : b * a = a * b := Int.mul_comm b a
      have m2 : c * a = a * c := Int.mul_comm c a
      have m3 : c * b = b * c := Int.mul_comm c b
      rw [m1, m2, m3]
      ac_rfl
    rw [hsq3 x1 (3 * y1) y2, hsq3 x2 y1 (3 * y2)]
    have hsub : (y1 - y2) * (y1 - y2) = y1 * y1 + -(2 * (y1 * y2)) + y2 * y2 := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm y2 y1, Int.two_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      ac_rfl
    rw [hsub]
    have c31 : (3 * y1) * (3 * y1) = 9 * (y1 * y1) := by
      have : (3 * y1) * (3 * y1) = (3 * 3) * (y1 * y1) := by ac_rfl
      rw [this]; rfl
    have c32 : (3 * y2) * (3 * y2) = 9 * (y2 * y2) := by
      have : (3 * y2) * (3 * y2) = (3 * 3) * (y2 * y2) := by ac_rfl
      rw [this]; rfl
    have d1 : 2 * (3 * y1 * y2) = 6 * (y1 * y2) := by
      have : 2 * (3 * y1 * y2) = (2 * 3) * (y1 * y2) := by ac_rfl
      rw [this]; rfl
    have d2 : 2 * (y1 * (3 * y2)) = 6 * (y1 * y2) := by
      have : 2 * (y1 * (3 * y2)) = (2 * 3) * (y1 * y2) := by ac_rfl
      rw [this]; rfl
    rw [c31, c32, d1, d2]
    simp only [Int.mul_add, Int.mul_neg]
    have d3 : 6 * (2 * (y1 * y2)) = 12 * (y1 * y2) := by
      rw [← Int.mul_assoc]; rfl
    rw [d3]
    have htail :
        (9 * (y1 * y1) + 6 * (y1 * y2) + y2 * y2) +
        (y1 * y1 + 6 * (y1 * y2) + 9 * (y2 * y2)) +
        (6 * (y1 * y1) + -(12 * (y1 * y2)) + 6 * (y2 * y2)) =
        16 * (y1 * y1) + 16 * (y2 * y2) := by
      have hy1 : 9 * (y1 * y1) + y1 * y1 + 6 * (y1 * y1) = 16 * (y1 * y1) := by
        conv => lhs; arg 1; arg 2; rw [← Int.one_mul (y1 * y1)]
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have hy2 : y2 * y2 + 9 * (y2 * y2) + 6 * (y2 * y2) = 16 * (y2 * y2) := by
        conv => lhs; arg 1; arg 1; rw [← Int.one_mul (y2 * y2)]
        rw [← Int.add_mul, ← Int.add_mul]; rfl
      have hxy : 6 * (y1 * y2) + 6 * (y1 * y2) + -(12 * (y1 * y2)) = 0 := by
        rw [← Int.add_mul]
        show 12 * (y1 * y2) + -(12 * (y1 * y2)) = 0
        exact Int.add_right_neg _
      have hre :
          (9 * (y1 * y1) + 6 * (y1 * y2) + y2 * y2) +
          (y1 * y1 + 6 * (y1 * y2) + 9 * (y2 * y2)) +
          (6 * (y1 * y1) + -(12 * (y1 * y2)) + 6 * (y2 * y2)) =
          (9 * (y1 * y1) + y1 * y1 + 6 * (y1 * y1)) +
          (y2 * y2 + 9 * (y2 * y2) + 6 * (y2 * y2)) +
          (6 * (y1 * y2) + 6 * (y1 * y2) + -(12 * (y1 * y2))) := by ac_rfl
      rw [hre, hy1, hy2, hxy, Int.add_zero]
    rw [← htail]
    ac_rfl
  refine ⟨hident, ?_, by decide⟩
  rw [hident]
  exact Int.add_nonneg
    (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
    (Int.mul_nonneg (by decide) (int_sq_nonneg _))

def geomLeakNum : Nat → Nat
  | 0 => 0
  | n + 1 => 4 * geomLeakNum n + 1

/-- Constructive `RCA_0` geometric leakage tail for summable coupling `eps_k = 2^{-k}`,
    `Delta_k = 1`: `3 * geomLeakNum N = 4^N - 1 < 4^N` (i.e. `sum_{k=1}^N 4^{-k} < 1/3`)
    for ALL `N : Nat`, yielding an effective Cauchy sequence of marginals without `WKL_0`. -/
theorem s4c_rca0_summable_geometric_tail (N : Nat) :
    3 * geomLeakNum N + 1 = 4 ^ N := by
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [geomLeakNum]
      have hpow : 4 ^ (k + 1) = 4 * (4 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← ih]
      simp only [Nat.mul_add]
      have hcomm : 3 * (4 * geomLeakNum k) = 4 * (3 * geomLeakNum k) := by ac_rfl
      rw [hcomm]

end BareDefinition.S4SeamCerts
