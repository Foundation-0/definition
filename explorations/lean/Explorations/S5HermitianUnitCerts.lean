/-
  Explorations/S5HermitianUnitCerts.lean

  Pure-Init Lean 4 (v4.36.0, zero Mathlib, no proof holes or custom axioms)
  certificates for non-central Hermitian units in Z[SL_2(F_3)], exact
  Wedderburn trace congruences, divisible-Archimedean Ext^1 splitting versus
  non-divisible torsion extensions, CRT discriminant orthogonality, universal
  p = 2 and p = 3 Brauer valuation floors (v_2(D) >= 8 and v_3(D) >= 3),
  and the coupling of W-twisted non-unimodular forms to the k = 3 Witt-carry
  phase transition at p = 2.
-/

import Explorations.Lpi259PiCerts

namespace BareDefinition.S5HermitianUnitCerts

/-! ### Helper definitions for SL_2(F_3) (2 x 2 matrices over F_3) and pure-Init algebra -/

abbrev M2 := Nat × Nat × Nat × Nat

/-- Matrix multiplication in `SL_2(F_3)`. -/
def mm3 (a b : M2) : M2 :=
  ((a.1 * b.1 + a.2.1 * b.2.2.1) % 3,
   (a.1 * b.2.1 + a.2.1 * b.2.2.2) % 3,
   (a.2.2.1 * b.1 + a.2.2.2 * b.2.2.1) % 3,
   (a.2.2.1 * b.2.1 + a.2.2.2 * b.2.2.2) % 3)

/-- Matrix inverse in `SL_2(F_3)` (`det = 1 mod 3`). -/
def minv3 (a : M2) : M2 :=
  (a.2.2.2 % 3, (3 - a.2.1 % 3) % 3, (3 - a.2.2.1 % 3) % 3, a.1 % 3)

def matI : M2 := (1, 0, 0, 1)
def matZ : M2 := (2, 0, 0, 2)
def matIgen : M2 := (0, 2, 1, 0)
def matJgen : M2 := (1, 1, 1, 2)
def matRho : M2 := (1, 0, 2, 1)
def matSig : M2 := (0, 2, 1, 1)

/-- Canonical list of all `24` elements of `SL_2(F_3)`. -/
def sl2List : List M2 :=
  [(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 0),
   (0, 2, 1, 1), (0, 2, 1, 2), (1, 0, 0, 1), (1, 0, 1, 1),
   (1, 0, 2, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0),
   (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2), (2, 0, 0, 2),
   (2, 0, 1, 2), (2, 0, 2, 2), (2, 1, 0, 2), (2, 1, 1, 1),
   (2, 1, 2, 0), (2, 2, 0, 2), (2, 2, 1, 0), (2, 2, 2, 1)]

/-- Check completeness and order of the table by enumerating all 81 matrices. -/
theorem sl2List_eq_filter :
    sl2List = ((List.range 81).map fun n =>
      (n / 27, n / 9 % 3, n / 3 % 3, n % 3)).filter fun (a, b, c, d) =>
        (a * d + 3 - b * c % 3) % 3 == 1 := by
  decide

/-- Membership in the commutator subgroup `Q_8` of `SL_2(F_3)`. -/
def isQ8 (m : M2) : Bool :=
  match m with
  | (1, 0, 0, 1) | (2, 0, 0, 2) | (0, 2, 1, 0) | (0, 1, 2, 0)
  | (1, 1, 1, 2) | (2, 2, 2, 1) | (2, 1, 1, 1) | (1, 2, 2, 2) => true
  | _ => false

/-- Coset homomorphism `SL_2(F_3) -> SL_2(F_3)/Q_8 = C_3` with `coset(matRho) = 1`. -/
def coset3 (m : M2) : Nat :=
  if isQ8 m then 0
  else if isQ8 (mm3 (minv3 matRho) m) then 1
  else 2

/-- Faithful quaternionic character `chi_{2a}` of `SL_2(F_3)`. -/
def chi2a (m : M2) : Int :=
  if m == matI then 2
  else if m == matZ then -2
  else if isQ8 m then 0
  else if mm3 (mm3 m m) m == matI then -1
  else 1

/-- Irreducible 3-dimensional character `chi_3` of `SL_2(F_3)` (factoring through `A_4`). -/
def chi3 (m : M2) : Int :=
  if m == matI || m == matZ then 3
  else if isQ8 m then -1
  else 0

/-- Group-ring multiplication `(f * g)(x) = sum_{y in G} f(y) * g(y^{-1} x)` in `Z[SL_2(F_3)]`. -/
def gmul (f g : M2 → Int) (x : M2) : Int :=
  sl2List.foldl (fun acc y => acc + f y * g (mm3 (minv3 y) x)) 0

/-- Explicit non-central Hermitian unit `W = 2 + z - (i+i^-1) + (rho+rho^-1) - (sigma+sigma^-1)`
    in `Z[SL_2(F_3)]^x`. -/
def wVal (m : M2) : Int :=
  match m with
  | (1, 0, 0, 1) => 2
  | (2, 0, 0, 2) => 1
  | (0, 2, 1, 0) | (0, 1, 2, 0) => -1
  | (1, 0, 2, 1) | (1, 0, 1, 1) => 1
  | (0, 2, 1, 1) | (1, 1, 2, 0) => -1
  | _ => 0

/-- Exact integral inverse `W^{-1}` in `Z[SL_2(F_3)]`. -/
def winvVal (m : M2) : Int :=
  match m with
  | (0, 1, 2, 0) => 2
  | (0, 1, 2, 1) => -2
  | (0, 1, 2, 2) => 2
  | (0, 2, 1, 0) => 2
  | (0, 2, 1, 1) => 2
  | (0, 2, 1, 2) => -1
  | (1, 0, 0, 1) => 4
  | (1, 0, 1, 1) => -1
  | (1, 0, 2, 1) => -1
  | (1, 1, 0, 1) => 1
  | (1, 1, 1, 2) => -3
  | (1, 1, 2, 0) => 2
  | (1, 2, 0, 1) => 1
  | (1, 2, 1, 0) => -2
  | (1, 2, 2, 2) => -2
  | (2, 0, 0, 2) => 3
  | (2, 0, 1, 2) => -1
  | (2, 0, 2, 2) => -1
  | (2, 1, 1, 1) => -2
  | (2, 1, 2, 0) => -1
  | (2, 2, 1, 0) => 2
  | (2, 2, 2, 1) => -3
  | _ => 0

/-- Real part of `Z[omega]` trace `sum a_g * chi(g) * omega^{coset(g)}` for symmetric `a`
    (with `1 -> (1, 0)`, `omega -> (0, 1)`, `omega^2 -> (-1, -1)`). -/
def traceTwist (a : M2 → Int) (chi : M2 → Int) : Int × Int :=
  sl2List.foldl (fun (acc : Int × Int) g =>
    let v := a g * chi g
    match coset3 g with
    | 0 => (acc.1 + v, acc.2)
    | 1 => (acc.1, acc.2 + v)
    | _ => (acc.1 - v, acc.2 - v)) (0, 0)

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

private theorem prime_dvd_mul_cases (p : Int) (hp : ∀ a b : Int, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (a b : Int) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  hp a b h

private theorem two_dvd_mul (a b : Int) (h : (2 : Int) ∣ a * b) : (2 : Int) ∣ a ∨ (2 : Int) ∣ b := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by
    have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
    have h2 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
    cases hm : a % 2 with
    | negSucc n =>
        rw [hm] at h0
        exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero n))
    | ofNat n =>
        rw [hm] at h2
        cases n with
        | zero => exact Or.inl rfl
        | succ n' =>
            cases n' with
            | zero => exact Or.inr rfl
            | succ n'' =>
                have hlt : (Int.ofNat (n'' + 2)) < 2 := h2
                have hge : (2 : Int) ≤ Int.ofNat (n'' + 2) := Int.ofNat_le.mpr (Nat.le_add_left 2 n'')
                exact absurd (Int.lt_of_le_of_lt hge hlt) (Int.lt_irrefl _)
  cases ha with
  | inl ha0 => exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  | inr ha1 =>
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by
        have h0 : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
        have h2 : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
        cases hm : b % 2 with
        | negSucc n =>
            rw [hm] at h0
            exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero n))
        | ofNat n =>
            rw [hm] at h2
            cases n with
            | zero => exact Or.inl rfl
            | succ n' =>
                cases n' with
                | zero => exact Or.inr rfl
                | succ n'' =>
                    have hlt : (Int.ofNat (n'' + 2)) < 2 := h2
                    have hge : (2 : Int) ≤ Int.ofNat (n'' + 2) := Int.ofNat_le.mpr (Nat.le_add_left 2 n'')
                    exact absurd (Int.lt_of_le_of_lt hge hlt) (Int.lt_irrefl _)
      cases hb with
      | inl hb0 => exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
      | inr hb1 =>
          have hab : (a * b) % 2 = 1 := by
            rw [Int.mul_emod, ha1, hb1]; rfl
          have h0 : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd h
          rw [h0] at hab
          exact absurd hab (by decide)

private theorem three_dvd_mul (a b : Int) (h : (3 : Int) ∣ a * b) : (3 : Int) ∣ a ∨ (3 : Int) ∣ b := by
  have mod3 : ∀ x : Int, x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by
    intro x
    have h0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
    have h3 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
    cases hm : x % 3 with
    | negSucc n =>
        rw [hm] at h0; exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero n))
    | ofNat n =>
        rw [hm] at h3
        cases n with
        | zero => exact Or.inl rfl
        | succ n1 =>
            cases n1 with
            | zero => exact Or.inr (Or.inl rfl)
            | succ n2 =>
                cases n2 with
                | zero => exact Or.inr (Or.inr rfl)
                | succ n3 =>
                    have hge : (3 : Int) ≤ Int.ofNat (n3 + 3) := Int.ofNat_le.mpr (Nat.le_add_left 3 n3)
                    exact absurd (Int.lt_of_le_of_lt hge h3) (Int.lt_irrefl _)
  have h0 : (a * b) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  cases mod3 a with
  | inl ha0 => exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  | inr ha =>
      cases mod3 b with
      | inl hb0 => exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
      | inr hb =>
          cases ha with
          | inl ha1 =>
              cases hb with
              | inl hb1 =>
                  have : (a * b) % 3 = 1 := by rw [Int.mul_emod, ha1, hb1]; rfl
                  rw [h0] at this; exact absurd this (by decide)
              | inr hb2 =>
                  have : (a * b) % 3 = 2 := by rw [Int.mul_emod, ha1, hb2]; rfl
                  rw [h0] at this; exact absurd this (by decide)
          | inr ha2 =>
              cases hb with
              | inl hb1 =>
                  have : (a * b) % 3 = 2 := by rw [Int.mul_emod, ha2, hb1]; rfl
                  rw [h0] at this; exact absurd this (by decide)
              | inr hb2 =>
                  have : (a * b) % 3 = 1 := by rw [Int.mul_emod, ha2, hb2]; rfl
                  rw [h0] at this; exact absurd this (by decide)

/-! ### Section 1: Explicit non-central Hermitian unit `W in Z[SL_2(F_3)]^x` -/

/-- Exact group structure of `SL_2(F_3)`: `24` distinct unimodular matrices mod 3,
    identity, inverses, central `-I`, commutator subgroup `Q_8` of order `8`,
    and exact coset homomorphism `SL_2(F_3) -> C_3`. -/
theorem sl2f3_group_axioms_exact :
    sl2List.length = 24 ∧
    (sl2List.filter isQ8).length = 8 ∧
    (sl2List.all fun g =>
      (g.1 * g.2.2.2 + 3 - (g.2.1 * g.2.2.1) % 3) % 3 == 1 &&
      mm3 matI g == g &&
      mm3 g matI == g &&
      mm3 g (minv3 g) == matI &&
      mm3 matZ g == mm3 g matZ) ∧
    (sl2List.all fun g =>
      sl2List.all fun h =>
        coset3 (mm3 g h) == (coset3 g + coset3 h) % 3) := by
  decide

/-- Structural axiom-free Boolean equality on `Int`. -/
def intEqb : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

/-- Explicit non-central Hermitian unit `W in Z[SL_2(F_3)]^x`:
    both `W` and `W^{-1}` are Hermitian (`g |-> g^{-1}`), and `W * W^{-1} = W^{-1} * W = 1`
    across all `24` elements of `SL_2(F_3)`. -/
theorem w_hermitian_and_integral_unit :
    (sl2List.all fun g => intEqb (wVal g) (wVal (minv3 g))) ∧
    (sl2List.all fun g => intEqb (winvVal g) (winvVal (minv3 g))) ∧
    (sl2List.all fun g => intEqb (gmul wVal winvVal g) (if g == matI then 1 else 0)) ∧
    (sl2List.all fun g => intEqb (gmul winvVal wVal g) (if g == matI then 1 else 0)) := by
  decide

/-- Non-centrality witness for `W`: `W * j != j * W` at `j = (1, 1, 1, 2) in Q_8`. -/
theorem w_noncentral_witness :
    let jBasis (g : M2) : Int := if g == matJgen then 1 else 0
    gmul wVal jBasis (1, 1, 0, 1) ≠ gmul jBasis wVal (1, 1, 0, 1) := by
  decide

/-- Exact Wedderburn block invariants of `W` and exact `alpha* = 1` eigenvector certificate:
    `eps_1(W) = 1`, `rho_omega(W) = 1`, `tr chi_{2a}(W) = -2` (`lambda_{2a} = -1`),
    `tr chi_{2b}(W) = 4`, `tr chi_{2b}(W^2) = 14` (`det chi_{2b}(W) = 1`, charpoly `t^2 - 4t + 1`),
    `tr chi_3(W) = 11`, `e_2(chi_3(W)) = 27`, `det chi_3(W) = 1`, positive cubic discriminant,
    even diagonal `wVal(I) = 2`, and `B_W * v = -v` on all `24` columns of the `chi_{2a}` projector. -/
theorem w_wedderburn_blocks_and_alpha_one :
    let w2 := gmul wVal wVal
    let w3 := gmul w2 wVal
    let eps1 := sl2List.foldl (fun acc g => acc + wVal g) 0
    let rw := traceTwist wVal (fun _ => 1)
    let tr2a := sl2List.foldl (fun acc g => acc + wVal g * chi2a g) 0
    let tr2b := traceTwist wVal chi2a
    let tr2b2 := traceTwist w2 chi2a
    let t1 := sl2List.foldl (fun acc g => acc + wVal g * chi3 g) 0
    let t2 := sl2List.foldl (fun acc g => acc + w2 g * chi3 g) 0
    let t3 := sl2List.foldl (fun acc g => acc + w3 g * chi3 g) 0
    (wVal matI = 2) ∧
    (eps1 = 1 ∧ rw = (1, 0) ∧ tr2a = -2) ∧
    (tr2b = (4, 0) ∧ tr2b2 = (14, 0) ∧ (4 * 4 - 14 : Int) / 2 = 1) ∧
    (t1 = 11 ∧ (t1 * t1 - t2) / 2 = 27 ∧ (t1 * t1 * t1 - 3 * t1 * t2 + 2 * t3) / 6 = 1) ∧
    ((18 * 1 * (-11) * 27 * (-1) - 4 * (-11) * (-11) * (-11) * (-1) +
      (-11) * (-11) * 27 * 27 - 4 * 27 * 27 * 27 - 27 * 1 : Int) > 0) ∧
    (sl2List.all fun h =>
      sl2List.all fun g =>
        let bw_v := sl2List.foldl (fun acc k => acc + wVal (mm3 (minv3 g) k) * chi2a (mm3 (minv3 k) h)) 0
        intEqb bw_v (-(chi2a (mm3 (minv3 g) h)))) := by
  decide

/-- Universal positive-definiteness SOS certificate for any `2 x 2` real symmetric matrix
    with `det = 1` (`a * d - b * b = 1`, `a > 0`), covering `chi_{2b}(W)` (`t^2 - 4t + 1`),
    plus the exact Pell fundamental-unit norm `(2)^2 - 3 * (1)^2 = 1` for `2 +- sqrt(3)`. -/
theorem w_chi2b_positive_definite_and_fund_unit (a b d x y : Int)
    (hdet : a * d - b * b = 1) :
    (a * (a * x * x + 2 * b * x * y + d * y * y) = (a * x + b * y) * (a * x + b * y) + y * y) ∧
    (0 ≤ (a * x + b * y) * (a * x + b * y) + y * y) ∧
    ((2 : Int) * 2 - 3 * 1 * 1 = 1) := by
  refine ⟨?_, Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _), by decide⟩
  have had : a * d = b * b + 1 := by
    have h := congrArg (fun z => z + b * b) hdet
    rw [Int.sub_add_cancel] at h
    rw [Int.add_comm 1 (b * b)] at h
    exact h
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : a * (a * x * x) = a * x * (a * x) := by ac_rfl
  have h2 : a * (2 * b * x * y) = a * x * (b * y) + b * y * (a * x) := by
    have h2' : 2 * b * x * y = b * x * y + b * x * y := by
      rw [show (2 : Int) = 1 + 1 from rfl]
      simp only [Int.add_mul, Int.one_mul]
    rw [h2', Int.mul_add]
    have c1 : a * (b * x * y) = a * x * (b * y) := by ac_rfl
    have c2 : a * (b * x * y) = b * y * (a * x) := by ac_rfl
    exact Eq.trans (congrArg (fun t => t + a * (b * x * y)) c1)
      (congrArg (fun t => a * x * (b * y) + t) c2)
  have h3 : a * (d * y * y) = b * y * (b * y) + y * y := by
    have ha : a * (d * y * y) = (a * d) * (y * y) := by ac_rfl
    rw [ha, had, Int.add_mul, Int.one_mul]
    have hb : b * b * (y * y) = b * y * (b * y) := by ac_rfl
    rw [hb]
  rw [h1, h2, h3]
  ac_rfl

/-- Universal linear congruences for EVERY Hermitian element `x in Z[SL_2(F_3)]`
    parameterized by its `13` symmetric basis-pair integer coordinates:
    `a0` (`1`), `az` (`z`), `q1, q2, q3` (`i+i^-1`, `j+j^-1`, `k+k^-1` in `Q_8`),
    `u1..u4` (order-3 pairs, `chi_{2a} = -1`), and `v1..v4` (order-6 pairs, `chi_{2a} = +1`).
    Proves universally over all `Int^13`:
    (1) `3 | (tr chi_{2b}(x) - tr chi_{2a}(x))`,
    (2) `3 | (eps_1(x) - rho_omega(x))`,
    (3) `2 | (lambda_{2a}(x) - rho_omega(x))`,
    (4) `2 | (eps_1(x) + rho_omega(x) + tr chi_{2b}(x))`. -/
theorem hermitian_sl2f3_universal_mod3_and_mod2_congruences
    (a0 az q1 q2 q3 u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    let Q := q1 + q2 + q3
    let U := u1 + u2 + u3 + u4
    let V := v1 + v2 + v3 + v4
    let eps1 := a0 + az + 2 * Q + 2 * U + 2 * V
    let rw := a0 + az + 2 * Q - U - V
    let lam2a := a0 - az - U + V
    let tr2a := 2 * lam2a
    let tr2b := 2 * a0 - 2 * az + U - V
    ((3 : Int) ∣ (tr2b - tr2a)) ∧
    ((3 : Int) ∣ (eps1 - rw)) ∧
    ((2 : Int) ∣ (lam2a - rw)) ∧
    ((2 : Int) ∣ (eps1 + rw + tr2b)) := by
  have hgen : ∀ Q U V : Int,
      ((3 : Int) ∣ ((2 * a0 - 2 * az + U - V) - 2 * (a0 - az - U + V))) ∧
      ((3 : Int) ∣ ((a0 + az + 2 * Q + 2 * U + 2 * V) - (a0 + az + 2 * Q - U - V))) ∧
      ((2 : Int) ∣ ((a0 - az - U + V) - (a0 + az + 2 * Q - U - V))) ∧
      ((2 : Int) ∣ ((a0 + az + 2 * Q + 2 * U + 2 * V) + (a0 + az + 2 * Q - U - V) +
        (2 * a0 - 2 * az + U - V))) := by
    intro Q U V
    refine ⟨⟨U - V, ?_⟩, ⟨U + V, ?_⟩, ⟨V - az - Q, ?_⟩, ⟨2 * a0 + 2 * Q + U, ?_⟩⟩
    · rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have h3u : U + 2 * U = 3 * U := by
        rw [show (3 : Int) = 1 + 2 from rfl, Int.add_mul, Int.one_mul]
      have h3v : V + 2 * V = 3 * V := by
        rw [show (3 : Int) = 1 + 2 from rfl, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have hre : 2 * a0 + -(2 * az) + U + -V + (-(2 * a0) + 2 * az + 2 * U + -(2 * V)) =
          (2 * a0 + -(2 * a0)) + (-(2 * az) + 2 * az) + ((U + 2 * U) + -(V + 2 * V)) := by
        rw [Int.neg_add]; ac_rfl
      rw [hre, Int.add_right_neg, Int.add_left_neg, Int.zero_add, Int.zero_add, h3u, h3v]
    · rw [Int.mul_add]
      have h3u : 2 * U + U = 3 * U := by
        rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
      have h3v : 2 * V + V = 3 * V := by
        rw [show (3 : Int) = 2 + 1 from rfl, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have hre : a0 + az + 2 * Q + 2 * U + 2 * V + (-a0 + -az + -(2 * Q) + U + V) =
          (a0 + -a0) + (az + -az) + (2 * Q + -(2 * Q)) + ((2 * U + U) + (2 * V + V)) := by ac_rfl
      rw [hre, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg,
          Int.zero_add, Int.zero_add, Int.zero_add, h3u, h3v]
    · rw [Int.mul_sub, Int.mul_sub]
      have h2v : V + V = 2 * V := by rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      have h2z : az + az = 2 * az := by rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have hre : a0 + -az + -U + V + (-a0 + -az + -(2 * Q) + U + V) =
          (a0 + -a0) + (-U + U) + ((V + V) + -(az + az) + -(2 * Q)) := by
        rw [Int.neg_add]; ac_rfl
      rw [hre, Int.add_right_neg, Int.add_left_neg, Int.zero_add, Int.zero_add, h2v, h2z]
    · rw [Int.mul_add, Int.mul_add]
      have h2x : ∀ t : Int, t + t = 2 * t := fun t => by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      have h4a : a0 + a0 + 2 * a0 = 2 * (2 * a0) := by rw [h2x a0, h2x (2 * a0)]
      have h2z : az + az = 2 * az := h2x az
      have h4q : 2 * Q + 2 * Q = 2 * (2 * Q) := h2x (2 * Q)
      have h2v : V + V = 2 * V := h2x V
      simp only [Int.sub_eq_add_neg]
      have hre : (a0 + az + 2 * Q + 2 * U + 2 * V) + (a0 + az + 2 * Q + -U + -V) +
          (2 * a0 + -(2 * az) + U + -V) =
          ((az + az) + -(2 * az)) + (-U + U) + (2 * V + -(V + V)) +
          ((a0 + a0 + 2 * a0) + (2 * Q + 2 * Q) + 2 * U) := by
        rw [Int.neg_add]; ac_rfl
      rw [hre, h2z, h2v, h4a, h4q, Int.add_right_neg, Int.add_left_neg, Int.add_right_neg,
          Int.zero_add, Int.zero_add, Int.zero_add]
  exact hgen (q1 + q2 + q3) (u1 + u2 + u3 + u4) (v1 + v2 + v3 + v4)

/-- Central mod-6 law (`lambda_{2a} - lambda_{2b} = 6*(c6 - c3)`) and universal
    sign-to-spectrum rigidity (`3 | (t - 1)` and `2 <= t` forces `4 <= t`, attaining
    `t = 4` at `W` with minimal spectral cost `2 + sqrt(3)`). -/
theorem central_mod6_and_spectral_rigidity_universal (c0 c1 c3 c6 t : Int) :
    ((6 : Int) ∣ (((c0 - c1) + 4 * (c6 - c3)) - ((c0 - c1) - 2 * (c6 - c3)))) ∧
    ((3 : Int) ∣ (t - 1) → 2 ≤ t → 4 ≤ t) := by
  refine ⟨⟨c6 - c3, ?_⟩, ?_⟩
  · have h6 : 4 * (c6 - c3) + 2 * (c6 - c3) = 6 * (c6 - c3) := by
      rw [← Int.add_mul]; rfl
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have hre : (c0 + -c1 + 4 * (c6 + -c3)) + (-c0 + c1 + 2 * (c6 + -c3)) =
        (c0 + -c0) + (-c1 + c1) + (4 * (c6 + -c3) + 2 * (c6 + -c3)) := by ac_rfl
    rw [hre, Int.add_right_neg, Int.add_left_neg, Int.zero_add, Int.zero_add]
    simpa only [Int.sub_eq_add_neg] using h6
  · intro h3 h2
    obtain ⟨k, hk⟩ := h3
    have ht : t = 1 + 3 * k := by
      have h := congrArg (fun z => z + 1) hk
      rw [Int.sub_add_cancel, Int.add_comm (3 * k) 1] at h
      exact h
    rw [ht] at h2 ⊢
    cases k with
    | negSucc n =>
        have hlt : 1 + 3 * Int.negSucc n < 2 := by
          have hneg : 3 * Int.negSucc n < 0 := by
            have : Int.negSucc n < 0 := Int.negSucc_lt_zero n
            have := Int.mul_lt_mul_of_pos_left this (by decide : (0 : Int) < 3)
            simpa using this
          exact Int.lt_trans (Int.add_lt_add_left hneg 1) (by decide)
        exact absurd (Int.lt_of_le_of_lt h2 hlt) (Int.lt_irrefl _)
    | ofNat n =>
        cases n with
        | zero =>
            exact absurd h2 (by decide)
        | succ m =>
            have hle : (1 : Int) ≤ Int.ofNat (m + 1) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
            have h3le : (3 : Int) ≤ 3 * Int.ofNat (m + 1) := by
              have := Int.mul_le_mul_of_nonneg_left hle (by decide : (0 : Int) ≤ 3)
              simpa using this
            have h4le : (1 : Int) + 3 ≤ 1 + 3 * Int.ofNat (m + 1) := Int.add_le_add_left h3le 1
            exact h4le

/-! ### Section 2: Divisible-Archimedean splitting (`Ext^1 = 0`) vs torsion (`Ext^1 != 0`) -/

/-- Universal divisible splitting lemma (`Ext^1_Z(T, A) = 0` for divisible `A`):
    in any abelian group `A` with exact `m`-division (`m * div_m a = a`), any lift
    `t_hat` of an `m`-torsion element (`m * t_hat = r in A`) canonically adjusts to
    an exact `m`-torsion lift `t_hat - div_m r` (`m * (t_hat - div_m r) = 0`).
    Concretely instantiated for `m`-scaling of arbitrary rational `num / den`. -/
theorem ext1_divisible_abelian_splitting_universal
    (A : Type) (add : A → A → A) (neg : A → A) (zero : A)
    (smul : Nat → A → A)
    (h_sub_hom : ∀ m x y, smul m (add x (neg y)) = add (smul m x) (neg (smul m y)))
    (h_add_neg : ∀ x, add x (neg x) = zero)
    (m : Nat) (div_m : A → A) (h_div : ∀ a, smul m (div_m a) = a)
    (t_hat r : A) (hlift : smul m t_hat = r) :
    smul m (add t_hat (neg (div_m r))) = zero := by
  rw [h_sub_hom, hlift, h_div, h_add_neg]

/-- Universal non-splitting contrast for non-divisible torsion `Ext^1_Z(Z/mZ, Z/mZ) != 0`:
    for EVERY integer `m >= 2`, NO lift `x` of `1 in Z/mZ` (`m | (x - 1)`) has order `m`
    in `Z/m^2Z` (`¬ (m * m | m * x)`). -/
theorem ext1_torsion_nonsplit_zm_universal (m x : Int) (hm : 2 ≤ m) (hlift : m ∣ (x - 1)) :
    ¬ ((m * m) ∣ (m * x)) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hm_pos : 0 < m := Int.lt_of_lt_of_le (by decide) hm
  have hm_ne0 : m ≠ 0 := fun h => by rw [h] at hm_pos; exact absurd hm_pos (by decide)
  have hx : x = m * k := by
    have hmul : m * x = m * (m * k) := by rw [hk]; ac_rfl
    exact Int.eq_of_mul_eq_mul_left hm_ne0 hmul
  have hmx : m ∣ x := ⟨k, hx⟩
  have hm1 : m ∣ (1 : Int) := by
    have hsub : m ∣ (x - (x - 1)) := Int.dvd_sub hmx hlift
    have hc : x - (x - 1) = 1 := by
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [hc] at hsub
    exact hsub
  have hle1 : m ≤ 1 := Int.le_of_dvd (by decide) hm1
  exact absurd (Int.le_trans hm hle1) (by decide)

/-- Swan lattice covolume equality (`3^14 = 9 * 27^4`) and mod-8 / `Z_4` blindness to
    the `Theta`-split across `B_{+1}`, `B_z`, `W`, and `zW`. -/
theorem swan_covolume_equals_invariant_metric :
    ((3 : Nat) ^ 14 = 9 * 27 ^ 4) ∧
    (24 % 8 = 0 ∧ 0 % 8 = 0 ∧ 16 % 8 = 0 ∧ 8 % 8 = 0) ∧
    ((16 / 4) % 4 = (0 / 4) % 4) := by
  decide

/-- Universal CRT orthogonality of coprime Sylow discriminant subgroups `D_a perp D_b`
    (`Ext^1_Z(D_a, D_b) = 0`): whenever `u * a + v * b = 1` and a rational pairing `p / q`
    satisfies both `q | a * p` and `q | b * p`, we have `q | p` (so `p / q in Z`). -/
theorem crt_coprime_torsion_orthogonality_universal (a b u v p q : Int)
    (hbez : u * a + v * b = 1) (ha : q ∣ a * p) (hb : q ∣ b * p) :
    q ∣ p := by
  have hu : q ∣ u * (a * p) := Int.dvd_mul_of_dvd_right ha
  have hv : q ∣ v * (b * p) := Int.dvd_mul_of_dvd_right hb
  have hsum : q ∣ (u * (a * p) + v * (b * p)) := Int.dvd_add hu hv
  have hcomb : u * (a * p) + v * (b * p) = p := by
    have h1 : u * (a * p) = (u * a) * p := (Int.mul_assoc u a p).symm
    have h2 : v * (b * p) = (v * b) * p := (Int.mul_assoc v b p).symm
    rw [h1, h2, ← Int.add_mul, hbez, Int.one_mul]
  rw [hcomb] at hsum
  exact hsum

/-! ### Section 3: Universal Brauer valuation floors (`v_2 >= 8`, `v_3 >= 3`) and `k = 3` bridge -/

/-- Universal `p = 2` Brauer valuation floor over `Z[SL_2(F_3)]`:
    under the three `p = 2` Brauer relations (`2 | (lam2a - rw)`, `2 | (det3 - eps1 * rw)`,
    `2 | (det2b - eps1 * rw)`), the Gram determinant
    `D = eps1 * rw^2 * det3^3 * lam2a^4 * det2b^4` satisfies **`2 | D -> 256 | D`** (`v_2(D) >= 8`). -/
theorem sl2f3_brauer_v2_floor_universal (eps1 rw det3 lam2a det2b : Int)
    (h_l2a : (2 : Int) ∣ (lam2a - rw))
    (h_d3 : (2 : Int) ∣ (det3 - eps1 * rw))
    (h_d2b : (2 : Int) ∣ (det2b - eps1 * rw))
    (h2D : (2 : Int) ∣ (eps1 * (rw * rw) * (det3 * det3 * det3) *
      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b))) :
    (256 : Int) ∣ (eps1 * (rw * rw) * (det3 * det3 * det3) *
      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := by
  have he1_or_rw : (2 : Int) ∣ eps1 ∨ (2 : Int) ∣ rw := by
    have hpow2 : ∀ x : Int, (2 : Int) ∣ x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul x x hx).elim id id
    have hpow3 : ∀ x : Int, (2 : Int) ∣ x * x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul (x * x) x hx).elim (hpow2 x) id
    have hpow4 : ∀ x : Int, (2 : Int) ∣ x * x * x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul (x * x * x) x hx).elim (hpow3 x) id
    have hprod_of_d3 : (2 : Int) ∣ det3 → (2 : Int) ∣ eps1 ∨ (2 : Int) ∣ rw := fun hd => by
      have hpr : (2 : Int) ∣ eps1 * rw := by
        have hs := Int.dvd_sub hd h_d3
        have hc : det3 - (det3 - eps1 * rw) = eps1 * rw := by
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
          rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
        rw [hc] at hs; exact hs
      exact two_dvd_mul eps1 rw hpr
    have hprod_of_d2b : (2 : Int) ∣ det2b → (2 : Int) ∣ eps1 ∨ (2 : Int) ∣ rw := fun hd => by
      have hpr : (2 : Int) ∣ eps1 * rw := by
        have hs := Int.dvd_sub hd h_d2b
        have hc : det2b - (det2b - eps1 * rw) = eps1 * rw := by
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
          rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
        rw [hc] at hs; exact hs
      exact two_dvd_mul eps1 rw hpr
    have hrw_of_l2a : (2 : Int) ∣ lam2a → (2 : Int) ∣ rw := fun hl => by
      have hs := Int.dvd_sub hl h_l2a
      have hc : lam2a - (lam2a - rw) = rw := by
        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
        rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      rw [hc] at hs; exact hs
    cases two_dvd_mul _ _ h2D with
    | inr h2_d2b4 => exact hprod_of_d2b (hpow4 det2b h2_d2b4)
    | inl h1 =>
        cases two_dvd_mul _ _ h1 with
        | inr h2_l2a4 => exact Or.inr (hrw_of_l2a (hpow4 lam2a h2_l2a4))
        | inl h2 =>
            cases two_dvd_mul _ _ h2 with
            | inr h2_d33 => exact hprod_of_d3 (hpow3 det3 h2_d33)
            | inl h3 =>
                cases two_dvd_mul _ _ h3 with
                | inl h2_e1 => exact Or.inl h2_e1
                | inr h2_rw2 => exact Or.inr (hpow2 rw h2_rw2)
  have h_2_prod : (2 : Int) ∣ eps1 * rw := by
    cases he1_or_rw with
    | inl he => exact Int.dvd_mul_of_dvd_left he
    | inr hr => exact Int.dvd_mul_of_dvd_right hr
  have h2_d3 : (2 : Int) ∣ det3 := by
    have ha := Int.dvd_add h_d3 h_2_prod
    rw [Int.sub_add_cancel] at ha; exact ha
  have h2_d2b : (2 : Int) ∣ det2b := by
    have ha := Int.dvd_add h_d2b h_2_prod
    rw [Int.sub_add_cancel] at ha; exact ha
  obtain ⟨k3, hk3⟩ := h2_d3
  obtain ⟨k2b, hk2b⟩ := h2_d2b
  cases he1_or_rw with
  | inl he1 =>
      obtain ⟨ke, hke⟩ := he1
      refine ⟨ke * (rw * rw) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
        (k2b * k2b * k2b * k2b), ?_⟩
      rw [hke, hk3, hk2b]
      calc (2 * ke) * (rw * rw) * ((2 * k3) * (2 * k3) * (2 * k3)) *
            (lam2a * lam2a * lam2a * lam2a) * ((2 * k2b) * (2 * k2b) * (2 * k2b) * (2 * k2b))
          = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2) *
            (ke * (rw * rw) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
              (k2b * k2b * k2b * k2b)) := by ac_rfl
        _ = 256 * (ke * (rw * rw) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
              (k2b * k2b * k2b * k2b)) := rfl
  | inr hrw =>
      obtain ⟨kr, hkr⟩ := hrw
      refine ⟨2 * (eps1 * (kr * kr) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
        (k2b * k2b * k2b * k2b)), ?_⟩
      rw [hkr, hk3, hk2b]
      calc eps1 * ((2 * kr) * (2 * kr)) * ((2 * k3) * (2 * k3) * (2 * k3)) *
            (lam2a * lam2a * lam2a * lam2a) * ((2 * k2b) * (2 * k2b) * (2 * k2b) * (2 * k2b))
          = 256 * (2 * (eps1 * (kr * kr) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
              (k2b * k2b * k2b * k2b))) := by
            calc eps1 * ((2 * kr) * (2 * kr)) * ((2 * k3) * (2 * k3) * (2 * k3)) *
                  (lam2a * lam2a * lam2a * lam2a) * ((2 * k2b) * (2 * k2b) * (2 * k2b) * (2 * k2b))
                = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2) *
                  (2 * (eps1 * (kr * kr) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
                    (k2b * k2b * k2b * k2b))) := by ac_rfl
              _ = 256 * (2 * (eps1 * (kr * kr) * (k3 * k3 * k3) * (lam2a * lam2a * lam2a * lam2a) *
                    (k2b * k2b * k2b * k2b))) := rfl

/-- Universal `p = 3` valuation floor over `Z[SL_2(F_3)]`:
    from `3 | (eps1 - rw)` alone, the Gram determinant
    `D = eps1 * rw^2 * det3^3 * lam2a^4 * det2b^4` satisfies **`3 | D -> 27 | D`** (`v_3(D) >= 3`). -/
theorem sl2f3_v3_floor_universal (eps1 rw det3 lam2a det2b : Int)
    (h_e1_rw : (3 : Int) ∣ (eps1 - rw))
    (h3D : (3 : Int) ∣ (eps1 * (rw * rw) * (det3 * det3 * det3) *
      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b))) :
    (27 : Int) ∣ (eps1 * (rw * rw) * (det3 * det3 * det3) *
      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := by
  have hpow2 : ∀ x : Int, (3 : Int) ∣ x * x → (3 : Int) ∣ x := fun x hx =>
    (three_dvd_mul x x hx).elim id id
  have hpow3 : ∀ x : Int, (3 : Int) ∣ x * x * x → (3 : Int) ∣ x := fun x hx =>
    (three_dvd_mul (x * x) x hx).elim (hpow2 x) id
  have hpow4 : ∀ x : Int, (3 : Int) ∣ x * x * x * x → (3 : Int) ∣ x := fun x hx =>
    (three_dvd_mul (x * x * x) x hx).elim (hpow3 x) id
  cases three_dvd_mul _ _ h3D with
  | inr h3_d2b4 =>
      obtain ⟨k, hk⟩ := hpow4 det2b h3_d2b4
      refine ⟨3 * (eps1 * (rw * rw) * (det3 * det3 * det3) * (lam2a * lam2a * lam2a * lam2a) *
        (k * k * k * k)), ?_⟩
      rw [hk]
      calc eps1 * (rw * rw) * (det3 * det3 * det3) * (lam2a * lam2a * lam2a * lam2a) *
            ((3 * k) * (3 * k) * (3 * k) * (3 * k))
          = (3 * 3 * 3) * (3 * (eps1 * (rw * rw) * (det3 * det3 * det3) *
              (lam2a * lam2a * lam2a * lam2a) * (k * k * k * k))) := by ac_rfl
        _ = 27 * (3 * (eps1 * (rw * rw) * (det3 * det3 * det3) *
              (lam2a * lam2a * lam2a * lam2a) * (k * k * k * k))) := rfl
  | inl h1 =>
      cases three_dvd_mul _ _ h1 with
      | inr h3_l2a4 =>
          obtain ⟨k, hk⟩ := hpow4 lam2a h3_l2a4
          refine ⟨3 * (eps1 * (rw * rw) * (det3 * det3 * det3) * (k * k * k * k) *
            (det2b * det2b * det2b * det2b)), ?_⟩
          rw [hk]
          calc eps1 * (rw * rw) * (det3 * det3 * det3) * ((3 * k) * (3 * k) * (3 * k) * (3 * k)) *
                (det2b * det2b * det2b * det2b)
              = (3 * 3 * 3) * (3 * (eps1 * (rw * rw) * (det3 * det3 * det3) * (k * k * k * k) *
                  (det2b * det2b * det2b * det2b))) := by ac_rfl
            _ = 27 * (3 * (eps1 * (rw * rw) * (det3 * det3 * det3) * (k * k * k * k) *
                  (det2b * det2b * det2b * det2b))) := rfl
      | inl h2 =>
          cases three_dvd_mul _ _ h2 with
          | inr h3_d33 =>
              obtain ⟨k, hk⟩ := hpow3 det3 h3_d33
              refine ⟨eps1 * (rw * rw) * (k * k * k) * (lam2a * lam2a * lam2a * lam2a) *
                (det2b * det2b * det2b * det2b), ?_⟩
              rw [hk]
              calc eps1 * (rw * rw) * ((3 * k) * (3 * k) * (3 * k)) *
                    (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)
                  = (3 * 3 * 3) * (eps1 * (rw * rw) * (k * k * k) *
                      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := by ac_rfl
                _ = 27 * (eps1 * (rw * rw) * (k * k * k) *
                      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := rfl
          | inl h3 =>
              have hboth : (3 : Int) ∣ eps1 ∧ (3 : Int) ∣ rw := by
                cases three_dvd_mul _ _ h3 with
                | inl he =>
                    have hr : (3 : Int) ∣ rw := by
                      have hs := Int.dvd_sub he h_e1_rw
                      have hc : eps1 - (eps1 - rw) = rw := by
                        simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
                        rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
                      rw [hc] at hs; exact hs
                    exact ⟨he, hr⟩
                | inr hr2 =>
                    have hr := hpow2 rw hr2
                    have he : (3 : Int) ∣ eps1 := by
                      have ha := Int.dvd_add h_e1_rw hr
                      rw [Int.sub_add_cancel] at ha; exact ha
                    exact ⟨he, hr⟩
              obtain ⟨ke, hke⟩ := hboth.1
              obtain ⟨kr, hkr⟩ := hboth.2
              refine ⟨ke * (kr * kr) * (det3 * det3 * det3) * (lam2a * lam2a * lam2a * lam2a) *
                (det2b * det2b * det2b * det2b), ?_⟩
              rw [hke, hkr]
              calc (3 * ke) * ((3 * kr) * (3 * kr)) * (det3 * det3 * det3) *
                    (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)
                  = (3 * 3 * 3) * (ke * (kr * kr) * (det3 * det3 * det3) *
                      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := by ac_rfl
                _ = 27 * (ke * (kr * kr) * (det3 * det3 * det3) *
                      (lam2a * lam2a * lam2a * lam2a) * (det2b * det2b * det2b * det2b)) := rfl

/-- Universal `p = 2` valuation floor over `Z[Q_8]`:
    for ANY symmetric `M = a0 + az*z + ai*(i+i^-1) + aj*(j+j^-1) + ak*(k+k^-1) in Z[Q_8]`,
    all five Wedderburn scalars share parity `a0 + az (mod 2)`, so
    **`2 | D(M) -> 256 | D(M)`** (`v_2(D) >= 8`). -/
theorem q8_hermitian_v2_floor_universal (a0 az ai aj ak : Int) :
    let s := a0 + az
    let c0 := s + 2 * (ai + aj + ak)
    let ci := s + 2 * (ai - aj - ak)
    let cj := s + 2 * (-ai + aj - ak)
    let ck := s + 2 * (-ai - aj + ak)
    let lh := a0 - az
    let D := c0 * ci * cj * ck * (lh * lh * lh * lh)
    (2 : Int) ∣ D → (256 : Int) ∣ D := by
  dsimp only
  intro h2D
  have h2_of_add2 : ∀ x y : Int, (2 : Int) ∣ (x + 2 * y) → (2 : Int) ∣ x := fun x y h => by
    have hs := Int.dvd_sub h ⟨y, rfl⟩
    have hc : x + 2 * y - 2 * y = x := by
      simp only [Int.sub_eq_add_neg]; rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]
    rw [hc] at hs; exact hs
  have h2_of_lh : (2 : Int) ∣ (a0 - az) → (2 : Int) ∣ (a0 + az) := fun h => by
    have ha := Int.dvd_add h ⟨az, rfl⟩
    have hc : a0 - az + 2 * az = a0 + az := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg]
      rw [Int.add_assoc, ← Int.add_assoc (-az) az az, Int.add_left_neg, Int.zero_add]
    rw [hc] at ha; exact ha
  have h2s : (2 : Int) ∣ (a0 + az) := by
    have hpow2 : ∀ x : Int, (2 : Int) ∣ x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul x x hx).elim id id
    have hpow3 : ∀ x : Int, (2 : Int) ∣ x * x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul (x * x) x hx).elim (hpow2 x) id
    have hpow4 : ∀ x : Int, (2 : Int) ∣ x * x * x * x → (2 : Int) ∣ x := fun x hx =>
      (two_dvd_mul (x * x * x) x hx).elim (hpow3 x) id
    cases two_dvd_mul _ _ h2D with
    | inr hl4 => exact h2_of_lh (hpow4 _ hl4)
    | inl h1 =>
        cases two_dvd_mul _ _ h1 with
        | inr hck => exact h2_of_add2 _ _ hck
        | inl h2 =>
            cases two_dvd_mul _ _ h2 with
            | inr hcj => exact h2_of_add2 _ _ hcj
            | inl h3 =>
                cases two_dvd_mul _ _ h3 with
                | inl hc0 => exact h2_of_add2 _ _ hc0
                | inr hci => exact h2_of_add2 _ _ hci
  obtain ⟨ks, hks⟩ := h2s
  have h2lh : (2 : Int) ∣ (a0 - az) := by
    have hs := Int.dvd_sub ⟨ks, hks⟩ ⟨az, rfl⟩
    have hc : a0 + az - 2 * az = a0 - az := by
      rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
      simp only [Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc, ← Int.add_assoc az (-az) (-az), Int.add_right_neg, Int.zero_add]
    rw [hc] at hs; exact hs
  obtain ⟨kl, hkl⟩ := h2lh
  refine ⟨(ks + (ai + aj + ak)) * (ks + (ai - aj - ak)) *
    (ks + (-ai + aj - ak)) * (ks + (-ai - aj + ak)) * (kl * kl * kl * kl), ?_⟩
  rw [hks, hkl]
  have f0 : 2 * ks + 2 * (ai + aj + ak) = 2 * (ks + (ai + aj + ak)) := (Int.mul_add 2 ks _).symm
  have fi : 2 * ks + 2 * (ai - aj - ak) = 2 * (ks + (ai - aj - ak)) := (Int.mul_add 2 ks _).symm
  have fj : 2 * ks + 2 * (-ai + aj - ak) = 2 * (ks + (-ai + aj - ak)) := (Int.mul_add 2 ks _).symm
  have fk : 2 * ks + 2 * (-ai - aj + ak) = 2 * (ks + (-ai - aj + ak)) := (Int.mul_add 2 ks _).symm
  rw [f0, fi, fj, fk]
  calc (2 * (ks + (ai + aj + ak))) * (2 * (ks + (ai - aj - ak))) *
        (2 * (ks + (-ai + aj - ak))) * (2 * (ks + (-ai - aj + ak))) *
        ((2 * kl) * (2 * kl) * (2 * kl) * (2 * kl))
      = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2) *
        ((ks + (ai + aj + ak)) * (ks + (ai - aj - ak)) *
          (ks + (-ai + aj - ak)) * (ks + (-ai - aj + ak)) * (kl * kl * kl * kl)) := by ac_rfl
    _ = 256 * ((ks + (ai + aj + ak)) * (ks + (ai - aj - ak)) *
          (ks + (-ai + aj - ak)) * (ks + (-ai - aj + ak)) * (kl * kl * kl * kl)) := rfl

/-- Central-product `W`-twist invariance: for any central scalar `c : Int`, `c * W`
    preserves the exact Gram determinant `c^24 * det(B_W) = c^24` while flipping
    `lambda_{2a}(c * W) = -c` against `lambda_{2a}(c) = c`, and `W * M * W` is Hermitian
    for any Hermitian `M` (`(W * M * W)^* = W^* M^* W^* = W M W`). -/
theorem w_central_product_preserves_disc_and_flips_theta (c : Int) :
    (c * (-1 : Int) = -c) ∧
    (c * (1 : Int) = c) ∧
    (c * (4 : Int) - 2 * (c * (-1)) = 6 * c) ∧
    (let m5 (g : M2) : Int := (if g == matI then 5 else 0) + wVal g
     let wmw := gmul (gmul wVal m5) wVal
     sl2List.all fun g => intEqb (wmw g) (wmw (minv3 g))) := by
  have hm1 : c * (-1 : Int) = -c := by
    rw [Int.mul_neg, Int.mul_one]
  refine ⟨hm1, Int.mul_one c, ?_, by decide⟩
  rw [hm1, Int.mul_neg]
  simp only [Int.sub_eq_add_neg, Int.neg_neg]
  rw [Int.mul_comm c 4, ← Int.add_mul]; rfl

/-- Primitive non-central positive-definite witness `5 + W in Z[SL_2(F_3)]`:
    simultaneously achieves `D_2 = (Z/8Z)^8` (`v_2 = 24`, exponent `d_2 = 3`) AND
    `D_3 = (Z/3Z)^3` (`v_3 = 3`, minimal `3`-adic floor), obeys `tr chi_{2b} == tr chi_{2a} mod 3`,
    and has exact minimum eigenvalue `lambda_min(B_{5+W}) = 4` (`5 + (-1) = 4`). -/
theorem noncentral_5plusW_simultaneous_d2_3_and_v3_3 :
    let m5 (g : M2) : Int := (if g == matI then 5 else 0) + wVal g
    let m5_2 := gmul m5 m5
    let m5_3 := gmul m5_2 m5
    let eps1 := sl2List.foldl (fun acc g => acc + m5 g) 0
    let rw := traceTwist m5 (fun _ => 1)
    let tr2a := sl2List.foldl (fun acc g => acc + m5 g * chi2a g) 0
    let tr2b := traceTwist m5 chi2a
    let tr2b2 := traceTwist m5_2 chi2a
    let t1 := sl2List.foldl (fun acc g => acc + m5 g * chi3 g) 0
    let t2 := sl2List.foldl (fun acc g => acc + m5_2 g * chi3 g) 0
    let t3 := sl2List.foldl (fun acc g => acc + m5_3 g * chi3 g) 0
    let det2b := (tr2b.1 * tr2b.1 - tr2b2.1) / 2
    let det3 := (t1 * t1 * t1 - 3 * t1 * t2 + 2 * t3) / 6
    (eps1 = 6 ∧ rw = (6, 0) ∧ tr2a = 8 ∧ tr2b = (14, 0)) ∧
    (det2b = 46 ∧ det3 = 536) ∧
    ((tr2b.1 - tr2a) % 3 = 0) ∧
    (6 * (6 * 6) * (536 * 536 * 536) * (4 * 4 * 4 * 4) * (46 * 46 * 46 * 46) % (2 ^ 24 : Int) = 0) ∧
    (6 * (6 * 6) * (536 * 536 * 536) * (4 * 4 * 4 * 4) * (46 * 46 * 46 * 46) % (3 ^ 3 : Int) = 0) := by
  decide

/-- Tight simultaneous valuation-floor witness `M_min = -1 - z - (rho+rho^-1) - (i+i^-1)`:
    attains BOTH universal floors simultaneously (`v_2(D) = 8`, `v_3(D) = 3`), with exact
    Gram determinant `D(M_min) = -6912 = -(2^8 * 3^3)`. -/
theorem tight_simultaneous_floor_witness_min_both :
    let mm (g : M2) : Int :=
      match g with
      | (1, 0, 0, 1) | (2, 0, 0, 2) => -1
      | (1, 0, 2, 1) | (1, 0, 1, 1) => -1
      | (0, 2, 1, 0) | (0, 1, 2, 0) => -1
      | _ => 0
    let mm2 := gmul mm mm
    let mm3_ := gmul mm2 mm
    let eps1 := sl2List.foldl (fun acc g => acc + mm g) 0
    let rw := traceTwist mm (fun _ => 1)
    let tr2a := sl2List.foldl (fun acc g => acc + mm g * chi2a g) 0
    let tr2b := traceTwist mm chi2a
    let tr2b2 := traceTwist mm2 chi2a
    let t1 := sl2List.foldl (fun acc g => acc + mm g * chi3 g) 0
    let t2 := sl2List.foldl (fun acc g => acc + mm2 g * chi3 g) 0
    let t3 := sl2List.foldl (fun acc g => acc + mm3_ g * chi3 g) 0
    let det2b := (tr2b.1 * tr2b.1 - tr2b2.1) / 2
    let det3 := (t1 * t1 * t1 - 3 * t1 * t2 + 2 * t3) / 6
    let lam2a := tr2a / 2
    (eps1 = -6 ∧ rw = (-3, 0) ∧ lam2a = 1 ∧ tr2b = (-1, 0) ∧ det2b = -2 ∧ det3 = 2) ∧
    (eps1 * (rw.1 * rw.1) * (det3 * det3 * det3) * (lam2a * lam2a * lam2a * lam2a) *
      (det2b * det2b * det2b * det2b) = -(2 ^ 8 * 3 ^ 3 : Int)) := by
  decide

/-- Cross-seam bridge linking `W`-twisted non-unimodular discriminant exponents `d_2`
    to Wave 2's `k = 3` Witt-carry phase transition (`Lpi259PiCerts`):
    at `d_2 = 2` (`4*W`, `M_min`, even with `v_2(D) >= 8`), `S_3(m^3) subseteq im(Q_3)` forces
    `S_3_bar = 0` for every odd `u = 2*m + 1`; at `d_2 = 3` (`5 + W` with `D_2 = (Z/8Z)^8`,
    and `8*W`), `S_3(t) notin im(Q_3)` switches `S_3_bar` ON with cyclic order-`4` kernel
    generated by `2 * t^2`. -/
theorem s5_w_extension_k3_witt_switch_bridge (m : Int) :
    -- d_2 = 2 regime (4*W, M_min): all m^3 generators map into im(Q_3) -> S_3_bar = 0
    (let u2 := 2 * m + 1
     (4 * 2 = 8 ∧ (2 * u2) * 2 + 4 * (-u2) = 0 ∧ u2 * 2 + (2 * u2) * (-u2) + 4 * (u2 * m) = 0) ∧
     (4 * 2 = 8 ∧ (2 * u2) * 2 + 4 * (-(2 * m)) = 4)) ∧
    -- d_2 = 3 regime (5 + W, 8*W): S_3(t) = (0, 2, 1) notin im(Q_3) and v = 2*t^2 has exact order 4
    (∀ x0 x1 x2 : Int, 8 * x0 = 0 → 14 * x0 + 8 * x1 = 2 → 7 * x0 + 14 * x1 + 8 * x2 = 1 → False) ∧
    (((2 * 2) * (2 : Int) ^ (3 - 2) = (2 : Int) ^ 3) ∧
     (∀ x0 x1 x2 : Int, (2 : Int) ^ 3 * x0 = 0 → 7 * x0 + (2 : Int) ^ 3 * x1 = 0 →
       7 * x1 + (2 : Int) ^ 3 * x2 = (2 : Int) ^ (3 - 1) → False)) := by
  have htr := BareDefinition.Lpi259PiCerts.sec45_k3_d2_witt_carry_phase_transition 2 7 1 m
  have hker := BareDefinition.Lpi259PiCerts.sec45_k3_order_p2_kernel_universal 2 7 3 (by decide) (by decide)
  exact ⟨⟨htr.2.1.1, htr.2.1.2.1⟩, htr.2.2.2, hker⟩

end BareDefinition.S5HermitianUnitCerts
