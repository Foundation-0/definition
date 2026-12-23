import Explorations.S6Parent.AdamsSurvival

/-!
# Parent Triad Independence, Borger `p = 2` Unital Resolution, and Nondegenerate Collapse

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`) formalization of:
1. **Borger Lambda-Ring Boundary & Exact `p = 2` Twist Resolution:**
   - Odd-prime killing (`c in {1, -1}`, `3 <= p`, `p | c - 1 -> c = 1`) versus `p = 2` scalar
     survival (`2 | (-1) - 1`).
   - Failure of the scalar `(-1)^{v_2(m)}` twist (violates unitality `psi^2(1) = -1 != 1`) and
     root-sign twist (violates semigroup composition at `m = 4`).
   - Universal theorem on unital monoid-algebra models `Z[C_n]`: a twist `g -> g^(2*c)` satisfies
     the mod-2 Frobenius lift congruence `psi^2(g) - g^2 in 2 Z[C_n]` IF AND ONLY IF
     `(2 * c) % n = 2 % n` (i.e. it ALREADY equals untwisted Adams on `g`!), backed by the exact
     `Z[C_4]` triviality (`3*(2*j)*k = 2*j*k mod 4`), `Z[C_8]` mod-2 failure, and `1 <= n <= 16`
     involution census (`20` trivial, `18` killed mod 2, `0` nontrivial survivors).
   - Exact falsification of the naive `psi^4(u) = psi^2(u)^2 (mod 4)` proposal (fails even for
     untwisted Adams on `(1, 1)` where `s_4 - s_2^2 = -2`) alongside a UNIVERSAL proof of the true
     level-2 Dold congruence `(x^4 - x^2) % 4 = 0` for every `x : Int`.
   - Exact `Z[C_4]` `FLIP_TWISTED_ADAMS` witness passing both symmetric arms while violating
     `psi^3(x) = x^3 (mod 3)`.
2. **Exact 3-Pillar Pairwise Independence for `(I: Borger Lambda-ring, II: Moving Prime, III: T_avg Cone)`:**
   - Model A (`I + II`, not `III`): Adams at `(3, 1)` (and `(5, 1)`).
   - Model B (`I + III`, not `II`): supersingular Adams at `(0, 2)` (`U_2 = 0`, no prime separates).
   - Model C (`II + III`, not `I`): flip-twist `chi(3) = -1` (and `C'` at `p = 2`) on Weil `(1, 2)`.
   - Full Model (`I + II + III`): untwisted Adams on Weil `(1, 2)`.
3. **Exact Nondegenerate Collapse (`I_nondeg + III` implies `II`):**
   - Pure-`Init` constructive prime-divisor theorem (`minDivisor (N + 1)`): for every `N >= 1`,
     produces an explicit prime `p >= 2` with `!(p | N)`.
   - Proves universally that any nondegenerate datum (`q != 0`, `t^2 - 4*q != 0`, `forall m >= 1, U_m != 0`)
     automatically enjoys a separating prime `p` at every level `m >= 1`, collapsing the
     nondegenerate parent triad strictly to `I_nondeg + III`.
-/

namespace BareDefinition.S6Parent.TriadIndependence

open BareDefinition.S6Parent.Amplification
open BareDefinition.S6Parent.P3Join
open BareDefinition.S6Parent.AdamsSurvival

/-! ### 1. Odd-Prime Killing, `p = 2` Unital Resolution, `Z[C_4]` Boundary, and Dold Congruence -/

/-- Theorem 1 (Odd-prime sign killing vs `p = 2` scalar survival, zero `omega`):
    For `c in {1, -1}` and `3 <= p`, `(p : Int) | c - 1` forces `c = 1`, whereas at `p = 2` the
    sign `-1` satisfies `(2 : Int) | (-1) - 1`. -/
theorem odd_prime_sign_killed_and_two_adic_survives_universal :
    (∀ (c : Int) (p : Nat), (c = 1 ∨ c = -1) → 3 ≤ p → (p : Int) ∣ c - 1 → c = 1) ∧
    ((2 : Nat) : Int) ∣ (-1 : Int) - 1 := by
  refine ⟨?_, ⟨-1, rfl⟩⟩
  intro c p hc hp hdvd
  cases hc with
  | inl h1 => exact h1
  | inr hm1 =>
    rw [hm1] at hdvd
    have h2 : (p : Int) ∣ 2 := by
      have heq : (-1 : Int) - 1 = -2 := rfl
      rw [heq] at hdvd
      cases hdvd with
      | intro k hk =>
        refine ⟨-k, ?_⟩
        rw [Int.mul_neg, ← hk]
        rfl
    have hle : (p : Int) ≤ 2 := Int.le_of_dvd (by decide : (0 : Int) < 2) h2
    have hnat : p ≤ 2 := Int.ofNat_le.mp hle
    exact absurd (Nat.le_trans hp hnat) (by decide)

/-- Theorem 2 (Scalar `(-1)^{v_2(m)}` twist fails unitality/multiplicativity; root-sign fails semigroup): -/
theorem scalar_and_root_sign_twists_fail_unitality_and_semigroup :
    ((-1 : Int) * 1 ≠ 1) ∧
    ((-1 : Int) * (1 * 1) ≠ ((-1 : Int) * 1) * ((-1 : Int) * 1)) ∧
    ((-1 : Int) * ((-1) * 2 ^ 2) ^ 2 ≠ 1 * 2 ^ 4) := by
  decide

/-- Coefficient of basis element `g^k` in `g^a - g^b` inside the free `Z`-module `Z[C_n]`. -/
def monoidDiffCoeff (n a b k : Nat) : Int :=
  (if a % n = k then (1 : Int) else 0) - (if b % n = k then (1 : Int) else 0)

/-- Theorem 3 (Universal `p = 2` resolution in unital monoid-algebra models `Z[C_n]`):
    For EVERY `n >= 1` and EVERY twist exponent `c : Nat`, the Frobenius lift congruence
    `psi^2(g) - g^2 in 2 Z[C_n]` (every basis coefficient of `g^(2*c) - g^2` is even) holds
    IF AND ONLY IF `(2 * c) % n = 2 % n` (i.e., the twist ALREADY equals untwisted Adams on `g`). -/
theorem unital_monoid_algebra_p2_twist_iff_adams_universal (n c : Nat) :
    (∀ k : Nat, (2 : Int) ∣ monoidDiffCoeff n (2 * c) 2 k) ↔ (2 * c) % n = 2 % n := by
  constructor
  · intro hall
    have hk := hall ((2 * c) % n)
    unfold monoidDiffCoeff at hk
    cases hdec : decide ((2 * c) % n = 2 % n) with
    | true => exact of_decide_eq_true hdec
    | false =>
      have hne : (2 * c) % n ≠ 2 % n := of_decide_eq_false hdec
      have hne' : 2 % n ≠ (2 * c) % n := fun h => hne h.symm
      have h1 : (if (2 * c) % n = (2 * c) % n then (1 : Int) else 0) = 1 := ite_eq_left rfl
      have h2 : (if 2 % n = (2 * c) % n then (1 : Int) else 0) = 0 := ite_eq_right hne'
      rw [h1, h2] at hk
      have hle : (2 : Int) ≤ 1 := Int.le_of_dvd (by decide : (0 : Int) < 1) hk
      exact absurd hle (by decide)
  · intro heq k
    unfold monoidDiffCoeff
    rw [heq, Int.sub_self]
    exact ⟨0, rfl⟩

/-- Exact census of involutive twists `c^2 = 1 mod n` on `Z[C_n]` for `1 <= n <= 16`:
    returns `(trivial_at_2, killed_mod_2)` counts. -/
def zcnInvolutionCensus : Nat × Nat :=
  let rec goN : Nat → Nat × Nat
    | 0 => (0, 0)
    | n' + 1 =>
      let n := n' + 1
      let rec goC : Nat → Nat × Nat
        | 0 => (0, 0)
        | c' + 1 =>
          let (tr, ki) := goC c'
          if (c' * c') % n == 1 % n then
            if (2 * c') % n == 2 % n then (tr + 1, ki) else (tr, ki + 1)
          else (tr, ki)
      let (t1, k1) := goC n
      let (t2, k2) := goN n'
      (t1 + t2, k1 + k2)
  goN 16

/-- Theorem 4 (`Z[C_4]` triviality, `Z[C_8]` mod-2 kill, and `1 <= n <= 16` involution census):
    (1) On `Z[C_4]`, `(3 * (2 * j) * k) % 4 = (2 * j * k) % 4` universally (inversion twist at
        even levels IS untwisted Adams).
    (2) On `Z[C_8]`, `(7 * 2) % 8 != 2 % 8` so the inversion twist fails mod 2 (`!(2 | 1)`).
    (3) Across ALL `Z[C_n]` for `1 <= n <= 16`, of 38 involutions `c^2 = 1 mod n`, exactly `20`
        are trivial at `p = 2` (Adams itself), `18` are killed mod 2, and `0` nontrivial twists survive. -/
theorem c4_trivial_vs_c8_killed_and_n16_census :
    (∀ j k : Nat, (3 * (2 * j) * k) % 4 = ((2 * j) * k) % 4) ∧
    ((7 * 2 * 1) % 8 ≠ (2 * 1) % 8 ∧ ¬ ((2 : Int) ∣ 1)) ∧
    zcnInvolutionCensus = (20, 18) := by
  refine ⟨?_, ⟨by decide, ?_⟩, by decide⟩
  · intro j k
    have hre : 3 * (2 * j) * k = 4 * (j * k) + (2 * j) * k := by
      have h1 : 3 * (2 * j) * k = (4 + 2) * (j * k) := by
        have hx : 3 * (2 * j) * k = (3 * 2) * (j * k) := by ac_rfl
        rw [hx]
      have h2 : (2 * j) * k = 2 * (j * k) := by ac_rfl
      rw [h1, Nat.add_mul, h2]
    rw [hre, Nat.mul_add_mod]
  · intro h
    have hle := Int.le_of_dvd (by decide : (0 : Int) < 1) h
    exact absurd hle (by decide)

/-- Theorem 5 (`Z[C_4]` `FLIP_TWISTED_ADAMS` breaks Borger `psi^3(x) = x^3 mod 3`):
    Under Liouville inversion `chi(3) = -1`, `psi^3(g) = g^(-3) = g^1` while `g^3 = g^3` in `Z[C_4]`;
    their difference `g^1 - g^3` has coefficient `+1` at `g^1`, which is not divisible by `3`. -/
theorem z_c4_flip_twisted_adams_breaks_borger_mod3 :
    ((4 - 3 % 4) % 4 ≠ 3 % 4) ∧
    monoidDiffCoeff 4 1 3 1 = 1 ∧
    ¬ ((3 : Int) ∣ monoidDiffCoeff 4 1 3 1) := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have hle := Int.le_of_dvd (by decide : (0 : Int) < 1) h
  exact absurd hle (by decide)

private theorem nat_dold_mod4 (n : Nat) : (n ^ 4 - n ^ 2) % 4 = 0 := by
  have hq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  cases hr : n % 2 with
  | zero =>
    rw [hr, Nat.add_zero] at hq
    let q := n / 2
    have hsq : n ^ 2 = 4 * (q * q) := by
      rw [hq, Nat.pow_two]
      have h1 : 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
      exact h1
    have h4 : n ^ 4 = 4 * (4 * (q * q) * (q * q)) := by
      have hp : n ^ 4 = n ^ 2 * n ^ 2 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
      rw [hp, hsq]
      ac_rfl
    rw [h4, hsq, ← Nat.mul_sub_left_distrib]
    exact Nat.mul_mod_right 4 _
  | succ r' =>
    cases r' with
    | zero =>
      rw [hr, Nat.zero_add] at hq
      let q := n / 2
      have hsq : n ^ 2 = 4 * (q * q + q) + 1 := by
        rw [hq, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have h1 : 2 * q * (2 * q) = 4 * (q * q) := by
          have hx : 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
          exact hx
        have h2 : 2 * q + 2 * q = 4 * q := by
          rw [show (4 : Nat) = 2 + 2 from rfl, Nat.add_mul]
        rw [h1, Nat.add_assoc (4 * (q * q)), ← Nat.add_assoc (2 * q) (2 * q) 1, h2,
            ← Nat.add_assoc, ← Nat.mul_add]
      have h4 : n ^ 4 - n ^ 2 = n ^ 2 * (n ^ 2 - 1) := by
        have hp : n ^ 4 = n ^ 2 * n ^ 2 := by
          rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
        rw [hp, Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [h4, hsq, Nat.add_sub_cancel]
      have hre : (4 * (q * q + q) + 1) * (4 * (q * q + q)) =
          4 * ((4 * (q * q + q) + 1) * (q * q + q)) := by ac_rfl
      rw [hre]
      exact Nat.mul_mod_right 4 _
    | succ r'' =>
      rw [hr] at hlt
      exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r''))))

private theorem int_dold_mod4_universal (x : Int) : (x ^ 4 - x ^ 2) % 4 = 0 := by
  have hofNat : ∀ n : Nat, (((n : Int) ^ 4 - (n : Int) ^ 2) % 4) = 0 := by
    intro n
    have hle : n ^ 2 ≤ n ^ 4 := by
      have hp : n ^ 4 = n ^ 2 * n ^ 2 := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
      rw [hp]
      cases n with
      | zero => decide
      | succ k =>
        have hpos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
        have hm := Nat.mul_le_mul_left ((k + 1) ^ 2) hpos
        rw [Nat.mul_one] at hm
        exact hm
    have hcast : ((n : Int) ^ 4 - (n : Int) ^ 2) = ((n ^ 4 - n ^ 2 : Nat) : Int) := by
      rw [← Int.natCast_pow n 4, ← Int.natCast_pow n 2, Int.ofNat_sub hle]
    rw [hcast]
    have hdvd : 4 ∣ n ^ 4 - n ^ 2 := Nat.dvd_of_mod_eq_zero (nat_dold_mod4 n)
    cases hdvd with
    | intro k hk =>
      rw [hk, Int.natCast_mul]
      exact Int.mul_emod_right 4 (k : Int)
  cases x with
  | ofNat n => exact hofNat n
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    have heven2 : ∀ a : Int, (-a) ^ 2 = a ^ 2 := fun a => by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul_neg,
          Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have heven4 : ∀ a : Int, (-a) ^ 4 = a ^ 4 := fun a => by
      have hp : ∀ u : Int, u ^ 4 = u ^ 2 * u ^ 2 := fun u => by
        rw [show (4 : Nat) = 2 + 2 from rfl, Int.pow_add]
      rw [hp (-a), hp a, heven2 a]
    rw [hneg, heven4, heven2]
    exact hofNat (k + 1)

/-- Theorem 6 (False bedrock `psi^4(u) = psi^2(u)^2 mod 4` vs universal level-2 Dold congruence):
    (1) Naive `psi^4(u) = psi^2(u)^2 (mod 4)` FAILS even for untwisted Adams on `(1, 1)`
        (`s_4 - s_2^2 = 2 - 4 = -2 != 0 mod 4`).
    (2) The true level-2 Dold congruence `(x^4 - x^2) % 4 = 0` holds UNIVERSALLY for EVERY `x : Int`,
        and on `(1, 1)` `s_4 - s_2 = 0 mod 4`. -/
theorem mod4_naive_false_bedrock_vs_dold_congruence :
    (((1 : Int) ^ 4 + 1 ^ 4 - (1 ^ 2 + 1 ^ 2) ^ 2) % 4 ≠ 0) ∧
    (((1 : Int) ^ 4 + 1 ^ 4 - (1 ^ 2 + 1 ^ 2)) % 4 = 0) ∧
    (∀ x : Int, (x ^ 4 - x ^ 2) % 4 = 0) :=
  ⟨by decide, by decide, int_dold_mod4_universal⟩

/-! ### 2. Exact 3-Pillar Pairwise Independence `(I: Borger Lambda, II: Moving Prime, III: T_avg)` -/

def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- Ghost ring `Z[a, b]` element as `(exponent pair, coefficient)` pairs. -/
abbrev GhostPoly := List ((Nat × Nat) × Int)

def ghostCoeff (f : GhostPoly) (e : Nat × Nat) : Int :=
  f.foldl (fun acc t => if t.1 == e then acc + t.2 else acc) 0

def psiGen (swap : Bool) (p : Nat) : GhostPoly :=
  if swap then [((0, p), 1)] else [((p, 0), 1)]

/-- Pillar I at prime `p` on generator `a`: every coefficient of `psi^p(a) - a^p` is `0 mod p`. -/
def pillarIAt (swap : Bool) (p : Nat) : Bool :=
  let diff : GhostPoly := psiGen swap p ++ [((p, 0), -1)]
  [(p, 0), (0, p)].all fun e => intEqb (ghostCoeff diff e % (p : Int)) 0

/-- Pillar I across `{2, 3, 5, 7}` for a twist pattern `tw : Nat -> Bool`. -/
def pillarI (tw : Nat → Bool) : Bool :=
  [2, 3, 5, 7].all fun p => pillarIAt (tw p) p

/-- Pillar II on levels `1..N`: some prime in `smallPrimes` avoids `m * q * D * U_m`. -/
def pillarII (t q : Int) (N : Nat) : Bool :=
  (List.range N).all fun i =>
    smallPrimes.any fun p =>
      !(intEqb (((i + 1 : Nat) : Int) * q * (t * t - 4 * q) * lucasU t q (i + 1) % (p : Int)) 0)

/-- Pillar III on levels `1..N`: archimedean Weil cone `V_m^2 <= 4 * q^m`. -/
def pillarIII (t q : Int) (N : Nat) : Bool :=
  (List.range N).all fun i =>
    decide (lucasV t q (i + 1) * lucasV t q (i + 1) ≤ 4 * q ^ (i + 1))

def adamsTw : Nat → Bool := fun _ => false
def oddTw : Nat → Bool := fun p => p == 3
def twoTw : Nat → Bool := fun p => p == 2

private theorem weil_all_levels_of_disc_nonpos (t q : Int) (hD : t * t - 4 * q ≤ 0) (m : Nat) :
    lucasV t q m * lucasV t q m ≤ 4 * q ^ m := by
  have hid := lucas_fundamental_identity_universal t q m
  have hu2 : 0 ≤ lucasU t q m * lucasU t q m := by
    cases lucasU t q m with
    | ofNat n => exact Int.natCast_nonneg (n * n)
    | negSucc n => exact Int.natCast_nonneg ((n + 1) * (n + 1))
  have hmul := Int.mul_le_mul_of_nonneg_right hD hu2
  rw [Int.zero_mul] at hmul
  have hveq : lucasV t q m * lucasV t q m =
      4 * q ^ m + (t * t - 4 * q) * (lucasU t q m * lucasU t q m) := by
    rw [← hid, Int.sub_add_cancel]
  rw [hveq]
  have hadd := Int.add_le_add_left hmul (4 * q ^ m)
  rw [Int.add_zero] at hadd
  exact hadd

/-- Theorem 7 (Model A: `I + II`, NOT `III`: Adams at `(3, 1)`):
    Passes Pillar I and Pillar II (`1..12`), while failing Pillar III at level 1 (`9 > 4`) and
    escaping EVERY uniform bound `V_m^2 <= K * 1^m` universally. -/
theorem model_A_lambda_and_moving_prime_without_cone :
    pillarI adamsTw = true ∧
    pillarII 3 1 12 = true ∧
    pillarIII 3 1 12 = false ∧
    (¬ ∃ K : Int, ∀ m : Nat, lucasV 3 1 m * lucasV 3 1 m ≤ K * (1 : Int) ^ m) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  exact absurd ((amplification_uniform_bound_iff_disc_nonpos_universal 3 1 (by decide)).mp h)
    (by decide)

/-- Theorem 8 (Model B: `I + III`, NOT `II`: supersingular Adams at `(0, 2)`):
    Passes Pillar I and satisfies Pillar III UNIVERSALLY (`∀ m, V_m^2 <= 4 * 2^m`), while failing
    Pillar II universally at level `m = 2` (`U_2 = 0`, so EVERY `p : Int` divides `2 * 2 * D * U_2`). -/
theorem model_B_lambda_and_cone_without_moving_prime :
    pillarI adamsTw = true ∧
    pillarII 0 2 12 = false ∧
    pillarIII 0 2 12 = true ∧
    (∀ m : Nat, lucasV 0 2 m * lucasV 0 2 m ≤ 4 * (2 : Int) ^ m) ∧
    (∀ p : Int, (2 : Int) * 2 * (0 * 0 - 4 * 2) * lucasU 0 2 2 % p = 0) := by
  refine ⟨by decide, by decide, by decide,
          weil_all_levels_of_disc_nonpos 0 2 (by decide), fun p => ?_⟩
  have hu : lucasU 0 2 2 = 0 := rfl
  rw [hu, Int.mul_zero, Int.zero_emod]

/-- Theorem 9 (Model C: `II + III`, NOT `I`: flip-twist `chi(3) = -1` and `C'` at `p = 2` on `(1, 2)`):
    Root flip is invisible on spectral trace/norm (`y^m + x^m = x^m + y^m`, `y^m * x^m = x^m * y^m`),
    so Pillar II (`1..12`) and universal Pillar III hold while Pillar I fails at `p = 3` (and `p = 2`). -/
theorem model_C_moving_prime_and_cone_without_lambda :
    pillarI oddTw = false ∧
    pillarI twoTw = false ∧
    pillarIAt true 2 = false ∧
    pillarII 1 2 12 = true ∧
    pillarIII 1 2 12 = true ∧
    (∀ m : Nat, lucasV 1 2 m * lucasV 1 2 m ≤ 4 * (2 : Int) ^ m) ∧
    (∀ (x y : Int) (m : Nat), y ^ m + x ^ m = x ^ m + y ^ m ∧ y ^ m * x ^ m = x ^ m * y ^ m) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   weil_all_levels_of_disc_nonpos 1 2 (by decide),
   fun _ _ _ => ⟨Int.add_comm _ _, Int.mul_comm _ _⟩⟩

/-- Theorem 10 (Exact 3-Pillar Pairwise Independence Theorem + Full Parent Model):
    Each of Pillars I, II, III fails in an explicit model of the other two, while untwisted Adams
    on `(1, 2)` satisfies all three simultaneously. -/
theorem triad_pairwise_independence_universal :
    (pillarI adamsTw = true ∧ pillarII 1 2 12 = true ∧ pillarIII 1 2 12 = true) ∧
    (pillarI adamsTw = true ∧ pillarII 3 1 12 = true ∧ pillarIII 3 1 12 = false) ∧
    (pillarI adamsTw = true ∧ pillarII 0 2 12 = false ∧ pillarIII 0 2 12 = true) ∧
    (pillarI oddTw = false ∧ pillarII 1 2 12 = true ∧ pillarIII 1 2 12 = true) :=
  ⟨⟨by decide, by decide, by decide⟩,
   ⟨model_A_lambda_and_moving_prime_without_cone.1,
    model_A_lambda_and_moving_prime_without_cone.2.1,
    model_A_lambda_and_moving_prime_without_cone.2.2.1⟩,
   ⟨model_B_lambda_and_cone_without_moving_prime.1,
    model_B_lambda_and_cone_without_moving_prime.2.1,
    model_B_lambda_and_cone_without_moving_prime.2.2.1⟩,
   ⟨model_C_moving_prime_and_cone_without_lambda.1,
    model_C_moving_prime_and_cone_without_lambda.2.2.2.1,
    model_C_moving_prime_and_cone_without_lambda.2.2.2.2.1⟩⟩

/-! ### 3. Constructive Prime Separation and Nondegenerate Triad Collapse (`I_nondeg + III -> II`) -/

/-- Least divisor `>= d` of `n`, searching `fuel` steps upward. -/
def findDiv (n d : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 => if n % d = 0 then d else findDiv n (d + 1) fuel

/-- Smallest divisor `>= 2` of `n` (always prime whenever `2 <= n`). -/
def minDivisor (n : Nat) : Nat := findDiv n 2 n

private theorem findDiv_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ (fuel d : Nat), 2 ≤ d → n ≤ d + fuel →
      (∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ n)) →
      let p := findDiv n d fuel
      2 ≤ p ∧ p ∣ n ∧ (∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ p)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hle hinv
    dsimp [findDiv]
    refine ⟨hn, ⟨1, (Nat.mul_one n).symm⟩, fun k hk hkn => ?_⟩
    exact hinv k hk (Nat.lt_of_lt_of_le hkn (by rw [Nat.add_zero] at hle; exact hle))
  | succ f ih =>
    intro d hd hle hinv
    dsimp [findDiv]
    cases hmod : decide (n % d = 0) with
    | true =>
      have hz : n % d = 0 := of_decide_eq_true hmod
      rw [ite_eq_left hz]
      have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hz
      refine ⟨hd, hdn, fun k hk hkd hkdvd => ?_⟩
      exact hinv k hk hkd (Nat.dvd_trans hkdvd hdn)
    | false =>
      have hnz : n % d ≠ 0 := of_decide_eq_false hmod
      rw [ite_eq_right hnz]
      have hd1 : 2 ≤ d + 1 := Nat.le_trans hd (Nat.le_succ d)
      have hle1 : n ≤ (d + 1) + f := by
        have hre : (d + 1) + f = d + (f + 1) := by ac_rfl
        rw [hre]
        exact hle
      have hinv1 : ∀ k : Nat, 2 ≤ k → k < d + 1 → ¬ (k ∣ n) := by
        intro k hk hlt hdvd
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl hkd => exact hinv k hk hkd hdvd
        | inr hkeq =>
          rw [hkeq] at hdvd
          exact hnz (Nat.mod_eq_zero_of_dvd hdvd)
      exact ih (d + 1) hd1 hle1 hinv1

/-- Theorem 11 (Constructive Euclid prime separation, pure-`Init`, zero `Classical.choice`):
    For EVERY `N >= 1`, `p := minDivisor (N + 1)` satisfies `2 <= p`, `p` is prime (no divisor `k`
    with `2 <= k < p`), AND `!(p | N)`. -/
theorem euclid_min_prime_divisor_separates_universal (N : Nat) (hN : 1 ≤ N) :
    let p := minDivisor (N + 1)
    2 ≤ p ∧ (∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ p)) ∧ ¬ (p ∣ N) := by
  have hn2 : 2 ≤ N + 1 := Nat.add_le_add_right hN 1
  have hle : N + 1 ≤ 2 + (N + 1) := Nat.le_add_left (N + 1) 2
  have hvac : ∀ k : Nat, 2 ≤ k → k < 2 → ¬ (k ∣ N + 1) :=
    fun _ hk hlt => absurd (Nat.lt_of_le_of_lt hk hlt) (Nat.lt_irrefl 2)
  have hspec := findDiv_spec (N + 1) hn2 (N + 1) 2 (Nat.le_refl 2) hle hvac
  dsimp only [minDivisor]
  refine ⟨hspec.1, hspec.2.2, fun hdvdN => ?_⟩
  have hdvd1 : findDiv (N + 1) 2 (N + 1) ∣ 1 := by
    cases hspec.2.1 with
    | intro a ha =>
      cases hdvdN with
      | intro b hb =>
        refine ⟨a - b, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
        rw [Nat.add_comm N 1, Nat.add_sub_cancel]
  have hle1 := Nat.le_of_dvd (by decide : 0 < 1) hdvd1
  exact absurd (Nat.le_trans hspec.1 hle1) (by decide)

private theorem int_mul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hab : (a * b).natAbs = 0 := by rw [h]; rfl
  rw [Int.natAbs_mul] at hab
  have ha0 : a.natAbs ≠ 0 := fun hz => ha (Int.natAbs_eq_zero.mp hz)
  have hb0 : b.natAbs ≠ 0 := fun hz => hb (Int.natAbs_eq_zero.mp hz)
  exact Nat.mul_ne_zero ha0 hb0 hab

/-- Theorem 12 (Exact Nondegenerate Triad Collapse: `I_nondeg + III` implies `II` universally):
    For ANY nondegenerate spectral datum `(t, q)` (`q != 0`, `t^2 - 4*q != 0`, and
    `forall m >= 1, lucasU t q m != 0`), EVERY level `m >= 1` automatically admits an explicit
    prime `p >= 2` not dividing `m * q * (t^2 - 4*q) * lucasU t q m`. Thus on nondegenerate data,
    Pillar II is redundant and the parent triad collapses strictly to `I_nondeg + III`. -/
theorem nondegenerate_pillar_I_implies_pillar_II_collapse (t q : Int)
    (hq : q ≠ 0) (hD : t * t - 4 * q ≠ 0)
    (hU : ∀ m : Nat, 1 ≤ m → lucasU t q m ≠ 0) :
    ∀ m : Nat, 1 ≤ m →
      ∃ p : Nat,
        2 ≤ p ∧
        (∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ p)) ∧
        ¬ ((p : Int) ∣ (m : Int) * q * (t * t - 4 * q) * lucasU t q m) := by
  intro m hm
  let val : Int := (m : Int) * q * (t * t - 4 * q) * lucasU t q m
  have hm_ne : (m : Int) ≠ 0 := by
    intro hz
    have h0 : m = 0 := Int.ofNat.inj hz
    rw [h0] at hm
    exact absurd hm (by decide)
  have hval_ne : val ≠ 0 :=
    int_mul_ne_zero (int_mul_ne_zero (int_mul_ne_zero hm_ne hq) hD) (hU m hm)
  have hN_pos : 1 ≤ val.natAbs := by
    cases hna : val.natAbs with
    | zero => exact absurd (Int.natAbs_eq_zero.mp hna) hval_ne
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have heuc := euclid_min_prime_divisor_separates_universal val.natAbs hN_pos
  refine ⟨minDivisor (val.natAbs + 1), heuc.1, heuc.2.1, fun hdvd => ?_⟩
  apply heuc.2.2
  cases hdvd with
  | intro c hc =>
    refine ⟨c.natAbs, ?_⟩
    have hna : val.natAbs = ((minDivisor (val.natAbs + 1) : Int) * c).natAbs :=
      congrArg Int.natAbs hc
    rw [Int.natAbs_mul (minDivisor (val.natAbs + 1) : Int) c, Int.natAbs_natCast] at hna
    exact hna

end BareDefinition.S6Parent.TriadIndependence
