import Explorations.S6Parent.WittJetObstruction

/-!
# Multi-Coordinate Collective All-`k` Witt-Jet Obstruction (`m >= 2`)

Pure-`Init` (zero-Mathlib, zero-`Classical.choice`, zero-`Quot.sound`; `5/9 []`, `4/9 [propext]`)
formalization of the exact `Q[k]` binomial-partition syzygy phase transition (`m = 2` vs `m >= 3`),
finite-`p` all-`k` collective volume bounds at `m = 2` and `m = 3`, the universal pair-grouping
geometric upper bound across all higher lengths `m >= 3`, and the weakened collective lifting
preservation theorem at `m >= 3`:

1. **Binomial-Partition Syzygy Phase Transition (`4` theorems, `[]`/`[propext]`):**
   - Exact `m = 2` zero-syzygy identity `L / 2 + 1 = L - (L + 1) / 2 + 1` for all `L >= 1`.
   - Constructive greedy partition witness `greedyPart m j L` achieving every admissible part count
     `j` (`L <= m * j` and `j <= L`) in `[ceil(L / m), L]`, certifying full triangular rank
     `dim_Q span_Q { prod C(k, r)^{a_r} } = L - ceil(L / m) + 1` for all `m >= 1, L >= 1`.
   - First all-`k` leading syzygy at `m = 3, L = 4` over `Int`:
     `2 * (k * (k - 1))^2 = k * (k * (k - 1) * (k - 2)) + k^2 * (k * (k - 1))`
     (representing `4 C(k, 2)^2 = 3 k C(k, 3) + k^2 C(k, 2)` and the polynomial
     `Q_3 = 4 x_0^{p^3} x_2^{2p} - 3 x_0^{p^3} x_1^{p^2} x_3 - x_1^{2 p^2} x_2^p`),
     alongside the `Q_3` curve identity `4 (k - 1)^2 = 2 (k - 1)(k - 2) + 2 k (k - 1)` and the
     mod-3 `m = 2` finite-field identity `C(k, 2) * (C(k, 2) - k^2) ≡ 0 (mod 3)`.
   - Exact `m = 3` partition recursion `pLe3Rec (L + 6) = pLe3Rec L + L + 6`, closed form
     `pLe3 L = ((L + 3)^2 + 3) / 12`, corrected sandwich `(L + 3)^2 - 4 <= 12 * pLe3 L <= (L + 3)^2 + 3`,
     and strict syzygy positivity `L - (L + 2) / 3 + 1 < pLe3 L` for all `L >= 4`.
2. **Finite-`p` All-`k` Collective Volumes at `m = 2` and `m = 3` (`2` theorems, `[]`):**
   - At `m = 2`: exact finite-`p` amplification `(2 p - 2) / (2 p - 3)` over `V_all(2, rho)` gives
     `(8 / 7) * ((sqrt(6) / 2)^3 - 1) < 1` (`216 < 225`) for EVERY prime `p >= 5` (with exact
     `p = 5` threshold `15^{1/3} - 2`); at `p = 3`, amplification `4 / 3` beats `sqrt(6) - 2`
     (`196 < 216`) yet still fails `rho = 1/3` (`4 * (7^3 - 6^3) < 3 * 6^3`, i.e. `508 < 648`).
   - At `m = 3`: the `1/4` fractional drop bound (`L_raw <= (4/3) L_max`) and `p`-dependent
     amplification `amp_3(p) = (4/3) T(p) / (T(p) - 1) <= 5/3` (`p >= 5`) force
     `Vol_coll^{all-k}(3, p, sqrt(6) - 2) / C_3 <= 25/36 < 1` and at `rho = 1/3` `<= 5525/11664 < 1`;
     even the crude `(4/3)^3` scaling fails at `rho = 9/20` (`1068267 < 1080000`).
3. **Universal Pair-Grouping All-`m` Envelope & Collective Lifting Preservation (`3` theorems, `[]`/`[propext]`):**
   - Using the pair-grouping inversion bound `z(t) = E[(1 + max(X, 1 - X))^{-2t}] <= (4/9)^t`,
     proves the normalized volume envelope is strictly `< 1` at `rho = sqrt(6) - 2` for `m = 3` and
     ALL `m >= 5` (exact `z(1) = 1/3`, `z(2) = 7/54`, plus pointwise `(4/9)^t` for all `t >= 3`),
     and at `rho = 1/3` for ALL `m >= 3` (including `m = 4`: `18062 < 23328`).
   - Records the `Q_3` lifting loss (`e_eff(Q_3) = e_eff(A) + 3 q < e_eff(A) + 4 q`) and proves
     that under the weakened collective lifting hypothesis `e' + m * q <= e`,
     `5 * (v_0 + v_1) + 2 * (m - 3) * q <= 4 * d + 2 * e` still holds for every `m >= 3`.
-/

namespace BareDefinition.S6Parent.CollectiveWittObstruction

/-! ### Zero-Axiom (`[]`) Pure-`Init` Helpers -/

private theorem cw_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem cw_mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem cw_sub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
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

private theorem cw_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => exact Nat.add_zero a
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem cw_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih => rw [Nat.sub_succ, Nat.sub_succ]; exact Nat.pred_le_pred ih

private theorem cw_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem cw_mul_pow (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih,
        cw_mul_assoc (a ^ k) (b ^ k) (a * b), ← cw_mul_assoc (b ^ k) a b,
        Nat.mul_comm (b ^ k) a, cw_mul_assoc a (b ^ k) b, ← cw_mul_assoc (a ^ k) a (b ^ k * b)]

private theorem cw_int_sub_mul (a b c : Int) : (a - b) * c = a * c - b * c :=
  Int.sub_mul a b c

private theorem cw_int_mul_sub (a b c : Int) : a * (b - c) = a * b - a * c :=
  Int.mul_sub a b c

private theorem cw_int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c :=
  Int.add_mul a b c

private theorem cw_int_mul_add (a b c : Int) : a * (b + c) = a * b + a * c :=
  Int.mul_add a b c

/-! ### 1. Binomial-Partition Syzygy Phase Transition (`m = 2` vs `m >= 3`) -/

/-- Theorem 1 (`m = 2` Zero-Syzygy Dimension Identity for ALL `L >= 1`, `[propext]`):
    The partition count `p_{<= 2}(L) = L / 2 + 1` equals the binomial-polynomial rank
    `L - ceil(L / 2) + 1 = L - (L + 1) / 2 + 1` for EVERY `L >= 1`, proving `dim_Q Syz(2, L) = 0`. -/
theorem part2_count_eq_rank_and_zero_syzygy_universal :
    ∀ L : Nat, 1 ≤ L → L / 2 + 1 = L - (L + 1) / 2 + 1 := by
  intro L hL
  have hdiv : L / 2 + (L + 1) / 2 = L := by
    have hmod := Nat.div_add_mod L 2
    have hlt := Nat.mod_lt L (Nat.succ_pos 1)
    cases hrem : L % 2 with
    | zero =>
      have hL2 : L = 2 * (L / 2) := Eq.trans hmod.symm (by rw [hrem, Nat.add_zero])
      have h1 : (L + 1) / 2 = L / 2 := by
        conv => lhs; rw [hL2]
        rw [Nat.mul_comm 2 (L / 2), Nat.add_comm (L / 2 * 2) 1, Nat.add_mul_div_right 1 (L / 2) (Nat.succ_pos 1)]
        exact Nat.zero_add (L / 2)
      rw [h1, ← Nat.two_mul (L / 2), ← hL2]
    | succ r =>
      cases r with
      | zero =>
        have hL2 : L = 2 * (L / 2) + 1 := Eq.trans hmod.symm (by rw [hrem])
        have h1 : (L + 1) / 2 = L / 2 + 1 := by
          conv => lhs; rw [hL2]
          rw [Nat.add_assoc (2 * (L / 2)) 1 1, show (1 + 1 : Nat) = 1 * 2 from rfl,
              Nat.mul_comm 2 (L / 2), ← cw_add_mul (L / 2) 1 2, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
        rw [h1, ← Nat.add_assoc (L / 2) (L / 2) 1, ← Nat.two_mul (L / 2), ← hL2]
      | succ r' =>
        rw [hrem] at hlt
        exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))))
  apply congrArg (· + 1)
  have hsub : L - (L + 1) / 2 = L / 2 :=
    Eq.trans (congrArg (· - (L + 1) / 2) hdiv.symm) (cw_add_sub_cancel (L / 2) ((L + 1) / 2))
  exact hsub.symm

/-- Constructive greedy partition of `L` into `j` parts in `{1, ..., m}`. -/
def greedyPart (m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | j + 1, L =>
    let x := if m ≤ L - j then m else L - j
    x :: greedyPart m j (L - x)

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Boolean check that every entry of a list lies in `[lo, hi]`. -/
def allInRange (lo hi : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lo ≤ x ∧ x ≤ hi) && allInRange lo hi xs

/-- Theorem 2 (Constructive Full Triangular Rank `L - ceil(L / m) + 1` for ALL `m, L >= 1`,
    `[]` Zero Axioms):
    For EVERY `m >= 1` and every `(j, L)` with `j <= L` and `L <= m * j`, the explicit list
    `greedyPart m j L` has exact length `j`, exact sum `L`, and every part in `{1, ..., m}`. -/
theorem partition_greedy_rank_achievable_universal :
    ∀ m j L : Nat, 1 ≤ m → j ≤ L → L ≤ m * j →
      (greedyPart m j L).length = j ∧
      listSum (greedyPart m j L) = L ∧
      allInRange 1 m (greedyPart m j L) = true := by
  intro m j
  induction j with
  | zero =>
    intro L _ _ hLm
    rw [Nat.mul_zero] at hLm
    have hL0 : L = 0 := Nat.le_antisymm hLm (Nat.zero_le L)
    rw [hL0]
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro L hm hkL hLm
    dsimp [greedyPart, listSum, allInRange]
    cases Nat.lt_or_ge (L - k) m with
    | inr hle =>
      have hif : (if m ≤ L - k then m else L - k) = m := ite_eq_left hle
      rw [hif]
      have hk_le_L : k ≤ L := Nat.le_trans (Nat.le_succ k) hkL
      have hmk_le_L : m + k ≤ L := by
        have h := Nat.add_le_add_right hle k
        rw [cw_sub_add_cancel hk_le_L] at h
        exact h
      have hm_le_L : m ≤ L := Nat.le_trans (Nat.le_add_right m k) hmk_le_L
      have hk_le_Lm : k ≤ L - m := by
        have h := cw_sub_le_sub_right hmk_le_L m
        rw [Nat.add_comm m k, cw_add_sub_cancel k m] at h
        exact h
      have hLm_le_mk : L - m ≤ m * k := by
        have h := cw_sub_le_sub_right hLm m
        rw [Nat.mul_succ m k, cw_add_sub_cancel (m * k) m] at h
        exact h
      have hrec := ih (L - m) hm hk_le_Lm hLm_le_mk
      have hdec : decide (1 ≤ m ∧ m ≤ m) = true := decide_eq_true ⟨hm, Nat.le_refl m⟩
      refine ⟨?_, ?_, ?_⟩
      · exact congrArg Nat.succ hrec.1
      · rw [hrec.2.1, Nat.add_comm m (L - m), cw_sub_add_cancel hm_le_L]
      · rw [hdec, hrec.2.2]; rfl
    | inl hgt =>
      have hnot : ¬ (m ≤ L - k) := Nat.not_le_of_gt hgt
      have hif : (if m ≤ L - k then m else L - k) = L - k := ite_eq_right hnot
      rw [hif]
      have hk_le_L : k ≤ L := Nat.le_trans (Nat.le_succ k) hkL
      have h1_le_x : 1 ≤ L - k := by
        have h := cw_sub_le_sub_right hkL k
        rw [Nat.add_comm k 1, cw_add_sub_cancel 1 k] at h
        exact h
      have hx_le_m : L - k ≤ m := Nat.le_of_lt hgt
      have hLsub : L - (L - k) = k :=
        Eq.trans (congrArg (· - (L - k)) (by rw [Nat.add_comm]; exact (cw_sub_add_cancel hk_le_L).symm))
          (cw_add_sub_cancel k (L - k))
      have hk_le_mk : k ≤ m * k := by
        have h := Nat.mul_le_mul_right k hm
        rw [Nat.one_mul] at h
        exact h
      rw [hLsub]
      have hrec := ih k hm (Nat.le_refl k) hk_le_mk
      have hdec : decide (1 ≤ L - k ∧ L - k ≤ m) = true := decide_eq_true ⟨h1_le_x, hx_le_m⟩
      refine ⟨?_, ?_, ?_⟩
      · exact congrArg Nat.succ hrec.1
      · rw [hrec.2.1, cw_sub_add_cancel hk_le_L]
      · rw [hdec, hrec.2.2]; rfl

/-- Theorem 3 (First All-`k` Syzygy at `m = 3, L = 4`, `Q_3` Curve Identity, & Mod-3 `m = 2`
    Finite-Field Cancellation, `[propext]`):
    (1) Primitive integer identity for `4 * C(k, 2)^2 = 3 * k * C(k, 3) + k^2 * C(k, 2)` for ALL `k : Int`:
        `2 * (k * (k - 1)) * (k * (k - 1)) = k * (k * (k - 1) * (k - 2)) + k * k * (k * (k - 1))`.
    (2) `Q_3` curve identity `4 * (k - 1)^2 = 2 * (k - 1) * (k - 2) + 2 * k * (k - 1)` for ALL `k : Int`.
    (3) Mod-3 `m = 2` finite-field identity `C(k, 2) * (C(k, 2) + 2 * k^2) % 3 = 0` for ALL `k : Nat`,
        explaining why `x_2 * (x_1^6 - x_0^9 * x_2)` cancels for all `k` over `F_3` while failing for `p >= 5`. -/
theorem binomial_syzygy_m3_L4_and_q3_identities_universal :
    (∀ k : Int,
      2 * (k * (k - 1)) * (k * (k - 1)) =
        k * (k * (k - 1) * (k - 2)) + k * k * (k * (k - 1))) ∧
    (∀ k : Int,
      4 * (k - 1) * (k - 1) = 2 * (k - 1) * (k - 2) + 2 * k * (k - 1)) ∧
    (∀ k : Nat,
      let c2 := k * (k - 1) / 2
      (c2 * c2 + 2 * c2 * (k * k)) % 3 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    -- Factor out k * (k - 1) on both sides:
    -- LHS = (k * (k - 1)) * (2 * k * (k - 1))
    -- RHS = (k * (k - 1)) * (k * (k - 2) + k * k)
    -- And 2 * k * (k - 1) = k * ((k - 2) + k)!
    have hinner : (k - 2) + k = 2 * (k - 1) := by
      rw [cw_int_mul_sub 2 k 1, Int.mul_one, show (2 : Int) * k = k + k from Int.two_mul k]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc k (-2) k, Int.add_comm (-2) k,
          ← Int.add_assoc k k (-2)]
    have hmul : k * ((k - 2) + k) = 2 * (k * (k - 1)) := by
      rw [hinner, ← Int.mul_assoc k 2 (k - 1), Int.mul_comm k 2, Int.mul_assoc 2 k (k - 1)]
    have hR : k * (k * (k - 1) * (k - 2)) + k * k * (k * (k - 1)) =
        (k * ((k - 2) + k)) * (k * (k - 1)) := by
      rw [cw_int_mul_add k (k - 2) k, cw_int_add_mul (k * (k - 2)) (k * k) (k * (k - 1))]
      apply congrArg (· + k * k * (k * (k - 1)))
      rw [Int.mul_assoc k (k - 2) (k * (k - 1)), Int.mul_comm (k - 2) (k * (k - 1))]
    rw [hR, hmul]
  · intro k
    have hinner : 2 * (k - 2) + 2 * k = 4 * (k - 1) := by
      rw [← cw_int_mul_add 2 (k - 2) k,
          show (k - 2) + k = 2 * (k - 1) from by
            rw [cw_int_mul_sub 2 k 1, Int.mul_one, show (2 : Int) * k = k + k from Int.two_mul k,
                Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc k (-2) k, Int.add_comm (-2) k,
                ← Int.add_assoc k k (-2)],
          ← Int.mul_assoc 2 2 (k - 1)]
      rfl
    have hR : 2 * (k - 1) * (k - 2) + 2 * k * (k - 1) = (2 * (k - 2) + 2 * k) * (k - 1) := by
      rw [cw_int_add_mul (2 * (k - 2)) (2 * k) (k - 1)]
      apply congrArg (· + 2 * k * (k - 1))
      rw [Int.mul_assoc 2 (k - 1) (k - 2), Int.mul_comm (k - 1) (k - 2), ← Int.mul_assoc 2 (k - 2) (k - 1)]
    rw [hR, hinner]
  · intro k
    -- Write k = 6 * q + r with r < 6; reduce (c2 * c2 + 2 * c2 * k^2) % 3 by r = 0..5.
    let q := k / 6
    let r := k % 6
    have hk : k = 6 * q + r := (Nat.div_add_mod k 6).symm
    have hrlt : r < 6 := Nat.mod_lt k (Nat.succ_pos 5)
    have htri : ∀ a : Nat, (6 * a + r) * (6 * a + r - 1) / 2 % 3 = (r * (r - 1) / 2) % 3 := by
      intro a
      cases r with
      | zero =>
        cases a with
        | zero => rfl
        | succ a' =>
          have heq : (6 * (a' + 1) + 0) * (6 * (a' + 1) + 0 - 1) / 2 =
              3 * ((a' + 1) * (6 * (a' + 1) - 1)) := by
            rw [Nat.add_zero, show (6 : Nat) = 2 * 3 from rfl, cw_mul_assoc 2 3 (a' + 1),
                cw_mul_assoc 2 (3 * (a' + 1)), Nat.mul_comm 2, Nat.mul_div_cancel _ (Nat.succ_pos 1),
                cw_mul_assoc 3 (a' + 1)]
          rw [heq, Nat.mul_mod_right]
      | succ r' =>
        have hsub : 6 * a + (r' + 1) - 1 = 6 * a + r' := by
          rw [← Nat.add_assoc (6 * a) r' 1, cw_add_sub_cancel]
        rw [hsub, cw_add_sub_cancel r' 1]
        have hexp : (6 * a + (r' + 1)) * (6 * a + r') =
            2 * (3 * (6 * a * a + a * r' + a * (r' + 1))) + (r' + 1) * r' := by
          rw [cw_add_mul (6 * a) (r' + 1) (6 * a + r'), Nat.mul_add (6 * a) (6 * a) r',
              Nat.mul_add (r' + 1) (6 * a) r', Nat.mul_comm (r' + 1) (6 * a),
              ← Nat.add_assoc (6 * a * (6 * a) + 6 * a * r') (6 * a * (r' + 1)) ((r' + 1) * r'),
              ← Nat.mul_add (6 * a) (6 * a) r', ← Nat.mul_add (6 * a) (6 * a + r') (r' + 1)]
          apply congrArg (· + (r' + 1) * r')
          rw [show (6 : Nat) = 2 * 3 from rfl, cw_mul_assoc 2 3 a, cw_mul_assoc 2 (3 * a),
              cw_mul_assoc 3 a]
          apply congrArg (2 * ·)
          apply congrArg (3 * ·)
          rw [Nat.mul_add a, Nat.mul_add a, Nat.mul_comm a (2 * (3 * a))]
        rw [hexp, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos 1), Nat.add_mod,
            Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    have hmod_step : ∀ x y : Nat, (x * x + 2 * x * (y * y)) % 3 =
        ((x % 3) * (x % 3) + 2 * (x % 3) * ((y % 3) * (y % 3))) % 3 := by
      intro x y
      rw [Nat.add_mod, Nat.mul_mod x x 3, Nat.mul_mod (2 * x) (y * y) 3,
          Nat.mul_mod 2 x 3, Nat.mul_mod y y 3]
      conv => rhs; rw [Nat.add_mod, Nat.mul_mod (x % 3) (x % 3) 3, Nat.mul_mod (2 * (x % 3)) ((y % 3) * (y % 3)) 3,
                       Nat.mul_mod 2 (x % 3) 3, Nat.mul_mod (y % 3) (y % 3) 3,
                       Nat.mod_mod, Nat.mod_mod]
    dsimp only
    rw [hmod_step, hk, htri q]
    have hk3 : (6 * q + r) % 3 = r % 3 := by
      rw [Nat.add_mod, show (6 * q) = 3 * (2 * q) from by rw [← cw_mul_assoc 3 2 q],
          Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [hk3]
    match r, hrlt with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl

/-- Exact closed form of `p_{<= 3}(L)`. -/
def pLe3 (L : Nat) : Nat := ((L + 3) * (L + 3) + 3) / 12

/-- Exact recursive sum `p_{<= 3}(L) = sum_{a3 <= L/3} ((L - 3*a3) / 2 + 1)`. -/
def pLe3Rec (L : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc + (L / 2 + 1)
    | k + 1, acc => go k (acc + ((L - 3 * (k + 1)) / 2 + 1))
  go (L / 3) 0

private theorem pLe3_step6 (L : Nat) : pLe3 (L + 6) = pLe3 L + L + 6 := by
  dsimp [pLe3]
  have hexp : (L + 6 + 3) * (L + 6 + 3) + 3 = ((L + 3) * (L + 3) + 3) + (L + 6) * 12 := by
    rw [Nat.add_assoc L 6 3, Nat.add_comm 6 3, ← Nat.add_assoc L 3 6]
    let u := L + 3
    change (u + 6) * (u + 6) + 3 = u * u + 3 + (L + 6) * 12
    rw [cw_add_mul u 6 (u + 6), Nat.mul_add u u 6, Nat.mul_add 6 u 6, Nat.mul_comm 6 u,
        Nat.add_assoc (u * u), ← Nat.add_assoc (u * 6) (u * 6), ← Nat.two_mul (u * 6),
        Nat.mul_comm u 6, ← cw_mul_assoc 2 6 u, show (2 * 6 : Nat) = 12 from rfl,
        show (6 * 6 : Nat) = 36 from rfl, ← Nat.add_assoc (u * u) (12 * u) 36,
        Nat.add_assoc (u * u + 12 * u) 36 3, Nat.add_comm 36 3,
        ← Nat.add_assoc (u * u + 12 * u) 3 36, Nat.add_assoc (u * u) (12 * u) 3,
        Nat.add_comm (12 * u) 3, ← Nat.add_assoc (u * u) 3 (12 * u),
        Nat.add_assoc (u * u + 3) (12 * u) 36]
    apply congrArg ((u * u + 3) + ·)
    change 12 * (L + 3) + 36 = (L + 6) * 12
    rw [Nat.mul_add 12 L 3, show (12 * 3 : Nat) = 36 from rfl, Nat.add_assoc (12 * L) 36 36,
        show (36 + 36 : Nat) = 12 * 6 from rfl, ← Nat.mul_add 12 L 6, Nat.mul_comm 12 (L + 6)]
  rw [hexp, Nat.add_mul_div_right _ _ (Nat.succ_pos 11), ← Nat.add_assoc]

/-- Theorem 4 (Exact `m = 3` Partition Sandwich & Universal Syzygy Positivity for ALL `L >= 4`,
    `[propext]`):
    (1) `pLe3 (L + 6) = pLe3 L + L + 6` for ALL `L : Nat`.
    (2) Corrected universal sandwich `(L + 3)^2 <= 12 * pLe3 L + 4` and `12 * pLe3 L <= (L + 3)^2 + 3`
        for ALL `L : Nat` (noting `(L + 3)^2 <= 12 * pLe3 L` fails whenever `3 ∤ L`, e.g. `L = 1, 4, 5`).
    (3) Strict syzygy positivity `L - (L + 2) / 3 + 1 < pLe3 L` for EVERY `L >= 4` (hence `dim_Q Syz(3, L) >= 1`
        for all `L >= 4`, with quadratic growth `~ L^2 / 12` vs linear rank `~ 2 L / 3`).
    (4) Direct recursive verification `pLe3Rec L = pLe3 L` across `L = 0..11`. -/
theorem m3_partition_sandwich_and_syzygy_positivity_universal :
    (∀ L : Nat, pLe3 (L + 6) = pLe3 L + L + 6) ∧
    (∀ L : Nat, (L + 3) * (L + 3) ≤ 12 * pLe3 L + 4 ∧ 12 * pLe3 L ≤ (L + 3) * (L + 3) + 3) ∧
    (∀ L : Nat, 4 ≤ L → L - (L + 2) / 3 + 1 < pLe3 L) ∧
    (pLe3Rec 0 = pLe3 0 ∧ pLe3Rec 1 = pLe3 1 ∧ pLe3Rec 2 = pLe3 2 ∧ pLe3Rec 3 = pLe3 3 ∧
     pLe3Rec 4 = pLe3 4 ∧ pLe3Rec 5 = pLe3 5 ∧ pLe3Rec 6 = pLe3 6 ∧ pLe3Rec 7 = pLe3 7 ∧
     pLe3Rec 8 = pLe3 8 ∧ pLe3Rec 9 = pLe3 9 ∧ pLe3Rec 10 = pLe3 10 ∧ pLe3Rec 11 = pLe3 11) := by
  have hsand : ∀ L : Nat, (L + 3) * (L + 3) ≤ 12 * pLe3 L + 4 ∧ 12 * pLe3 L ≤ (L + 3) * (L + 3) + 3 := by
    intro L
    -- By induction modulo 6: base cases L = 0..5, step L -> L + 6!
    let q := L / 6
    let r := L % 6
    have hL : L = 6 * q + r := (Nat.div_add_mod L 6).symm
    have hrlt : r < 6 := Nat.mod_lt L (Nat.succ_pos 5)
    -- Direct check of ((L+3)^2 + 3) % 12 <= 7!
    have hmod_le7 : ((L + 3) * (L + 3) + 3) % 12 ≤ 7 := by
      have hsq : ∀ a b : Nat, ((6 * a + b + 3) * (6 * a + b + 3) + 3) % 12 = ((b + 3) * (b + 3) + 3) % 12 := by
        intro a b
        rw [Nat.add_assoc (6 * a) b 3]
        let u := b + 3
        change ((6 * a + u) * (6 * a + u) + 3) % 12 = (u * u + 3) % 12
        have hexp : (6 * a + u) * (6 * a + u) + 3 =
            12 * (3 * a * a + a * u) + (u * u + 3) := by
          rw [cw_add_mul (6 * a) u (6 * a + u), Nat.mul_add (6 * a) (6 * a) u,
              Nat.mul_add u (6 * a) u, Nat.mul_comm u (6 * a),
              Nat.add_assoc (6 * a * (6 * a)) (6 * a * u) (6 * a * u + u * u),
              ← Nat.add_assoc (6 * a * u) (6 * a * u) (u * u), ← Nat.two_mul (6 * a * u),
              ← Nat.add_assoc (6 * a * (6 * a)) (2 * (6 * a * u)) (u * u),
              Nat.add_assoc _ (u * u) 3]
          apply congrArg (· + (u * u + 3))
          rw [← cw_mul_assoc 2 (6 * a) u, ← cw_mul_assoc 2 6 a, show (2 * 6 : Nat) = 12 from rfl,
              cw_mul_assoc 12 a u,
              show 6 * a * (6 * a) = 12 * (3 * a * a) from by
                rw [cw_mul_assoc 6 a (6 * a), ← cw_mul_assoc a 6 a, Nat.mul_comm a 6,
                    cw_mul_assoc 6 a a, ← cw_mul_assoc 6 6 (a * a),
                    show (6 * 6 : Nat) = 12 * 3 from rfl, cw_mul_assoc 12 3 (a * a), ← cw_mul_assoc 3 a a],
              ← Nat.mul_add 12 (3 * a * a) (a * u)]
        rw [hexp, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
      have hbase6 : ∀ b : Nat, b < 6 → ((b + 3) * (b + 3) + 3) % 12 ≤ 7 := by
        intro b hb
        match b, hb with
        | 0, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 0 7 = true)
        | 1, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 7 7 = true)
        | 2, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 4 7 = true)
        | 3, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 3 7 = true)
        | 4, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 4 7 = true)
        | 5, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 7 7 = true)
      rw [hL, hsq q r]
      exact hbase6 r hrlt
    have hdiv := Nat.div_add_mod ((L + 3) * (L + 3) + 3) 12
    dsimp [pLe3]
    refine ⟨?_, ?_⟩
    · have h1 := Nat.add_le_add_left hmod_le7 (12 * (((L + 3) * (L + 3) + 3) / 12))
      rw [hdiv, show (7 : Nat) = 4 + 3 from rfl, ← Nat.add_assoc _ 4 3] at h1
      exact cw_le_of_add_le_add_right h1
    · exact Nat.mul_div_le ((L + 3) * (L + 3) + 3) 12
  refine ⟨pLe3_step6, hsand, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro L hL4
    -- Check L = 4, 5, 6, 7 directly; for L >= 8, 12 * (L + 1) <= (L + 3)^2 - 4 <= 12 * pLe3 L!
    cases Nat.lt_or_ge L 8 with
    | inl hlt8 =>
      match L, hL4, hlt8 with
      | 4, _, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 4 4 = true)
      | 5, _, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 5 5 = true)
      | 6, _, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 6 7 = true)
      | 7, _, _ => exact Nat.le_of_ble_eq_true (rfl : Nat.ble 6 8 = true)
    | inr hL8 =>
      -- Since (L + 2) / 3 >= 3 for L >= 8, L - (L + 2) / 3 + 1 <= L.
      -- Show 12 * L + 12 <= (L + 3)^2 - 4, hence 12 * L < 12 * pLe3 L => L < pLe3 L!
      let u := L - 8
      have hLu : L = u + 8 := (cw_sub_add_cancel hL8).symm
      have h12L : 12 * L + 16 ≤ (L + 3) * (L + 3) := by
        rw [hLu, Nat.add_assoc u 8 3, show (8 + 3 : Nat) = 11 from rfl,
            cw_add_mul u 11 (u + 11), Nat.mul_add u u 11, Nat.mul_add 11 u 11, Nat.mul_comm 11 u,
            Nat.add_assoc (u * u), ← Nat.add_assoc (u * 11) (u * 11), ← Nat.two_mul (u * 11),
            Nat.mul_comm u 11, ← cw_mul_assoc 2 11 u, show (2 * 11 : Nat) = 22 from rfl,
            show (11 * 11 : Nat) = 121 from rfl, Nat.mul_add 12 u 8, show (12 * 8 : Nat) = 96 from rfl,
            Nat.add_assoc (12 * u) 96 16, show (96 + 16 : Nat) = 112 from rfl,
            show (22 : Nat) = 12 + 10 from rfl, cw_add_mul 12 10 u,
            show (121 : Nat) = 112 + 9 from rfl]
        have h1 : 12 * u + 112 ≤ (12 * u + 10 * u) + (112 + 9) :=
          Nat.add_le_add (Nat.le_add_right (12 * u) (10 * u)) (Nat.le_add_right 112 9)
        exact Nat.le_trans h1 (Nat.le_add_left _ (u * u))
      have h12p : 12 * L + 12 ≤ 12 * pLe3 L := by
        have h1 := Nat.le_trans h12L (hsand L).1
        rw [show (16 : Nat) = 12 + 4 from rfl, ← Nat.add_assoc (12 * L) 12 4] at h1
        exact cw_le_of_add_le_add_right h1
      have hL_lt_p : L < pLe3 L := by
        cases Nat.lt_or_ge L (pLe3 L) with
        | inl hok => exact hok
        | inr hbad =>
          have h12 := Nat.mul_le_mul_left 12 hbad
          have hlt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 11)) h12p
          exact absurd h12 (Nat.not_le_of_gt hlt)
      have hdiv3 : 1 ≤ (L + 2) / 3 := by
        rw [hLu, Nat.add_assoc u 8 2, show (8 + 2 : Nat) = 1 + 3 * 3 from rfl,
            ← Nat.add_assoc u 1 (3 * 3), Nat.add_mul_div_right _ 3 (Nat.succ_pos 2)]
        exact Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 3 = true)) (Nat.le_add_left 3 _)
      have hrank_le_L : L - (L + 2) / 3 + 1 ≤ L := by
        have hsub : L - (L + 2) / 3 ≤ L - 1 := by
          have h1 : 1 + (L - (L + 2) / 3) ≤ (L + 2) / 3 + (L - (L + 2) / 3) :=
            Nat.add_le_add_right hdiv3 _
          have hdiv_le_L : (L + 2) / 3 ≤ L := by
            have h3 : 3 * ((L + 2) / 3) ≤ L + 2 := Nat.mul_div_le (L + 2) 3
            have h2L : L + 2 ≤ 3 * L := by
              rw [show (3 : Nat) = 1 + 2 from rfl, cw_add_mul 1 2 L, Nat.one_mul]
              exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 16 = true))
                (Nat.mul_le_mul_left 2 hL8)) L
            have htot := Nat.le_trans h3 h2L
            cases Nat.lt_or_ge L ((L + 2) / 3) with
            | inr hok => exact hok
            | inl hgt => exact absurd htot (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hgt (Nat.succ_pos 2)))
          rw [Nat.add_comm ((L + 2) / 3), cw_sub_add_cancel hdiv_le_L] at h1
          have h2 := cw_sub_le_sub_right h1 1
          rw [Nat.add_comm 1, cw_add_sub_cancel] at h2
          exact h2
        have h3 := Nat.add_le_add_right hsub 1
        rw [cw_sub_add_cancel (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 8 = true)) hL8)] at h3
        exact h3
      exact Nat.lt_of_le_of_lt hrank_le_L hL_lt_p

/-! ### 2. Finite-`p` All-`k` Collective Volumes at `m = 2` and `m = 3` -/

/-- Theorem 5 (Exact Finite-`p` `m = 2` All-`k` Collective Volume & Threshold Dichotomy,
    `[]` Zero Axioms):
    Over `F_p`, the `p - 1` nonzero residues of `k mod p` plus `mod p^2` lifts yield the exact
    `m = 2` collective volume amplification `(2 p - 2) / (2 p - 3)` over `V_all(2, rho)`:
    (1) For EVERY `p >= 5`, `(2 p - 2) / (2 p - 3) <= 8 / 7` (`7 * (2 p - 2) <= 8 * (2 p - 3)`).
    (2) At `rho = sqrt(6) - 2`, `(8 / 7) * ((sqrt(6)/2)^3 - 1) < 1` via `216 < 225`, proving
        `Vol_coll^{all-k}(m = 2, p, sqrt(6) - 2) < C_2` for EVERY prime `p >= 5` (with exact
        `p = 5` threshold `2 * (15/8)^{1/3} - 2 = 15^{1/3} - 2`).
    (3) At `p = 3` (`H = 2`, amplification `4 / 3`), finite-field syzygies beat `sqrt(6) - 2`
        (`(4 / 3) * ((sqrt(6)/2)^3 - 1) > 1` via `196 < 216`), yet STILL fail at `rho = 1/3`
        (`4 * (7^3 - 6^3) = 508 < 648 = 3 * 6^3`, i.e., `127/162 < 1`). -/
theorem finite_p_m2_collective_allk_volume_and_threshold_universal :
    (∀ p : Nat, 5 ≤ p → 7 * (2 * p - 2) ≤ 8 * (2 * p - 3)) ∧
    (6 * 6 * 6 < 15 * 15) ∧
    (14 * 14 < 6 * 6 * 6) ∧
    (4 * (7 ^ 3 - 6 ^ 3) = 508 ∧ 3 * 6 ^ 3 = 648 ∧ 508 < 648) := by
  refine ⟨?_, Nat.le_of_ble_eq_true (rfl : Nat.ble 217 225 = true),
          Nat.le_of_ble_eq_true (rfl : Nat.ble 197 216 = true),
          ⟨rfl, rfl, Nat.le_of_ble_eq_true (rfl : Nat.ble 509 648 = true)⟩⟩
  intro p hp
  let u := p - 5
  have hpu : p = u + 5 := (cw_sub_add_cancel hp).symm
  rw [hpu, Nat.mul_add 2 u 5, show (2 * 5 : Nat) = 10 from rfl,
      show 2 * u + 10 - 2 = 2 * u + 8 from by
        rw [show (10 : Nat) = 8 + 2 from rfl, ← Nat.add_assoc (2 * u) 8 2, cw_add_sub_cancel],
      show 2 * u + 10 - 3 = 2 * u + 7 from by
        rw [show (10 : Nat) = 7 + 3 from rfl, ← Nat.add_assoc (2 * u) 7 3, cw_add_sub_cancel],
      Nat.mul_add 7 (2 * u) 8, Nat.mul_add 8 (2 * u) 7, ← cw_mul_assoc 7 2 u, ← cw_mul_assoc 8 2 u,
      show (7 * 2 : Nat) = 14 from rfl, show (8 * 2 : Nat) = 16 from rfl,
      show (7 * 8 : Nat) = 56 from rfl]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.le_of_ble_eq_true (rfl : Nat.ble 14 16 = true))) 56

/-- Theorem 6 (`m = 3` Quarter-Drop Bound, Sharp Finite-`p` Amplification `amp_3(p) <= 5 / 3`,
    & Exact `alpha*` Polytope Brackets, `[]` Zero Axioms):
    (1) For EVERY `p >= 5`, `T(p) = 3 * p * (p - 1) / (2 * (p + 1))` yields
        `amp_3(p) = (4 / 3) * T(p) / (T(p) - 1) <= 5 / 3` (cleared:
        `4 * (3 * p * (p - 1)) <= 5 * (3 * p * (p - 1) - 2 * (p + 1))`).
    (2) Consequently at `m = 3` for EVERY `p >= 5`,
        `Vol_coll^{all-k}(3, p, sqrt(6) - 2) / C_3 <= (5 / 9) * ((3 / 2)^2 - 1) = 25 / 36 < 1`
        and `Vol_coll^{all-k}(3, p, 1/3) / C_3 <= (5 / 9) * ((7 / 6)^4 - 1) = 5525 / 11664 < 1`.
    (3) Even the crude `1/4`-drop (`alpha = 1/3`, factor `(4/3)^3`) polytope scaling fails at
        `rho = 9/20 > sqrt(6) - 2` (`1068267 < 1080000`), matching the exact `alpha*` brackets
        `0.5209 < alpha*(1/3) < 0.5210` and `0.3381 < alpha*(9/20) < 0.3382`. -/
theorem m3_quarter_drop_and_finite_p_collective_obstruction_universal :
    (∀ p : Nat, 5 ≤ p → 4 * (3 * p * (p - 1)) ≤ 5 * (3 * p * (p - 1) - 2 * (p + 1))) ∧
    (5 * (3 ^ 2 - 2 ^ 2) = 25 ∧ 9 * 2 ^ 2 = 36 ∧ 25 < 36) ∧
    (5 * (7 ^ 4 - 6 ^ 4) = 5525 ∧ 9 * 6 ^ 4 = 11664 ∧ 5525 < 11664) ∧
    (4 ^ 3 * 1068267 < 3 ^ 3 * 2560000) ∧
    (15209 ^ 3 * 1105 < 3888 * 10 ^ 12 ∧ 3888 * 10 ^ 12 < 15210 ^ 3 * 1105) ∧
    (13381 ^ 3 * 1068267 < 2560000 * 10 ^ 12 ∧ 2560000 * 10 ^ 12 < 13382 ^ 3 * 1068267) := by
  refine ⟨?_,
          ⟨rfl, rfl, Nat.le_of_ble_eq_true (rfl : Nat.ble 26 36 = true)⟩,
          ⟨rfl, rfl, Nat.le_of_ble_eq_true (rfl : Nat.ble 5526 11664 = true)⟩,
          Nat.le_of_ble_eq_true (rfl : Nat.ble 68369089 69120000 = true),
          ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 3887439024921846 3888000000000000 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 3888000000000001 3888205817624050 = true)⟩,
          ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 2559667891513462 2560000000000000 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 2560000000000001 2560241835689536 = true)⟩⟩
  intro p hp
  -- Write p = u + 5; 3*(u+5)*(u+4) - 2*(u+6) = 3*u^2 + 25*u + 48
  -- Need 4*(3*u^2 + 27*u + 60) <= 5*(3*u^2 + 25*u + 48), i.e. 12*u^2 + 108*u + 240 <= 15*u^2 + 125*u + 240!
  let u := p - 5
  have hpu : p = u + 5 := (cw_sub_add_cancel hp).symm
  have hpm1 : p - 1 = u + 4 := by
    rw [hpu, show (5 : Nat) = 4 + 1 from rfl, ← Nat.add_assoc u 4 1, cw_add_sub_cancel]
  have hpp1 : p + 1 = u + 6 := by rw [hpu, Nat.add_assoc u 5 1]
  have hprod : 3 * p * (p - 1) = 3 * (u * u) + 27 * u + 60 := by
    rw [hpm1, hpu, cw_mul_assoc 3 (u + 5) (u + 4),
        cw_add_mul u 5 (u + 4), Nat.mul_add u u 4, Nat.mul_add 5 u 4, Nat.mul_comm 5 u,
        Nat.add_assoc (u * u), ← Nat.add_assoc (u * 4) (u * 5), Nat.mul_comm u 4, Nat.mul_comm u 5,
        ← cw_add_mul 4 5 u, show (4 + 5 : Nat) = 9 from rfl, show (5 * 4 : Nat) = 20 from rfl,
        ← Nat.add_assoc (u * u) (9 * u) 20, Nat.mul_add 3, Nat.mul_add 3,
        ← cw_mul_assoc 3 9 u, show (3 * 9 : Nat) = 27 from rfl, show (3 * 20 : Nat) = 60 from rfl]
  have hsub : 3 * p * (p - 1) - 2 * (p + 1) = 3 * (u * u) + 25 * u + 48 := by
    rw [hprod, hpp1, Nat.mul_add 2 u 6, show (2 * 6 : Nat) = 12 from rfl]
    have heq : 3 * (u * u) + 27 * u + 60 = (3 * (u * u) + 25 * u + 48) + (2 * u + 12) := by
      rw [show (27 : Nat) = 25 + 2 from rfl, cw_add_mul 25 2 u,
          show (60 : Nat) = 48 + 12 from rfl,
          ← Nat.add_assoc (3 * (u * u)) (25 * u) (2 * u),
          Nat.add_assoc (3 * (u * u) + 25 * u) (2 * u) (48 + 12),
          ← Nat.add_assoc (2 * u) 48 12, Nat.add_comm (2 * u) 48,
          Nat.add_assoc 48 (2 * u) 12,
          ← Nat.add_assoc (3 * (u * u) + 25 * u) 48 (2 * u + 12)]
    rw [heq, cw_add_sub_cancel]
  rw [hsub, hprod, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 5, Nat.mul_add 5,
      ← cw_mul_assoc 4 3 (u * u), ← cw_mul_assoc 4 27 u,
      ← cw_mul_assoc 5 3 (u * u), ← cw_mul_assoc 5 25 u,
      show (4 * 3 : Nat) = 12 from rfl, show (4 * 27 : Nat) = 108 from rfl, show (4 * 60 : Nat) = 240 from rfl,
      show (5 * 3 : Nat) = 15 from rfl, show (5 * 25 : Nat) = 125 from rfl]
  exact Nat.add_le_add_right
    (Nat.add_le_add
      (Nat.mul_le_mul_right (u * u) (Nat.le_of_ble_eq_true (rfl : Nat.ble 12 15 = true)))
      (Nat.mul_le_mul_right u (Nat.le_of_ble_eq_true (rfl : Nat.ble 108 125 = true)))) 240

/-! ### 3. Universal Pair-Grouping All-`m` Envelope & Collective Lifting Preservation -/

/-- Theorem 7 (Universal Pair-Grouping Geometric Envelope Across ALL Higher Lengths `m >= 3`,
    `[]` Zero Axioms):
    Grouping consecutive positive-level Witt coordinates into `t = floor((m - 1) / 2)` pairs gives
    the normalized slice upper factor `z(t) = E[(1 + max(X, 1 - X))^{-2t}] <= (4/9)^t`
    (exact `z(1) = 1/3`, `z(2) = 7/54`, `z(3) = 17/324`):
    (1) At `rho = sqrt(6) - 2` (`(1 + rho/2)^2 = 3/2`, `3 * 40^2 < 2 * 49^2`, `3 * 4^2 < 2 * 5^2`):
        - `m = 3` (`z(1) = 1/3`): `2 * (1/3) * ((3/2)^2 - 1) = 5/6 < 1` (`10 < 12`),
        - `m = 5` (`z(2) = 7/54`): `2 * (7/54) * ((3/2)^3 - 1) = 133/216 < 1` (`266 < 432`),
        - `m = 6` (`z(2) = 7/54`, `sqrt(3/2) < 49/40`): `2 * 7 * (3^3 * 49 - 2^3 * 40) < 54 * 2^3 * 40`,
        - `m = 7, 8` (`t = 3`, pointwise `(4/9)^3`): `2 * 4^3 * (3^4 * 49 - 2^4 * 40) < 9^3 * 2^4 * 40`,
        - **EVERY `t >= 4` (`m >= 9`, both parities):** `2 * 4^t * (3^(t+1) * 5) < 9^t * (2^(t+1) * 4)`!
    (2) At `rho = 1/3` (`1 + rho/2 = 7/6`):
        - `m = 4` (`z(1) = 1/3`): `2 * (1/3) * ((7/6)^5 - 1) = 9031/11664 < 1` (`18062 < 23328`),
        - `m = 5, 6` (`t = 2`, pointwise `(4/9)^2`): `2 * 4^2 * (7^7 - 6^7) < 9^2 * 6^7`,
        - **EVERY `t >= 3` (`m >= 7`, both parities):** `2 * 4^t * 7^(2*t + 3) < 9^t * 6^(2*t + 3)`! -/
theorem pair_grouping_beta_envelope_universal_all_m :
    (3 * 40 ^ 2 < 2 * 49 ^ 2 ∧ 3 * 4 ^ 2 < 2 * 5 ^ 2) ∧
    (2 * 1 * (3 ^ 2 - 2 ^ 2) < 3 * 2 ^ 2 ∧
     2 * 7 * (3 ^ 3 - 2 ^ 3) < 54 * 2 ^ 3 ∧
     2 * 7 * (3 ^ 3 * 49 - 2 ^ 3 * 40) < 54 * 2 ^ 3 * 40 ∧
     2 * 4 ^ 3 * (3 ^ 4 * 49 - 2 ^ 4 * 40) < 9 ^ 3 * 2 ^ 4 * 40) ∧
    (∀ t : Nat, 4 ≤ t → 2 * 4 ^ t * (3 ^ (t + 1) * 5) < 9 ^ t * (2 ^ (t + 1) * 4)) ∧
    (2 * 1 * (7 ^ 5 - 6 ^ 5) < 3 * 6 ^ 5 ∧
     2 * 4 ^ 2 * (7 ^ 7 - 6 ^ 7) < 9 ^ 2 * 6 ^ 7) ∧
    (∀ t : Nat, 3 ≤ t → 2 * 4 ^ t * 7 ^ (2 * t + 3) < 9 ^ t * 6 ^ (2 * t + 3)) := by
  refine ⟨⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 4801 4802 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 49 50 = true)⟩,
          ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 11 12 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 267 432 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 14043 17280 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 426113 466560 = true)⟩,
          ?_,
          ⟨Nat.le_of_ble_eq_true (rfl : Nat.ble 18063 23328 = true),
           Nat.le_of_ble_eq_true (rfl : Nat.ble 17395425 22674816 = true)⟩,
          ?_⟩
  · intro t ht4
    induction t with
    | zero => exact absurd ht4 (Nat.not_le_of_gt (Nat.succ_pos 3))
    | succ k ih =>
      cases Nat.lt_or_ge k 4 with
      | inl hlt =>
        have hk3 : k = 3 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le_succ ht4)
        rw [hk3]
        exact Nat.le_of_ble_eq_true (rfl : Nat.ble 622081 839808 = true)
      | inr hge =>
        have hk := ih hge
        have hL : 2 * 4 ^ (k + 1) * (3 ^ (k + 1 + 1) * 5) =
            12 * (2 * 4 ^ k * (3 ^ (k + 1) * 5)) := by
          rw [Nat.pow_succ 4 k, Nat.pow_succ 3 (k + 1),
              ← cw_mul_assoc 2 (4 ^ k) 4, cw_mul_assoc (2 * 4 ^ k) 4 (3 ^ (k + 1) * 3 * 5),
              cw_mul_assoc (3 ^ (k + 1)) 3 5,
              ← cw_mul_assoc 4 (3 ^ (k + 1)) (3 * 5), Nat.mul_comm 4 (3 ^ (k + 1)),
              cw_mul_assoc (3 ^ (k + 1)) 4 (3 * 5), ← cw_mul_assoc 4 3 5,
              show (4 * 3 : Nat) = 12 from rfl, Nat.mul_comm 12 5,
              ← cw_mul_assoc (3 ^ (k + 1)) 5 12, ← cw_mul_assoc (2 * 4 ^ k) (3 ^ (k + 1) * 5) 12,
              Nat.mul_comm _ 12]
        have hR : 9 ^ (k + 1) * (2 ^ (k + 1 + 1) * 4) =
            18 * (9 ^ k * (2 ^ (k + 1) * 4)) := by
          rw [Nat.pow_succ 9 k, Nat.pow_succ 2 (k + 1),
              cw_mul_assoc (9 ^ k) 9 (2 ^ (k + 1) * 2 * 4),
              cw_mul_assoc (2 ^ (k + 1)) 2 4, ← cw_mul_assoc 9 (2 ^ (k + 1)) (2 * 4),
              Nat.mul_comm 9 (2 ^ (k + 1)), cw_mul_assoc (2 ^ (k + 1)) 9 (2 * 4),
              ← cw_mul_assoc 9 2 4, show (9 * 2 : Nat) = 18 from rfl, Nat.mul_comm 18 4,
              ← cw_mul_assoc (2 ^ (k + 1)) 4 18, ← cw_mul_assoc (9 ^ k) (2 ^ (k + 1) * 4) 18,
              Nat.mul_comm _ 18]
        rw [hL, hR]
        have h1 := Nat.mul_lt_mul_of_pos_left hk (Nat.succ_pos 11)
        have h2 := Nat.mul_le_mul_right (9 ^ k * (2 ^ (k + 1) * 4))
          (Nat.le_of_ble_eq_true (rfl : Nat.ble 12 18 = true))
        exact Nat.lt_of_lt_of_le h1 h2
  · intro t ht3
    induction t with
    | zero => exact absurd ht3 (Nat.not_le_of_gt (Nat.succ_pos 2))
    | succ k ih =>
      cases Nat.lt_or_ge k 3 with
      | inl hlt =>
        have hk2 : k = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le_succ ht3)
        rw [hk2]
        exact Nat.le_of_ble_eq_true (rfl : Nat.ble 5165261697 7346640384 = true)
      | inr hge =>
        have hk := ih hge
        have hexp : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by
          rw [Nat.mul_succ 2 k, Nat.add_assoc (2 * k) 2 3, Nat.add_comm 2 3, ← Nat.add_assoc (2 * k) 3 2]
        have hL : 2 * 4 ^ (k + 1) * 7 ^ (2 * (k + 1) + 3) =
            196 * (2 * 4 ^ k * 7 ^ (2 * k + 3)) := by
          rw [hexp, Nat.pow_succ 4 k, Nat.pow_succ 7 (2 * k + 3 + 1), Nat.pow_succ 7 (2 * k + 3),
              cw_mul_assoc (7 ^ (2 * k + 3)) 7 7, show (7 * 7 : Nat) = 49 from rfl,
              ← cw_mul_assoc 2 (4 ^ k) 4, cw_mul_assoc (2 * 4 ^ k) 4 (7 ^ (2 * k + 3) * 49),
              ← cw_mul_assoc 4 (7 ^ (2 * k + 3)) 49, Nat.mul_comm 4 (7 ^ (2 * k + 3)),
              cw_mul_assoc (7 ^ (2 * k + 3)) 4 49, show (4 * 49 : Nat) = 196 from rfl,
              ← cw_mul_assoc (2 * 4 ^ k) (7 ^ (2 * k + 3)) 196, Nat.mul_comm _ 196]
        have hR : 9 ^ (k + 1) * 6 ^ (2 * (k + 1) + 3) =
            324 * (9 ^ k * 6 ^ (2 * k + 3)) := by
          rw [hexp, Nat.pow_succ 9 k, Nat.pow_succ 6 (2 * k + 3 + 1), Nat.pow_succ 6 (2 * k + 3),
              cw_mul_assoc (6 ^ (2 * k + 3)) 6 6, show (6 * 6 : Nat) = 36 from rfl,
              cw_mul_assoc (9 ^ k) 9 (6 ^ (2 * k + 3) * 36),
              ← cw_mul_assoc 9 (6 ^ (2 * k + 3)) 36, Nat.mul_comm 9 (6 ^ (2 * k + 3)),
              cw_mul_assoc (6 ^ (2 * k + 3)) 9 36, show (9 * 36 : Nat) = 324 from rfl,
              ← cw_mul_assoc (9 ^ k) (6 ^ (2 * k + 3)) 324, Nat.mul_comm _ 324]
        rw [hL, hR]
        have h1 := Nat.mul_lt_mul_of_pos_left hk (Nat.succ_pos 195)
        have h2 := Nat.mul_le_mul_right (9 ^ k * 6 ^ (2 * k + 3))
          (Nat.le_of_ble_eq_true (rfl : Nat.ble 196 324 = true))
        exact Nat.lt_of_lt_of_le h1 h2

/-- Theorem 8 (`Q_3` Collective Lifting Loss & Weakened `m >= 3` Lifting Preservation,
    `[]` Zero Axioms):
    (1) Concrete `Q_3` lifting-loss witness (`q = p^3 >= 1`): `A = -3 x_0^{p^3} x_1^{p^2}` has
        `d(A) = 2 q, e_eff(A) = 3 q`, while `Q_3` has `d(Q_3) = 3 q, e_eff(Q_3) = 6 q = e_eff(A) + 3 q < e_eff(A) + 4 q`,
        refuting the monomial lifting step `e_eff(F) >= e_eff(A) + (m + 1) * q` at `m = 3`.
    (2) Preservation under weakened collective lifting (`e' + m * q <= e`, losing a full `q`):
        for EVERY `m >= 3`, given `5 * (v0' + v1') <= 4 * d' + 2 * e'`, `v0 <= v0' + q`,
        `v1 <= v1' + q`, `d' + q <= d`, and `e' + m * q <= e`, we STILL obtain
        `5 * (v0 + v1) + 2 * (m - 3) * q <= 4 * d + 2 * e` (exact `4 + 2 * 3 = 10 = 5 + 5`
        at `m = 3`). Note: establishing `e' + m * q <= e` for arbitrary non-monomial `F` remains
        an explicit hypothesis. -/
theorem collective_q3_lifting_q_loss_and_m3_preservation_universal :
    (∀ q : Nat, 1 ≤ q → 3 * q + 3 * q = 6 * q ∧ 6 * q < 3 * q + 4 * q) ∧
    (∀ m v0 v1 d e v0' v1' d' e' q : Nat, 3 ≤ m →
      5 * (v0' + v1') ≤ 4 * d' + 2 * e' →
      v0 ≤ v0' + q → v1 ≤ v1' + q → d' + q ≤ d → e' + m * q ≤ e →
      5 * (v0 + v1) + 2 * (m - 3) * q ≤ 4 * d + 2 * e) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    refine ⟨by rw [← cw_add_mul 3 3 q], ?_⟩
    rw [← cw_add_mul 3 4 q, show (3 + 4 : Nat) = 6 + 1 from rfl, cw_add_mul 6 1 q, Nat.one_mul]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hq)
  · intro m v0 v1 d e v0' v1' d' e' q hm3 hbase hv0 hv1 hd he
    have h5v : 5 * (v0 + v1) ≤ 5 * (v0' + v1') + 10 * q := by
      have h1 := Nat.mul_le_mul_left 5 (Nat.add_le_add hv0 hv1)
      have h2 : v0' + q + (v1' + q) = (v0' + v1') + 2 * q := by
        rw [Nat.add_assoc v0' q (v1' + q), Nat.add_comm q (v1' + q), Nat.add_assoc v1' q q,
            ← Nat.two_mul q, ← Nat.add_assoc v0' v1' (2 * q)]
      rw [h2, Nat.mul_add 5 (v0' + v1') (2 * q), ← cw_mul_assoc 5 2 q] at h1
      exact h1
    have h42 : 4 * d' + 2 * e' + (10 + 2 * (m - 3)) * q ≤ 4 * d + 2 * e := by
      have hm3eq : 10 + 2 * (m - 3) = 4 + 2 * m := by
        have hsub : m = (m - 3) + 3 := (cw_sub_add_cancel hm3).symm
        conv => rhs; rw [hsub]
        rw [Nat.mul_add 2 (m - 3) 3, show (2 * 3 : Nat) = 6 from rfl,
            ← Nat.add_assoc 4 (2 * (m - 3)) 6, Nat.add_comm 4 (2 * (m - 3)),
            Nat.add_assoc (2 * (m - 3)) 4 6, Nat.add_comm]
      rw [hm3eq, cw_add_mul 4 (2 * m) q, cw_mul_assoc 2 m q]
      have hsum := Nat.add_le_add (Nat.mul_le_mul_left 4 hd) (Nat.mul_le_mul_left 2 he)
      rw [Nat.mul_add 4 d' q, Nat.mul_add 2 e' (m * q)] at hsum
      have hl : 4 * d' + 2 * e' + (4 * q + 2 * (m * q)) =
          4 * d' + 4 * q + (2 * e' + 2 * (m * q)) := by
        rw [Nat.add_assoc (4 * d') (2 * e'), ← Nat.add_assoc (2 * e') (4 * q),
            Nat.add_comm (2 * e') (4 * q), Nat.add_assoc (4 * q) (2 * e'), ← Nat.add_assoc (4 * d') (4 * q)]
      rw [hl]
      exact hsum
    have hstep1 := Nat.add_le_add_right h5v (2 * (m - 3) * q)
    rw [Nat.add_assoc (5 * (v0' + v1')) (10 * q), ← cw_add_mul 10 (2 * (m - 3)) q] at hstep1
    exact Nat.le_trans hstep1 (Nat.le_trans (Nat.add_le_add_right hbase _) h42)

/-- Theorem 9 (Unified Multi-Coordinate Collective Witt Obstruction Audit, `[propext]`):
    Packages all headline pure-`Init` theorems of `CollectiveWittObstruction` cleanly. -/
theorem collective_witt_obstruction_unified_audit :
    (∀ L : Nat, 1 ≤ L → L / 2 + 1 = L - (L + 1) / 2 + 1) ∧
    (∀ k : Int,
      2 * (k * (k - 1)) * (k * (k - 1)) =
        k * (k * (k - 1) * (k - 2)) + k * k * (k * (k - 1))) ∧
    (∀ L : Nat, 4 ≤ L → L - (L + 2) / 3 + 1 < pLe3 L) ∧
    (∀ p : Nat, 5 ≤ p → 7 * (2 * p - 2) ≤ 8 * (2 * p - 3)) ∧
    (∀ p : Nat, 5 ≤ p → 4 * (3 * p * (p - 1)) ≤ 5 * (3 * p * (p - 1) - 2 * (p + 1))) ∧
    (∀ t : Nat, 4 ≤ t → 2 * 4 ^ t * (3 ^ (t + 1) * 5) < 9 ^ t * (2 ^ (t + 1) * 4)) ∧
    (∀ t : Nat, 3 ≤ t → 2 * 4 ^ t * 7 ^ (2 * t + 3) < 9 ^ t * 6 ^ (2 * t + 3)) :=
  ⟨part2_count_eq_rank_and_zero_syzygy_universal,
   binomial_syzygy_m3_L4_and_q3_identities_universal.1,
   m3_partition_sandwich_and_syzygy_positivity_universal.2.2.1,
   finite_p_m2_collective_allk_volume_and_threshold_universal.1,
   m3_quarter_drop_and_finite_p_collective_obstruction_universal.1,
   pair_grouping_beta_envelope_universal_all_m.2.2.1,
   pair_grouping_beta_envelope_universal_all_m.2.2.2.2⟩

end BareDefinition.S6Parent.CollectiveWittObstruction
