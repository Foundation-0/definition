import DepthSpectrum.Realization

/-!
# A bounded index with no rational supremum

The partial sums of `1/1! + 1/2! + 1/3! + ⋯` are bounded by `2` and have no least rational
upper bound. The integer form of Fourier's argument comes first and uses no axioms. By the
realization theorem these sums are the local indices of one integral matrix, so a uniform
height budget does not give a rational supremum.

If some depth step vanishes the supremum is attained and rational. That condition is
sufficient. It is not necessary: `telescoping_infinite_support_has_rat_lub` gives a profile
whose steps never vanish and whose indices have supremum `1`.
-/

namespace DepthSpectrum

open BareDefinition

/-! ### Axiom-free arithmetic helpers -/

private theorem mulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mulAssoc a b c, Nat.mul_add]

private theorem mulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mulAssoc, Nat.mul_comm a b, mulAssoc]

private theorem mulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [mulAssoc, Nat.mul_comm b c, ← mulAssoc]

private theorem subEqZero : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ_eq_sub]
    exact subEqZero (Nat.le_of_succ_le_succ h)

private theorem addSubSelf (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => by
    show a + b + 1 - (b + 1) = a
    rw [Nat.succ_sub_succ_eq_sub]
    exact addSubSelf a b

private theorem leInt : ∀ {a b : Nat}, a ≤ b → (a : Int) ≤ (b : Int)
  | 0, b, _ => Int.NonNeg.mk b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    show Int.NonNeg (Int.subNatNat (b + 1) (a + 1))
    unfold Int.subNatNat
    rw [subEqZero h]
    exact Int.NonNeg.mk _

private theorem ltInt {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  leInt (a := a + 1) h

private theorem negOfNat_le : ∀ (m s : Nat), Int.negOfNat m ≤ (s : Int)
  | 0, s => Int.NonNeg.mk s
  | m + 1, s => Int.NonNeg.mk (s + (m + 1))

private theorem negOfNat_lt : ∀ (m s : Nat), 0 < s → Int.negOfNat m < (s : Int)
  | 0, _, h => ltInt h
  | 1, s, _ => Int.NonNeg.mk s
  | m + 2, s, _ => Int.NonNeg.mk (s + (m + 1))

private theorem divGo_mul (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel) (c : Nat),
    x = c * y → Nat.div.go y hy fuel x h = c
  | 0, x, h, _, _ => absurd h (Nat.not_lt_zero x)
  | fuel + 1, x, h, 0, hx => by
    have hx0 : x = 0 := hx.trans (Nat.zero_mul y)
    show dite (y ≤ x) _ _ = 0
    exact dite_eq_right (fun hle => Nat.not_le_of_gt hy (hx0 ▸ hle))
  | fuel + 1, x, h, c + 1, hx => by
    have hx' : x = c * y + y := hx.trans (Nat.succ_mul c y)
    have hle : y ≤ x := hx' ▸ Nat.le_add_left y (c * y)
    show dite (y ≤ x) _ _ = c + 1
    rw [dite_eq_left hle]
    exact congrArg Nat.succ
      (divGo_mul y hy fuel (x - y) _ c (by rw [hx']; exact addSubSelf (c * y) y))

private theorem mulDivSelf (c : Nat) {y : Nat} (hy : 0 < y) : c * y / y = c := by
  show Nat.div (c * y) y = c
  unfold Nat.div
  rw [dite_eq_left hy]
  exact divGo_mul y hy _ _ _ c rfl

private theorem le_max_left' (a b : Nat) : a ≤ max a b := by
  rw [Nat.max_def]
  exact match Nat.decLe a b with
    | isTrue h => by rw [ite_eq_left h]; exact h
    | isFalse h => by rw [ite_eq_right h]; exact Nat.le_refl a

private theorem le_max_right' (a b : Nat) : b ≤ max a b := by
  rw [Nat.max_def]
  exact match Nat.decLe a b with
    | isTrue h => by rw [ite_eq_left h]; exact Nat.le_refl b
    | isFalse h => by rw [ite_eq_right h]; exact (Nat.le_total a b).resolve_left h

/-! ### Factorials -/

/-- The factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The integer `n! * ∑_{k=1}^n 1/k!`. -/
def factSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * factSum n + 1

/-- Factorials are positive. -/
theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- A positive `q ≤ n` divides `n!`. -/
theorem dvd_fact {q n : Nat} (hq : 0 < q) (h : q ≤ n) : q ∣ fact n := by
  induction n with
  | zero => exact absurd hq (Nat.not_lt_of_le h)
  | succ n ih =>
    cases Nat.lt_or_ge n q with
    | inl hlt =>
      have e : q = n + 1 := Nat.le_antisymm h hlt
      exact ⟨fact n, by rw [e]; rfl⟩
    | inr hle =>
      obtain ⟨c, hc⟩ := ih hle
      exact ⟨(n + 1) * c, by
        show (n + 1) * fact n = q * ((n + 1) * c)
        rw [hc, mulLeftComm]⟩

/-- `I_{n+k} + 1/(n (n+k)!) ≤ I_n + 1/(n n!)`, with denominators cleared. -/
theorem factSum_tail_strong (n : Nat) : ∀ k : Nat,
    (n * factSum (n + k) + 1) * fact n ≤ (n * factSum n + 1) * fact (n + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := factSum_tail_strong n k
    show (n * ((n + k + 1) * factSum (n + k) + 1) + 1) * fact n ≤
      (n * factSum n + 1) * ((n + k + 1) * fact (n + k))
    have h1 : n * ((n + k + 1) * factSum (n + k) + 1) + 1 ≤
        (n + k + 1) * (n * factSum (n + k) + 1) := by
      rw [Nat.mul_add, Nat.mul_add, mulLeftComm, Nat.mul_one, Nat.mul_one, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.le_add_right n k)) _
    refine Nat.le_trans (Nat.mul_le_mul_right (fact n) h1) ?_
    rw [mulAssoc, mulLeftComm (n * factSum n + 1)]
    exact Nat.mul_le_mul_left (n + k + 1) ih

/-- `I_{n+k} ≤ I_n + 1/(n n!)`, with denominators cleared. The hypothesis `2 ≤ n` is part of
the requested interface. The proof does not need it. -/
theorem factSum_tail_bound (n k : Nat) (_hn : 2 ≤ n) :
    n * factSum (n + k) * fact n ≤ (n * factSum n + 1) * fact (n + k) :=
  Nat.le_trans (Nat.mul_le_mul_right (fact n) (Nat.le_succ _)) (factSum_tail_strong n k)

/-- `I_m ≤ I_{m+k}`, with denominators cleared. -/
theorem factSum_mono (m : Nat) : ∀ k : Nat,
    factSum m * fact (m + k) ≤ factSum (m + k) * fact m
  | 0 => Nat.le_refl _
  | k + 1 => by
    show factSum m * ((m + k + 1) * fact (m + k)) ≤
      ((m + k + 1) * factSum (m + k) + 1) * fact m
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (fact m) (Nat.le_succ _))
    rw [mulLeftComm, mulAssoc]
    exact Nat.mul_le_mul_left (m + k + 1) (factSum_mono m k)

/-- The rational `(n * factSum n + 1) / (n * n!)` bounds every partial sum. -/
theorem factSum_upper (n m : Nat) (hn : 2 ≤ n) :
    factSum m * (n * fact n) ≤ (n * factSum n + 1) * fact m := by
  cases Nat.le_total n m with
  | inl h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    rw [← hk, ← mulAssoc, Nat.mul_comm (factSum (n + k)) n]
    exact factSum_tail_bound n k hn
  | inr h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    have hm := factSum_mono m k
    rw [hk] at hm
    rw [mulLeftComm]
    refine Nat.le_trans (Nat.mul_le_mul_left n hm) ?_
    rw [← mulAssoc]
    exact Nat.mul_le_mul_right (fact m) (Nat.le_succ _)

/-- **Fourier's argument over the integers.** Put `n = max q 2`. The integer `p * (n! / q)` is
either at most `factSum n`, and then `p / q` is below the next partial sum, or at least
`factSum n + 1`, and then the rational `(n * factSum n + 1) / (n * n!)` is below `p / q` and
bounds every partial sum. The proof uses no axioms at all. -/
theorem fourier_no_rat_lub_int (p : Int) (q : Nat) (hq : 0 < q) :
    (p * ((fact (max q 2) : Int) / (q : Int)) ≤ (factSum (max q 2) : Int) ∧
      p * (fact (max q 2 + 1) : Int) < (q : Int) * (factSum (max q 2 + 1) : Int)) ∨
    ((factSum (max q 2) : Int) + 1 ≤ p * ((fact (max q 2) : Int) / (q : Int)) ∧
      ((max q 2 * factSum (max q 2) + 1 : Nat) : Int) * (q : Int) <
        p * ((max q 2 * fact (max q 2) : Nat) : Int) ∧
      ∀ m : Nat, factSum m * (max q 2 * fact (max q 2)) ≤
        (max q 2 * factSum (max q 2) + 1) * fact m) := by
  have hqn := le_max_left' q 2
  have hn := le_max_right' q 2
  generalize max q 2 = n at hqn hn ⊢
  obtain ⟨d, hd⟩ := dvd_fact hq hqn
  have hd' : fact n = d * q := hd.trans (Nat.mul_comm q d)
  have hdiv : (fact n : Int) / (q : Int) = (d : Int) := by
    show Int.ofNat (fact n / q) = Int.ofNat d
    rw [hd', mulDivSelf d hq]
  rw [hdiv]
  cases p with
  | ofNat a =>
    cases Nat.lt_or_ge (factSum n) (a * d) with
    | inr hle =>
      refine Or.inl ⟨leInt (a := a * d) hle, ltInt (a := a * fact (n + 1)) (b := q * factSum (n + 1)) ?_⟩
      show a * ((n + 1) * fact n) < q * ((n + 1) * factSum n + 1)
      have e : a * ((n + 1) * fact n) = q * ((n + 1) * (a * d)) := by
        rw [hd, mulLeftComm a (n + 1), mulLeftComm a q, mulLeftComm (n + 1) q]
      rw [e]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.mul_le_mul_left (n + 1) hle)) hq
    | inl hlt =>
      refine Or.inr ⟨leInt (a := factSum n + 1) (b := a * d) hlt,
        ltInt (a := (n * factSum n + 1) * q) (b := a * (n * fact n)) ?_,
        fun m => factSum_upper n m hn⟩
      have e : a * (n * fact n) = q * (n * (a * d)) := by
        rw [hd, mulLeftComm a n, mulLeftComm a q, mulLeftComm n q]
      rw [e, Nat.mul_comm _ q]
      refine Nat.mul_lt_mul_of_pos_left ?_ hq
      refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left n hlt)
      show n * factSum n + 1 < n * factSum n + n
      exact Nat.add_lt_add_left hn _
  | negSucc a =>
    refine Or.inl ⟨negOfNat_le ((a + 1) * d) (factSum n),
      negOfNat_lt ((a + 1) * fact (n + 1)) (q * factSum (n + 1)) ?_⟩
    exact Nat.mul_pos hq (Nat.succ_pos _)

/-! ## Rational least upper bounds -/

/-- `B` is the least rational upper bound of `f`. -/
def IsRatLub (f : Nat → Rat) (B : Rat) : Prop :=
  (∀ n, f n ≤ B) ∧ ∀ U : Rat, (∀ n, f n ≤ U) → B ≤ U

/-- `f` has a least rational upper bound. -/
def HasRatLub (f : Nat → Rat) : Prop :=
  ∃ L : Rat, (∀ n, f n ≤ L) ∧ (∀ U : Rat, (∀ n, f n ≤ U) → L ≤ U)

/-- A sequence has no rational supremum if every rational is either passed by the sequence or
lies strictly above a rational upper bound of it. -/
theorem not_hasRatLub_of_gap {f : Nat → Rat}
    (h : ∀ r : Rat, (∃ n, r < f n) ∨ ∃ r' : Rat, r' < r ∧ ∀ n, f n ≤ r') : ¬ HasRatLub f := by
  rintro ⟨B, hB, hleast⟩
  cases h B with
  | inl h =>
    obtain ⟨n, hn⟩ := h
    exact Rat.not_le.mpr hn (hB n)
  | inr h =>
    obtain ⟨r', hlt, hr'⟩ := h
    exact Rat.not_le.mpr hlt (hleast r' hr')

/-! ## The inverse factorial profile -/

private theorem fact_pos_rat (n : Nat) : (0 : Rat) < (fact n : Rat) :=
  Rat.natCast_pos.mpr (fact_pos n)

private theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  apply Rat.not_lt.mp
  rw [Rat.div_lt_iff hc]
  exact Rat.not_lt.mpr h

private theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  apply Rat.not_lt.mp
  rw [Rat.lt_div_iff hc]
  exact Rat.not_lt.mpr h

private theorem mul_den (r : Rat) : r * (r.den : Rat) = (r.num : Rat) := by
  have h : (r.den : Rat) ≠ 0 := by
    have : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr r.den_pos
    grind
  have e : r = (r.num : Rat) / (r.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  generalize (r.den : Rat) = d at h e ⊢
  generalize (r.num : Rat) = c at e ⊢
  rw [e]
  grind

/-- The profile `Δ n = 1 / (n + 1)!`. -/
def invFactProfile : ConcaveProfile where
  Δ := fun n => 1 / (fact (n + 1) : Rat)
  nonneg := fun n => le_div_of_mul_le (fact_pos_rat _) (by grind)
  antitone := fun n => by
    apply div_le_of_le_mul (fact_pos_rat _)
    have h1 := fact_pos_rat (n + 1)
    have h2 : (fact (n + 1) : Rat) ≤ (fact (n + 2) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h3 : 1 / (fact (n + 1) : Rat) * (fact (n + 1) : Rat) = 1 := by grind
    have h4 : 0 ≤ 1 / (fact (n + 1) : Rat) := le_div_of_mul_le h1 (by grind)
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 h4
    grind
  le_one := div_le_of_le_mul (fact_pos_rat _) (by
    show (1 : Rat) ≤ 1 * ((1 : Nat) : Rat)
    exact_mod_cast Nat.le_refl 1)

/-- The partial sums are `factSum n / n!`. -/
theorem partialSum_invFact (n : Nat) :
    partialSum invFactProfile.Δ n = (factSum n : Rat) / (fact n : Rat) := by
  induction n with
  | zero => simp only [partialSum, factSum]; grind
  | succ n ih =>
    have h1 := fact_pos_rat n
    have h2 : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
    simp only [partialSum, ih]
    show _ + 1 / (((n + 1) * fact n : Nat) : Rat) =
      (((n + 1) * factSum n + 1 : Nat) : Rat) / (((n + 1) * fact n : Nat) : Rat)
    rw [Rat.natCast_mul, Rat.natCast_add ((n + 1) * factSum n), Rat.natCast_mul]
    generalize ((n + 1 : Nat) : Rat) = a at h2 ⊢
    generalize (fact n : Rat) = b at h1 ⊢
    have ha : a ≠ 0 := by grind
    have hb : b ≠ 0 := by grind
    have hc : ((1 : Nat) : Rat) = 1 := rfl
    grind

/-- The partial sums are at most `2`. -/
theorem partialSum_invFact_le_two (n : Nat) : partialSum invFactProfile.Δ n ≤ 2 := by
  rw [partialSum_invFact]
  apply div_le_of_le_mul (fact_pos_rat n)
  have h : factSum n ≤ 2 * fact n := by
    cases n with
    | zero => decide
    | succ n =>
      have h := factSum_tail_strong 1 n
      simp only [fact, factSum, Nat.add_comm 1 n] at h ⊢
      omega
  exact_mod_cast h

/-- Every rational is passed by the partial sums or lies strictly above a rational upper bound
of all of them. The witnesses come from `fourier_no_rat_lub_int`. -/
theorem partialSum_invFact_gap (r : Rat) :
    (∃ n, r < partialSum invFactProfile.Δ n) ∨
      ∃ r' : Rat, r' < r ∧ ∀ n, partialSum invFactProfile.Δ n ≤ r' := by
  have hden : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr r.den_pos
  have hr : r * (r.den : Rat) = (r.num : Rat) := mul_den r
  cases fourier_no_rat_lub_int r.num r.den r.den_pos with
  | inl h =>
    refine Or.inl ⟨max r.den 2 + 1, ?_⟩
    have h1 := Rat.intCast_lt_intCast.mpr h.2
    generalize max r.den 2 + 1 = n at h1 ⊢
    rw [partialSum_invFact, Rat.lt_div_iff (fact_pos_rat n)]
    simp only [Rat.intCast_mul, Rat.intCast_natCast] at h1
    apply Rat.lt_of_mul_lt_mul_left (c := (r.den : Rat)) _ (Rat.le_of_lt hden)
    grind
  | inr h =>
    obtain ⟨-, h1, h2⟩ := h
    have hn : 0 < max r.den 2 := by omega
    generalize max r.den 2 = n at h1 h2 hn
    have hpos : (0 : Rat) < ((n * fact n : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.mul_pos hn (fact_pos n))
    refine Or.inr ⟨((n * factSum n + 1 : Nat) : Rat) / ((n * fact n : Nat) : Rat), ?_, ?_⟩
    · have h3 := Rat.intCast_lt_intCast.mpr h1
      rw [Rat.div_lt_iff hpos]
      simp only [Rat.intCast_mul, Rat.intCast_natCast] at h3
      apply Rat.lt_of_mul_lt_mul_left (c := (r.den : Rat)) _ (Rat.le_of_lt hden)
      grind
    · intro m
      rw [partialSum_invFact]
      apply div_le_of_le_mul (fact_pos_rat m)
      have h3 : (factSum m : Rat) * ((n * fact n : Nat) : Rat) ≤
          ((n * factSum n + 1 : Nat) : Rat) * (fact m : Rat) := by
        exact_mod_cast h2 m
      have h4 := le_div_of_mul_le hpos h3
      have h5 : ((n * factSum n + 1 : Nat) : Rat) * (fact m : Rat) / ((n * fact n : Nat) : Rat) =
          ((n * factSum n + 1 : Nat) : Rat) / ((n * fact n : Nat) : Rat) * (fact m : Rat) := by
        rw [Rat.div_def, Rat.div_def]
        grind
      rwa [h5] at h4

/-! ## The obstruction in Core -/

/-- Constructive form of the obstruction for the local index of the realizing model. -/
theorem irrational_supremum_gap (r : Rat) :
    (∃ n, r < invFactProfile.integralStructure.truncatedIndex tGen line n) ∨
      ∃ r' : Rat, r' < r ∧
        ∀ n, invFactProfile.integralStructure.truncatedIndex tGen line n ≤ r' := by
  simp only [invFactProfile.realize_truncatedIndex_eq]
  exact partialSum_invFact_gap r

/-- **Irrational supremum obstruction.** For the inverse factorial model there are a height and
a presentation with budget `2` whose index bounds the loss at every depth, yet the local index
has no least rational upper bound. Neither does the weighted index. -/
theorem irrational_supremum_obstruction :
    ∃ (H : BareAdelicHeight) (Q : H.Presentation),
      (∀ n, totalTruncatedIndex invFactProfile.places tGen line n ≤ H.index Q) ∧
      H.η (H.source Q) + H.hadamardSize Q - H.η (H.kernel Q) = 2 ∧
      (∀ n, totalTruncatedIndex invFactProfile.places tGen line n ≤ 2) ∧
      ¬ HasRatLub (fun n => invFactProfile.integralStructure.truncatedIndex tGen line n) ∧
      ¬ HasRatLub (fun n => totalTruncatedIndex invFactProfile.places tGen line n) := by
  obtain ⟨H, Q, h1, h2, h3⟩ :=
    realize_with_height_bound invFactProfile 2 partialSum_invFact_le_two
  refine ⟨H, Q, h1, h2, fun n => h2 ▸ h3 n, not_hasRatLub_of_gap irrational_supremum_gap, ?_⟩
  simp only [invFactProfile.realize_totalTruncatedIndex_eq]
  exact not_hasRatLub_of_gap partialSum_invFact_gap

/-- A uniform height budget does not imply a rational supremum, over all bare models. -/
theorem height_bound_does_not_imply_rat_lub :
    ¬ ∀ (M : MatrixAction) (R : BareRankModule M) (places : List (WeightedPlace R))
      (ι κ : M.Arity) (t : M.Mat κ ι) (S : R.Obj ι) (H : BareAdelicHeight) (Q : H.Presentation),
      allIntegral places t → (∀ n, totalTruncatedIndex places t S n ≤ H.index Q) →
      HasRatLub (fun n => totalTruncatedIndex places t S n) := by
  intro h
  obtain ⟨H, Q, h1, -, -, -, h2⟩ := irrational_supremum_obstruction
  exact h2 (h _ _ invFactProfile.places () () tGen line H Q invFactProfile.places_allIntegral h1)

/-! ## Finite active depth -/

section Sharpness

variable {M : MatrixAction} {P : BarePlaceModule M} {R : BareRankModule M}
  (L : BareIntegralStructure M P R) {ι κ : M.Arity} (t : M.Mat κ ι) (S : R.Obj ι)

/-- If the step at depth `N` vanishes, the index at depth `N` is the supremum. -/
theorem isRatLub_of_depthStep_zero (ht : L.integral t) {N : Nat} (h0 : depthStep L t S N = 0) :
    IsRatLub (fun n => L.truncatedIndex t S n) (L.truncatedIndex t S N) := by
  refine ⟨fun n => ?_, fun U hU => hU N⟩
  cases Nat.le_total n N with
  | inl h => exact L.truncatedIndex_mono t S ht h
  | inr h =>
    show L.truncatedIndex t S n ≤ _
    rw [depthStep_zero_implies_saturated L t S ht h0 n h]
    exact Rat.le_refl

/-- **Finite active depth suffices** for a rational supremum, in every bare model. -/
theorem finite_support_has_rat_lub (ht : L.integral t) (h : ∃ N, depthStep L t S N = 0) :
    HasRatLub (fun n => L.truncatedIndex t S n) := by
  obtain ⟨N, h0⟩ := h
  exact ⟨_, isRatLub_of_depthStep_zero L t S ht h0⟩

/-- Without a rational supremum every depth step is strictly positive. -/
theorem depthStep_pos_of_not_hasRatLub (ht : L.integral t)
    (h : ¬ HasRatLub (fun n => L.truncatedIndex t S n)) (n : Nat) : 0 < depthStep L t S n := by
  apply Rat.not_le.mp
  intro hle
  exact h (finite_support_has_rat_lub L t S ht
    ⟨n, Rat.le_antisymm hle (depthStep_bounds L t S ht n).1⟩)

end Sharpness

/-! ## Finite active depth is not necessary -/

/-- The profile `Δ n = 1/(n + 1) - 1/(n + 2)`. -/
def telescopingProfile : ConcaveProfile where
  Δ := fun n => 1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2)
  nonneg := fun n => by
    have h : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    have e : 1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2) =
        1 / (((n : Rat) + 1) * ((n : Rat) + 2)) := by grind
    rw [e]
    exact le_div_of_mul_le (Rat.mul_pos (by grind) (by grind)) (by grind)
  antitone := fun n => by
    have h : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    rw [Rat.natCast_add]
    have hc : ((1 : Nat) : Rat) = 1 := rfl
    have e : (1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2)) -
        (1 / ((n : Rat) + (1 : Nat) + 1) - 1 / ((n : Rat) + (1 : Nat) + 2)) =
        2 / (((n : Rat) + 1) * ((n : Rat) + 2) * ((n : Rat) + 3)) := by grind
    have h2 : (0 : Rat) ≤ 2 / (((n : Rat) + 1) * ((n : Rat) + 2) * ((n : Rat) + 3)) :=
      le_div_of_mul_le (Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (by grind)) (by grind)
    grind
  le_one := by
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]
    grind

theorem partialSum_telescoping (n : Nat) :
    partialSum telescopingProfile.Δ n = 1 - 1 / ((n : Rat) + 1) := by
  induction n with
  | zero =>
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    simp only [partialSum, h0]
    grind
  | succ n ih =>
    have hn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    have hc : ((1 : Nat) : Rat) = 1 := rfl
    simp only [partialSum]
    rw [ih, Rat.natCast_add, hc]
    show _ + (1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2)) = _
    have e : (n : Rat) + 1 + 1 = (n : Rat) + 2 := by grind
    rw [e]
    grind

/-- **Finite active depth is not necessary.** Here no depth step vanishes, yet the local index
has rational supremum `1`. -/
theorem telescoping_infinite_support_has_rat_lub :
    (∀ n, 0 < depthStep telescopingProfile.integralStructure tGen line n) ∧
      IsRatLub (fun n => telescopingProfile.integralStructure.truncatedIndex tGen line n) 1 := by
  constructor
  · intro n
    have h : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    rw [telescopingProfile.realize_depthStep_eq]
    show 0 < 1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2)
    have e : 1 / ((n : Rat) + 1) - 1 / ((n : Rat) + 2) =
        1 / (((n : Rat) + 1) * ((n : Rat) + 2)) := by grind
    rw [e, Rat.lt_div_iff (Rat.mul_pos (by grind) (by grind))]
    grind
  · simp only [telescopingProfile.realize_truncatedIndex_eq, partialSum_telescoping]
    constructor
    · intro n
      have h : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
      have h2 : (0 : Rat) ≤ 1 / ((n : Rat) + 1) := le_div_of_mul_le (by grind) (by grind)
      grind
    · intro U hU
      apply Rat.not_lt.mp
      intro hlt
      let e := 1 - U
      have he : 0 < e := by grind
      have hd : (0 : Rat) < (e.den : Rat) := Rat.natCast_pos.mpr e.den_pos
      have hnum : e * (e.den : Rat) = (e.num : Rat) := mul_den e
      have hn1 : (1 : Rat) ≤ (e.num : Rat) := by
        have h1 : (0 : Rat) < (e.num : Rat) := hnum ▸ Rat.mul_pos he hd
        have h2 : 0 < e.num := Rat.intCast_pos.mp h1
        exact_mod_cast h2
      have hu : e ≤ 1 / ((e.den : Rat) + 1) := by have := hU e.den; grind
      have hlt2 : 1 / ((e.den : Rat) + 1) < e := by
        rw [Rat.div_lt_iff (by grind)]
        grind
      exact Rat.not_le.mpr hlt2 hu

end DepthSpectrum
