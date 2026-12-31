import WittPoleSpectrum.Witt3Power

/-!
# The one-centre pole dimension (Theorem B)

Fix an odd prime `p`, `Q = p²`, budgets `A_k = (1-k)D` (`k > 0`) and `A_k = D - kM` (`k < 0`).
For the homogeneous weight `N`, the slice pole condition at `k` is
`wdeg_{p,Q} f(U^k) ≤ kN + A_k Q`. This file proves that the space of `f` satisfying it for
every `0 < |k| < p` splits into `H`-blocks, each isomorphic to a space of polynomials in
`Y = z₂/z₁^{2p}` with prescribed root multiplicities at the distinct points `(s-1)/(2s)`.
-/

namespace WittPoleSpectrum
open CRing Poly

/-! ## Numerical data -/

/-- `Q = p²`. -/
def Q (p : Nat) : Nat := p * p

/-- `A_k = (1 - k) D` for `k > 0`. -/
def budgetPos (D : Nat) (k : Int) : Int := (1 - k) * D

/-- `A_k = D - k M` for `k < 0`. -/
def budgetNeg (D M : Nat) (k : Int) : Int := D - k * M

/-- The budget `A_k`. -/
def budget (D M : Nat) (k : Int) : Int := if 0 < k then budgetPos D k else budgetNeg D M k

/-- The pole bound `k N + A_k Q`. -/
def poleBound (p D M N : Nat) (k : Int) : Int := k * N + budget D M k * Q p

/-- `B_s = min_{k ∈ {s, s-p}} (k N + A_k Q)`. -/
def Bs (p D M N s : Nat) : Int := min (poleBound p D M N s) (poleBound p D M N ((s : Int) - p))

/-- `max(0, ⌈x / Q⌉)`. -/
def ceilQ (p : Nat) (x : Int) : Nat := ((x + (Q p : Int) - 1) / (Q p : Int)).toNat

/-- `r_s = max(0, ⌈(pH - B_s)/Q⌉)`. -/
def rS (p D M N H s : Nat) : Nat := ceilQ p ((p : Int) * H - Bs p D M N s)

/-- `∑_{s=1}^{p-1} r_s`. -/
def rSum (p D M N H : Nat) : Nat :=
  (List.range (p - 1)).foldl (fun acc i => acc + rS p D M N H (i + 1)) 0

/-- `max(0, 1 + ⌊H/(2p)⌋ - ∑ r_s)`. -/
def blockDim (p D M N H : Nat) : Nat := H / (2 * p) + 1 - rSum p D M N H

/-- `∑_{i < n} f i`. -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n

/-- `∑_{N ≤ MQ} ∑_{H ≤ ⌊2N/p⌋} blockDim`. -/
def predictedDim (p D M : Nat) : Nat :=
  nsum (fun N => nsum (fun H => blockDim p D M N H) (2 * N / p + 1)) (M * Q p + 1)

/-- Number of individually admissible monomials `z₁^{H-2pb} z₂^b` in block `(N, H)`:
`r_s = 0` for `2 ≤ s ≤ p-1` and `r_1 ≤ b ≤ ⌊H/(2p)⌋`. -/
def monoCount (p D M N H : Nat) : Nat :=
  if (List.range (p - 2)).all (fun i => rS p D M N H (i + 2) == 0) then
    H / (2 * p) + 1 - rS p D M N H 1
  else 0

/-- The number of individually admissible monomials. -/
def monomialDim (p D M : Nat) : Nat :=
  nsum (fun N => nsum (fun H => monoCount p D M N H) (2 * N / p + 1)) (M * Q p + 1)

/-! ## Ceiling arithmetic -/

theorem lt_toNat_iff (j : Nat) (t : Int) : j < t.toNat ↔ (j : Int) < t := by
  cases t with
  | ofNat n => show j < n ↔ (j : Int) < (n : Int); exact Int.ofNat_lt.symm
  | negSucc n =>
    show j < 0 ↔ (j : Int) < Int.negSucc n
    constructor
    · intro h; exact absurd h (Nat.not_lt_zero _)
    · intro h; exfalso; rw [Int.negSucc_eq] at h; have := Int.natCast_nonneg j; omega

theorem Q_pos (p : Nat) [hp : PrimeP p] : (0 : Int) < (Q p : Int) := by
  have := hp.prime.pos
  unfold Q; exact Int.ofNat_lt.mpr (Nat.mul_pos this this)

theorem lt_ceilQ_iff (p : Nat) [PrimeP p] (x : Int) (j : Nat) :
    j < ceilQ p x ↔ (Q p : Int) * j < x := by
  unfold ceilQ
  rw [lt_toNat_iff]
  have hQ := Q_pos p
  constructor
  · intro h
    have h1 : (j : Int) + 1 ≤ (x + (Q p : Int) - 1) / (Q p : Int) := by omega
    have h2 := (Int.le_ediv_iff_mul_le hQ).mp h1
    rw [Int.add_mul, Int.one_mul, Int.mul_comm] at h2
    omega
  · intro h
    have h2 : ((j : Int) + 1) * (Q p : Int) ≤ x + (Q p : Int) - 1 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm]; omega
    have := (Int.le_ediv_iff_mul_le hQ).mpr h2
    omega

theorem ceilQ_mono (p : Nat) [PrimeP p] {x y : Int} (h : x ≤ y) : ceilQ p x ≤ ceilQ p y := by
  unfold ceilQ
  exact Int.toNat_le_toNat (Int.ediv_le_ediv (Q_pos p) (by omega))

theorem ceilQ_sub_min (p : Nat) [PrimeP p] (x B B' : Int) :
    ceilQ p (x - min B B') = max (ceilQ p (x - B)) (ceilQ p (x - B')) := by
  rw [Int.min_def]
  by_cases h : B ≤ B'
  · rw [ite_eq_left h]
    exact (Nat.max_eq_left (ceilQ_mono p (by omega))).symm
  · rw [ite_eq_right h]
    exact (Nat.max_eq_right (ceilQ_mono p (by omega))).symm

/-! ## Critical points -/

section Crit
variable {p : Nat} [hp : OddPrime p]

theorem two_ne_zero_Fp : (2 : Fp p) ≠ 0 := by
  intro h
  rw [show (2 : Fp p) = intCast 2 from ofNat_eq 2, Fp.intCast_eq_zero_iff] at h
  have hle := Int.le_of_dvd (by decide) h
  have h2 := hp.prime.two_le
  have hodd := hp.odd
  have : p ≤ 2 := by omega
  have : p = 2 := by omega
  rw [this] at hodd; exact absurd hodd (by decide)

theorem intCast_ne_zero_of_lt {k : Int} (hk0 : k ≠ 0) (hkp : k.natAbs < p) :
    (intCast k : Fp p) ≠ 0 := by
  intro h
  rw [Fp.intCast_eq_zero_iff] at h
  exact hk0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hkp)

theorem Fp_mul_left_cancel {t x y : Fp p} (ht : t ≠ 0) (h : t * x = t * y) : x = y := by
  calc x = Fp.inv t * t * x := by rw [Fp.inv_mul_cancel ht, one_mul]
    _ = Fp.inv t * (t * y) := by rw [mul_assoc, h]
    _ = y := by rw [← mul_assoc, Fp.inv_mul_cancel ht, one_mul]

/-- The critical point `c_k = (k - 1) / (2k)` in `𝔽_p`. -/
def critPt (p : Nat) [OddPrime p] (k : Int) : Fp p := (intCast k - 1) * Fp.inv (2 * intCast k)

theorem critPt_eq {k : Int} (hk : (intCast k : Fp p) ≠ 0) :
    intCast (choose2 k) * Fp.inv (intCast k) * Fp.inv (intCast k) = critPt p k := by
  have h2k : (2 : Fp p) * intCast k ≠ 0 := Fp.mul_ne_zero two_ne_zero_Fp hk
  apply Fp_mul_left_cancel h2k
  unfold critPt
  have hc : (2 : Fp p) * intCast (choose2 k) = intCast k * (intCast k - 1) := by
    rw [show (2 : Fp p) = intCast 2 from ofNat_eq 2, ← intCast_mul, two_mul_choose2, intCast_mul,
      intCast_sub, intCast_one]
  have hi := Fp.mul_inv_cancel hk
  have hi2 := Fp.mul_inv_cancel h2k
  calc (2 : Fp p) * intCast k * (intCast (choose2 k) * Fp.inv (intCast k) * Fp.inv (intCast k))
      = ((2 : Fp p) * intCast (choose2 k)) * Fp.inv (intCast k) * Fp.inv (intCast k) * intCast k := by
        cring
    _ = (intCast k * (intCast k - 1)) * Fp.inv (intCast k) * Fp.inv (intCast k) * intCast k := by
        rw [hc]
    _ = (intCast k - 1) * (intCast k * Fp.inv (intCast k)) * (intCast k * Fp.inv (intCast k)) := by
        cring
    _ = (intCast k - 1) * ((2 * intCast k) * Fp.inv (2 * intCast k)) := by rw [hi, hi2]; cring
    _ = 2 * intCast k * ((intCast k - 1) * Fp.inv (2 * intCast k)) := by cring

theorem critPt_sub_p (s : Int) : critPt p (s - p) = critPt p s := by
  unfold critPt
  have : (intCast (s - (p : Int)) : Fp p) = intCast s := by
    rw [intCast_sub, Fp.char_eq_zero]; cring
  rw [this]

theorem critPt_one : critPt p 1 = 0 := by
  unfold critPt; rw [intCast_one]; cring

/-- **The critical points `(s-1)/(2s)`, `1 ≤ s ≤ p-1`, are pairwise distinct.** -/
theorem critical_points_distinct (s t : Nat) (hs1 : 1 ≤ s) (hsp : s < p) (ht1 : 1 ≤ t)
    (htp : t < p) (h : critPt p s = critPt p t) : s = t := by
  have ha : (intCast (s : Int) : Fp p) ≠ 0 :=
    intCast_ne_zero_of_lt (by omega) (by show s < p; exact hsp)
  have hb : (intCast (t : Int) : Fp p) ≠ 0 :=
    intCast_ne_zero_of_lt (by omega) (by show t < p; exact htp)
  have h2a := Fp.mul_ne_zero two_ne_zero_Fp ha
  have h2b := Fp.mul_ne_zero two_ne_zero_Fp hb
  unfold critPt at h
  have e1 : ((intCast (s : Int) : Fp p) - 1) * (2 * intCast (t : Int)) =
      ((intCast (t : Int) : Fp p) - 1) * (2 * intCast (s : Int)) := by
    calc ((intCast (s : Int) : Fp p) - 1) * (2 * intCast (t : Int))
        = ((intCast (s : Int) : Fp p) - 1) * Fp.inv (2 * intCast (s : Int)) *
            ((2 * intCast (s : Int)) * (2 * intCast (t : Int))) := by
          rw [show ((intCast (s : Int) : Fp p) - 1) * Fp.inv (2 * intCast (s : Int)) *
            ((2 * intCast (s : Int)) * (2 * intCast (t : Int))) =
            ((intCast (s : Int) : Fp p) - 1) * ((2 * intCast (s : Int)) *
              Fp.inv (2 * intCast (s : Int))) * (2 * intCast (t : Int)) by cring,
            Fp.mul_inv_cancel h2a]; cring
      _ = ((intCast (t : Int) : Fp p) - 1) * Fp.inv (2 * intCast (t : Int)) *
            ((2 * intCast (s : Int)) * (2 * intCast (t : Int))) := by rw [h]
      _ = ((intCast (t : Int) : Fp p) - 1) * (2 * intCast (s : Int)) := by
          rw [show ((intCast (t : Int) : Fp p) - 1) * Fp.inv (2 * intCast (t : Int)) *
            ((2 * intCast (s : Int)) * (2 * intCast (t : Int))) =
            ((intCast (t : Int) : Fp p) - 1) * ((2 * intCast (t : Int)) *
              Fp.inv (2 * intCast (t : Int))) * (2 * intCast (s : Int)) by cring,
            Fp.mul_inv_cancel h2b]; cring
  have e2 : (intCast (2 * ((s : Int) - t)) : Fp p) = 0 := by
    rw [intCast_mul, intCast_sub, show (intCast 2 : Fp p) = 2 from (ofNat_eq 2).symm]
    calc (2 : Fp p) * (intCast (s : Int) - intCast (t : Int))
        = ((intCast (s : Int) : Fp p) - 1) * (2 * intCast (t : Int)) -
          ((intCast (t : Int) : Fp p) - 1) * (2 * intCast (s : Int)) := by cring
      _ = 0 := by rw [e1]; cring
  rw [Fp.intCast_eq_zero_iff] at e2
  rcases hp.prime.int_dvd_mul e2 with h2 | h2
  · have := Int.le_of_dvd (by decide) h2
    have := hp.prime.two_le
    have hodd := hp.odd
    have : p = 2 := by omega
    rw [this] at hodd; exact absurd hodd (by decide)
  · have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h2 (by
      show ((s : Int) - t).natAbs < p; omega)
    omega

end Crit

/-! ## Blocks of the `H`-grading -/

section Blocks
variable {p : Nat} [hp : OddPrime p]

/-- The block polynomial of `f` in grade `H = a + 2pb`: `∑_b f_{H-2pb, b} Y^b`. -/
def blk (f : BiPoly (Fp p)) (H : Nat) : PolyF p :=
  ofVec (fun b : Fin (H / (2 * p) + 1) => bcoeff f (H - 2 * p * b.1) b.1)

/-- The bivariate polynomial `z₁^H g(z₂/z₁^{2p})` (degree of `g` truncated at `⌊H/(2p)⌋`). -/
def blockPoly (p : Nat) [OddPrime p] (H : Nat) (g : PolyF p) : BiPoly (Fp p) :=
  sumR (fun b => C (C (g.coeff b)) * z1 ^ (H - 2 * p * b) * z2 ^ b) (H / (2 * p) + 1)

theorem two_p_pos : 0 < 2 * p := by have := hp.prime.pos; omega

theorem le_of_lt_div_succ {H b : Nat} (h : b < H / (2 * p) + 1) : 2 * p * b ≤ H := by
  have h1 : b ≤ H / (2 * p) := by omega
  have := (Nat.le_div_iff_mul_le (two_p_pos (p := p))).mp h1
  rw [Nat.mul_comm]; exact this

theorem lt_div_succ_of_le {H b : Nat} (h : 2 * p * b ≤ H) : b < H / (2 * p) + 1 := by
  have : b ≤ H / (2 * p) := (Nat.le_div_iff_mul_le (two_p_pos (p := p))).mpr (by rw [Nat.mul_comm]; exact h)
  omega

theorem coeff_blk (f : BiPoly (Fp p)) (H b : Nat) :
    (blk f H).coeff b = if 2 * p * b ≤ H then bcoeff f (H - 2 * p * b) b else 0 := by
  unfold blk; rw [coeff_ofVec]
  by_cases h : b < H / (2 * p) + 1
  · rw [dite_eq_left h, ite_eq_left (le_of_lt_div_succ h)]
  · rw [dite_eq_right h, ite_eq_right (fun h' => h (lt_div_succ_of_le h'))]

theorem len_blk (f : BiPoly (Fp p)) (H : Nat) : DegBound (blk f H) (H / (2 * p)) := len_ofVec _

theorem bcoeff_mono (c : Fp p) (m n a b : Nat) :
    bcoeff (C (C c) * z1 ^ m * z2 ^ n : BiPoly (Fp p)) a b = if a = m ∧ b = n then c else 0 := by
  unfold bcoeff z1 z2
  rw [← C_pow, ← C_mul, coeff_C_mul, coeff_X_pow]
  by_cases hb : b = n
  · rw [ite_eq_left hb, mul_one', coeff_C_mul, coeff_X_pow]
    by_cases ha : a = m
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩, mul_one']
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), mul_zero]
  · rw [ite_eq_right hb, mul_zero, coeff_zero', ite_eq_right (fun h => hb h.2)]

theorem bcoeff_blockPoly (H : Nat) (g : PolyF p) (a b : Nat) :
    bcoeff (blockPoly p H g) a b = if a + 2 * p * b = H then g.coeff b else 0 := by
  unfold blockPoly
  rw [bcoeff_sumR]
  rw [sumR_congr (g := fun i => if a = H - 2 * p * i ∧ b = i then g.coeff i else 0)
    (fun i _ => bcoeff_mono _ _ _ _ _)]
  by_cases h : a + 2 * p * b = H
  · rw [ite_eq_left h]
    have hb : b < H / (2 * p) + 1 := lt_div_succ_of_le (by omega)
    rw [sumR_single hb, ite_eq_left ⟨by omega, rfl⟩]
    intro i _ hne
    exact ite_eq_right (fun h' => hne h'.2.symm)
  · rw [ite_eq_right h]
    apply sumR_zero_fun
    intro i hi
    apply ite_eq_right
    intro ⟨h1, h2⟩
    subst h2
    have := le_of_lt_div_succ hi
    omega

/-- The grading `H = a + 2pb`. -/
abbrev hgrad (p : Nat) [OddPrime p] : GPred (BiPoly (Fp p)) := gradW (Fp p) 1 ((2 * p : Nat) : Int)

theorem hgrad_iff (H : Nat) (F : BiPoly (Fp p)) :
    (hgrad p).P H F ↔ ∀ a b, bcoeff F a b ≠ 0 → a + 2 * p * b = H := by
  rw [gradW_iff]
  constructor
  · intro h a b hab
    have := h a b hab
    have e : ((a + 2 * p * b : Nat) : Int) = (H : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]; omega
    exact Int.ofNat.inj e
  · intro h a b hab
    have := h a b hab
    have e : ((a + 2 * p * b : Nat) : Int) = (H : Int) := by rw [this]
    rw [Int.natCast_add, Int.natCast_mul] at e; omega

theorem hgrad_blockPoly (H : Nat) (g : PolyF p) : (hgrad p).P H (blockPoly p H g) := by
  rw [hgrad_iff]; intro a b hab
  rw [bcoeff_blockPoly] at hab
  by_cases h : a + 2 * p * b = H
  · exact h
  · exact absurd (ite_eq_right h) hab

/-- `φ_k` preserves the `H`-grading. -/
theorem phiK_hgrad (k : Int) (H : Int) (F : BiPoly (Fp p)) (hF : (hgrad p).P H F) :
    (hgrad p).P H (phiK p k F) := by
  have hc : ∀ z : Int, (hgrad p).P 0 (intCast z : BiPoly (Fp p)) := fun z => by
    rw [← CC_intCast]; exact gradW_CC _ _ _
  apply biEval_mem (hgrad p) (GPred.grad (Fp p)) CC 1 ((2 * p : Nat) : Int) _ _ _ _ _ H F hF
  · intro B a ha
    rcases ha with ha | ha
    · rw [ha]; show (hgrad p).P B (C (C 0)); rw [C_zero, C_zero]; exact (hgrad p).zero B
    · rw [ha]; exact gradW_CC _ _ a
  · exact (hgrad p).congrB (Int.zero_add 1) ((hgrad p).mul _ _ _ _ (hc k) (gradW_z1 _ _))
  · apply (hgrad p).add
    · exact (hgrad p).congrB (Int.zero_add _) ((hgrad p).mul _ _ _ _ (hc k) (gradW_z2 _ _))
    · have hz := (hgrad p).pow _ _ (gradW_z1 _ _) (gradW_one _ _) (2 * p)
      exact (hgrad p).congrB (by rw [Int.mul_one, Int.zero_add])
        ((hgrad p).mul _ _ _ _ (hc (choose2 k)) hz)

/-! ### Dehomogenization `z₁ = 1` -/

/-- Evaluation at `z₁ = 1`, `z₂ = Y`. -/
def dehom (p : Nat) [OddPrime p] : RHom (BiPoly (Fp p)) (PolyF p) :=
  mapHom (eval₂Hom (RHom.id (Fp p)) 1)

theorem coeff_dehom (F : BiPoly (Fp p)) (j : Nat) :
    ((dehom p).toFun F).coeff j = peval (F.coeff j) 1 := coeff_map _ F j

theorem peval_single (g : PolyF p) (m : Nat) (h : ∀ a, a ≠ m → g.coeff a = 0) :
    peval g 1 = g.coeff m := by
  have e : g = C (g.coeff m) * X ^ m := ext fun a => by
    rw [coeff_C_mul, coeff_X_pow]
    by_cases ha : a = m
    · rw [ite_eq_left ha, mul_one', ha]
    · rw [ite_eq_right ha, mul_zero, h a ha]
  calc peval g 1 = peval (C (g.coeff m) * X ^ m) 1 := by rw [← e]
    _ = g.coeff m := by
      unfold peval; rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, one_pow, mul_one']; rfl

theorem coeff_dehom_homog (H : Nat) (F : BiPoly (Fp p)) (hF : (hgrad p).P H F) (j : Nat) :
    ((dehom p).toFun F).coeff j = if 2 * p * j ≤ H then bcoeff F (H - 2 * p * j) j else 0 := by
  rw [coeff_dehom, hgrad_iff] at *
  by_cases h : 2 * p * j ≤ H
  · rw [ite_eq_left h]
    apply peval_single
    intro a ha
    by_cases hz : bcoeff F a j = 0
    · exact hz
    · have := hF a j hz; omega
  · rw [ite_eq_right h]
    have : F.coeff j = 0 := ext fun a => by
      rw [coeff_zero']
      by_cases hz : bcoeff F a j = 0
      · exact hz
      · have := hF a j hz; omega
    rw [this]; unfold peval; exact eval₂_zero _ _

/-- **Homogeneous blocks.** For `F` of `H`-grade `H`, the weighted-degree bound `B` is
divisibility of the dehomogenization by `Y^{⌈(pH - B)/Q⌉}`. -/
theorem homog_wfilt_iff (H : Nat) (F : BiPoly (Fp p)) (hF : (hgrad p).P H F) (B : Int) :
    (wfilt p).P B F ↔ X ^ ceilQ p ((p : Int) * H - B) ∣ (dehom p).toFun F := by
  rw [wfiltW_iff, X_pow_dvd_iff]
  have hQ : ((Q p : Nat) : Int) = (p : Int) * p := by unfold Q; rw [Int.natCast_mul]
  constructor
  · intro h j hj
    rw [coeff_dehom_homog H F hF]
    by_cases hj2 : 2 * p * j ≤ H
    · rw [ite_eq_left hj2]
      by_cases hz : bcoeff F (H - 2 * p * j) j = 0
      · exact hz
      · exfalso
        have h1 := h _ _ hz
        have h2 := (lt_ceilQ_iff p _ j).mp hj
        rw [hQ] at h2
        rw [Int.ofNat_sub hj2, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          show ((2 : Nat) : Int) = 2 from rfl] at h1
        have e : (p : Int) * ((H : Int) - 2 * p * j) + (p : Int) * p * j =
            (p : Int) * H - (p : Int) * p * j := by cring
        omega
    · rw [ite_eq_right hj2]
  · intro h a b hab
    have hg := (hgrad_iff H F).mp hF a b hab
    have hb2 : 2 * p * b ≤ H := by omega
    have hcoef := coeff_dehom_homog H F hF b
    rw [ite_eq_left hb2, show H - 2 * p * b = a by omega] at hcoef
    have hnot : ¬ b < ceilQ p ((p : Int) * H - B) := fun hlt => hab (by rw [← hcoef]; exact h b hlt)
    rw [lt_ceilQ_iff, hQ] at hnot
    have e1 : ((a + 2 * p * b : Nat) : Int) = H := by rw [hg]
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl] at e1
    have e2 : (p : Int) * ((a : Int) + 2 * p * b) = (p : Int) * a + 2 * ((p : Int) * p * b) := by cring
    rw [e1] at e2
    rw [Int.natCast_mul]
    omega

/-! ### The dehomogenized block substitution -/

theorem dehom_CC (c : Fp p) : (dehom p).toFun (C (C c)) = C c := by
  show map _ (C (C c)) = _; rw [map_C]; show C (eval₂ (RHom.id (Fp p)) 1 (C c)) = _; rw [eval₂_C]; rfl

theorem dehom_z1 : (dehom p).toFun (z1 : BiPoly (Fp p)) = 1 := by
  show map _ (C X) = _; rw [map_C]; show C (eval₂ (RHom.id (Fp p)) 1 X) = _; rw [eval₂_X, C_one]

theorem dehom_z2 : (dehom p).toFun (z2 : BiPoly (Fp p)) = X := map_X _

theorem dehom_intCast (z : Int) : (dehom p).toFun (intCast z : BiPoly (Fp p)) = C (intCast z) :=
  (dehom p).map_intCast z

theorem dehom_phiK (k : Int) (F : BiPoly (Fp p)) :
    (dehom p).toFun (phiK p k F) =
      biEval Chom (C (intCast k)) (C (intCast k) * X + C (intCast (choose2 k))) F := by
  unfold phiK
  rw [biEval_comp]
  have h1 : (dehom p).toFun (intCast k * z1) = C (intCast k) := by
    rw [(dehom p).map_mul, dehom_intCast, dehom_z1, mul_one']
  have h2 : (dehom p).toFun (intCast k * z2 + intCast (choose2 k) * z1 ^ (2 * p)) =
      C (intCast k) * X + C (intCast (choose2 k)) := by
    rw [(dehom p).map_add, (dehom p).map_mul, (dehom p).map_mul, (dehom p).map_pow, dehom_intCast,
      dehom_intCast, dehom_z1, dehom_z2, one_pow, mul_one']
  rw [h1, h2]
  apply biEval_congr_hom
  intro c; exact dehom_CC c

theorem comp_expand (g : PolyF p) (n : Nat) (hg : g.len ≤ n) (L : PolyF p) :
    comp g L = sumR (fun b => C (g.coeff b) * L ^ b) n := by
  have e := ofVec_coeff_eq g hg
  calc comp g L = comp (ofVec (fun i : Fin n => g.coeff i.1)) L := by rw [e]
    _ = sumR (fun b => C (g.coeff b) * L ^ b) n := by
      unfold ofVec
      rw [show comp (sumR _ n) L = (compHom L).toFun (sumR _ n) from rfl, RHom.map_sumR]
      apply sumR_congr
      intro i hi
      show comp _ L = _
      rw [comp_mul, comp_C, comp_pow, comp_X, dite_eq_left hi]

theorem pow_block_identity (k : Fp p) (ik : Fp p) (hik : k * ik = 1) (H b : Nat)
    (hb : 2 * p * b ≤ H) : k ^ H * (ik * ik) ^ b = k ^ (H - 2 * p * b) := by
  have e1 : (H - 2 * p * b) + p * (2 * b) = H := by
    rw [show p * (2 * b) = 2 * p * b by rw [← Nat.mul_assoc, Nat.mul_comm p 2]]; omega
  have h2 : k ^ 2 * (ik * ik) = 1 := by
    calc k ^ 2 * (ik * ik) = (k * ik) * (k * ik) := by cring
      _ = 1 := by rw [hik]; cring
  calc k ^ H * (ik * ik) ^ b = k ^ ((H - 2 * p * b) + p * (2 * b)) * (ik * ik) ^ b := by rw [e1]
    _ = k ^ (H - 2 * p * b) * ((k ^ 2) ^ b * (ik * ik) ^ b) := by
        rw [pow_add, Fp.pow_char_mul, pow_mul]; cring
    _ = k ^ (H - 2 * p * b) := by rw [← mul_pow, h2, one_pow, mul_one']

/-- **Block substitution.** On block `H`, `φ_k` acts (after `z₁ = 1`) as
`g(Y) ↦ k^H g(Y/k + (k-1)/(2k))`. -/
theorem dehom_phiK_block (k : Int) (hk : (intCast k : Fp p) ≠ 0) (H : Nat) (g : PolyF p)
    (hg : DegBound g (H / (2 * p))) :
    (dehom p).toFun (phiK p k (blockPoly p H g)) =
      C ((intCast k : Fp p) ^ H) * comp g (C (Fp.inv (intCast k)) * X + C (critPt p k)) := by
  rw [dehom_phiK, ← critPt_eq hk]
  generalize hik : Fp.inv (intCast k : Fp p) = ik
  have hkik : (intCast k : Fp p) * ik = 1 := by rw [← hik]; exact Fp.mul_inv_cancel hk
  generalize (intCast k : Fp p) = κ at hkik ⊢
  generalize (intCast (choose2 k) : Fp p) = c2
  rw [comp_expand g _ hg, mul_sumR]
  unfold blockPoly
  rw [show biEval Chom (C κ) (C κ * X + C c2) (sumR _ _) =
      (biEvalHom Chom (C κ) (C κ * X + C c2)).toFun (sumR _ _) from rfl, RHom.map_sumR]
  apply sumR_congr
  intro b hb
  show biEval _ _ _ _ = _
  rw [biEval_mul, biEval_mul, biEval_CC, biEval_pow, biEval_pow, biEval_z1, biEval_z2]
  show C (g.coeff b) * C κ ^ (H - 2 * p * b) * (C κ * X + C c2) ^ b = _
  have hL : C ik * X + C (c2 * ik * ik) = C (ik * ik) * (C κ * X + C c2) := by
    have e : C (ik * ik) * (C κ * X + C c2) = C (ik * ik * κ) * X + C (ik * ik * c2) := by
      rw [C_mul (ik * ik) κ, C_mul (ik * ik) c2]; cring
    rw [e, show ik * ik * κ = ik by
      calc ik * ik * κ = ik * (κ * ik) := by cring
        _ = ik := by rw [hkik, mul_one']]
    congr 2; cring
  rw [hL, mul_pow, ← C_pow, ← C_pow, ← pow_block_identity κ ik hkik H b (le_of_lt_div_succ hb),
    C_mul, C_pow (ik * ik)]
  cring

theorem X_pow_dvd_C_mul_iff {u : Fp p} (hu : u ≠ 0) (h : PolyF p) (r : Nat) :
    X ^ r ∣ C u * h ↔ X ^ r ∣ h := by
  constructor
  · intro hd
    have := dvd_mul_of_dvd (C (Fp.inv u)) hd
    rwa [← mul_assoc, ← C_mul, Fp.inv_mul_cancel hu, C_one, one_mul] at this
  · exact dvd_mul_of_dvd _

/-- On a single block, the carry-free condition is a root-multiplicity condition. -/
theorem phiK_block_iff (k : Int) (hk : (intCast k : Fp p) ≠ 0) (H : Nat) (g : PolyF p)
    (hg : DegBound g (H / (2 * p))) (B : Int) :
    (wfilt p).P B (phiK p k (blockPoly p H g)) ↔
      (linFactor (critPt p k)) ^ ceilQ p ((p : Int) * H - B) ∣ g := by
  rw [homog_wfilt_iff H _ (phiK_hgrad k H _ (hgrad_blockPoly H g)), dehom_phiK_block k hk H g hg,
    X_pow_dvd_C_mul_iff (Fp.pow_ne_zero hk H), affine_dvd_iff _ (Fp.inv_ne_zero hk)]

/-- **Block pole criterion.** For `p ∤ k`, the pole condition `wdeg f(U^k) ≤ B` on the block
`z₁^H g(z₂/z₁^{2p})` holds iff `(Y - (k-1)/(2k))^{⌈(pH - B)/Q⌉}` divides `g`. -/
theorem block_pole_iff_divisible (k : Int) (hk : (intCast k : Fp p) ≠ 0) (H : Nat) (g : PolyF p)
    (hg : DegBound g (H / (2 * p))) (B : Int) :
    (wfilt p).P B (Fk p k (blockPoly p H g)) ↔
      (linFactor (critPt p k)) ^ ceilQ p ((p : Int) * H - B) ∣ g := by
  rw [← shear_wfilt_iff (shearCoef p k), shear_Fk k hk]
  exact phiK_block_iff k hk H g hg B

end Blocks


/-! ## Splitting into `H`-blocks -/

section Decomp
variable {p : Nat} [hp : OddPrime p]

theorem blk_eq_zero_of (f : BiPoly (Fp p)) (H : Nat)
    (h : ∀ a b, bcoeff f a b ≠ 0 → a + 2 * p * b ≠ H) : blk f H = 0 :=
  ext fun b => by
    rw [coeff_blk, coeff_zero']
    by_cases hb : 2 * p * b ≤ H
    · rw [ite_eq_left hb]
      by_cases hz : bcoeff f (H - 2 * p * b) b = 0
      · exact hz
      · exact absurd (by omega) (h _ _ hz)
    · rw [ite_eq_right hb]

/-- Every `f` is the sum of its `H`-blocks. -/
theorem bi_decomp (f : BiPoly (Fp p)) (Hb : Nat) (h : ∀ a b, bcoeff f a b ≠ 0 → a + 2 * p * b ≤ Hb) :
    f = sumR (fun H => blockPoly p H (blk f H)) (Hb + 1) := by
  apply bi_ext; intro a b
  rw [bcoeff_sumR, sumR_congr (g := fun H => if a + 2 * p * b = H then (blk f H).coeff b else 0)
    (fun H _ => bcoeff_blockPoly _ _ _ _)]
  by_cases hz : bcoeff f a b = 0
  · rw [hz]; apply Eq.symm; apply sumR_zero_fun; intro H _
    by_cases hH : a + 2 * p * b = H
    · rw [ite_eq_left hH, coeff_blk, ite_eq_left (by omega), show H - 2 * p * b = a by omega, hz]
    · exact ite_eq_right hH
  · have hle := h a b hz
    rw [sumR_single (j := a + 2 * p * b) (by omega)]
    · rw [ite_eq_left rfl, coeff_blk, ite_eq_left (by omega), show a + 2 * p * b - 2 * p * b = a by omega]
    · intro i _ hne; exact ite_eq_right (fun e => hne e.symm)

/-- **Disjoint `H`-supports.** A sum of `H`-homogeneous pieces satisfies a weighted-degree
bound iff every piece does: distinct grades never cancel. -/
theorem h_grading_disjoint_support (G : Nat → BiPoly (Fp p)) (n : Nat)
    (hG : ∀ H : Nat, (hgrad p).P H (G H)) (B : Int) :
    (wfilt p).P B (sumR G n) ↔ ∀ H, H < n → (wfilt p).P B (G H) := by
  have key : ∀ a b, bcoeff (sumR G n) a b =
      if a + 2 * p * b < n then bcoeff (G (a + 2 * p * b)) a b else 0 := by
    intro a b
    rw [bcoeff_sumR]
    by_cases hlt : a + 2 * p * b < n
    · rw [ite_eq_left hlt, sumR_single hlt]
      intro i _ hne
      by_cases hz : bcoeff (G i) a b = 0
      · exact hz
      · exact absurd ((hgrad_iff i (G i)).mp (hG i) a b hz).symm hne
    · rw [ite_eq_right hlt]
      apply sumR_zero_fun; intro i hi
      by_cases hz : bcoeff (G i) a b = 0
      · exact hz
      · have := (hgrad_iff i (G i)).mp (hG i) a b hz; omega
  rw [wfiltW_iff]
  constructor
  · intro h H hH
    rw [wfiltW_iff]; intro a b hab
    have hg := (hgrad_iff H (G H)).mp (hG H) a b hab
    apply h a b
    rw [key, ite_eq_left (by omega), hg]; exact hab
  · intro h a b hab
    rw [key] at hab
    by_cases hlt : a + 2 * p * b < n
    · rw [ite_eq_left hlt] at hab
      exact (wfiltW_iff _ _ _ _).mp (h _ hlt) a b hab
    · exact absurd (ite_eq_right hlt) hab

theorem bcoeff_bound (f : BiPoly (Fp p)) :
    ∀ a b, bcoeff f a b ≠ 0 → a + 2 * p * b ≤ wdegW 1 (2 * p) f := by
  intro a b h
  have := (wdegW_le_iff 1 (2 * p) _ f).mp (Nat.le_refl _) a b h
  omega

/-- The pole condition at `k` (`p ∤ k`) is the root-multiplicity condition on every block. -/
theorem Fk_cond_iff (k : Int) (hk : (intCast k : Fp p) ≠ 0) (f : BiPoly (Fp p)) (B : Int) :
    (wfilt p).P B (Fk p k f) ↔
      ∀ H : Nat, (linFactor (critPt p k)) ^ ceilQ p ((p : Int) * H - B) ∣ blk f H := by
  rw [← shear_wfilt_iff (shearCoef p k), shear_Fk k hk]
  have hb := bcoeff_bound f
  have e : phiK p k f =
      sumR (fun H => phiK p k (blockPoly p H (blk f H))) (wdegW 1 (2 * p) f + 1) := by
    calc phiK p k f = phiK p k (sumR (fun H => blockPoly p H (blk f H)) (wdegW 1 (2 * p) f + 1)) :=
          congrArg _ (bi_decomp f _ hb)
      _ = _ := (biEvalHom CC _ _).map_sumR _ _
  rw [e, h_grading_disjoint_support _ _ (fun H => phiK_hgrad k H _ (hgrad_blockPoly H _))]
  constructor
  · intro h H
    by_cases hH : H < wdegW 1 (2 * p) f + 1
    · exact (phiK_block_iff k hk H _ (len_blk f H) B).mp (h H hH)
    · rw [blk_eq_zero_of f H (fun a b hab => by have := hb a b hab; omega)]; exact dvd_zero _
  · intro h H _
    exact (phiK_block_iff k hk H _ (len_blk f H) B).mpr (h H)

end Decomp

/-! ## The admissible space at weight `N` -/

section Admissible
variable {p : Nat} [hp : OddPrime p]

/-- The slice pole conditions at weight `N` for every `0 < |k| < p`. -/
def admissible (p D M N : Nat) [OddPrime p] (f : BiPoly (Fp p)) : Prop :=
  ∀ k : Int, k ≠ 0 → k.natAbs < p → (wfilt p).P (poleBound p D M N k) (Fk p k f)

/-- The list `[(c_n, r_n), …, (c_1, r_1)]` of critical points and multiplicities. -/
def csL (p D M N H : Nat) [OddPrime p] : Nat → List (Fp p × Nat)
  | 0 => []
  | n + 1 => (critPt p ((n + 1 : Nat) : Int), rS p D M N H (n + 1)) :: csL p D M N H n

/-- `[(c_s, r_s)]_{1 ≤ s ≤ p-1}`. -/
def csList (p D M N H : Nat) [OddPrime p] : List (Fp p × Nat) := csL p D M N H (p - 1)

theorem mem_csL {D M N H : Nat} {cr : Fp p × Nat} {n : Nat} :
    cr ∈ csL p D M N H n ↔ ∃ s, 1 ≤ s ∧ s ≤ n ∧ cr = (critPt p (s : Int), rS p D M N H s) := by
  induction n with
  | zero =>
    exact ⟨fun h => absurd h List.not_mem_nil,
      fun ⟨_, h1, h2, _⟩ => (Nat.not_succ_le_zero 0 (Nat.le_trans h1 h2)).elim⟩
  | succ n ih =>
    show cr ∈ (_ :: csL p D M N H n) ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨s, h1, h2, h3⟩)
      · exact ⟨n + 1, by omega, Nat.le_refl _, h⟩
      · exact ⟨s, h1, by omega, h3⟩
    · rintro ⟨s, h1, h2, h3⟩
      by_cases hs : s = n + 1
      · subst hs; exact Or.inl h3
      · exact Or.inr ⟨s, h1, by omega, h3⟩

theorem distinct_csL (D M N H : Nat) (n : Nat) (hn : n < p) : DistinctRoots (csL p D M N H n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    unfold DistinctRoots
    show List.Pairwise _ (critPt p ((n + 1 : Nat) : Int) :: (csL p D M N H n).map Prod.fst)
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih (by omega)⟩
    obtain ⟨cr, hcr, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, h1, h2, rfl⟩ := mem_csL.mp hcr
    intro e
    have := critical_points_distinct (n + 1) s (by omega) hn h1 (by omega) e
    omega

theorem foldl_csL (D M N H : Nat) (n a : Nat) :
    (List.range n).foldl (fun acc i => acc + rS p D M N H (i + 1)) a =
      a + totalMult (csL p D M N H n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    show a + totalMult (csL p D M N H n) + rS p D M N H (n + 1) =
      a + (rS p D M N H (n + 1) + totalMult (csL p D M N H n))
    omega

theorem totalMult_csList (D M N H : Nat) :
    totalMult (csList p D M N H) = rSum p D M N H := by
  unfold rSum csList; rw [foldl_csL]; omega

theorem pow_dvd_pow' (a : PolyF p) {m n : Nat} (h : m ≤ n) : a ^ m ∣ a ^ n :=
  ⟨a ^ (n - m), by rw [← pow_add, Nat.add_sub_of_le h]⟩

/-- **Admissibility = root multiplicities on every block.** -/
theorem admissible_iff (D M N : Nat) (f : BiPoly (Fp p)) :
    admissible p D M N f ↔
      ∀ H, ∀ cr ∈ csList p D M N H, (linFactor cr.1) ^ cr.2 ∣ blk f H := by
  have h2 := hp.prime.two_le
  constructor
  · intro h H cr hcr
    obtain ⟨s, hs1, hs2, rfl⟩ := mem_csL.mp hcr
    have hsp : s < p := by omega
    have hk1 : ((s : Int)) ≠ 0 := by omega
    have hk1' : ((s : Int)).natAbs < p := by show s < p; exact hsp
    have hk2 : ((s : Int) - p) ≠ 0 := by omega
    have hk2' : ((s : Int) - p).natAbs < p := by
      have e : (s : Int) - p = -((p - s : Nat) : Int) := by
        rw [Int.ofNat_sub (by omega)]; omega
      rw [e, Int.natAbs_neg]; show p - s < p; omega
    have c1 := (Fk_cond_iff _ (intCast_ne_zero_of_lt hk1 hk1') f _).mp (h _ hk1 hk1') H
    have c2 := (Fk_cond_iff _ (intCast_ne_zero_of_lt hk2 hk2') f _).mp (h _ hk2 hk2') H
    rw [critPt_sub_p] at c2
    show _ ∣ _
    unfold rS Bs
    rw [ceilQ_sub_min]
    rcases Nat.le_total (ceilQ p ((p : Int) * H - poleBound p D M N (s : Int)))
        (ceilQ p ((p : Int) * H - poleBound p D M N ((s : Int) - p))) with hle | hle
    · rw [Nat.max_eq_right hle]; exact c2
    · rw [Nat.max_eq_left hle]; exact c1
  · intro h k hk0 hkp
    have hk := intCast_ne_zero_of_lt hk0 hkp
    rw [Fk_cond_iff k hk]
    intro H
    have hex : ∃ s : Nat, 1 ≤ s ∧ s ≤ p - 1 ∧ ((s : Int) = k ∨ (s : Int) - p = k) := by
      cases k with
      | ofNat n =>
        have hn : n < p := hkp
        have hn0 : n ≠ 0 := fun e => hk0 (by rw [e]; rfl)
        exact ⟨n, by omega, by omega, Or.inl rfl⟩
      | negSucc n =>
        have hn : n + 1 < p := hkp
        refine ⟨p - (n + 1), by omega, by omega, Or.inr ?_⟩
        rw [Int.ofNat_sub (by omega), Int.negSucc_eq]; omega
    obtain ⟨s, hs1, hs2, hks⟩ := hex
    have hmem := h H _ (mem_csL.mpr ⟨s, hs1, hs2, rfl⟩)
    have hc : critPt p k = critPt p s := by
      rcases hks with e | e
      · rw [← e]
      · rw [← e, critPt_sub_p]
    rw [hc]
    refine dvd_trans (pow_dvd_pow' _ ?_) hmem
    show _ ≤ rS p D M N H s
    unfold rS Bs
    apply ceilQ_mono
    rcases hks with e | e
    · rw [e]; have := Int.min_le_left (poleBound p D M N k) (poleBound p D M N ((s : Int) - p)); omega
    · rw [e]; have := Int.min_le_right (poleBound p D M N (s : Int)) (poleBound p D M N k); omega

omit hp in
theorem poleBound_one (D M N : Nat) : poleBound p D M N 1 = N := by
  unfold poleBound budget budgetPos
  rw [ite_eq_left (by decide : (0 : Int) < 1)]
  show (1 : Int) * N + (1 - 1) * D * (Q p : Int) = N
  rw [Int.sub_self, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.one_mul]

/-- Admissible `f` live in blocks `H ≤ 2N/p` (from the `k = 1` condition `wdeg f ≤ N`). -/
theorem admissible_bound {D M N : Nat} {f : BiPoly (Fp p)} (hf : admissible p D M N f) :
    ∀ a b, bcoeff f a b ≠ 0 → a + 2 * p * b ≤ 2 * N / p := by
  intro a b hab
  have h1 := hf 1 (by decide) (by show 1 < p; have := hp.prime.two_le; omega)
  rw [Fk_one, poleBound_one, wfiltW_iff] at h1
  have h := h1 a b hab
  apply (Nat.le_div_iff_mul_le hp.prime.pos).mpr
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.natCast_mul] at h
  have e : ((a : Int) + (2 : Nat) * p * b) * p = (p : Int) * a + 2 * ((p : Int) * p * b) := by
    rw [show ((2 : Nat) : Int) = 2 from rfl]; cring
  have hpa : (0 : Int) ≤ (p : Int) * a := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [e, show ((2 : Nat) : Int) = 2 from rfl]
  omega

theorem blk_add (f g : BiPoly (Fp p)) (H : Nat) : blk (f + g) H = blk f H + blk g H :=
  ext fun b => by
    rw [coeff_add, coeff_blk, coeff_blk, coeff_blk]
    by_cases hb : 2 * p * b ≤ H
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, bcoeff_add]
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb, add_zero']

theorem bcoeff_CC_mul (c : Fp p) (f : BiPoly (Fp p)) (a b : Nat) :
    bcoeff (C (C c) * f) a b = c * bcoeff f a b := by
  unfold bcoeff; rw [coeff_C_mul, coeff_C_mul]

theorem blk_smul (c : Fp p) (f : BiPoly (Fp p)) (H : Nat) : blk (C (C c) * f) H = C c * blk f H :=
  ext fun b => by
    rw [coeff_C_mul, coeff_blk, coeff_blk]
    by_cases hb : 2 * p * b ≤ H
    · rw [ite_eq_left hb, ite_eq_left hb, bcoeff_CC_mul]
    · rw [ite_eq_right hb, ite_eq_right hb, mul_zero]

theorem blk_sum (g : Nat → PolyF p) (n : Nat) (hg : ∀ H, H < n → DegBound (g H) (H / (2 * p)))
    (H' : Nat) : blk (sumR (fun H => blockPoly p H (g H)) n) H' = if H' < n then g H' else 0 :=
  ext fun b => by
    rw [coeff_blk]
    by_cases hb : 2 * p * b ≤ H'
    · rw [ite_eq_left hb, bcoeff_sumR, sumR_congr (g := fun H =>
        if H' - 2 * p * b + 2 * p * b = H then (g H).coeff b else 0)
        (fun H _ => bcoeff_blockPoly _ _ _ _)]
      by_cases hn : H' < n
      · rw [ite_eq_left hn, sumR_single hn, ite_eq_left (by omega)]
        intro i _ hne; exact ite_eq_right (fun e => hne (by omega))
      · rw [ite_eq_right hn, coeff_zero']
        apply sumR_zero_fun; intro i hi
        exact ite_eq_right (fun e => hn (by omega))
    · rw [ite_eq_right hb]
      by_cases hn : H' < n
      · rw [ite_eq_left hn]
        apply Eq.symm; apply coeff_eq_zero_of_len_le
        have := hg H' hn
        unfold DegBound at this
        have : ¬ b < H' / (2 * p) + 1 := fun h => hb (le_of_lt_div_succ h)
        omega
      · rw [ite_eq_right hn, coeff_zero']

end Admissible

/-! ## Explicit linear algebra: products of subspaces -/

section LinAlg
variable {p : Nat} [PrimeP p]

/-- An `𝔽_p`-space with a zero. -/
class FpSpace (p : Nat) [PrimeP p] (A : Type) extends FpVec p A where
  vzero : A
  vadd_zero : vadd vzero vzero = vzero
  vsmul_zero : ∀ c, vsmul c vzero = vzero

/-- A linear subspace given by a predicate. -/
structure LinPred (p : Nat) [PrimeP p] (A : Type) [FpSpace p A] where
  P : A → Prop
  zero : P (FpSpace.vzero (p := p))
  add : ∀ x y, P x → P y → P (FpVec.vadd (p := p) x y)
  smul : ∀ (c : Fp p) x, P x → P (FpVec.vsmul c x)

variable {A : Type} [FpSpace p A]

/-- The subspace as a type. -/
abbrev SubT (L : LinPred p A) : Type := {x : A // L.P x}

instance subTVec (L : LinPred p A) : FpVec p (SubT L) where
  vadd x y := ⟨FpVec.vadd (p := p) x.1 y.1, L.add _ _ x.2 y.2⟩
  vsmul c x := ⟨FpVec.vsmul c x.1, L.smul c _ x.2⟩

/-- Families `(g_i)_{i < n}` with `g_i ∈ L_i`, extended by zero. -/
abbrev SubPi (L : Nat → LinPred p A) (n : Nat) : Type :=
  {g : Nat → A // (∀ i, i < n → (L i).P (g i)) ∧ ∀ i, n ≤ i → g i = FpSpace.vzero (p := p)}

instance subPiVec (L : Nat → LinPred p A) (n : Nat) : FpVec p (SubPi L n) where
  vadd g h := ⟨fun i => FpVec.vadd (p := p) (g.1 i) (h.1 i),
    ⟨fun i hi => (L i).add _ _ (g.2.1 i hi) (h.2.1 i hi),
     fun i hi => by
       show FpVec.vadd (p := p) (g.1 i) (h.1 i) = _
       rw [g.2.2 i hi, h.2.2 i hi]; exact FpSpace.vadd_zero⟩⟩
  vsmul c g := ⟨fun i => FpVec.vsmul c (g.1 i),
    ⟨fun i hi => (L i).smul c _ (g.2.1 i hi),
     fun i hi => by
       show FpVec.vsmul c (g.1 i) = _
       rw [g.2.2 i hi]; exact FpSpace.vsmul_zero c⟩⟩

instance prodVec (V W : Type) [FpVec p V] [FpVec p W] : FpVec p (V × W) where
  vadd x y := (FpVec.vadd (p := p) x.1 y.1, FpVec.vadd (p := p) x.2 y.2)
  vsmul c x := (FpVec.vsmul c x.1, FpVec.vsmul c x.2)

/-- Composition of linear isomorphisms. -/
def FpLinEquiv.trans {U V W : Type} [FpVec p U] [FpVec p V] [FpVec p W]
    (e : FpLinEquiv p U V) (f : FpLinEquiv p V W) : FpLinEquiv p U W where
  toFun u := f.toFun (e.toFun u)
  invFun w := e.invFun (f.invFun w)
  left_inv u := by rw [f.left_inv, e.left_inv]
  right_inv w := by rw [e.right_inv, f.right_inv]
  map_add u v := by rw [e.map_add, f.map_add]
  map_smul c u := by rw [e.map_smul, f.map_smul]

/-- Product of linear isomorphisms. -/
def FpLinEquiv.prodCongr {V V' W W' : Type} [FpVec p V] [FpVec p V'] [FpVec p W] [FpVec p W']
    (e : FpLinEquiv p V V') (f : FpLinEquiv p W W') : FpLinEquiv p (V × W) (V' × W') where
  toFun x := (e.toFun x.1, f.toFun x.2)
  invFun y := (e.invFun y.1, f.invFun y.2)
  left_inv x := by
    show (e.invFun (e.toFun x.1), f.invFun (f.toFun x.2)) = x
    rw [e.left_inv, f.left_inv]
  right_inv y := by
    show (e.toFun (e.invFun y.1), f.toFun (f.invFun y.2)) = y
    rw [e.right_inv, f.right_inv]
  map_add x y := by
    show (e.toFun (FpVec.vadd (p := p) x.1 y.1), f.toFun (FpVec.vadd (p := p) x.2 y.2)) = _
    rw [e.map_add, f.map_add]; rfl
  map_smul c x := by
    show (e.toFun (FpVec.vsmul c x.1), f.toFun (FpVec.vsmul c x.2)) = _
    rw [e.map_smul, f.map_smul]; rfl

/-- `𝔽_p^a × 𝔽_p^b ≅ 𝔽_p^{a+b}`. -/
def finSumEquiv (a b : Nat) :
    FpLinEquiv p ((Fin a → Fp p) × (Fin b → Fp p)) (Fin (a + b) → Fp p) where
  toFun x i := if h : i.1 < a then x.1 ⟨i.1, h⟩ else x.2 ⟨i.1 - a, by have := i.2; omega⟩
  invFun u := (fun i => u ⟨i.1, by have := i.2; omega⟩, fun j => u ⟨a + j.1, by have := j.2; omega⟩)
  left_inv x := by
    apply Prod.ext
    · funext i
      show (if h : i.1 < a then x.1 ⟨i.1, h⟩ else _) = x.1 i
      rw [dite_eq_left i.2]
    · funext j
      show (if h : a + j.1 < a then _ else x.2 ⟨a + j.1 - a, _⟩) = x.2 j
      rw [dite_eq_right (by omega)]
      exact congrArg x.2 (Fin.ext (by show a + j.1 - a = j.1; omega))
  right_inv u := by
    funext i
    by_cases h : i.1 < a
    · show (if h : i.1 < a then u ⟨i.1, _⟩ else _) = u i
      rw [dite_eq_left h]
    · show (if h : i.1 < a then _ else u ⟨a + (i.1 - a), _⟩) = u i
      rw [dite_eq_right h]
      exact congrArg u (Fin.ext (by show a + (i.1 - a) = i.1; omega))
  map_add x y := by
    funext i
    by_cases h : i.1 < a
    · show (if h : i.1 < a then x.1 ⟨i.1, h⟩ + y.1 ⟨i.1, h⟩ else _) =
        (if h : i.1 < a then x.1 ⟨i.1, h⟩ else _) + (if h : i.1 < a then y.1 ⟨i.1, h⟩ else _)
      rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
    · show (if h : i.1 < a then _ else x.2 ⟨i.1 - a, _⟩ + y.2 ⟨i.1 - a, _⟩) =
        (if h : i.1 < a then _ else x.2 ⟨i.1 - a, _⟩) + (if h : i.1 < a then _ else y.2 ⟨i.1 - a, _⟩)
      rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
  map_smul c x := by
    funext i
    by_cases h : i.1 < a
    · show (if h : i.1 < a then c * x.1 ⟨i.1, h⟩ else _) =
        c * (if h : i.1 < a then x.1 ⟨i.1, h⟩ else _)
      rw [dite_eq_left h, dite_eq_left h]
    · show (if h : i.1 < a then _ else c * x.2 ⟨i.1 - a, _⟩) =
        c * (if h : i.1 < a then _ else x.2 ⟨i.1 - a, _⟩)
      rw [dite_eq_right h, dite_eq_right h]

/-- Reindexing along `a = b`. -/
def finCast {a b : Nat} (h : a = b) : FpLinEquiv p (Fin a → Fp p) (Fin b → Fp p) where
  toFun v i := v ⟨i.1, by rw [h]; exact i.2⟩
  invFun w i := w ⟨i.1, by rw [← h]; exact i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- `SubPi L 0` is the zero space. -/
def subPiZero (L : Nat → LinPred p A) : FpLinEquiv p (SubPi L 0) (Fin 0 → Fp p) where
  toFun _ i := i.elim0
  invFun _ := ⟨fun _ => FpSpace.vzero (p := p), ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩⟩
  left_inv g := Subtype.ext (funext fun i => (g.2.2 i (Nat.zero_le i)).symm)
  right_inv _ := funext fun i => i.elim0
  map_add _ _ := funext fun i => i.elim0
  map_smul _ _ := funext fun i => i.elim0

/-- `SubPi L (n+1) ≅ SubPi L n × L_n`. -/
def subPiSucc (L : Nat → LinPred p A) (n : Nat) :
    FpLinEquiv p (SubPi L (n + 1)) (SubPi L n × SubT (L n)) where
  toFun g := (⟨fun i => if i < n then g.1 i else FpSpace.vzero (p := p),
      ⟨fun i hi => by
        show (L i).P (if i < n then g.1 i else _); rw [ite_eq_left hi]; exact g.2.1 i (by omega),
       fun i hi => by show (if i < n then g.1 i else _) = _; exact ite_eq_right (by omega)⟩⟩, ⟨g.1 n, g.2.1 n (by omega)⟩)
  invFun x := ⟨fun i => if i = n then x.2.1 else x.1.1 i,
    ⟨fun i hi => by
      show (L i).P (if i = n then x.2.1 else x.1.1 i)
      by_cases h : i = n
      · rw [ite_eq_left h, h]; exact x.2.2
      · rw [ite_eq_right h]; exact x.1.2.1 i (by omega),
     fun i hi => by
      show (if i = n then x.2.1 else x.1.1 i) = _
      rw [ite_eq_right (by omega)]; exact x.1.2.2 i (by omega)⟩⟩
  left_inv g := by
    apply Subtype.ext; funext i
    show (if i = n then g.1 n else (if i < n then g.1 i else FpSpace.vzero (p := p))) = g.1 i
    by_cases h : i = n
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
      by_cases hlt : i < n
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]; exact (g.2.2 i (by omega)).symm
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; funext i
      show (if i < n then (if i = n then x.2.1 else x.1.1 i) else FpSpace.vzero (p := p)) = x.1.1 i
      by_cases hlt : i < n
      · rw [ite_eq_left hlt, ite_eq_right (by omega)]
      · rw [ite_eq_right hlt]; exact (x.1.2.2 i (by omega)).symm
    · apply Subtype.ext
      show (if n = n then x.2.1 else x.1.1 n) = x.2.1
      rw [ite_eq_left rfl]
  map_add g h := by
    apply Prod.ext
    · apply Subtype.ext; funext i
      show (if i < n then FpVec.vadd (p := p) (g.1 i) (h.1 i) else FpSpace.vzero (p := p)) =
        FpVec.vadd (p := p) (if i < n then g.1 i else FpSpace.vzero (p := p))
          (if i < n then h.1 i else FpSpace.vzero (p := p))
      by_cases hlt : i < n
      · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt]; exact FpSpace.vadd_zero.symm
    · rfl
  map_smul c g := by
    apply Prod.ext
    · apply Subtype.ext; funext i
      show (if i < n then FpVec.vsmul c (g.1 i) else FpSpace.vzero (p := p)) =
        FpVec.vsmul c (if i < n then g.1 i else FpSpace.vzero (p := p))
      by_cases hlt : i < n
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]; exact (FpSpace.vsmul_zero c).symm
    · rfl

/-- **Product of subspaces.** If each `L_i ≅ 𝔽_p^{d_i}`, then `∏_{i<n} L_i ≅ 𝔽_p^{∑ d_i}`. -/
def subPiEquiv (L : Nat → LinPred p A) (d : Nat → Nat)
    (E : ∀ i, FpLinEquiv p (SubT (L i)) (Fin (d i) → Fp p)) :
    (n : Nat) → FpLinEquiv p (SubPi L n) (Fin (nsum d n) → Fp p)
  | 0 => subPiZero L
  | n + 1 => (subPiSucc L n).trans
      ((FpLinEquiv.prodCongr (subPiEquiv L d E n) (E n)).trans (finSumEquiv _ _))

end LinAlg

/-! ## The dimension theorem -/

section Main
variable {p : Nat} [hp : OddPrime p]

instance polySpace : FpSpace p (PolyF p) where
  vadd f g := f + g
  vsmul c g := C c * g
  vzero := 0
  vadd_zero := add_zero' 0
  vsmul_zero _ := mul_zero _

instance biSpace : FpSpace p (BiPoly (Fp p)) where
  vadd f g := f + g
  vsmul c f := C (C c) * f
  vzero := 0
  vadd_zero := add_zero' 0
  vsmul_zero _ := mul_zero _

/-- The admissible space at weight `N` as a subspace. -/
def K0Pred (p D M N : Nat) [OddPrime p] : LinPred p (BiPoly (Fp p)) where
  P := admissible p D M N
  zero k _ _ := by
    show (wfilt p).P _ (biEval _ _ _ 0); rw [biEval_zero]; exact (wfilt p).zero _
  add f g hf hg k hk0 hkp := by
    show (wfilt p).P _ (biEval _ _ _ (f + g)); rw [biEval_add]
    exact (wfilt p).add _ _ _ (hf k hk0 hkp) (hg k hk0 hkp)
  smul c f hf k hk0 hkp := by
    show (wfilt p).P _ (biEval _ _ _ (C (C c) * f)); rw [biEval_mul, biEval_CC]
    exact (wfilt p).congrB (Int.zero_add _)
      ((wfilt p).mul _ _ _ _ (wfiltW_CC _ _ 0 (Int.le_refl 0) c) (hf k hk0 hkp))

/-- The root-multiplicity space of block `(N, H)` as a subspace. -/
def rootPred (p D M N : Nat) [OddPrime p] (H : Nat) : LinPred p (PolyF p) where
  P g := DegBound g (H / (2 * p)) ∧ ∀ cr ∈ csList p D M N H, (linFactor cr.1) ^ cr.2 ∣ g
  zero := ⟨by
      show DegBound (0 : PolyF p) _; unfold DegBound; rw [(len_zero_iff 0).mpr rfl]
      exact Nat.zero_le _,
    fun _ _ => dvd_zero _⟩
  add g h hg hh := ⟨by
      show DegBound (g + h) _
      have := len_add_le g h
      have h1 := hg.1; have h2 := hh.1
      unfold DegBound at h1 h2 ⊢; omega,
    fun cr hm => dvd_add (hg.2 cr hm) (hh.2 cr hm)⟩
  smul c g hg := ⟨Nat.le_trans (len_C_mul_le c g) hg.1, fun cr hm => dvd_mul_of_dvd _ (hg.2 cr hm)⟩

/-- **The one-centre admissible space** `K₀`: families `(f_N)_{N ≤ MQ}` (the homogeneous
components `P_N = x₀^N f_N(x₁/x₀^p, x₂/x₀^Q)`) each satisfying the slice pole conditions. -/
abbrev K0 (p D M : Nat) [OddPrime p] : Type := SubPi (fun N => K0Pred p D M N) (M * Q p + 1)

/-- Each root-multiplicity block is `𝔽_p^{blockDim}`. -/
def rootEquiv (D M N H : Nat) :
    FpLinEquiv p (SubT (rootPred p D M N H)) (Fin (blockDim p D M N H) → Fp p) :=
  let E := rootSpaceEquiv (csList p D M N H) (distinct_csL D M N H (p - 1)
    (by have := hp.prime.pos; omega)) (H / (2 * p))
  let W : FpLinEquiv p (SubT (rootPred p D M N H)) (RootSpace p (csList p D M N H) (H / (2 * p))) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  W.trans (E.trans (finCast (by unfold blockDim; rw [totalMult_csList])))

/-- Weight-`N` admissible space `≅ ∏_{H ≤ 2N/p}` root-multiplicity blocks. -/
def blockEquivN (D M N : Nat) :
    FpLinEquiv p (SubT (K0Pred p D M N)) (SubPi (rootPred p D M N) (2 * N / p + 1)) where
  toFun f := ⟨fun H => blk f.1 H,
    ⟨fun H _ => ⟨len_blk f.1 H, (admissible_iff D M N f.1).mp f.2 H⟩,
     fun H hH => blk_eq_zero_of f.1 H (fun a b hab => by
      have := admissible_bound f.2 a b hab; omega)⟩⟩
  invFun g := ⟨sumR (fun H => blockPoly p H (g.1 H)) (2 * N / p + 1),
    (admissible_iff D M N _).mpr (fun H cr hcr => by
      rw [blk_sum _ _ (fun H hH => (g.2.1 H hH).1)]
      by_cases hH : H < 2 * N / p + 1
      · rw [ite_eq_left hH]; exact (g.2.1 H hH).2 cr hcr
      · rw [ite_eq_right hH]; exact dvd_zero _)⟩
  left_inv f := Subtype.ext (bi_decomp f.1 _ (admissible_bound f.2)).symm
  right_inv g := Subtype.ext (funext fun H => by
    show blk (sumR (fun H => blockPoly p H (g.1 H)) (2 * N / p + 1)) H = g.1 H
    rw [blk_sum _ _ (fun H hH => (g.2.1 H hH).1)]
    by_cases hH : H < 2 * N / p + 1
    · rw [ite_eq_left hH]
    · rw [ite_eq_right hH]; exact (g.2.2 H (by omega)).symm)
  map_add f g := Subtype.ext (funext fun H => blk_add f.1 g.1 H)
  map_smul c f := Subtype.ext (funext fun H => blk_smul c f.1 H)

/-- **Theorem B (one-centre pole dimension).** The admissible space `K₀` is explicitly
`𝔽_p`-linearly isomorphic to `𝔽_p^{predictedDim}`, where
`predictedDim = ∑_{N ≤ MQ} ∑_{H ≤ ⌊2N/p⌋} max(0, 1 + ⌊H/(2p)⌋ - ∑_s r_s)`. -/
theorem one_centre_witt_pole_dim_exact (p D M : Nat) [OddPrime p] :
    Nonempty (FpLinEquiv p (K0 p D M) (Fin (predictedDim p D M) → Fp p)) :=
  ⟨subPiEquiv (fun N => K0Pred p D M N)
    (fun N => nsum (fun H => blockDim p D M N H) (2 * N / p + 1))
    (fun N => (blockEquivN D M N).trans
      (subPiEquiv (rootPred p D M N) (fun H => blockDim p D M N H) (fun H => rootEquiv D M N H)
        (2 * N / p + 1)))
    (M * Q p + 1)⟩

end Main


/-! ## Individually admissible monomials -/

section Monomials
variable {p : Nat} [hp : OddPrime p]

/-- The monomial `z₁^a z₂^b`. -/
def mono (p : Nat) [OddPrime p] (a b : Nat) : BiPoly (Fp p) := C (C 1) * z1 ^ a * z2 ^ b

theorem blk_mono (H b H' : Nat) (hb : 2 * p * b ≤ H) :
    blk (mono p (H - 2 * p * b) b) H' = if H' = H then X ^ b else 0 :=
  ext fun j => by
    rw [coeff_blk]
    unfold mono
    by_cases hH : H' = H
    · subst hH
      rw [ite_eq_left rfl, coeff_X_pow]
      by_cases hj : j = b
      · subst hj; rw [ite_eq_left hb, bcoeff_mono, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
      · rw [ite_eq_right hj]
        by_cases hj2 : 2 * p * j ≤ H'
        · rw [ite_eq_left hj2, bcoeff_mono, ite_eq_right (fun h => hj h.2)]
        · rw [ite_eq_right hj2]
    · rw [ite_eq_right hH, coeff_zero']
      by_cases hj2 : 2 * p * j ≤ H'
      · rw [ite_eq_left hj2, bcoeff_mono]
        apply ite_eq_right
        intro ⟨h1, h2⟩
        subst h2
        exact hH (by omega)
      · rw [ite_eq_right hj2]

theorem X_pow_dvd_X_pow_iff (r b : Nat) : (X : PolyF p) ^ r ∣ X ^ b ↔ r ≤ b := by
  constructor
  · intro hd
    by_cases h : r ≤ b
    · exact h
    · exfalso
      have := (X_pow_dvd_iff _ r).mp hd b (by omega)
      rw [coeff_X_pow, ite_eq_left rfl] at this
      exact Fp.one_ne_zero this
  · exact pow_dvd_pow' X

theorem linFactor_pow_dvd_X_pow_iff {c : Fp p} (hc : c ≠ 0) (r b : Nat) :
    (linFactor c) ^ r ∣ (X : PolyF p) ^ b ↔ r = 0 := by
  constructor
  · intro hd
    cases r with
    | zero => rfl
    | succ r =>
      exfalso
      obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow' (linFactor c) (Nat.succ_pos r)) hd
      have e : peval ((X : PolyF p) ^ b) c = peval ((linFactor c) ^ 1 * q) c := by rw [← hq]
      rw [peval_pow, peval_mul, pow_one, peval_linFactor] at e
      unfold peval at e
      rw [eval₂_X, sub_self, zero_mul] at e
      exact Fp.pow_ne_zero hc b e
  · intro h; rw [h, pow_zero']; exact ⟨X ^ b, (one_mul _).symm⟩

theorem linFactor_zero : linFactor (0 : Fp p) = X := by
  unfold linFactor; rw [C_zero]; cring

theorem critPt_ne_zero (s : Nat) (hs2 : 2 ≤ s) (hsp : s < p) : critPt p (s : Int) ≠ 0 := by
  intro h
  have h1 : critPt p ((1 : Nat) : Int) = 0 := critPt_one
  have := critical_points_distinct s 1 (by omega) hsp (Nat.le_refl 1) (by have := hp.prime.two_le; omega)
    (h.trans h1.symm)
  omega

/-- **Monomial criterion.** `z₁^{H-2pb} z₂^b` is admissible at weight `N` iff `r_1 ≤ b` and
`r_s = 0` for `2 ≤ s ≤ p-1`. -/
theorem monomial_admissible_iff (D M N H b : Nat) (hb : 2 * p * b ≤ H) :
    admissible p D M N (mono p (H - 2 * p * b) b) ↔
      rS p D M N H 1 ≤ b ∧ ∀ s, 2 ≤ s → s ≤ p - 1 → rS p D M N H s = 0 := by
  have h2 := hp.prime.two_le
  rw [admissible_iff]
  constructor
  · intro h
    have hall : ∀ s, 1 ≤ s → s ≤ p - 1 →
        (linFactor (critPt p (s : Int))) ^ rS p D M N H s ∣ (X : PolyF p) ^ b := by
      intro s h1 h2'
      have := h H _ (mem_csL.mpr ⟨s, h1, h2', rfl⟩)
      rwa [blk_mono H b H hb, ite_eq_left rfl] at this
    refine ⟨?_, fun s hs2 hsp => ?_⟩
    · have := hall 1 (Nat.le_refl 1) (by omega)
      rw [show critPt p ((1 : Nat) : Int) = 0 from critPt_one, linFactor_zero] at this
      exact (X_pow_dvd_X_pow_iff _ _).mp this
    · exact (linFactor_pow_dvd_X_pow_iff (critPt_ne_zero s hs2 (by omega)) _ _).mp
        (hall s (by omega) hsp)
  · intro ⟨h1, h2'⟩ H' cr hcr
    rw [blk_mono H b H' hb]
    by_cases hH : H' = H
    · subst hH
      rw [ite_eq_left rfl]
      obtain ⟨s, hs1, hsp, rfl⟩ := mem_csL.mp hcr
      by_cases hs : s = 1
      · subst hs
        show (linFactor (critPt p ((1 : Nat) : Int))) ^ _ ∣ _
        rw [show critPt p ((1 : Nat) : Int) = 0 from critPt_one, linFactor_zero]
        exact (X_pow_dvd_X_pow_iff _ _).mpr h1
      · show _ ∣ _
        exact (linFactor_pow_dvd_X_pow_iff (critPt_ne_zero s (by omega) (by omega)) _ _).mpr
          (h2' s (by omega) hsp)
    · rw [ite_eq_right hH]; exact dvd_zero _

/-- The Boolean admissibility test of `z₁^{H-2pb} z₂^b` used by `monoCount`. -/
def monoOK (p D M N H b : Nat) : Bool :=
  decide (rS p D M N H 1 ≤ b) && (List.range (p - 2)).all (fun i => rS p D M N H (i + 2) == 0)

omit hp in
theorem all_rS_iff (D M N H : Nat) :
    (List.range (p - 2)).all (fun i => rS p D M N H (i + 2) == 0) = true ↔
      ∀ s, 2 ≤ s → s ≤ p - 1 → rS p D M N H s = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h s hs2 hsp
    have hlt : s - 2 < p - 2 := by omega
    have := h (s - 2) (List.mem_range.mpr hlt)
    have e : s - 2 + 2 = s := by omega
    rw [e] at this
    exact Nat.eq_of_beq_eq_true this
  · intro h i hi
    have hi' := List.mem_range.mp hi
    have h1 : 2 ≤ i + 2 := by omega
    have h2 : i + 2 ≤ p - 1 := by omega
    have e := h (i + 2) h1 h2
    show (rS p D M N H (i + 2) == 0) = true
    rw [e]; exact Nat.beq_refl 0

/-- `monoOK` decides exactly the admissibility of the monomial. -/
theorem monoOK_iff (D M N H b : Nat) (hb : 2 * p * b ≤ H) :
    monoOK p D M N H b = true ↔ admissible p D M N (mono p (H - 2 * p * b) b) := by
  rw [monomial_admissible_iff D M N H b hb, ← all_rS_iff]
  unfold monoOK
  rw [Bool.and_eq_true, decide_eq_true_eq]

theorem nsum_indicator (r n : Nat) : nsum (fun b => if r ≤ b then 1 else 0) n = n - r := by
  induction n with
  | zero => exact (Nat.zero_sub r).symm
  | succ n ih =>
    show nsum _ n + (if r ≤ n then 1 else 0) = n + 1 - r
    rw [ih]
    by_cases h : r ≤ n
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega

theorem nsum_zero_fun (f : Nat → Nat) (n : Nat) (h : ∀ i, f i = 0) : nsum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show nsum f n + f n = 0; rw [ih, h]

omit hp in
/-- **`monoCount` counts admissible monomials** in block `(N, H)`: it is the number of
`b ≤ ⌊H/(2p)⌋` for which `z₁^{H-2pb} z₂^b` is admissible (by `monoOK_iff`). -/
theorem monoCount_eq (D M N H : Nat) :
    monoCount p D M N H = nsum (fun b => if monoOK p D M N H b = true then 1 else 0) (H / (2 * p) + 1) := by
  unfold monoCount monoOK
  cases hA : (List.range (p - 2)).all (fun i => rS p D M N H (i + 2) == 0) with
  | false =>
    rw [ite_eq_right (by decide)]
    apply Eq.symm; apply nsum_zero_fun; intro b
    rw [Bool.and_false]; exact ite_eq_right (by decide)
  | true =>
    rw [ite_eq_left rfl, ← nsum_indicator]
    apply congrArg (fun F => nsum F (H / (2 * p) + 1))
    funext b
    rw [Bool.and_true]
    by_cases h : rS p D M N H 1 ≤ b
    · rw [ite_eq_left h, ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (of_decide_eq_true e))]

end Monomials

/-! ## Cleared orders and witnesses -/

section Witness

/-- The cleared `u₀`-order `kN + A_k Q - wdeg f(U^k)` (meaningful for `f(U^k) ≠ 0`). -/
def clearedOrder (p D M N : Nat) [OddPrime p] (k : Int) (f : BiPoly (Fp p)) : Int :=
  poleBound p D M N k - (wdeg p (Fk p k f) : Int)

/-- The pole condition is nonnegativity of the cleared order. -/
theorem pole_condition_iff_clearedOrder {p : Nat} [OddPrime p] (D M N : Nat) (k : Int)
    (f : BiPoly (Fp p)) (hF : Fk p k f ≠ 0) :
    (wfilt p).P (poleBound p D M N k) (Fk p k f) ↔ 0 ≤ clearedOrder p D M N k f := by
  rw [wfiltW_iff_wdegW _ _ _ hF]
  unfold clearedOrder wdeg
  constructor
  · intro h; omega
  · intro h; omega

/-- The witness `x₀^{25} x₁³ x₂ - x₁^{13}` at `(N, H) = (65, 13)`, as `z₁³ z₂ - z₁^{13}`. -/
def witness523 : BiPoly (Fp 5) := z1 ^ 3 * z2 - z1 ^ 13

/-- **Cancellation witness at `(p, D, M) = (5, 2, 3)`.** The predicted dimension is `441`
against `431` individually admissible monomials; the witness has cleared orders
`0, 15, 30, 70, 20, 5, 15, 25` at `k = 1, 2, 3, 4, -1, -2, -3, -4`, while each of its two
terms has cleared order `-5` at `k = -1`. -/
theorem cancellation_witness_5_2_3 :
    predictedDim 5 2 3 = 441 ∧ monomialDim 5 2 3 = 431 ∧
    [1, 2, 3, 4, -1, -2, -3, -4].map (fun k => clearedOrder 5 2 3 65 k witness523) =
      [0, 15, 30, 70, 20, 5, 15, 25] ∧
    clearedOrder 5 2 3 65 (-1) (z1 ^ 3 * z2) = -5 ∧
    clearedOrder 5 2 3 65 (-1) (z1 ^ 13) = -5 := by
  set_option maxRecDepth 100000 in decide

theorem Fk_witness_ne_zero :
    [1, 2, 3, 4, -1, -2, -3, -4].all (fun k => decide (Fk 5 k witness523 ≠ 0)) = true ∧
    decide (Fk 5 (-1) (z1 ^ 3 * z2) ≠ 0) = true ∧ decide (Fk 5 (-1) (z1 ^ 13) ≠ 0) = true := by
  set_option maxRecDepth 100000 in decide

theorem admissible_of_orders {p : Nat} [OddPrime p] (D M N : Nat) (f : BiPoly (Fp p))
    (h : ∀ k : Int, k ≠ 0 → k.natAbs < p → Fk p k f = 0 ∨ 0 ≤ clearedOrder p D M N k f) :
    admissible p D M N f := by
  intro k hk0 hkp
  rcases h k hk0 hkp with h0 | h0
  · rw [h0]; exact (wfilt p).zero _
  · by_cases hF : Fk p k f = 0
    · rw [hF]; exact (wfilt p).zero _
    · exact (pole_condition_iff_clearedOrder D M N k f hF).mpr h0

theorem int_cases_lt5 (k : Int) (hk0 : k ≠ 0) (hkp : k.natAbs < 5) :
    k ∈ [1, 2, 3, 4, -1, -2, -3, -4] := by
  cases k with
  | ofNat n =>
    have hn : n < 5 := hkp
    match n, hn with
    | 0, _ => exact absurd rfl hk0
    | 1, _ => exact .head _
    | 2, _ => exact .tail _ (.head _)
    | 3, _ => exact .tail _ (.tail _ (.head _))
    | 4, _ => exact .tail _ (.tail _ (.tail _ (.head _)))
  | negSucc n =>
    have hn : n + 1 < 5 := hkp
    match n, hn with
    | 0, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    | 1, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    | 2, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    | 3, _ => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

/-- The witness is admissible at weight `65`, while neither of its terms is. -/
theorem witness_admissible :
    admissible 5 2 3 65 witness523 ∧ ¬ admissible 5 2 3 65 (z1 ^ 3 * z2) ∧
      ¬ admissible 5 2 3 65 (z1 ^ 13) := by
  obtain ⟨_, _, hord, h1, h2⟩ := cancellation_witness_5_2_3
  obtain ⟨_, hne1, hne2⟩ := Fk_witness_ne_zero
  refine ⟨admissible_of_orders 2 3 65 _ (fun k hk0 hkp => Or.inr ?_), ?_, ?_⟩
  · have hk := int_cases_lt5 k hk0 hkp
    have hmem := List.mem_map_of_mem (f := fun k => clearedOrder 5 2 3 65 k witness523) hk
    rw [hord] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e | e | e | e | e | e | e <;> rw [e] <;> decide
  · intro h
    have hc := (pole_condition_iff_clearedOrder 2 3 65 (-1) _ (of_decide_eq_true hne1)).mp
      (h (-1) (by decide) (by decide))
    rw [h1] at hc; exact absurd hc (by decide)
  · intro h
    have hc := (pole_condition_iff_clearedOrder 2 3 65 (-1) _ (of_decide_eq_true hne2)).mp
      (h (-1) (by decide) (by decide))
    rw [h2] at hc; exact absurd hc (by decide)

theorem lt_ceilQ_iff_pos (p : Nat) (hp0 : 0 < p) (x : Int) (j : Nat) :
    j < ceilQ p x ↔ (Q p : Int) * j < x := by
  unfold ceilQ
  rw [lt_toNat_iff]
  have hQ : (0 : Int) < (Q p : Int) := by unfold Q; exact Int.ofNat_lt.mpr (Nat.mul_pos hp0 hp0)
  constructor
  · intro h
    have h1 : (j : Int) + 1 ≤ (x + (Q p : Int) - 1) / (Q p : Int) := by omega
    have h2 := (Int.le_ediv_iff_mul_le hQ).mp h1
    rw [Int.add_mul, Int.one_mul, Int.mul_comm] at h2
    omega
  · intro h
    have h2 : ((j : Int) + 1) * (Q p : Int) ≤ x + (Q p : Int) - 1 := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm]; omega
    have := (Int.le_ediv_iff_mul_le hQ).mpr h2
    omega

theorem foldl_range_add (f : Nat → Nat) (n a : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) a = a + nsum f n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    show a + nsum f n + f n = a + (nsum f n + f n)
    omega

theorem le_nsum (f : Nat → Nat) (n j : Nat) (hj : j < n) : f j ≤ nsum f n := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    show f j ≤ nsum f n + f n
    by_cases h : j = n
    · subst h; omega
    · have := ih (by omega); omega

theorem nsum_zero_of_lt (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) : nsum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show nsum f n + f n = 0
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rS_zero_budget (p M s : Nat) (hs1 : 1 ≤ s) (hsp : s < p) : rS p 0 M 0 0 s = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have h := (lt_ceilQ_iff_pos p (by omega) _ 0).mp hpos
  have e1 : poleBound p 0 M 0 (s : Int) = 0 := by
    unfold poleBound budget budgetPos
    rw [ite_eq_left (by omega : (0 : Int) < (s : Int)), Int.natCast_zero, Int.mul_zero, Int.mul_zero,
      Int.zero_mul, Int.add_zero]
  have e2 : 0 ≤ poleBound p 0 M 0 ((s : Int) - p) := by
    unfold poleBound budget budgetNeg
    rw [ite_eq_right (by omega : ¬ (0 : Int) < (s : Int) - p), Int.natCast_zero, Int.mul_zero,
      Int.zero_add]
    have : (0 - ((s : Int) - p) * M) = ((p : Int) - s) * M := by cring
    rw [this]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  unfold Bs at h
  rw [e1, Int.min_def, Int.natCast_zero, Int.mul_zero, Int.mul_zero] at h
  split at h <;> omega

/-- `blockDim p 0 M 0 0 = 1`. -/
theorem blockDim_zero_budget (p M : Nat) : blockDim p 0 M 0 0 = 1 := by
  unfold blockDim rSum
  rw [foldl_range_add, nsum_zero_of_lt _ _ (fun i hi => rS_zero_budget p M (i + 1) (by omega)
    (by omega)), Nat.zero_div]

theorem rS_two_pos (p D M : Nat) (hp3 : 3 ≤ p) (hD : 1 ≤ D) : 1 ≤ rS p D M 0 0 2 := by
  show 0 < ceilQ p _
  apply (lt_ceilQ_iff_pos p (by omega) _ 0).mpr
  have e1 : poleBound p D M 0 ((2 : Nat) : Int) = -((D : Int) * (Q p : Int)) := by
    unfold poleBound budget budgetPos
    rw [ite_eq_left (by decide : (0 : Int) < ((2 : Nat) : Int))]
    show (2 : Int) * ((0 : Nat) : Int) + (1 - 2) * (D : Int) * (Q p : Int) = _
    rw [Int.natCast_zero]; cring
  have hDQ : (0 : Int) < (D : Int) * (Q p : Int) :=
    Int.mul_pos (by omega) (by unfold Q; exact Int.ofNat_lt.mpr (Nat.mul_pos (by omega) (by omega)))
  have hm := Int.min_le_left (poleBound p D M 0 ((2 : Nat) : Int))
    (poleBound p D M 0 (((2 : Nat) : Int) - p))
  unfold Bs
  rw [Int.natCast_zero, Int.mul_zero, Int.mul_zero]
  rw [e1] at hm
  omega

/-- `blockDim p D M 0 0 = 0` for `p ≥ 3` and `D ≥ 1`. -/
theorem blockDim_pos_budget (p D M : Nat) (hp3 : 3 ≤ p) (hD : 1 ≤ D) : blockDim p D M 0 0 = 0 := by
  unfold blockDim rSum
  rw [foldl_range_add, Nat.zero_div]
  have h1 := rS_two_pos p D M hp3 hD
  have h2 : rS p D M 0 0 2 ≤ nsum (fun i => rS p D M 0 0 (i + 1)) (p - 1) :=
    le_nsum (fun i => rS p D M 0 0 (i + 1)) (p - 1) 1 (by omega)
  omega

/-- **Census witnesses.** Predicted dimension against individually admissible monomials:
`(3,2,3)`: `122` vs `120`; `(3,3,5)`: `449` vs `396`; `(7,1,2)`: `496` vs `496`; and the
`(N, H) = (0, 0)` block has dimension `1` with zero budget and `0` when `D ≥ 1`. -/
theorem census_witnesses :
    (predictedDim 3 2 3 = 122 ∧ monomialDim 3 2 3 = 120) ∧
    (predictedDim 3 3 5 = 449 ∧ monomialDim 3 3 5 = 396) ∧
    (predictedDim 7 1 2 = 496 ∧ monomialDim 7 1 2 = 496) ∧
    (∀ p M : Nat, blockDim p 0 M 0 0 = 1) ∧
    (∀ p D M : Nat, 3 ≤ p → 1 ≤ D → blockDim p D M 0 0 = 0) := by
  refine ⟨?_, ?_, ?_, blockDim_zero_budget, blockDim_pos_budget⟩ <;>
    (set_option maxRecDepth 100000 in decide)

end Witness

end WittPoleSpectrum
