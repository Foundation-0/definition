import WittPoleSpectrum.FieldPoly

/-!
# Bivariate polynomials, weighted filtrations and gradings

`Poly (Poly R)`: outer variable `z₂ = X`, inner variable `z₁ = C X`.
-/

namespace WittPoleSpectrum
open CRing Poly

/-! ## Graded predicates -/

/-- An `Int`-indexed family of subsets closed under `0`, `+`, `-` and with
`P B₁ x → P B₂ y → P (B₁+B₂) (x*y)` (a filtration or a grading). -/
structure GPred (R : Type u) [CRing R] where
  P : Int → R → Prop
  zero : ∀ B, P B 0
  add : ∀ B x y, P B x → P B y → P B (x + y)
  neg : ∀ B x, P B x → P B (-x)
  mul : ∀ B₁ B₂ x y, P B₁ x → P B₂ y → P (B₁ + B₂) (x * y)

namespace GPred
variable {R : Type u} [CRing R]

theorem sub (Φ : GPred R) (B : Int) (x y : R) (hx : Φ.P B x) (hy : Φ.P B y) : Φ.P B (x - y) := by
  rw [sub_eq]; exact Φ.add B x (-y) hx (Φ.neg B y hy)

theorem congrB (Φ : GPred R) {B B' : Int} (h : B = B') {x : R} (hx : Φ.P B x) : Φ.P B' x := h ▸ hx

theorem pow (Φ : GPred R) (B : Int) (x : R) (hx : Φ.P B x) (h1 : Φ.P 0 1) (n : Nat) :
    Φ.P (n * B) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero']; exact Φ.congrB (by simp) h1
  | succ n ih =>
    rw [pow_succ]
    have := Φ.mul _ _ _ _ ih hx
    exact Φ.congrB (by rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]) this

theorem sumR_mem (Φ : GPred R) (B : Int) (f : Nat → R) (n : Nat) (h : ∀ i, i < n → Φ.P B (f i)) :
    Φ.P B (sumR f n) := by
  induction n with
  | zero => exact Φ.zero B
  | succ n ih =>
    exact Φ.add B _ _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-- Filtration base: `x = 0 ∨ 0 ≤ B`. -/
def filt (R : Type u) [CRing R] : GPred R where
  P B x := x = 0 ∨ 0 ≤ B
  zero _ := Or.inl rfl
  add B x y hx hy := by
    rcases hx with hx | hx
    · rw [hx, zero_add]; exact hy
    · exact Or.inr hx
  neg B x hx := by
    rcases hx with hx | hx
    · left; rw [hx, neg_zero]
    · exact Or.inr hx
  mul B₁ B₂ x y hx hy := by
    rcases hx with hx | hx
    · left; rw [hx, zero_mul]
    rcases hy with hy | hy
    · left; rw [hy, mul_zero]
    exact Or.inr (by omega)

/-- Grading base: `x = 0 ∨ B = 0`. -/
def grad (R : Type u) [CRing R] : GPred R where
  P B x := x = 0 ∨ B = 0
  zero _ := Or.inl rfl
  add B x y hx hy := by
    rcases hx with hx | hx
    · rw [hx, zero_add]; exact hy
    · exact Or.inr hx
  neg B x hx := by
    rcases hx with hx | hx
    · left; rw [hx, neg_zero]
    · exact Or.inr hx
  mul B₁ B₂ x y hx hy := by
    rcases hx with hx | hx
    · left; rw [hx, zero_mul]
    rcases hy with hy | hy
    · left; rw [hy, mul_zero]
    exact Or.inr (by omega)

end GPred

section Lift
variable {R : Type u} [CRing R] [DecidableEq R]

omit [DecidableEq R] in
theorem conv_mem (Φ : GPred R) (w B₁ B₂ : Int) (f g : Nat → R)
    (hf : ∀ n : Nat, Φ.P (B₁ - w * n) (f n)) (hg : ∀ n : Nat, Φ.P (B₂ - w * n) (g n)) (n : Nat) :
    Φ.P (B₁ + B₂ - w * n) (conv f g n) := by
  unfold conv
  apply Φ.sumR_mem
  intro i hi
  have e : ((n - i : Nat) : Int) = (n : Int) - i := Int.ofNat_sub (by omega)
  have := Φ.mul _ _ _ _ (hf i) (hg (n - i))
  exact Φ.congrB (by rw [e, Int.mul_sub]; omega) this

/-- Lift a graded predicate to polynomials, the variable having weight `w`. -/
def GPred.lift (Φ : GPred R) (w : Int) : GPred (Poly R) where
  P B f := ∀ n : Nat, Φ.P (B - w * n) (f.coeff n)
  zero B n := by rw [coeff_zero']; exact Φ.zero _
  add B f g hf hg n := by rw [coeff_add]; exact Φ.add _ _ _ (hf n) (hg n)
  neg B f hf n := by rw [coeff_neg]; exact Φ.neg _ _ (hf n)
  mul B₁ B₂ f g hf hg n := by rw [coeff_mul]; exact conv_mem Φ w B₁ B₂ _ _ hf hg n

theorem GPred.lift_C (Φ : GPred R) (w B : Int) (c : R) (hc : Φ.P B c) : (Φ.lift w).P B (C c) := by
  intro n
  rw [coeff_C]; unfold delta0
  split
  · next h => subst h; exact Φ.congrB (by simp) hc
  · exact Φ.zero _

theorem GPred.lift_X (Φ : GPred R) (w : Int) (h1 : Φ.P 0 1) : (Φ.lift w).P w (X : Poly R) := by
  intro n
  rw [coeff_X]
  split
  · next h => subst h; exact Φ.congrB (by simp) h1
  · exact Φ.zero _

theorem GPred.lift_coeff (Φ : GPred R) (w B : Int) (f : Poly R) (hf : (Φ.lift w).P B f) (n : Nat) :
    Φ.P (B - w * n) (f.coeff n) := hf n

/-- **Substitution lemma.** If `φ` maps `Φ_B` into `Ψ_B` and `x ∈ Ψ_w`, then `f ↦ f(x)` maps
`(Φ.lift w)_B` into `Ψ_B`. -/
theorem eval₂_mem {S : Type v} [CRing S] (Φ : GPred R) (Ψ : GPred S) (φ : RHom R S) (w : Int)
    (x : S) (hφ : ∀ B a, Φ.P B a → Ψ.P B (φ.toFun a)) (hx : Ψ.P w x) :
    ∀ B (f : Poly R), (Φ.lift w).P B f → Ψ.P B (eval₂ φ x f) := by
  have key : ∀ n B (f : Poly R), f.toList.length ≤ n → (Φ.lift w).P B f → Ψ.P B (eval₂ φ x f) := by
    intro n
    induction n with
    | zero =>
      intro B f hl _
      have : f = 0 := (eq_zero_iff f).mpr (List.eq_nil_of_length_eq_zero (by omega))
      rw [this, eval₂_zero]; exact Ψ.zero B
    | succ n ih =>
      intro B f hl hf
      by_cases h0 : f = 0
      · rw [h0, eval₂_zero]; exact Ψ.zero B
      rw [eq_C_add_X_mul f, eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
      apply Ψ.add
      · have h0' := hf 0
        simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero] at h0'
        exact hφ _ _ h0'
      · have ht : (Φ.lift w).P (B - w) f.tail := fun m => by
          rw [coeff_tail]; exact Φ.congrB (by rw [Int.natCast_succ, Int.mul_add]; omega) (hf (m + 1))
        exact Ψ.congrB (by omega) (Ψ.mul _ _ _ _ hx (ih (B - w) f.tail
          (by have := tail_lt f h0; omega) ht))
  intro B f hf
  exact key _ B f (Nat.le_refl _) hf

end Lift

/-! ## Coefficient maps -/

namespace Poly
variable {R : Type u} {S : Type v} [CRing R] [DecidableEq R] [CRing S] [DecidableEq S]

/-- Apply a ring homomorphism to every coefficient. -/
def map (ψ : RHom R S) (f : Poly R) : Poly S := eval₂ (Chom.comp ψ) X f

/-- `map` as a ring homomorphism. -/
def mapHom (ψ : RHom R S) : RHom (Poly R) (Poly S) := eval₂Hom (Chom.comp ψ) X

theorem coeff_map (ψ : RHom R S) (f : Poly R) (n : Nat) : (map ψ f).coeff n = ψ.toFun (f.coeff n) := by
  have key : ∀ m (f : Poly R), f.toList.length ≤ m → ∀ n, (map ψ f).coeff n = ψ.toFun (f.coeff n) := by
    intro m
    induction m with
    | zero =>
      intro f hl n
      have : f = 0 := (eq_zero_iff f).mpr (List.eq_nil_of_length_eq_zero (by omega))
      rw [this]
      show (eval₂ _ X 0).coeff n = _
      rw [eval₂_zero, coeff_zero', coeff_zero', ψ.map_zero]
    | succ m ih =>
      intro f hl n
      by_cases h0 : f = 0
      · rw [h0]; show (eval₂ _ X 0).coeff n = _
        rw [eval₂_zero, coeff_zero', coeff_zero', ψ.map_zero]
      have e : map ψ f = C (ψ.toFun (f.coeff 0)) + X * map ψ f.tail := by
        show eval₂ _ X f = _
        conv => lhs; rw [eq_C_add_X_mul f]
        rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]; rfl
      rw [e, coeff_add, coeff_C]
      cases n with
      | zero => rw [coeff_X_mul_zero]; simp [delta0]
      | succ n =>
        rw [coeff_X_mul_succ, ih f.tail (by have := tail_lt f h0; omega) n, coeff_tail]
        simp [delta0]
  exact key _ f (Nat.le_refl _) n

theorem map_C (ψ : RHom R S) (c : R) : map ψ (C c) = C (ψ.toFun c) := eval₂_C _ _ _
theorem map_X (ψ : RHom R S) : map ψ (X : Poly R) = X := eval₂_X _ _

end Poly

/-! ## Bivariate polynomials -/

section Bi
variable {R : Type u} [CRing R] [DecidableEq R]

/-- Bivariate polynomials `R[z₁][z₂]`. -/
abbrev BiPoly (R : Type u) [CRing R] [DecidableEq R] := Poly (Poly R)

/-- Inner variable `z₁`. -/
def z1 : BiPoly R := C X
/-- Outer variable `z₂`. -/
def z2 : BiPoly R := X

/-- Coefficient of `z₁^a z₂^b`. -/
def bcoeff (f : BiPoly R) (a b : Nat) : R := (f.coeff b).coeff a

/-- Constant embedding into bivariate polynomials. -/
def CC : RHom R (BiPoly R) := Chom.comp Chom

theorem CC_apply (c : R) : CC.toFun c = C (C c) := rfl

/-- Bivariate evaluation `f(s₁, s₂)` along `φ`. -/
def biEval {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) (f : BiPoly R) : S :=
  eval₂ (eval₂Hom φ s1) s2 f

/-- Bivariate evaluation as a ring homomorphism. -/
def biEvalHom {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) : RHom (BiPoly R) S :=
  eval₂Hom (eval₂Hom φ s1) s2

theorem biEval_CC {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) (c : R) :
    biEval φ s1 s2 (C (C c)) = φ.toFun c := by
  unfold biEval; rw [eval₂_C]; show eval₂ φ s1 (C c) = _; rw [eval₂_C]

theorem biEval_z1 {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) :
    biEval φ s1 s2 (z1 : BiPoly R) = s1 := by
  unfold biEval z1; rw [eval₂_C]; show eval₂ φ s1 X = _; rw [eval₂_X]

theorem biEval_z2 {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) :
    biEval φ s1 s2 (z2 : BiPoly R) = s2 := by
  unfold biEval z2; rw [eval₂_X]

/-- Homomorphisms out of `R[z₁][z₂]` agreeing on constants, `z₁`, `z₂` agree. -/
theorem bi_hom_ext {S : Type v} [CRing S] (Ψ₁ Ψ₂ : RHom (BiPoly R) S)
    (hC : ∀ c, Ψ₁.toFun (C (C c)) = Ψ₂.toFun (C (C c)))
    (h1 : Ψ₁.toFun z1 = Ψ₂.toFun z1) (h2 : Ψ₁.toFun z2 = Ψ₂.toFun z2) (f : BiPoly R) :
    Ψ₁.toFun f = Ψ₂.toFun f := by
  apply hom_ext Ψ₁ Ψ₂ _ h2
  intro g
  exact hom_ext (Ψ₁.comp Chom) (Ψ₂.comp Chom) hC h1 g

theorem biEval_comp {S : Type v} {T : Type w} [CRing S] [CRing T] (φ : RHom R S)
    (Θ : RHom S T) (s1 s2 : S) (f : BiPoly R) :
    Θ.toFun (biEval φ s1 s2 f) = biEval (Θ.comp φ) (Θ.toFun s1) (Θ.toFun s2) f := by
  have := bi_hom_ext (Θ.comp (biEvalHom φ s1 s2)) (biEvalHom (Θ.comp φ) (Θ.toFun s1) (Θ.toFun s2))
    (fun c => by
      show Θ.toFun (biEval φ s1 s2 (C (C c))) = biEval _ _ _ (C (C c))
      rw [biEval_CC, biEval_CC]; rfl)
    (by show Θ.toFun (biEval φ s1 s2 z1) = biEval _ _ _ z1; rw [biEval_z1, biEval_z1])
    (by show Θ.toFun (biEval φ s1 s2 z2) = biEval _ _ _ z2; rw [biEval_z2, biEval_z2]) f
  exact this

/-- Substituting into a substitution. -/
theorem biEval_subst {S : Type v} [CRing S] (φ : RHom R S) (s1 s2 : S) (g1 g2 : BiPoly R)
    (f : BiPoly R) :
    biEval φ s1 s2 (biEval CC g1 g2 f) = biEval φ (biEval φ s1 s2 g1) (biEval φ s1 s2 g2) f := by
  have hc := biEval_comp CC (biEvalHom φ s1 s2) g1 g2 f
  change biEval φ s1 s2 (biEval CC g1 g2 f) = _ at hc
  rw [hc]
  have := bi_hom_ext (biEvalHom ((biEvalHom φ s1 s2).comp CC) (biEval φ s1 s2 g1)
      (biEval φ s1 s2 g2)) (biEvalHom φ (biEval φ s1 s2 g1) (biEval φ s1 s2 g2))
    (fun c => by
      show biEval _ _ _ (C (C c)) = biEval _ _ _ (C (C c))
      rw [biEval_CC, biEval_CC]
      show biEval φ s1 s2 (C (C c)) = _
      rw [biEval_CC])
    (by show biEval _ _ _ z1 = biEval _ _ _ z1; rw [biEval_z1, biEval_z1])
    (by show biEval _ _ _ z2 = biEval _ _ _ z2; rw [biEval_z2, biEval_z2]) f
  exact this

/-- Evaluation at the variables is the identity. -/
theorem biEval_id (f : BiPoly R) : biEval CC z1 z2 f = f := by
  have := bi_hom_ext (biEvalHom CC z1 z2) (RHom.id _)
    (fun c => biEval_CC _ _ _ c) (biEval_z1 _ _ _) (biEval_z2 _ _ _) f
  exact this

theorem bcoeff_add (f g : BiPoly R) (a b : Nat) : bcoeff (f + g) a b = bcoeff f a b + bcoeff g a b := by
  unfold bcoeff; rw [coeff_add, coeff_add]

theorem bcoeff_zero (a b : Nat) : bcoeff (0 : BiPoly R) a b = 0 := by
  unfold bcoeff; rw [coeff_zero', coeff_zero']

theorem bcoeff_sumR (F : Nat → BiPoly R) (n a b : Nat) :
    bcoeff (sumR F n) a b = sumR (fun i => bcoeff (F i) a b) n := by
  induction n with
  | zero => exact bcoeff_zero a b
  | succ n ih => rw [sumR_succ, bcoeff_add, ih, sumR_succ]

theorem bi_ext {f g : BiPoly R} (h : ∀ a b, bcoeff f a b = bcoeff g a b) : f = g :=
  Poly.ext fun b => Poly.ext fun a => h a b

/-! ### Weighted filtration `(p, p²)` and grading `H = a + 2p b` -/

/-- Weighted-degree filtration on `R[z₁][z₂]` with weights `(w₁, w₂)`. -/
def wfiltW (R : Type u) [CRing R] [DecidableEq R] (w1 w2 : Int) : GPred (BiPoly R) :=
  ((GPred.filt R).lift w1).lift w2

theorem wfiltW_iff (w1 w2 B : Int) (f : BiPoly R) :
    (wfiltW R w1 w2).P B f ↔ ∀ a b, bcoeff f a b ≠ 0 → w1 * a + w2 * b ≤ B := by
  constructor
  · intro h a b hne
    rcases h b a with h1 | h1
    · exact absurd h1 hne
    · omega
  · intro h b a
    by_cases h0 : bcoeff f a b = 0
    · exact Or.inl h0
    · exact Or.inr (by have := h a b h0; omega)

/-- Grading on `R[z₁][z₂]` with weights `(w₁, w₂)`. -/
def gradW (R : Type u) [CRing R] [DecidableEq R] (w1 w2 : Int) : GPred (BiPoly R) :=
  ((GPred.grad R).lift w1).lift w2

theorem gradW_iff (w1 w2 H : Int) (f : BiPoly R) :
    (gradW R w1 w2).P H f ↔ ∀ a b, bcoeff f a b ≠ 0 → w1 * a + w2 * b = H := by
  constructor
  · intro h a b hne
    rcases h b a with h1 | h1
    · exact absurd h1 hne
    · omega
  · intro h b a
    by_cases h0 : bcoeff f a b = 0
    · exact Or.inl h0
    · exact Or.inr (by have := h a b h0; omega)

theorem wfiltW_mono (w1 w2 : Int) {B B' : Int} (hB : B ≤ B') (f : BiPoly R)
    (hf : (wfiltW R w1 w2).P B f) : (wfiltW R w1 w2).P B' f := by
  rw [wfiltW_iff] at hf ⊢
  intro a b h; have := hf a b h; omega

theorem wfiltW_one (w1 w2 : Int) : (wfiltW R w1 w2).P 0 1 := by
  rw [wfiltW_iff]; intro a b h
  unfold bcoeff at h; rw [coeff_one] at h; unfold delta0 at h
  split at h
  · next hb => subst hb; rw [coeff_one] at h; unfold delta0 at h
               split at h
               · next ha => subst ha; omega
               · exact absurd rfl h
  · rw [coeff_zero'] at h; exact absurd rfl h

theorem gradW_one (w1 w2 : Int) : (gradW R w1 w2).P 0 1 := by
  rw [gradW_iff]; intro a b h
  unfold bcoeff at h; rw [coeff_one] at h; unfold delta0 at h
  split at h
  · next hb => subst hb; rw [coeff_one] at h; unfold delta0 at h
               split at h
               · next ha => subst ha; simp
               · exact absurd rfl h
  · rw [coeff_zero'] at h; exact absurd rfl h

theorem wfiltW_CC (w1 w2 B : Int) (hB : 0 ≤ B) (c : R) : (wfiltW R w1 w2).P B (C (C c)) := by
  rw [wfiltW_iff]; intro a b h
  unfold bcoeff at h; rw [coeff_C] at h; unfold delta0 at h
  split at h
  · next hb => subst hb; rw [coeff_C] at h; unfold delta0 at h
               split at h
               · next ha => subst ha; simp; exact hB
               · exact absurd rfl h
  · rw [coeff_zero'] at h; exact absurd rfl h

theorem gradW_CC (w1 w2 : Int) (c : R) : (gradW R w1 w2).P 0 (C (C c)) := by
  rw [gradW_iff]; intro a b h
  unfold bcoeff at h; rw [coeff_C] at h; unfold delta0 at h
  split at h
  · next hb => subst hb; rw [coeff_C] at h; unfold delta0 at h
               split at h
               · next ha => subst ha; simp
               · exact absurd rfl h
  · rw [coeff_zero'] at h; exact absurd rfl h

theorem bcoeff_z1 (a b : Nat) : bcoeff (z1 : BiPoly R) a b = if a = 1 ∧ b = 0 then 1 else 0 := by
  unfold bcoeff z1; rw [coeff_C]; unfold delta0
  by_cases hb : b = 0
  · rw [ite_eq_left hb, coeff_X]
    by_cases ha : a = 1
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
  · rw [ite_eq_right hb, coeff_zero', ite_eq_right (fun h => hb h.2)]

theorem bcoeff_z2 (a b : Nat) : bcoeff (z2 : BiPoly R) a b = if a = 0 ∧ b = 1 then 1 else 0 := by
  unfold bcoeff z2; rw [coeff_X]
  by_cases hb : b = 1
  · rw [ite_eq_left hb, coeff_one]; unfold delta0
    by_cases ha : a = 0
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hb⟩]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1)]
  · rw [ite_eq_right hb, coeff_zero', ite_eq_right (fun h => hb h.2)]

theorem wfiltW_z1 (w1 w2 : Int) : (wfiltW R w1 w2).P w1 (z1 : BiPoly R) := by
  rw [wfiltW_iff]; intro a b h; rw [bcoeff_z1] at h
  split at h
  · next h' => obtain ⟨rfl, rfl⟩ := h'; omega
  · exact absurd rfl h

theorem wfiltW_z2 (w1 w2 : Int) : (wfiltW R w1 w2).P w2 (z2 : BiPoly R) := by
  rw [wfiltW_iff]; intro a b h; rw [bcoeff_z2] at h
  split at h
  · next h' => obtain ⟨rfl, rfl⟩ := h'; omega
  · exact absurd rfl h

theorem gradW_z1 (w1 w2 : Int) : (gradW R w1 w2).P w1 (z1 : BiPoly R) := by
  rw [gradW_iff]; intro a b h; rw [bcoeff_z1] at h
  split at h
  · next h' => obtain ⟨rfl, rfl⟩ := h'; simp
  · exact absurd rfl h

theorem gradW_z2 (w1 w2 : Int) : (gradW R w1 w2).P w2 (z2 : BiPoly R) := by
  rw [gradW_iff]; intro a b h; rw [bcoeff_z2] at h
  split at h
  · next h' => obtain ⟨rfl, rfl⟩ := h'; simp
  · exact absurd rfl h

/-- Substitution preserving a bivariate graded predicate. -/
theorem biEval_mem {S : Type v} [CRing S] [DecidableEq S] (Ψ : GPred (BiPoly S))
    (base : GPred R) (φ : RHom R (BiPoly S)) (w1 w2 : Int) (s1 s2 : BiPoly S)
    (hφ : ∀ B a, base.P B a → Ψ.P B (φ.toFun a)) (h1 : Ψ.P w1 s1) (h2 : Ψ.P w2 s2) :
    ∀ B (f : BiPoly R), ((base.lift w1).lift w2).P B f → Ψ.P B (biEval φ s1 s2 f) := by
  apply eval₂_mem (base.lift w1) Ψ (eval₂Hom φ s1) w2 s2 _ h2
  intro B g hg
  exact eval₂_mem base Ψ φ w1 s1 hφ h1 B g hg

end Bi
end WittPoleSpectrum

/-!
# Normalized `W₃` vectors, the exact power formula, the output shear and the slice equivalence

Over a commutative ring `S` of characteristic `p` (`intCast p = 0`), a normalized
length-3 Witt vector `(1, a, b) = 1 + V[a] + V²[b]` multiplies by
`(1,a₁,a₂)(1,b₁,b₂) = (1, a₁+b₁, a₂+b₂+a₁^p b₁^p - T(a₁,b₁))`, `T` the Witt carry polynomial
(the characteristic-`p` reduction of the ghost-component product).
-/

namespace WittPoleSpectrum
open CRing Poly

/-! ## Integer helpers -/

/-- `C(k,2) = k(k-1)/2` (exact). -/
def choose2 (k : Int) : Int := k * (k - 1) / 2

theorem two_dvd_mul_pred (k : Int) : (2 : Int) ∣ k * (k - 1) := by
  rcases Int.emod_two_eq k with h | h
  · have e : k = 2 * (k / 2) := by omega
    generalize k / 2 = m at e
    subst e
    exact ⟨m * (2 * m - 1), by cring⟩
  · have e : k = 2 * (k / 2) + 1 := by omega
    generalize k / 2 = m at e
    subst e
    exact ⟨(2 * m + 1) * m, by cring⟩

theorem two_mul_choose2 (k : Int) : 2 * choose2 k = k * (k - 1) :=
  Int.mul_ediv_cancel' (two_dvd_mul_pred k)

theorem choose2_succ (k : Int) : choose2 (k + 1) = choose2 k + k := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0)
  rw [Int.mul_add, two_mul_choose2, two_mul_choose2]; cring

theorem choose2_neg (k : Int) : choose2 (-k) = -choose2 k + k * k := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0)
  have : 2 * (-choose2 k + k * k) = -(2 * choose2 k) + 2 * (k * k) := by cring
  rw [this, two_mul_choose2, two_mul_choose2]; cring

theorem choose2_zero : choose2 0 = 0 := rfl

theorem carryInt_zero (p : Nat) (hp : IsPrime p) : carryInt p 0 = 0 := by
  unfold carryInt; rw [Int.zero_pow (by have := hp.pos; omega), Int.sub_self, Int.zero_ediv]

theorem carryInt_succ {p : Nat} (hp : IsPrime p) (k : Int) :
    carryInt p (k + 1) = carryInt p k - carryPoly p k 1 := by
  have hp0 : (p : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hp.pos)
  apply Int.eq_of_mul_eq_mul_left hp0
  rw [Int.mul_sub, mul_carryInt hp, mul_carryInt hp, p_mul_carryPoly_int hp]; cring

theorem carryInt_neg {p : Nat} (hp : IsOddPrime p) (k : Int) :
    carryInt p (-k) = -carryInt p k := by
  have hp0 : (p : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hp.1.pos)
  apply Int.eq_of_mul_eq_mul_left hp0
  rw [mul_carryInt hp.1, Int.mul_neg, mul_carryInt hp.1, neg_pow_odd hp.2]; cring

theorem carryPoly_int_one_neg {p : Nat} (hp : IsOddPrime p) : carryPoly p (1 : Int) (-1) = 0 := by
  have hp0 : (p : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hp.1.pos)
  apply Int.eq_of_mul_eq_mul_left hp0
  have := p_mul_carryPoly (R := Int) hp.1 1 (-1)
  rw [intCast_int] at this
  rw [this, neg_pow_odd hp.2, CRing.one_pow, show (1 : Int) + -1 = 0 from rfl,
    Int.zero_pow (by have := hp.1.pos; omega)]
  rfl

theorem carryPoly_int_neg_one {p : Nat} (hp : IsOddPrime p) : carryPoly p (-1 : Int) 1 = 0 := by
  have hp0 : (p : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hp.1.pos)
  apply Int.eq_of_mul_eq_mul_left hp0
  have := p_mul_carryPoly (R := Int) hp.1 (-1) 1
  rw [intCast_int] at this
  rw [this, neg_pow_odd hp.2, CRing.one_pow, show (-1 : Int) + 1 = 0 from rfl,
    Int.zero_pow (by have := hp.1.pos; omega)]
  rfl

/-! ## Characteristic `p` -/

section CharP
variable {S : Type u} [CRing S]

/-- Fermat in characteristic `p`: `(k : S)^p = k`. -/
theorem intCast_pow_char {p : Nat} (hp : IsPrime p) (hchar : (intCast (p : Int) : S) = 0) (k : Int) :
    (intCast k : S) ^ p = intCast k := by
  rw [← intCast_pow]
  have h := mul_carryInt hp k
  have : k ^ p = k - (p : Int) * carryInt p k := by rw [h]; cring
  rw [this, intCast_sub, intCast_mul, hchar]; cring

theorem carryPoly_zero_right (p : Nat) (a : S) : carryPoly p a 0 = 0 := by
  unfold carryPoly
  apply sumR_zero_fun
  intro i hi
  rw [zero_pow_pos (by omega), mul_zero]

theorem carryPoly_zero_left (p : Nat) (b : S) : carryPoly p 0 b = 0 := by
  unfold carryPoly
  apply sumR_zero_fun
  intro i _
  rw [zero_pow, mul_zero, zero_mul]

theorem carryPoly_neg_right {p : Nat} (hp : IsOddPrime p) (a : S) : carryPoly p a (-a) = 0 := by
  have h := carryPoly_homog p a (1 : S) (-1)
  rw [mul_one', show a * -1 = -a by cring] at h
  rw [h, show (1 : S) = intCast 1 from one_eq, show (-intCast 1 : S) = intCast (-1) from
    (intCast_neg 1).symm, ← intCast_carryPoly, carryPoly_int_one_neg hp, intCast_zero, mul_zero]

theorem carryPoly_neg_left {p : Nat} (hp : IsOddPrime p) (a : S) : carryPoly p (-a) a = 0 := by
  have h := carryPoly_homog p a (-1 : S) 1
  rw [mul_one', show a * -1 = -a by cring] at h
  rw [h, show (1 : S) = intCast 1 from one_eq, show (-intCast 1 : S) = intCast (-1) from
    (intCast_neg 1).symm, ← intCast_carryPoly, carryPoly_int_neg_one hp, intCast_zero, mul_zero]

theorem RHom.map_carryPoly {T : Type v} [CRing T] (ψ : RHom S T) (p : Nat) (a b : S) :
    ψ.toFun (carryPoly p a b) = carryPoly p (ψ.toFun a) (ψ.toFun b) := by
  unfold carryPoly
  rw [ψ.map_sumR]
  apply sumR_congr
  intro i _
  rw [ψ.map_mul, ψ.map_mul, ψ.map_intCast, ψ.map_pow, ψ.map_pow]

end CharP

/-! ## Normalized `W₃` vectors -/

/-- The normalized Witt vector `(1, d1, d2)`. -/
structure NVec (S : Type u) where
  d1 : S
  d2 : S

section NV
variable {S : Type u} [CRing S]

/-- The unit `(1, 0, 0)`. -/
def nOne : NVec S := ⟨0, 0⟩

/-- Product of normalized vectors in `W₃` of a characteristic-`p` ring. -/
def nmul (p : Nat) (U V : NVec S) : NVec S :=
  ⟨U.d1 + V.d1, U.d2 + V.d2 + U.d1 ^ p * V.d1 ^ p - carryPoly p U.d1 V.d1⟩

/-- Inverse of a normalized vector (odd `p`). -/
def ninv (p : Nat) (U : NVec S) : NVec S := ⟨-U.d1, -U.d2 + U.d1 ^ (2 * p)⟩

/-- Natural powers. -/
def npowN (p : Nat) (U : NVec S) : Nat → NVec S
  | 0 => nOne
  | n + 1 => nmul p (npowN p U n) U

/-- Integer powers `U^k` (`k < 0` through the inverse). -/
def w3Pow (p : Nat) (U : NVec S) : Int → NVec S
  | Int.ofNat n => npowN p U n
  | Int.negSucc n => ninv p (npowN p U (n + 1))

/-- Apply a ring homomorphism digitwise. -/
def nmap {T : Type v} [CRing T] (ψ : RHom S T) (U : NVec S) : NVec T := ⟨ψ.toFun U.d1, ψ.toFun U.d2⟩

omit [CRing S] in
theorem NVec.ext' {U V : NVec S} (h1 : U.d1 = V.d1) (h2 : U.d2 = V.d2) : U = V := by
  cases U; cases V; cases h1; cases h2; rfl

theorem nmul_one {p : Nat} (hp : 0 < p) (U : NVec S) : nmul p U nOne = U := by
  apply NVec.ext'
  · show U.d1 + 0 = U.d1; rw [add_zero']
  · show U.d2 + 0 + U.d1 ^ p * 0 ^ p - carryPoly p U.d1 0 = U.d2
    rw [carryPoly_zero_right, zero_pow_pos hp]; cring

theorem nmul_ninv {p : Nat} (hp : IsOddPrime p) (U : NVec S) : nmul p U (ninv p U) = nOne := by
  apply NVec.ext'
  · show U.d1 + -U.d1 = 0; exact add_neg' _
  · show U.d2 + (-U.d2 + U.d1 ^ (2 * p)) + U.d1 ^ p * (-U.d1) ^ p - carryPoly p U.d1 (-U.d1) = 0
    rw [carryPoly_neg_right hp, neg_pow_odd hp.2, Nat.mul_comm 2 p, pow_mul]; cring

theorem ninv_nmul {p : Nat} (hp : IsOddPrime p) (U : NVec S) : nmul p (ninv p U) U = nOne := by
  apply NVec.ext'
  · show -U.d1 + U.d1 = 0; exact neg_add' _
  · show -U.d2 + U.d1 ^ (2 * p) + U.d2 + (-U.d1) ^ p * U.d1 ^ p - carryPoly p (-U.d1) U.d1 = 0
    rw [carryPoly_neg_left hp, neg_pow_odd hp.2, Nat.mul_comm 2 p, pow_mul]; cring

theorem nmap_nmul {T : Type v} [CRing T] (ψ : RHom S T) (p : Nat) (U V : NVec S) :
    nmap ψ (nmul p U V) = nmul p (nmap ψ U) (nmap ψ V) := by
  apply NVec.ext'
  · exact ψ.map_add _ _
  · show ψ.toFun (U.d2 + V.d2 + U.d1 ^ p * V.d1 ^ p - carryPoly p U.d1 V.d1) = _
    rw [ψ.map_sub, ψ.map_add, ψ.map_add, ψ.map_mul, ψ.map_pow, ψ.map_pow, RHom.map_carryPoly]; rfl

theorem nmap_ninv {T : Type v} [CRing T] (ψ : RHom S T) (p : Nat) (U : NVec S) :
    nmap ψ (ninv p U) = ninv p (nmap ψ U) := by
  apply NVec.ext'
  · exact ψ.map_neg _
  · show ψ.toFun (-U.d2 + U.d1 ^ (2 * p)) = _
    rw [ψ.map_add, ψ.map_neg, ψ.map_pow]; rfl

theorem nmap_npowN {T : Type v} [CRing T] (ψ : RHom S T) (p : Nat) (U : NVec S) (n : Nat) :
    nmap ψ (npowN p U n) = npowN p (nmap ψ U) n := by
  induction n with
  | zero => apply NVec.ext' <;> exact ψ.map_zero
  | succ n ih => show nmap ψ (nmul p _ U) = _; rw [nmap_nmul, ih]; rfl

theorem nmap_w3Pow {T : Type v} [CRing T] (ψ : RHom S T) (p : Nat) (U : NVec S) (k : Int) :
    nmap ψ (w3Pow p U k) = w3Pow p (nmap ψ U) k := by
  cases k with
  | ofNat n => exact nmap_npowN ψ p U n
  | negSucc n => show nmap ψ (ninv p _) = _; rw [nmap_ninv, nmap_npowN]; rfl

/-- Formula for the right-hand side. -/
def powFormula (p : Nat) (U : NVec S) (k : Int) : NVec S :=
  ⟨intCast k * U.d1, intCast k * U.d2 + intCast (choose2 k) * U.d1 ^ (2 * p) +
    intCast (carryInt p k) * U.d1 ^ p⟩

theorem npowN_formula {p : Nat} (hp : IsOddPrime p) (hchar : (intCast (p : Int) : S) = 0)
    (U : NVec S) (n : Nat) : npowN p U n = powFormula p U n := by
  induction n with
  | zero =>
    apply NVec.ext'
    · show (0 : S) = intCast ((0 : Nat) : Int) * U.d1
      rw [Int.natCast_zero, intCast_zero, zero_mul]
    · show (0 : S) = intCast ((0 : Nat) : Int) * U.d2 + intCast (choose2 ((0 : Nat) : Int)) * _ +
        intCast (carryInt p ((0 : Nat) : Int)) * _
      rw [Int.natCast_zero, choose2_zero, carryInt_zero p hp.1, intCast_zero]; cring
  | succ n ih =>
    show nmul p (npowN p U n) U = _
    rw [ih]
    apply NVec.ext'
    · show intCast (n : Int) * U.d1 + U.d1 = intCast ((n + 1 : Nat) : Int) * U.d1
      rw [intCast_natCast_succ]; cring
    · show intCast (n : Int) * U.d2 + intCast (choose2 n) * U.d1 ^ (2 * p) +
          intCast (carryInt p n) * U.d1 ^ p + U.d2 + (intCast (n : Int) * U.d1) ^ p * U.d1 ^ p -
          carryPoly p (intCast (n : Int) * U.d1) U.d1 =
        intCast ((n + 1 : Nat) : Int) * U.d2 + intCast (choose2 ((n + 1 : Nat) : Int)) * U.d1 ^ (2 * p) +
          intCast (carryInt p ((n + 1 : Nat) : Int)) * U.d1 ^ p
      rw [carryPoly_scale_left, mul_pow, intCast_pow_char hp.1 hchar, Int.natCast_add,
        Int.natCast_one, choose2_succ, carryInt_succ hp.1, intCast_add, intCast_add, intCast_sub,
        intCast_one, Nat.mul_comm 2 p, pow_mul]
      cring

/-- **Exact `W₃` normalized power formula** (every integer `k`, odd `p`, characteristic `p`):
`(1, z₁, z₂)^k = (1, k z₁, k z₂ + C(k,2) z₁^{2p} + ((k - k^p)/p) z₁^p)`. -/
theorem w3_normalized_pow_formula {p : Nat} (hp : IsOddPrime p) {S : Type u} [CRing S]
    (hchar : (intCast (p : Int) : S) = 0) (U : NVec S) (k : Int) :
    w3Pow p U k = ⟨intCast k * U.d1, intCast k * U.d2 + intCast (choose2 k) * U.d1 ^ (2 * p) +
      intCast (carryInt p k) * U.d1 ^ p⟩ := by
  cases k with
  | ofNat n => exact npowN_formula hp hchar U n
  | negSucc n =>
    show ninv p (npowN p U (n + 1)) = _
    rw [npowN_formula hp hchar]
    unfold powFormula ninv
    apply NVec.ext'
    · show -(intCast ((n + 1 : Nat) : Int) * U.d1) = intCast (Int.negSucc n) * U.d1
      rw [Int.negSucc_eq, intCast_neg, ← Int.natCast_one, ← Int.natCast_add]; cring
    · show -(intCast ((n + 1 : Nat) : Int) * U.d2 + intCast (choose2 ((n + 1 : Nat) : Int)) *
          U.d1 ^ (2 * p) + intCast (carryInt p ((n + 1 : Nat) : Int)) * U.d1 ^ p) +
          (intCast ((n + 1 : Nat) : Int) * U.d1) ^ (2 * p) = _
      have e : Int.negSucc n = -((n + 1 : Nat) : Int) := by rw [Int.negSucc_eq]; rfl
      rw [e, choose2_neg, carryInt_neg hp, intCast_neg, intCast_add, intCast_neg, intCast_neg,
        intCast_mul, mul_pow, Nat.mul_comm 2 p, pow_mul, pow_mul, intCast_pow_char hp.1 hchar]
      cring

/-- `U^k · U^{-k} = 1`. -/
theorem w3Pow_mul_neg {p : Nat} (hp : IsOddPrime p) (U : NVec S) (k : Int) :
    nmul p (w3Pow p U k) (w3Pow p U (-k)) = nOne := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact nmul_one hp.1.pos nOne
    | succ n => exact nmul_ninv hp _
  | negSucc n => exact ninv_nmul hp _

/-- `(UV)^k = U^k V^k` in characteristic `p` (Frobenius). -/
theorem w3Pow_nmul {p : Nat} (hp : IsOddPrime p) (hchar : (intCast (p : Int) : S) = 0)
    (U V : NVec S) (k : Int) :
    w3Pow p (nmul p U V) k = nmul p (w3Pow p U k) (w3Pow p V k) := by
  rw [w3_normalized_pow_formula hp hchar, w3_normalized_pow_formula hp hchar,
    w3_normalized_pow_formula hp hchar]
  apply NVec.ext'
  · show intCast k * (U.d1 + V.d1) = intCast k * U.d1 + intCast k * V.d1; cring
  · show intCast k * (U.d2 + V.d2 + U.d1 ^ p * V.d1 ^ p - carryPoly p U.d1 V.d1) +
        intCast (choose2 k) * (U.d1 + V.d1) ^ (2 * p) + intCast (carryInt p k) * (U.d1 + V.d1) ^ p =
      intCast k * U.d2 + intCast (choose2 k) * U.d1 ^ (2 * p) + intCast (carryInt p k) * U.d1 ^ p +
        (intCast k * V.d2 + intCast (choose2 k) * V.d1 ^ (2 * p) + intCast (carryInt p k) * V.d1 ^ p) +
        (intCast k * U.d1) ^ p * (intCast k * V.d1) ^ p -
        carryPoly p (intCast k * U.d1) (intCast k * V.d1)
    have hk2 : (intCast k : S) * intCast k = intCast k + 2 * intCast (choose2 k) := by
      rw [← intCast_mul, show (2 : S) = intCast 2 from ofNat_eq 2, ← intCast_mul, ← intCast_add,
        two_mul_choose2]; congr 1; cring
    rw [carryPoly_homog, mul_pow, mul_pow, intCast_pow_char hp.1 hchar, Nat.mul_comm 2 p, pow_mul,
      pow_mul, pow_mul, frobenius hp.1 hchar]
    have : (intCast k : S) * U.d1 ^ p * (intCast k * V.d1 ^ p) =
        (intCast k * intCast k) * (U.d1 ^ p * V.d1 ^ p) := by cring
    rw [this, hk2]; cring

/-- The explicit normalized `k`-th root of `W`, given an inverse `κ` of `k`. -/
def nroot (p : Nat) (k : Int) (κ : S) (W : NVec S) : NVec S :=
  ⟨κ * W.d1, κ * (W.d2 - intCast (choose2 k) * (κ * W.d1) ^ (2 * p) -
    intCast (carryInt p k) * (κ * W.d1) ^ p)⟩

/-- `B^k = W` for the explicit root (triangular back-substitution). -/
theorem nroot_pow {p : Nat} (hp : IsOddPrime p) (hchar : (intCast (p : Int) : S) = 0)
    (k : Int) (κ : S) (hκ : intCast k * κ = 1) (W : NVec S) : w3Pow p (nroot p k κ W) k = W := by
  rw [w3_normalized_pow_formula hp hchar]
  apply NVec.ext'
  · show intCast k * (κ * W.d1) = W.d1
    rw [← mul_assoc, hκ, one_mul]
  · show intCast k * (κ * (W.d2 - intCast (choose2 k) * (κ * W.d1) ^ (2 * p) -
        intCast (carryInt p k) * (κ * W.d1) ^ p)) + intCast (choose2 k) * (κ * W.d1) ^ (2 * p) +
        intCast (carryInt p k) * (κ * W.d1) ^ p = W.d2
    rw [← mul_assoc (intCast k), hκ, one_mul]; cring

end NV

/-! ## The map `𝔽_p → S` in characteristic `p` -/

section FpHom
variable {p : Nat} [hpP : PrimeP p] {S : Type u} [CRing S]

omit hpP in
theorem intCast_emod_char (hchar : (intCast (p : Int) : S) = 0) (z : Int) :
    (intCast (z % p) : S) = intCast z := by
  have : z % p = z - (p : Int) * (z / p) := Int.emod_def z p
  rw [this, intCast_sub, intCast_mul, hchar, zero_mul]; cring

/-- The canonical ring homomorphism `𝔽_p → S` in characteristic `p`. -/
def fpHom (hchar : (intCast (p : Int) : S) = 0) : RHom (Fp p) S where
  toFun c := intCast (c.val : Int)
  map_add a b := by
    show intCast (((Fp.ofInt ((a.val : Int) + b.val) : Fp p)).val : Int) = _
    rw [Fp.val_ofInt, intCast_emod_char hchar, intCast_add]
  map_mul a b := by
    show intCast (((Fp.ofInt ((a.val : Int) * b.val) : Fp p)).val : Int) = _
    rw [Fp.val_ofInt, intCast_emod_char hchar, intCast_mul]
  map_intCast z := by
    show intCast (((Fp.ofInt z : Fp p)).val : Int) = _
    rw [Fp.val_ofInt, intCast_emod_char hchar]

theorem intCast_char_Fp : (intCast (p : Int) : Fp p) = 0 := Fp.char_eq_zero

end FpHom


/-! ## Bivariate evaluation as a ring map -/

section BiEvalLemmas
variable {R : Type u} [CRing R] [DecidableEq R] {S : Type v} [CRing S]

theorem biEval_add (φ : RHom R S) (s1 s2 : S) (f g : BiPoly R) :
    biEval φ s1 s2 (f + g) = biEval φ s1 s2 f + biEval φ s1 s2 g := (biEvalHom φ s1 s2).map_add f g
theorem biEval_mul (φ : RHom R S) (s1 s2 : S) (f g : BiPoly R) :
    biEval φ s1 s2 (f * g) = biEval φ s1 s2 f * biEval φ s1 s2 g := (biEvalHom φ s1 s2).map_mul f g
theorem biEval_sub (φ : RHom R S) (s1 s2 : S) (f g : BiPoly R) :
    biEval φ s1 s2 (f - g) = biEval φ s1 s2 f - biEval φ s1 s2 g := (biEvalHom φ s1 s2).map_sub f g
theorem biEval_neg (φ : RHom R S) (s1 s2 : S) (f : BiPoly R) :
    biEval φ s1 s2 (-f) = -biEval φ s1 s2 f := (biEvalHom φ s1 s2).map_neg f
theorem biEval_pow (φ : RHom R S) (s1 s2 : S) (f : BiPoly R) (n : Nat) :
    biEval φ s1 s2 (f ^ n) = biEval φ s1 s2 f ^ n := (biEvalHom φ s1 s2).map_pow f n
theorem biEval_intCast (φ : RHom R S) (s1 s2 : S) (z : Int) :
    biEval φ s1 s2 (intCast z : BiPoly R) = intCast z := (biEvalHom φ s1 s2).map_intCast z
theorem biEval_zero (φ : RHom R S) (s1 s2 : S) :
    biEval φ s1 s2 (0 : BiPoly R) = 0 := (biEvalHom φ s1 s2).map_zero

theorem CC_intCast (z : Int) : (C (C (intCast z : R)) : BiPoly R) = intCast z := CC.map_intCast z

end BiEvalLemmas

/-! ## Computable weighted degree -/

section WDeg
variable {R : Type u} [CRing R] [DecidableEq R]

/-- Largest `w₁ (a₀+i) + base` over nonzero entries `i` of a coefficient list (`0` if none). -/
def innerDeg (w1 base : Nat) : Nat → List R → Nat
  | _, [] => 0
  | a, c :: cs => max (if c = 0 then 0 else w1 * a + base) (innerDeg w1 base (a + 1) cs)

/-- Largest weighted degree over the rows `b₀, b₀+1, …` of a bivariate coefficient list. -/
def outerDeg (w1 w2 : Nat) : Nat → List (Poly R) → Nat
  | _, [] => 0
  | b, g :: gs => max (innerDeg w1 (w2 * b) 0 g.toList) (outerDeg w1 w2 (b + 1) gs)

/-- Weighted degree with weights `(w₁, w₂)`: `max (w₁ a + w₂ b)` over the support (`0` for `0`). -/
def wdegW (w1 w2 : Nat) (f : BiPoly R) : Nat := outerDeg w1 w2 0 f.toList

theorem innerDeg_le_iff (w1 base B : Nat) (l : List R) (a0 : Nat) :
    innerDeg w1 base a0 l ≤ B ↔ ∀ i, cf l i ≠ 0 → w1 * (a0 + i) + base ≤ B := by
  induction l generalizing a0 with
  | nil => exact ⟨fun _ i h => absurd (cf_nil i) h, fun _ => Nat.zero_le _⟩
  | cons c cs ih =>
    show max _ _ ≤ B ↔ _
    rw [Nat.max_le, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero =>
        have hc : c ≠ 0 := hi
        rw [ite_eq_right hc] at h1; rw [Nat.add_zero]; exact h1
      | succ i =>
        have := h2 i hi
        rw [show a0 + (i + 1) = a0 + 1 + i by omega]; exact this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc : c = 0
        · rw [ite_eq_left hc]; exact Nat.zero_le _
        · rw [ite_eq_right hc]; have := h 0 hc; rw [Nat.add_zero] at this; exact this
      · have := h (i + 1) hi; rw [show a0 + 1 + i = a0 + (i + 1) by omega]; exact this

theorem outerDeg_le_iff (w1 w2 B : Nat) (l : List (Poly R)) (b0 : Nat) :
    outerDeg w1 w2 b0 l ≤ B ↔ ∀ a b, (cf l b).coeff a ≠ 0 → w1 * a + w2 * (b0 + b) ≤ B := by
  induction l generalizing b0 with
  | nil =>
    refine ⟨fun _ a b h => absurd ?_ h, fun _ => Nat.zero_le _⟩
    rw [cf_nil]; exact coeff_zero' a
  | cons g gs ih =>
    show max _ _ ≤ B ↔ _
    rw [Nat.max_le, ih, innerDeg_le_iff]
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      cases b with
      | zero =>
        have := h1 a hab; rw [Nat.zero_add] at this; rw [Nat.add_zero]; exact this
      | succ b =>
        have := h2 a b hab; rw [show b0 + (b + 1) = b0 + 1 + b by omega]; exact this
    · intro h
      refine ⟨fun i hi => ?_, fun a b hab => ?_⟩
      · have := h i 0 hi; rw [Nat.add_zero] at this; rw [Nat.zero_add]; exact this
      · have := h a (b + 1) hab; rw [show b0 + 1 + b = b0 + (b + 1) by omega]; exact this

/-- `wdegW f ≤ B` iff every monomial in the support has weighted degree `≤ B`. -/
theorem wdegW_le_iff (w1 w2 B : Nat) (f : BiPoly R) :
    wdegW w1 w2 f ≤ B ↔ ∀ a b, bcoeff f a b ≠ 0 → w1 * a + w2 * b ≤ B := by
  unfold wdegW; rw [outerDeg_le_iff]
  constructor
  · intro h a b hab; have := h a b hab; rw [Nat.zero_add] at this; exact this
  · intro h a b hab; rw [Nat.zero_add]; exact h a b hab

theorem eq_zero_of_bcoeff (f : BiPoly R) (h : ∀ a b, bcoeff f a b = 0) : f = 0 :=
  bi_ext fun a b => by rw [h, bcoeff_zero]

/-- For `f ≠ 0`, membership in the weighted filtration at any integer level is `wdegW f ≤ B`. -/
theorem wfiltW_iff_wdegW (w1 w2 : Nat) (f : BiPoly R) (hf : f ≠ 0) (B : Int) :
    (wfiltW R w1 w2).P B f ↔ (wdegW w1 w2 f : Int) ≤ B := by
  rw [wfiltW_iff]
  constructor
  · intro h
    by_cases hB : 0 ≤ B
    · have e : B = (B.toNat : Int) := (Int.toNat_of_nonneg hB).symm
      rw [e]; apply Int.ofNat_le.mpr; rw [wdegW_le_iff]
      intro a b hab
      have := h a b hab; omega
    · exfalso; apply hf; apply eq_zero_of_bcoeff
      intro a b
      by_cases h0 : bcoeff f a b = 0
      · exact h0
      · have := h a b h0
        have : (0 : Int) ≤ (w1 : Int) * a + (w2 : Int) * b :=
          Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        omega
  · intro h a b hab
    have := (wdegW_le_iff w1 w2 _ f).mp (Nat.le_refl _) a b hab
    have : ((w1 * a + w2 * b : Nat) : Int) ≤ (wdegW w1 w2 f : Int) := Int.ofNat_le.mpr this
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at this
    omega

theorem wfiltW_wdegW (w1 w2 : Nat) (f : BiPoly R) : (wfiltW R w1 w2).P (wdegW w1 w2 f) f := by
  rw [wfiltW_iff]; intro a b hab
  have := (wdegW_le_iff w1 w2 _ f).mp (Nat.le_refl _) a b hab
  have : ((w1 * a + w2 * b : Nat) : Int) ≤ (wdegW w1 w2 f : Int) := Int.ofNat_le.mpr this
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at this
  exact this

theorem wdegW_le_of_wfiltW (w1 w2 : Nat) (f : BiPoly R) (B : Nat)
    (h : (wfiltW R w1 w2).P B f) : wdegW w1 w2 f ≤ B := by
  rw [wdegW_le_iff]; intro a b hab
  rw [wfiltW_iff] at h
  have := h a b hab
  have e : ((w1 * a + w2 * b : Nat) : Int) ≤ (B : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; exact this
  exact Int.ofNat_le.mp e

end WDeg

/-! ## The generic normalized vector, the output shear and the carry removal -/

section Generic
variable {p : Nat} [hp : OddPrime p]

theorem charBi : (intCast (p : Int) : BiPoly (Fp p)) = 0 := by
  rw [← CC_intCast, Fp.char_eq_zero]; rfl

/-- The generic normalized vector `U = (1, z₁, z₂)`. -/
def Ugen : NVec (BiPoly (Fp p)) := ⟨z1, z2⟩

/-- `F_k = f(U^k)`: `f` evaluated at the two higher digits of `U^k`. -/
def Fk (p : Nat) [OddPrime p] (k : Int) (f : BiPoly (Fp p)) : BiPoly (Fp p) :=
  biEval CC (w3Pow p Ugen k).d1 (w3Pow p Ugen k).d2 f

/-- The carry-free triangular substitution
`φ_k(f) = f(k z₁, k z₂ + C(k,2) z₁^{2p})`. -/
def phiK (p : Nat) [OddPrime p] (k : Int) (f : BiPoly (Fp p)) : BiPoly (Fp p) :=
  biEval CC (intCast k * z1) (intCast k * z2 + intCast (choose2 k) * z1 ^ (2 * p)) f

/-- The output shear `z₂ ↦ z₂ + α z₁^p`. -/
def shear (p : Nat) [OddPrime p] (α : Fp p) (F : BiPoly (Fp p)) : BiPoly (Fp p) :=
  biEval CC z1 (z2 + C (C α) * z1 ^ p) F

/-- The shear coefficient `-c_k / k`, with `c_k = (k - k^p)/p`. -/
def shearCoef (p : Nat) [OddPrime p] (k : Int) : Fp p :=
  -(intCast (carryInt p k)) * Fp.inv (intCast k)

/-- The `(p, p²)` weighted degree. -/
def wdeg (p : Nat) [OddPrime p] (f : BiPoly (Fp p)) : Nat := wdegW p (p * p) f

/-- The `(p, p²)` weighted filtration. -/
abbrev wfilt (p : Nat) [OddPrime p] : GPred (BiPoly (Fp p)) := wfiltW (Fp p) p ((p * p : Nat) : Int)

theorem Fk_eq (k : Int) (f : BiPoly (Fp p)) :
    Fk p k f = biEval CC (intCast k * z1)
      (intCast k * z2 + intCast (choose2 k) * z1 ^ (2 * p) + intCast (carryInt p k) * z1 ^ p) f := by
  unfold Fk; rw [w3_normalized_pow_formula hp.isOddPrime charBi]; rfl

theorem Fk_one (f : BiPoly (Fp p)) : Fk p 1 f = f := by
  rw [Fk_eq]
  have h1 : choose2 1 = 0 := rfl
  have h2 : carryInt p 1 = 0 := by
    unfold carryInt; rw [Int.one_pow, Int.sub_self, Int.zero_ediv]
  rw [h1, h2, intCast_one, intCast_zero, zero_mul, zero_mul, add_zero', add_zero', one_mul, one_mul,
    biEval_id]

theorem shear_add (α β : Fp p) (F : BiPoly (Fp p)) :
    shear p α (shear p β F) = shear p (α + β) F := by
  unfold shear
  rw [biEval_subst, biEval_z1, biEval_add, biEval_mul, biEval_pow, biEval_z1, biEval_z2, biEval_CC]
  congr 1
  rw [CC_apply, C_add, C_add]; cring

theorem shear_zero (F : BiPoly (Fp p)) : shear p 0 F = F := by
  unfold shear
  have : (z2 + C (C (0 : Fp p)) * z1 ^ p : BiPoly (Fp p)) = z2 := by
    rw [C_zero, C_zero, zero_mul, add_zero']
  rw [this, biEval_id]

/-- The shear is invertible with inverse the opposite shear. -/
theorem shear_neg_shear (α : Fp p) (F : BiPoly (Fp p)) : shear p (-α) (shear p α F) = F := by
  rw [shear_add, neg_add', shear_zero]

/-- The shear preserves the `(p, p²)` weighted filtration. -/
theorem shear_wfilt (α : Fp p) (B : Int) (F : BiPoly (Fp p)) (hF : (wfilt p).P B F) :
    (wfilt p).P B (shear p α F) := by
  apply biEval_mem (wfilt p) (GPred.filt (Fp p)) CC (p : Int) ((p * p : Nat) : Int) _ _ _
    (wfiltW_z1 _ _) _ B F hF
  · intro B a ha
    rcases ha with ha | ha
    · rw [ha]; exact (wfilt p).zero B
    · exact wfiltW_CC _ _ B ha a
  · apply (wfilt p).add
    · exact wfiltW_z2 _ _
    · have hc := wfiltW_CC (R := Fp p) (p : Int) ((p * p : Nat) : Int) 0 (Int.le_refl 0) α
      have hz := (wfilt p).pow _ _ (wfiltW_z1 _ _) (wfiltW_one _ _) p
      exact (wfilt p).congrB (by rw [Int.natCast_mul]; omega) ((wfilt p).mul _ _ _ _ hc hz)

theorem shear_eq_zero_iff (α : Fp p) (F : BiPoly (Fp p)) : shear p α F = 0 ↔ F = 0 := by
  constructor
  · intro h
    have := shear_neg_shear α F
    rw [h] at this; rw [← this]; unfold shear; exact biEval_zero _ _ _
  · intro h; rw [h]; unfold shear; exact biEval_zero _ _ _

/-- The shear preserves the filtration in both directions. -/
theorem shear_wfilt_iff (α : Fp p) (B : Int) (F : BiPoly (Fp p)) :
    (wfilt p).P B (shear p α F) ↔ (wfilt p).P B F := by
  refine ⟨fun h => ?_, shear_wfilt α B F⟩
  have := shear_wfilt (-α) B _ h
  rwa [shear_neg_shear] at this

/-- **The output shear preserves the weighted degree, and `shear (-α)` inverts `shear α`.** -/
theorem shear_preserves_wdeg (α : Fp p) (F : BiPoly (Fp p)) :
    wdeg p (shear p α F) = wdeg p F ∧ shear p (-α) (shear p α F) = F := by
  refine ⟨?_, shear_neg_shear α F⟩
  apply Nat.le_antisymm
  · apply wdegW_le_of_wfiltW
    exact shear_wfilt α _ F (wfiltW_wdegW _ _ F)
  · apply wdegW_le_of_wfiltW
    exact (shear_wfilt_iff α _ F).mp (wfiltW_wdegW _ _ _)

/-- **Carry removal.** For `p ∤ k`, the shear `z₂ ↦ z₂ - (c_k/k) z₁^p` applied to the output
`F_k = f(U^k)` gives the carry-free substitution `φ_k(f)`. -/
theorem shear_Fk (k : Int) (hk : (intCast k : Fp p) ≠ 0) (f : BiPoly (Fp p)) :
    shear p (shearCoef p k) (Fk p k f) = phiK p k f := by
  rw [Fk_eq]; unfold shear phiK
  rw [biEval_subst]
  congr 1
  · rw [biEval_mul, biEval_intCast, biEval_z1]
  · rw [biEval_add, biEval_add, biEval_mul, biEval_mul, biEval_mul, biEval_intCast, biEval_intCast,
      biEval_intCast, biEval_pow, biEval_pow, biEval_z1, biEval_z2]
    have key : (intCast k : BiPoly (Fp p)) * C (C (shearCoef p k)) + intCast (carryInt p k) = 0 := by
      rw [← CC_intCast, ← CC_intCast, ← C_mul, ← C_mul, ← C_add, ← C_add]
      have : (intCast k : Fp p) * shearCoef p k + intCast (carryInt p k) = 0 := by
        unfold shearCoef
        have hi := Fp.mul_inv_cancel hk
        calc (intCast k : Fp p) * (-intCast (carryInt p k) * Fp.inv (intCast k)) +
              intCast (carryInt p k)
            = -(intCast (carryInt p k)) * ((intCast k : Fp p) * Fp.inv (intCast k)) +
              intCast (carryInt p k) := by cring
          _ = 0 := by rw [hi]; cring
      rw [this, C_zero, C_zero]
    have e : (intCast k : BiPoly (Fp p)) * (z2 + C (C (shearCoef p k)) * z1 ^ p) +
        intCast (choose2 k) * z1 ^ (2 * p) + intCast (carryInt p k) * z1 ^ p =
        intCast k * z2 + intCast (choose2 k) * z1 ^ (2 * p) +
        ((intCast k : BiPoly (Fp p)) * C (C (shearCoef p k)) + intCast (carryInt p k)) * z1 ^ p := by
      cring
    rw [e, key]; cring

end Generic


/-! ## The slice equivalence: a generic second vector `W` gives the same condition -/

section Slice
variable {R : Type u} [CRing R] [DecidableEq R] {T : Type v} [CRing T]

theorem biEval_congr_hom (φ ψ : RHom R T) (h : ∀ c, φ.toFun c = ψ.toFun c) (s1 s2 : T)
    (f : BiPoly R) : biEval φ s1 s2 f = biEval ψ s1 s2 f :=
  bi_hom_ext (biEvalHom φ s1 s2) (biEvalHom ψ s1 s2)
    (fun c => by show biEval φ s1 s2 _ = biEval ψ s1 s2 _; rw [biEval_CC, biEval_CC, h])
    (by show biEval φ s1 s2 _ = biEval ψ s1 s2 _; rw [biEval_z1, biEval_z1])
    (by show biEval φ s1 s2 _ = biEval ψ s1 s2 _; rw [biEval_z2, biEval_z2]) f

end Slice

section SliceMain
variable {p : Nat} [hp : OddPrime p] {S : Type v} [CRing S] [DecidableEq S]

/-- Coefficientwise map `R[z₁,z₂] → S[z₁,z₂]`. -/
def mapBi {R : Type u} [CRing R] [DecidableEq R] (ι : RHom R S) : RHom (BiPoly R) (BiPoly S) :=
  biEvalHom (CC.comp ι) z1 z2

/-- The generic normalized vector over `S`. -/
def UgenS (S : Type v) [CRing S] [DecidableEq S] : NVec (BiPoly S) := ⟨z1, z2⟩

/-- The `(p, p²)` filtration on `S[z₁, z₂]`, constants of weight `0`. -/
abbrev wfiltS (p : Nat) (S : Type v) [CRing S] [DecidableEq S] : GPred (BiPoly S) :=
  wfiltW S p ((p * p : Nat) : Int)

/-- `f(U^k W)` for a normalized vector `W` over `S`, `U` generic over `S`. -/
def FkW (p : Nat) [OddPrime p] (ι : RHom (Fp p) S) (W : NVec S) (k : Int) (f : BiPoly (Fp p)) :
    BiPoly S :=
  biEval (CC.comp ι) (nmul p (w3Pow p (UgenS S) k) (nmap CC W)).d1
    (nmul p (w3Pow p (UgenS S) k) (nmap CC W)).d2 f

omit hp in
theorem mapBi_wfilt {R : Type u} [CRing R] [DecidableEq R] (ι : RHom R S) (B : Int) (F : BiPoly R)
    (hF : (wfiltW R p ((p * p : Nat) : Int)).P B F) : (wfiltS p S).P B ((mapBi ι).toFun F) := by
  apply biEval_mem (wfiltS p S) (GPred.filt R) (CC.comp ι) (p : Int) ((p * p : Nat) : Int) _ _ _
    (wfiltW_z1 _ _) (wfiltW_z2 _ _) B F hF
  intro B a ha
  rcases ha with ha | ha
  · rw [ha]; show (wfiltS p S).P B (C (C (ι.toFun 0))); rw [ι.map_zero, C_zero, C_zero]
    exact (wfiltS p S).zero B
  · exact wfiltW_CC _ _ B ha _

omit hp in
theorem wfiltS_of_CC (B : Int) (hB : 0 ≤ B) (x : BiPoly S) (hx : ∃ c, x = C (C c)) :
    (wfiltS p S).P B x := by
  obtain ⟨c, rfl⟩ := hx; exact wfiltW_CC _ _ B hB c

omit hp in
theorem wfiltS_intCast (z : Int) : (wfiltS p S).P 0 (intCast z : BiPoly S) := by
  rw [← CC_intCast]; exact wfiltW_CC _ _ 0 (Int.le_refl 0) _

omit [DecidableEq S] in
theorem charS (ι : RHom (Fp p) S) : (intCast (p : Int) : S) = 0 := by
  rw [← ι.map_intCast, Fp.char_eq_zero, ι.map_zero]

theorem charBiS (ι : RHom (Fp p) S) : (intCast (p : Int) : BiPoly S) = 0 := by
  rw [← CC_intCast, charS ι, C_zero, C_zero]

omit hp in
/-- The Witt carry of `z₁` with a weight-`0` element has weight `≤ p²`. -/
theorem carryPoly_wfiltS (b : BiPoly S) (hb : (wfiltS p S).P 0 b) :
    (wfiltS p S).P ((p * p : Nat) : Int) (carryPoly p z1 b) := by
  unfold carryPoly
  apply GPred.sumR_mem
  intro i hi
  have h1 := (wfiltS p S).pow _ _ (wfiltW_z1 _ _) (wfiltW_one _ _) (i + 1)
  have h2 := (wfiltS p S).pow _ _ hb (wfiltW_one _ _) (p - (i + 1))
  have h3 := (wfiltS p S).mul _ _ _ _ ((wfiltS p S).mul _ _ _ _ (wfiltS_intCast (tau p (i + 1))) h1) h2
  apply wfiltW_mono _ _ _ _ h3
  have : ((i + 1 : Nat) : Int) * (p : Int) ≤ ((p * p : Nat) : Int) := by
    rw [← Int.natCast_mul]; apply Int.ofNat_le.mpr
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p (by omega)
  rw [Int.mul_zero]; omega

omit hp in
/-- Right multiplication by a weight-`0` normalized vector preserves the filtration. -/
theorem nmul_const_wfilt (Bv : NVec (BiPoly S)) (h1 : (wfiltS p S).P 0 Bv.d1)
    (h2 : (wfiltS p S).P 0 Bv.d2) (B : Int) (F : BiPoly S) (hF : (wfiltS p S).P B F) :
    (wfiltS p S).P B (biEval CC (nmul p (UgenS S) Bv).d1 (nmul p (UgenS S) Bv).d2 F) := by
  have hp0 : (0 : Int) ≤ p := Int.natCast_nonneg p
  have hQ : (0 : Int) ≤ ((p * p : Nat) : Int) := Int.natCast_nonneg _
  apply biEval_mem (wfiltS p S) (GPred.filt S) CC (p : Int) ((p * p : Nat) : Int) _ _ _ _ _ B F hF
  · intro B a ha
    rcases ha with ha | ha
    · rw [ha]; show (wfiltS p S).P B (C (C 0)); rw [C_zero, C_zero]; exact (wfiltS p S).zero B
    · exact wfiltW_CC _ _ B ha a
  · show (wfiltS p S).P p (z1 + Bv.d1)
    exact (wfiltS p S).add _ _ _ (wfiltW_z1 _ _) (wfiltW_mono _ _ hp0 _ h1)
  · show (wfiltS p S).P _ (z2 + Bv.d2 + z1 ^ p * Bv.d1 ^ p - carryPoly p z1 Bv.d1)
    apply (wfiltS p S).sub
    · apply (wfiltS p S).add
      · exact (wfiltS p S).add _ _ _ (wfiltW_z2 _ _) (wfiltW_mono _ _ hQ _ h2)
      · have hz := (wfiltS p S).pow _ _ (wfiltW_z1 _ _) (wfiltW_one _ _) p
        have hb := (wfiltS p S).pow _ _ h1 (wfiltW_one _ _) p
        exact (wfiltS p S).congrB (by rw [Int.natCast_mul, Int.mul_zero, Int.add_zero])
          ((wfiltS p S).mul _ _ _ _ hz hb)
    · exact carryPoly_wfiltS _ h1

omit hp in
theorem wfiltS_closure_CC (x : BiPoly S) (hx : (wfiltS p S).P 0 x) (y : BiPoly S)
    (hy : (wfiltS p S).P 0 y) : (wfiltS p S).P 0 (x * y) :=
  (wfiltS p S).congrB (Int.add_zero 0) ((wfiltS p S).mul _ _ _ _ hx hy)

theorem nmap_UgenS (ι : RHom (Fp p) S) : nmap (mapBi ι) (Ugen (p := p)) = UgenS S := by
  apply NVec.ext'
  · exact biEval_z1 _ _ _
  · exact biEval_z2 _ _ _

/-- `f(U^k)` computed over `S` is the coefficient image of `f(U^k)` over `𝔽_p`. -/
theorem mapBi_Fk (ι : RHom (Fp p) S) (k : Int) (f : BiPoly (Fp p)) :
    (mapBi ι).toFun (Fk p k f) =
      biEval (CC.comp ι) (w3Pow p (UgenS S) k).d1 (w3Pow p (UgenS S) k).d2 f := by
  unfold Fk
  rw [biEval_comp, ← nmap_UgenS ι, ← nmap_w3Pow]
  apply biEval_congr_hom
  intro c; show (mapBi ι).toFun (C (C c)) = _; unfold mapBi; exact biEval_CC _ _ _ c

/-- **Slice equivalence.** Let `S` be an `𝔽_p`-algebra (`ι : 𝔽_p → S`) with a retraction
`π : S → 𝔽_p` sending the normalized vector `W` to `1` (for instance `S = 𝔽_p[y₁, y₂]`,
`W = (1, y₁, y₂)`, `π` = evaluation at `0`). For `p ∤ k`, the weighted-degree condition on
`f(U^k W)` over `S` is equivalent to the slice condition on `f(U^k)` over `𝔽_p`.
The forward direction specializes along `π`; the backward direction uses the explicit
normalized root `B` with `B^k = W` and the filtration-preserving substitution `U ↦ U B`. -/
theorem slice_equiv_generic_w (ι : RHom (Fp p) S) (π : RHom S (Fp p))
    (hπι : ∀ c, π.toFun (ι.toFun c) = c) (W : NVec S) (hW : nmap π W = nOne)
    (k : Int) (hk : (intCast k : Fp p) ≠ 0) (f : BiPoly (Fp p)) (B : Int) :
    (wfiltS p S).P B (FkW p ι W k f) ↔ (wfilt p).P B (Fk p k f) := by
  constructor
  · intro h
    have h' := mapBi_wfilt (p := p) π B _ h
    have e : (mapBi π).toFun (FkW p ι W k f) = Fk p k f := by
      unfold FkW
      rw [biEval_comp]
      change biEval _ (nmap (mapBi π) (nmul p (w3Pow p (UgenS S) k) (nmap CC W))).d1
        (nmap (mapBi π) (nmul p (w3Pow p (UgenS S) k) (nmap CC W))).d2 f = _
      rw [nmap_nmul, nmap_w3Pow]
      have hU : nmap (mapBi π) (UgenS S) = Ugen := by
        apply NVec.ext'
        · exact biEval_z1 _ _ _
        · exact biEval_z2 _ _ _
      have hW' : nmap (mapBi π) (nmap CC W) = nOne := by
        have h1 : π.toFun W.d1 = 0 := congrArg NVec.d1 hW
        have h2 : π.toFun W.d2 = 0 := congrArg NVec.d2 hW
        apply NVec.ext'
        · show (mapBi π).toFun (C (C W.d1)) = 0
          unfold mapBi; show biEval _ _ _ _ = _; rw [biEval_CC]
          show C (C (π.toFun W.d1)) = 0; rw [h1, C_zero, C_zero]
        · show (mapBi π).toFun (C (C W.d2)) = 0
          unfold mapBi; show biEval _ _ _ _ = _; rw [biEval_CC]
          show C (C (π.toFun W.d2)) = 0; rw [h2, C_zero, C_zero]
      rw [hU, hW', nmul_one hp.isOddPrime.1.pos]
      unfold Fk
      apply biEval_congr_hom
      intro c
      show (mapBi π).toFun (C (C (ι.toFun c))) = C (C c)
      unfold mapBi; show biEval _ _ _ _ = _; rw [biEval_CC]
      show C (C (π.toFun (ι.toFun c))) = _; rw [hπι]
    rw [e] at h'; exact h'
  · intro h
    have hpo := hp.isOddPrime
    -- the inverse of `k` in `S[z₁, z₂]`
    let κ : BiPoly S := C (C (ι.toFun (Fp.inv (intCast k))))
    have hκ : (intCast k : BiPoly S) * κ = 1 := by
      rw [← CC_intCast, ← ι.map_intCast]
      show C (C (ι.toFun (intCast k))) * C (C (ι.toFun (Fp.inv (intCast k)))) = 1
      rw [← C_mul, ← C_mul, ← ι.map_mul, Fp.mul_inv_cancel hk, ι.map_one, C_one, C_one]
    let Wt : NVec (BiPoly S) := nmap CC W
    let Bv : NVec (BiPoly S) := nroot p k κ Wt
    have hBk : w3Pow p Bv k = Wt := nroot_pow hpo (charBiS ι) k κ hκ Wt
    -- weights of the constants
    have hW1 : (wfiltS p S).P 0 Wt.d1 := wfiltW_CC _ _ 0 (Int.le_refl 0) _
    have hW2 : (wfiltS p S).P 0 Wt.d2 := wfiltW_CC _ _ 0 (Int.le_refl 0) _
    have hκ0 : (wfiltS p S).P 0 κ := wfiltW_CC _ _ 0 (Int.le_refl 0) _
    have hpow : ∀ (x : BiPoly S), (wfiltS p S).P 0 x → ∀ n : Nat, (wfiltS p S).P 0 (x ^ n) :=
      fun x hx n => (wfiltS p S).congrB (Int.mul_zero _) ((wfiltS p S).pow _ _ hx (wfiltW_one _ _) n)
    have hB1 : (wfiltS p S).P 0 Bv.d1 := wfiltS_closure_CC _ hκ0 _ hW1
    have hB2 : (wfiltS p S).P 0 Bv.d2 := by
      show (wfiltS p S).P 0 (κ * (Wt.d2 - intCast (choose2 k) * (κ * Wt.d1) ^ (2 * p) -
        intCast (carryInt p k) * (κ * Wt.d1) ^ p))
      apply wfiltS_closure_CC _ hκ0
      apply (wfiltS p S).sub
      · apply (wfiltS p S).sub _ _ _ hW2
        exact wfiltS_closure_CC _ (wfiltS_intCast _) _ (hpow _ hB1 _)
      · exact wfiltS_closure_CC _ (wfiltS_intCast _) _ (hpow _ hB1 _)
    -- the substitution `U ↦ U B`
    let σ : RHom (BiPoly S) (BiPoly S) :=
      biEvalHom CC (nmul p (UgenS S) Bv).d1 (nmul p (UgenS S) Bv).d2
    have hσU : nmap σ (UgenS S) = nmul p (UgenS S) Bv := by
      apply NVec.ext'
      · exact biEval_z1 _ _ _
      · exact biEval_z2 _ _ _
    have hσk : nmap σ (w3Pow p (UgenS S) k) = nmul p (w3Pow p (UgenS S) k) Wt := by
      rw [nmap_w3Pow, hσU, w3Pow_nmul hpo (charBiS ι), hBk]
    have e : FkW p ι W k f = σ.toFun ((mapBi ι).toFun (Fk p k f)) := by
      rw [mapBi_Fk, biEval_comp]
      unfold FkW
      rw [← hσk]
      apply biEval_congr_hom
      intro c
      show C (C (ι.toFun c)) = σ.toFun (C (C (ι.toFun c)))
      show _ = biEval _ _ _ _; rw [biEval_CC]; rfl
    rw [e]
    exact nmul_const_wfilt Bv hB1 hB2 B _ (mapBi_wfilt ι B _ h)

end SliceMain

end WittPoleSpectrum
