import WittPoleSpectrum

/-!
# Exact statements of the ten headline theorems

Each `example` restates a headline theorem in full and is closed by the theorem itself,
so the kernel checks that the stored type is the one written here.
-/

open WittPoleSpectrum CRing

universe u

/-- Theorem A: Witt-stable levels are exactly the superadditive ones. -/
example : ∀ (p m : Nat) (ℓ : Nat → Nat),
    0 < p → (WittLevelStable p m ℓ ↔ IsSuperadditive p m ℓ) :=
  witt_level_stable_iff_superadditive

/-- Upper-half charging `q_j = 1_{2j>m}` is stable. -/
example : ∀ (p m : Nat), 0 < p → WittLevelStable p m (upperHalfLevel p m) :=
  upper_half_charging_stable

/-- Stability gives no pole bound: `x₁^{15}` at `(5, 2, 2, 3)`. -/
example : level (upperHalfLevel 5 2) x1pow15 = 0 ∧ weight 5 x1pow15 = 75 ∧ 75 ≤ 3 * Q 5 ∧
    poleBound 5 2 3 75 (-1) = 125 - 75 ∧ wdeg 5 (Fk 5 (-1) (z1 ^ 15)) = 75 ∧
    clearedOrder 5 2 3 75 (-1) (z1 ^ 15) = -25 ∧ ¬ admissible 5 2 3 75 (z1 ^ 15) :=
  upper_half_low_coord_pole_failure

/-- The exact normalized `W₃` power formula for every integer `k`. -/
example : ∀ {p : Nat}, IsOddPrime p → ∀ {S : Type u} [CRing S],
    (intCast (p : Int) : S) = 0 → ∀ (U : NVec S) (k : Int),
      w3Pow p U k = ⟨intCast k * U.d1, intCast k * U.d2 + intCast (choose2 k) * U.d1 ^ (2 * p) +
        intCast (carryInt p k) * U.d1 ^ p⟩ :=
  @w3_normalized_pow_formula

/-- The output shear preserves the weighted degree and is inverted by the opposite shear. -/
example : ∀ {p : Nat} [OddPrime p] (α : Fp p) (F : BiPoly (Fp p)),
    wdeg p (shear p α F) = wdeg p F ∧ shear p (-α) (shear p α F) = F :=
  @shear_preserves_wdeg

/-- The slice equivalence for a generic second vector `W`. -/
example : ∀ {p : Nat} [OddPrime p] {S : Type u} [CRing S] [DecidableEq S]
    (ι : RHom (Fp p) S) (π : RHom S (Fp p)), (∀ c, π.toFun (ι.toFun c) = c) →
    ∀ (W : NVec S), nmap π W = nOne → ∀ (k : Int), (intCast k : Fp p) ≠ 0 →
    ∀ (f : BiPoly (Fp p)) (B : Int), (wfiltS p S).P B (FkW p ι W k f) ↔ (wfilt p).P B (Fk p k f) :=
  @slice_equiv_generic_w

/-- The critical points `(s-1)/(2s)` are pairwise distinct. -/
example : ∀ {p : Nat} [OddPrime p] (s t : Nat),
    1 ≤ s → s < p → 1 ≤ t → t < p → critPt p (s : Int) = critPt p (t : Int) → s = t :=
  @critical_points_distinct

/-- Block pole criterion: a pole bound on a block is a root-multiplicity condition. -/
example : ∀ {p : Nat} [OddPrime p] (k : Int), (intCast k : Fp p) ≠ 0 →
    ∀ (H : Nat) (g : PolyF p), DegBound g (H / (2 * p)) → ∀ (B : Int),
      (wfilt p).P B (Fk p k (blockPoly p H g)) ↔
        (linFactor (critPt p k)) ^ ceilQ p ((p : Int) * H - B) ∣ g :=
  @block_pole_iff_divisible

/-- Theorem B: the one-centre admissible space is `𝔽_p^{predictedDim}`. -/
example : ∀ (p D M : Nat) [OddPrime p],
    Nonempty (FpLinEquiv p (K0 p D M) (Fin (predictedDim p D M) → Fp p)) :=
  one_centre_witt_pole_dim_exact

/-- The cancellation witness at `(5, 2, 3)`. -/
example : predictedDim 5 2 3 = 441 ∧ monomialDim 5 2 3 = 431 ∧
    [1, 2, 3, 4, -1, -2, -3, -4].map (fun k => clearedOrder 5 2 3 65 k witness523) =
      [0, 15, 30, 70, 20, 5, 15, 25] ∧
    clearedOrder 5 2 3 65 (-1) (z1 ^ 3 * z2) = -5 ∧
    clearedOrder 5 2 3 65 (-1) (z1 ^ 13) = -5 :=
  cancellation_witness_5_2_3
