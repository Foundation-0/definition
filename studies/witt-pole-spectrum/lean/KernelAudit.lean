import Lean
import WittPoleSpectrum
import Check
import CheckSignatures

/-!
Kernel-level environment audit for `WittPoleSpectrum`.

Directly inspects the Lean 4.36.0 kernel environment via `Lean.collectAxioms` and structural AST
checks (`eqExprRaw` / `eqExprStruct`, alpha-equivalent modulo binder names while checking exact
AST structure, binder infos `{}`/`()`/`[]`, and universe `levelParams`):
1. Verifies strict pure-`Init` import isolation across all 7 non-meta modules
   (`WittPoleSpectrum`, its 4 submodules, `Check`, and `CheckSignatures`).
2. Verifies structural AST + `levelParams` equality on all 36 core prerequisite definitions
   (including `K0`, `SubPi`, `SubT`, `Q`, `budgetPos`, `budgetNeg`, `budget`, `poleBound`, `Bs`,
   `ceilQ`, `rS`, `rSum`, `blockDim`, `monoCount`, `Fk`, `FkW`, `wfilt`, `wfiltS`, `wdeg`, `Ugen`,
   `UgenS`, `nmul`, `ninv`, `nOne`, `pairMono`, `IsPrime`, `IsOddPrime`, `carryInt`, `level`,
   `weight`, `IsSuperadditive`, `SumShape`, `ProdShape`, `WittLevelStable`, `upperHalfLevel`,
   `choose2`, `shear`, `shearCoef`, `critPt`, `admissible`, `predictedDim`, `monomialDim`,
   `clearedOrder`, `witness523`), plus definitional `rfl` locks on `K0Pred.P`, `witness523`,
   `x1pow15`, `nsum`, `prodMono`, `pairWeight`, `npowN`, and `w3Pow`, field counts on all 5 core
   structures (`Poly`, `FpLinEquiv`, `NVec`, `GPred`, `LinPred`), and strict `eqExprRaw` +
   `levelParams` on all 12 headline theorem signatures.
3. Iterates over EVERY constant in all 5 `WittPoleSpectrum` library modules (`1,669` total
   constants = `1,643` fresh-replay-eligible + `1` `*.ctorIdx._impl` + `25` `*._unsafe_rec`),
   forbidding declared postulates (`axiomInfo`), `opaqueInfo`, user `unsafe`, user `partial`, and
   any kernel axiom outside `{propext, Quot.sound}` (`0` `Classical.choice`, `0` `sorryAx`,
   `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).
-/

namespace F0D2KernelAudit

open WittPoleSpectrum WittPoleSpectrum.CRing WittPoleSpectrum.Poly Lean Meta

universe u v

-- 36 core prerequisite definitions (exact structural + levelParams locks)
def Exp_IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Exp_IsOddPrime (p : Nat) : Prop := IsPrime p ∧ p % 2 = 1
def Exp_carryInt (p : Nat) (k : Int) : Int := (k - k ^ p) / p
def Exp_level (ℓ : Nat → Nat) (μ : WMono) : Nat := μ.foldr (fun v acc => v.2 * ℓ v.1.2 + acc) 0
def Exp_weight (p : Nat) (μ : WMono) : Nat := μ.foldr (fun v acc => v.2 * p ^ v.1.2 + acc) 0
def Exp_IsSuperadditive (p m : Nat) (ℓ : Nat → Nat) : Prop :=
  ∀ i j, i + j ≤ m → p ^ j * ℓ i + p ^ i * ℓ j ≤ ℓ (i + j)
def Exp_SumShape (p k : Nat) (μ : WMono) : Prop := (∀ v ∈ μ, v.1.2 ≤ k) ∧ weight p μ = p ^ k
def Exp_pairMono (p i j e : Nat) : WMono := [((false, i), e * p ^ j), ((true, j), e * p ^ i)]
def Exp_ProdShape (p k : Nat) (μ : WMono) : Prop :=
  ∃ L : List ((Nat × Nat) × Nat), (∀ t ∈ L, t.1.1 + t.1.2 ≤ k) ∧ pairWeight p L = p ^ k ∧
    μ = prodMono p L
def Exp_WittLevelStable (p m : Nat) (ℓ : Nat → Nat) : Prop :=
  ∀ k, k ≤ m → (∀ μ, SumShape p k μ → level ℓ μ ≤ ℓ k) ∧ (∀ μ, ProdShape p k μ → level ℓ μ ≤ ℓ k)
def Exp_upperHalfLevel (p m : Nat) (j : Nat) : Nat := if m < 2 * j then p ^ j else 0
def Exp_choose2 (k : Int) : Int := k * (k - 1) / 2
def Exp_nOne {S : Type u} [CRing S] : NVec S := ⟨0, 0⟩
def Exp_nmul {S : Type u} [CRing S] (p : Nat) (U V : NVec S) : NVec S :=
  ⟨U.d1 + V.d1, U.d2 + V.d2 + U.d1 ^ p * V.d1 ^ p - carryPoly p U.d1 V.d1⟩
def Exp_ninv {S : Type u} [CRing S] (p : Nat) (U : NVec S) : NVec S := ⟨-U.d1, -U.d2 + U.d1 ^ (2 * p)⟩
def Exp_Ugen {p : Nat} [OddPrime p] : NVec (BiPoly (Fp p)) := ⟨z1, z2⟩
def Exp_Fk (p : Nat) [OddPrime p] (k : Int) (f : BiPoly (Fp p)) : BiPoly (Fp p) :=
  biEval CC (w3Pow p Ugen k).d1 (w3Pow p Ugen k).d2 f
def Exp_shear (p : Nat) [OddPrime p] (α : Fp p) (F : BiPoly (Fp p)) : BiPoly (Fp p) :=
  biEval CC z1 (z2 + C (C α) * z1 ^ p) F
def Exp_shearCoef (p : Nat) [OddPrime p] (k : Int) : Fp p :=
  -(intCast (carryInt p k)) * Fp.inv (intCast k)
def Exp_wdeg (p : Nat) [OddPrime p] (f : BiPoly (Fp p)) : Nat := wdegW p (p * p) f
abbrev Exp_wfilt (p : Nat) [OddPrime p] : GPred (BiPoly (Fp p)) := wfiltW (Fp p) p ((p * p : Nat) : Int)
def Exp_UgenS (S : Type v) [CRing S] [DecidableEq S] : NVec (BiPoly S) := ⟨z1, z2⟩
abbrev Exp_wfiltS (p : Nat) (S : Type v) [CRing S] [DecidableEq S] : GPred (BiPoly S) :=
  wfiltW S p ((p * p : Nat) : Int)
def Exp_FkW {S : Type v} [CRing S] [DecidableEq S] (p : Nat) [OddPrime p]
    (ι : RHom (Fp p) S) (W : NVec S) (k : Int) (f : BiPoly (Fp p)) : BiPoly S :=
  biEval (CC.comp ι) (nmul p (w3Pow p (UgenS S) k) (nmap CC W)).d1
    (nmul p (w3Pow p (UgenS S) k) (nmap CC W)).d2 f
def Exp_Q (p : Nat) : Nat := p * p
def Exp_budgetPos (D : Nat) (k : Int) : Int := (1 - k) * D
def Exp_budgetNeg (D M : Nat) (k : Int) : Int := D - k * M
def Exp_budget (D M : Nat) (k : Int) : Int := if 0 < k then budgetPos D k else budgetNeg D M k
def Exp_poleBound (p D M N : Nat) (k : Int) : Int := k * N + budget D M k * Q p
def Exp_Bs (p D M N s : Nat) : Int := min (poleBound p D M N s) (poleBound p D M N ((s : Int) - p))
def Exp_ceilQ (p : Nat) (x : Int) : Nat := ((x + (Q p : Int) - 1) / (Q p : Int)).toNat
def Exp_rS (p D M N H s : Nat) : Nat := ceilQ p ((p : Int) * H - Bs p D M N s)
def Exp_rSum (p D M N H : Nat) : Nat :=
  (List.range (p - 1)).foldl (fun acc i => acc + rS p D M N H (i + 1)) 0
def Exp_blockDim (p D M N H : Nat) : Nat := H / (2 * p) + 1 - rSum p D M N H
def Exp_predictedDim (p D M : Nat) : Nat :=
  nsum (fun N => nsum (fun H => blockDim p D M N H) (2 * N / p + 1)) (M * Q p + 1)
def Exp_monoCount (p D M N H : Nat) : Nat :=
  if (List.range (p - 2)).all (fun i => rS p D M N H (i + 2) == 0) then
    H / (2 * p) + 1 - rS p D M N H 1
  else 0
def Exp_monomialDim (p D M : Nat) : Nat :=
  nsum (fun N => nsum (fun H => monoCount p D M N H) (2 * N / p + 1)) (M * Q p + 1)
def Exp_critPt (p : Nat) [OddPrime p] (k : Int) : Fp p := (intCast k - 1) * Fp.inv (2 * intCast k)
def Exp_admissible (p D M N : Nat) [OddPrime p] (f : BiPoly (Fp p)) : Prop :=
  ∀ k : Int, k ≠ 0 → k.natAbs < p → (wfilt p).P (poleBound p D M N k) (Fk p k f)
abbrev Exp_SubT {p : Nat} [PrimeP p] {A : Type} [FpSpace p A] (L : LinPred p A) : Type := {x : A // L.P x}
abbrev Exp_SubPi {p : Nat} [PrimeP p] {A : Type} [FpSpace p A] (L : Nat → LinPred p A) (n : Nat) : Type :=
  {g : Nat → A // (∀ i, i < n → (L i).P (g i)) ∧ ∀ i, n ≤ i → g i = FpSpace.vzero (p := p)}
abbrev Exp_K0 (p D M : Nat) [OddPrime p] : Type := SubPi (fun N => K0Pred p D M N) (M * Q p + 1)
def Exp_clearedOrder (p D M N : Nat) [OddPrime p] (k : Int) (f : BiPoly (Fp p)) : Int :=
  poleBound p D M N k - (wdeg p (Fk p k f) : Int)
def Exp_witness523 : BiPoly (Fp 5) := z1 ^ 3 * z2 - z1 ^ 13

-- Kernel `rfl` definitional locks on K0Pred's slice predicate, concrete witnesses, and recursive combinators
example (p D M N : Nat) [OddPrime p] : (K0Pred p D M N).P = admissible p D M N := rfl
example : witness523 = z1 ^ 3 * z2 - z1 ^ 13 := rfl
example : x1pow15 = [((false, 1), 15)] := rfl
example (f : Nat → Nat) : nsum f 0 = 0 := rfl
example (f : Nat → Nat) (n : Nat) : nsum f (n + 1) = nsum f n + f n := rfl
example (p : Nat) : prodMono p [] = [] := rfl
example (p : Nat) (t : (Nat × Nat) × Nat) (L : List ((Nat × Nat) × Nat)) :
    prodMono p (t :: L) = pairMono p t.1.1 t.1.2 t.2 ++ prodMono p L := rfl
example (p : Nat) : pairWeight p [] = 0 := rfl
example (p : Nat) (t : (Nat × Nat) × Nat) (L : List ((Nat × Nat) × Nat)) :
    pairWeight p (t :: L) = t.2 * p ^ (t.1.1 + t.1.2) + pairWeight p L := rfl
example {S : Type u} [CRing S] (p : Nat) (U : NVec S) : npowN p U 0 = nOne := rfl
example {S : Type u} [CRing S] (p : Nat) (U : NVec S) (n : Nat) :
    npowN p U (n + 1) = nmul p (npowN p U n) U := rfl
example {S : Type u} [CRing S] (p : Nat) (U : NVec S) (n : Nat) :
    w3Pow p U (Int.ofNat n) = npowN p U n := rfl
example {S : Type u} [CRing S] (p : Nat) (U : NVec S) (n : Nat) :
    w3Pow p U (Int.negSucc n) = ninv p (npowN p U (n + 1)) := rfl

-- Expected types of all 12 headline theorems (elaborated in theorem-type position so Lean produces
-- identical ASTs with zero `._proof_` abstraction mismatch, checked by strict `eqExprRaw` + `levelParams`)
theorem ExpSig_witt_level_stable_iff_superadditive :
    (∀ (p m : Nat) (ℓ : Nat → Nat), 0 < p → (WittLevelStable p m ℓ ↔ IsSuperadditive p m ℓ)) → True :=
  fun _ => trivial

theorem ExpSig_upper_half_charging_stable :
    (∀ (p m : Nat), 0 < p → WittLevelStable p m (upperHalfLevel p m)) → True :=
  fun _ => trivial

theorem ExpSig_upper_half_low_coord_pole_failure :
    (level (upperHalfLevel 5 2) x1pow15 = 0 ∧ weight 5 x1pow15 = 75 ∧ 75 ≤ 3 * Q 5 ∧
      poleBound 5 2 3 75 (-1) = 125 - 75 ∧ wdeg 5 (Fk 5 (-1) (z1 ^ 15)) = 75 ∧
      clearedOrder 5 2 3 75 (-1) (z1 ^ 15) = -25 ∧ ¬ admissible 5 2 3 75 (z1 ^ 15)) → True :=
  fun _ => trivial

theorem ExpSig_w3_normalized_pow_formula :
    (∀ {p : Nat}, IsOddPrime p → ∀ {S : Type u} [CRing S],
      (intCast (p : Int) : S) = 0 → ∀ (U : NVec S) (k : Int),
        w3Pow p U k = ⟨intCast k * U.d1, intCast k * U.d2 + intCast (choose2 k) * U.d1 ^ (2 * p) +
          intCast (carryInt p k) * U.d1 ^ p⟩) → True :=
  fun _ => trivial

theorem ExpSig_shear_preserves_wdeg :
    (∀ {p : Nat} [OddPrime p] (α : Fp p) (F : BiPoly (Fp p)),
      wdeg p (shear p α F) = wdeg p F ∧ shear p (-α) (shear p α F) = F) → True :=
  fun _ => trivial

theorem ExpSig_slice_equiv_generic_w :
    (∀ {p : Nat} [OddPrime p] {S : Type v} [CRing S] [DecidableEq S]
      (ι : RHom (Fp p) S) (π : RHom S (Fp p)), (∀ c, π.toFun (ι.toFun c) = c) →
      ∀ (W : NVec S), nmap π W = nOne → ∀ (k : Int), (intCast k : Fp p) ≠ 0 →
      ∀ (f : BiPoly (Fp p)) (B : Int), (wfiltS p S).P B (FkW p ι W k f) ↔ (wfilt p).P B (Fk p k f)) → True :=
  fun _ => trivial

theorem ExpSig_critical_points_distinct :
    (∀ {p : Nat} [OddPrime p] (s t : Nat),
      1 ≤ s → s < p → 1 ≤ t → t < p → critPt p (s : Int) = critPt p (t : Int) → s = t) → True :=
  fun _ => trivial

theorem ExpSig_block_pole_iff_divisible :
    (∀ {p : Nat} [OddPrime p] (k : Int), (intCast k : Fp p) ≠ 0 →
      ∀ (H : Nat) (g : PolyF p), DegBound g (H / (2 * p)) → ∀ (B : Int),
        (wfilt p).P B (Fk p k (blockPoly p H g)) ↔
          (linFactor (critPt p k)) ^ ceilQ p ((p : Int) * H - B) ∣ g) → True :=
  fun _ => trivial

theorem ExpSig_one_centre_witt_pole_dim_exact :
    (∀ (p D M : Nat) [OddPrime p],
      Nonempty (FpLinEquiv p (K0 p D M) (Fin (predictedDim p D M) → Fp p))) → True :=
  fun _ => trivial

theorem ExpSig_cancellation_witness_5_2_3 :
    (predictedDim 5 2 3 = 441 ∧ monomialDim 5 2 3 = 431 ∧
      [1, 2, 3, 4, -1, -2, -3, -4].map (fun k => clearedOrder 5 2 3 65 k witness523) =
        [0, 15, 30, 70, 20, 5, 15, 25] ∧
      clearedOrder 5 2 3 65 (-1) (z1 ^ 3 * z2) = -5 ∧
      clearedOrder 5 2 3 65 (-1) (z1 ^ 13) = -5) → True :=
  fun _ => trivial

theorem ExpSig_witness_admissible :
    (admissible 5 2 3 65 witness523 ∧ ¬ admissible 5 2 3 65 (z1 ^ 3 * z2) ∧
      ¬ admissible 5 2 3 65 (z1 ^ 13)) → True :=
  fun _ => trivial

theorem ExpSig_census_witnesses :
    ((predictedDim 3 2 3 = 122 ∧ monomialDim 3 2 3 = 120) ∧
      (predictedDim 3 3 5 = 449 ∧ monomialDim 3 3 5 = 396) ∧
      (predictedDim 7 1 2 = 496 ∧ monomialDim 7 1 2 = 496) ∧
      (∀ p M : Nat, blockDim p 0 M 0 0 = 1) ∧
      (∀ p D M : Nat, 3 ≤ p → 1 ≤ D → blockDim p D M 0 0 = 0)) → True :=
  fun _ => trivial

private def isProofHelper (n : Name) : Bool :=
  (n.toString.splitOn "._proof_").length > 1

private def eqExprRaw : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 ls1, .const n2 ls2 => n1 == n2 && ls1 == ls2
  | .app f1 a1, .app f2 a2 => eqExprRaw f1 f2 && eqExprRaw a1 a2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
      bi1 == bi2 && eqExprRaw t1 t2 && eqExprRaw b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
      bi1 == bi2 && eqExprRaw t1 t2 && eqExprRaw b1 b2
  | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
      nd1 == nd2 && eqExprRaw t1 t2 && eqExprRaw v1 v2 && eqExprRaw b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata _ e1, e2 => eqExprRaw e1 e2
  | e1, .mdata _ e2 => eqExprRaw e1 e2
  | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && eqExprRaw s1 s2
  | _, _ => false

private def eqExprStruct (env : Environment) : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 ls1, .const n2 ls2 =>
      (n1 == n2 && ls1 == ls2) ||
      (match env.find? n1, env.find? n2 with
       | some (.thmInfo t1), some (.thmInfo t2) =>
           isProofHelper n1 && isProofHelper n2 &&
           ls1 == ls2 && t1.levelParams == t2.levelParams && eqExprRaw t1.type t2.type
       | _, _ => false)
  | .app f1 a1, .app f2 a2 => eqExprStruct env f1 f2 && eqExprStruct env a1 a2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
      bi1 == bi2 && eqExprStruct env t1 t2 && eqExprStruct env b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
      bi1 == bi2 && eqExprStruct env t1 t2 && eqExprStruct env b1 b2
  | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
      nd1 == nd2 && eqExprStruct env t1 t2 && eqExprStruct env v1 v2 && eqExprStruct env b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata _ e1, e2 => eqExprStruct env e1 e2
  | e1, .mdata _ e2 => eqExprStruct env e1 e2
  | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && eqExprStruct env s1 s2
  | _, _ => false

#eval show MetaM Unit from do
  let env ← getEnv

  let proofMods : List Name := [
    `WittPoleSpectrum,
    `WittPoleSpectrum.FieldPoly,
    `WittPoleSpectrum.Superadditive,
    `WittPoleSpectrum.Witt3Power,
    `WittPoleSpectrum.PoleDimension
  ]
  let auditMods : List Name := proofMods ++ [`Check, `CheckSignatures]

  -- 1. Pure-Init import isolation across all 7 non-meta modules
  for mod in auditMods do
    let some idx := env.getModuleIdx? mod
      | throwError "missing module {mod}"
    let mdata := env.header.moduleData[idx.toNat]!
    for imp in mdata.imports do
      let impMod := imp.module
      if impMod != `Init && !proofMods.contains impMod then
        throwError "unauthorized import {impMod} in {mod}"

  -- 2. Exact structural check on all 44 core prerequisite definitions (incl. K0, SubPi, SubT, wfilt, Fk, FkW, poleBound, etc.)
  let defPairs : List (Name × Name) := [
    (`WittPoleSpectrum.IsPrime, `F0D2KernelAudit.Exp_IsPrime),
    (`WittPoleSpectrum.IsOddPrime, `F0D2KernelAudit.Exp_IsOddPrime),
    (`WittPoleSpectrum.carryInt, `F0D2KernelAudit.Exp_carryInt),
    (`WittPoleSpectrum.level, `F0D2KernelAudit.Exp_level),
    (`WittPoleSpectrum.weight, `F0D2KernelAudit.Exp_weight),
    (`WittPoleSpectrum.IsSuperadditive, `F0D2KernelAudit.Exp_IsSuperadditive),
    (`WittPoleSpectrum.SumShape, `F0D2KernelAudit.Exp_SumShape),
    (`WittPoleSpectrum.pairMono, `F0D2KernelAudit.Exp_pairMono),
    (`WittPoleSpectrum.ProdShape, `F0D2KernelAudit.Exp_ProdShape),
    (`WittPoleSpectrum.WittLevelStable, `F0D2KernelAudit.Exp_WittLevelStable),
    (`WittPoleSpectrum.upperHalfLevel, `F0D2KernelAudit.Exp_upperHalfLevel),
    (`WittPoleSpectrum.choose2, `F0D2KernelAudit.Exp_choose2),
    (`WittPoleSpectrum.nOne, `F0D2KernelAudit.Exp_nOne),
    (`WittPoleSpectrum.nmul, `F0D2KernelAudit.Exp_nmul),
    (`WittPoleSpectrum.ninv, `F0D2KernelAudit.Exp_ninv),
    (`WittPoleSpectrum.Ugen, `F0D2KernelAudit.Exp_Ugen),
    (`WittPoleSpectrum.Fk, `F0D2KernelAudit.Exp_Fk),
    (`WittPoleSpectrum.shear, `F0D2KernelAudit.Exp_shear),
    (`WittPoleSpectrum.shearCoef, `F0D2KernelAudit.Exp_shearCoef),
    (`WittPoleSpectrum.wdeg, `F0D2KernelAudit.Exp_wdeg),
    (`WittPoleSpectrum.wfilt, `F0D2KernelAudit.Exp_wfilt),
    (`WittPoleSpectrum.UgenS, `F0D2KernelAudit.Exp_UgenS),
    (`WittPoleSpectrum.wfiltS, `F0D2KernelAudit.Exp_wfiltS),
    (`WittPoleSpectrum.FkW, `F0D2KernelAudit.Exp_FkW),
    (`WittPoleSpectrum.Q, `F0D2KernelAudit.Exp_Q),
    (`WittPoleSpectrum.budgetPos, `F0D2KernelAudit.Exp_budgetPos),
    (`WittPoleSpectrum.budgetNeg, `F0D2KernelAudit.Exp_budgetNeg),
    (`WittPoleSpectrum.budget, `F0D2KernelAudit.Exp_budget),
    (`WittPoleSpectrum.poleBound, `F0D2KernelAudit.Exp_poleBound),
    (`WittPoleSpectrum.Bs, `F0D2KernelAudit.Exp_Bs),
    (`WittPoleSpectrum.ceilQ, `F0D2KernelAudit.Exp_ceilQ),
    (`WittPoleSpectrum.rS, `F0D2KernelAudit.Exp_rS),
    (`WittPoleSpectrum.rSum, `F0D2KernelAudit.Exp_rSum),
    (`WittPoleSpectrum.blockDim, `F0D2KernelAudit.Exp_blockDim),
    (`WittPoleSpectrum.predictedDim, `F0D2KernelAudit.Exp_predictedDim),
    (`WittPoleSpectrum.monoCount, `F0D2KernelAudit.Exp_monoCount),
    (`WittPoleSpectrum.monomialDim, `F0D2KernelAudit.Exp_monomialDim),
    (`WittPoleSpectrum.critPt, `F0D2KernelAudit.Exp_critPt),
    (`WittPoleSpectrum.admissible, `F0D2KernelAudit.Exp_admissible),
    (`WittPoleSpectrum.SubT, `F0D2KernelAudit.Exp_SubT),
    (`WittPoleSpectrum.SubPi, `F0D2KernelAudit.Exp_SubPi),
    (`WittPoleSpectrum.K0, `F0D2KernelAudit.Exp_K0),
    (`WittPoleSpectrum.clearedOrder, `F0D2KernelAudit.Exp_clearedOrder),
    (`WittPoleSpectrum.witness523, `F0D2KernelAudit.Exp_witness523)
  ]
  if defPairs.length != 44 then
    throwError "unexpected defPairs count {defPairs.length}"
  for (dName, expName) in defPairs do
    let some (.defnInfo d1) := env.find? dName
      | throwError "missing definition {dName}"
    let some (.defnInfo d2) := env.find? expName
      | throwError "missing expected definition {expName}"
    if d1.levelParams != d2.levelParams || !eqExprStruct env d1.type d2.type || !eqExprStruct env d1.value d2.value then
      throwError "prerequisite definition drift for {dName}"

  -- 3. Pin exact field counts on all 5 core structures
  let structChecks : List (Name × Nat) := [
    (`WittPoleSpectrum.Poly, 2),
    (`WittPoleSpectrum.FpLinEquiv, 6),
    (`WittPoleSpectrum.NVec, 2),
    (`WittPoleSpectrum.GPred, 5),
    (`WittPoleSpectrum.LinPred, 4)
  ]
  for (sName, expFields) in structChecks do
    let some (.inductInfo ii) := env.find? sName
      | throwError "missing structure {sName}"
    let some ctorName := ii.ctors.head?
      | throwError "missing constructor for {sName}"
    let some (.ctorInfo ci) := env.find? ctorName
      | throwError "missing ctorInfo for {ctorName}"
    if ci.numFields != expFields then
      throwError "structure {sName} field count mismatch: got {ci.numFields}, expected {expFields}"

  -- 4. Exact structural check on all 12 headline theorem signatures (strict AST + binder infos + levelParams)
  let thmPairs : List (Name × Name) := [
    (`WittPoleSpectrum.witt_level_stable_iff_superadditive, `F0D2KernelAudit.ExpSig_witt_level_stable_iff_superadditive),
    (`WittPoleSpectrum.upper_half_charging_stable, `F0D2KernelAudit.ExpSig_upper_half_charging_stable),
    (`WittPoleSpectrum.upper_half_low_coord_pole_failure, `F0D2KernelAudit.ExpSig_upper_half_low_coord_pole_failure),
    (`WittPoleSpectrum.w3_normalized_pow_formula, `F0D2KernelAudit.ExpSig_w3_normalized_pow_formula),
    (`WittPoleSpectrum.shear_preserves_wdeg, `F0D2KernelAudit.ExpSig_shear_preserves_wdeg),
    (`WittPoleSpectrum.slice_equiv_generic_w, `F0D2KernelAudit.ExpSig_slice_equiv_generic_w),
    (`WittPoleSpectrum.critical_points_distinct, `F0D2KernelAudit.ExpSig_critical_points_distinct),
    (`WittPoleSpectrum.block_pole_iff_divisible, `F0D2KernelAudit.ExpSig_block_pole_iff_divisible),
    (`WittPoleSpectrum.one_centre_witt_pole_dim_exact, `F0D2KernelAudit.ExpSig_one_centre_witt_pole_dim_exact),
    (`WittPoleSpectrum.cancellation_witness_5_2_3, `F0D2KernelAudit.ExpSig_cancellation_witness_5_2_3),
    (`WittPoleSpectrum.witness_admissible, `F0D2KernelAudit.ExpSig_witness_admissible),
    (`WittPoleSpectrum.census_witnesses, `F0D2KernelAudit.ExpSig_census_witnesses)
  ]
  for (tName, expName) in thmPairs do
    let some (.thmInfo t1) := env.find? tName
      | throwError "missing theorem {tName}"
    let some (.thmInfo t2) := env.find? expName
      | throwError "missing expected theorem signature {expName}"
    let .forallE _ expTy _ _ := t2.type
      | throwError "malformed expected theorem wrapper {expName}"
    if t1.levelParams != t2.levelParams || !eqExprRaw t1.type expTy then
      throwError "headline theorem signature drift for {tName}: levelParams={t1.levelParams} vs {t2.levelParams}"

  -- 5. Full-environment zero-Classical.choice kernel axiom audit across EVERY constant in all 5 modules
  let mut totalConsts : Nat := 0
  let mut replayEligible : Nat := 0
  let mut implHelpers : Nat := 0
  let mut recHelpers : Nat := 0
  let mut theoremConsts : Nat := 0
  let mut defnConsts : Nat := 0
  let mut axNone : Nat := 0
  let mut axProp : Nat := 0
  let mut axQuot : Nat := 0
  let mut axPropQuot : Nat := 0

  for mod in proofMods do
    let some idx := env.getModuleIdx? mod
      | throwError "missing module {mod}"
    let mdata := env.header.moduleData[idx.toNat]!
    for n in mdata.constNames do
      totalConsts := totalConsts + 1
      let some ci := env.find? n
        | throwError "missing constant {n}"
      if ci matches .axiomInfo _ then
        throwError "declared postulate forbidden: {n}"
      if ci matches .opaqueInfo _ then
        throwError "opaque constant forbidden: {n}"
      if ci.isUnsafe then
        if !n.toString.endsWith ".ctorIdx._impl" then
          throwError "user non-safe constant forbidden: {n}"
        implHelpers := implHelpers + 1
      else if ci.isPartial then
        if !n.toString.endsWith "._unsafe_rec" then
          throwError "user non-total constant forbidden: {n}"
        recHelpers := recHelpers + 1
      else
        replayEligible := replayEligible + 1
      match ci with
      | .thmInfo _ => theoremConsts := theoremConsts + 1
      | .defnInfo _ => defnConsts := defnConsts + 1
      | _ => pure ()
      let deps ← Lean.collectAxioms n
      for ax in deps do
        if ax != ``propext && ax != ``Quot.sound then
          throwError "forbidden kernel axiom {ax} on {n}"
      let hasProp := deps.contains ``propext
      let hasQuot := deps.contains ``Quot.sound
      if !hasProp && !hasQuot then axNone := axNone + 1
      else if hasProp && !hasQuot then axProp := axProp + 1
      else if !hasProp && hasQuot then axQuot := axQuot + 1
      else axPropQuot := axPropQuot + 1

  if totalConsts != 1669 || replayEligible != 1643 || implHelpers != 1 || recHelpers != 25
      || theoremConsts != 1159 || defnConsts != 458
      || axNone != 717 || axProp != 123 || axQuot != 2 || axPropQuot != 827 then
    throwError "unexpected inventory: total={totalConsts} replay={replayEligible} impl={implHelpers} rec={recHelpers} thms={theoremConsts} defns={defnConsts} axNone={axNone} axProp={axProp} axQuot={axQuot} axPropQuot={axPropQuot}"

  IO.println "F0D2_KERNEL_AUDIT_ALL_1669_OK=1"

end F0D2KernelAudit
