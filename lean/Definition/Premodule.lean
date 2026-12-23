/-!
# Measuring subspaces

A matrix sends one space into another. The part it sends to zero and the
part that reaches the target account for the whole dimension of the source.

The modular law for a relative image and inverse image gives rank-nullity
and contraction. Compare `lsernau/abc-lean@6b1a33c`,
`src/New/Foundations/RankModule/Premodule.lean:88,128,247` and `Defs.lean:107`.
Here the values are rational and the matrix operations are abstract.
-/

namespace BareDefinition

/-- Abstract matrix category acting on finite arities. -/
structure MatrixAction where
  Arity : Type
  card : Arity → Nat
  Mat : Arity → Arity → Type
  idMat : (ι : Arity) → Mat ι ι
  compMat : {ι κ μ : Arity} → Mat μ κ → Mat κ ι → Mat μ ι
  id_comp : ∀ {ι κ} (t : Mat κ ι), compMat (idMat κ) t = t
  comp_id : ∀ {ι κ} (t : Mat κ ι), compMat t (idMat ι) = t
  comp_assoc : ∀ {ι κ μ ν} (r : Mat ν μ) (s : Mat μ κ) (t : Mat κ ι),
    compMat (compMat r s) t = compMat r (compMat s t)

/-- Linear algebra without elements: objects standing for submodules of powers `W ^ ι`,
matrix morphisms `t A <= B`, relative image `t A + B`, relative preimage `A ∩ t⁻¹ B`,
and a monotone modular real/rational valuation `val`. -/
structure BarePremodule (M : MatrixAction) where
  Obj : M.Arity → Type
  hom : {ι κ : M.Arity} → Obj ι → Obj κ → M.Mat κ ι → Prop
  mapSup : {ι κ : M.Arity} → Obj ι → M.Mat κ ι → Obj κ → Obj κ
  infComap : {ι κ : M.Arity} → Obj ι → M.Mat κ ι → Obj κ → Obj ι
  val : {ι : M.Arity} → Obj ι → Rat
  one_mem : ∀ {ι} (A : Obj ι), hom A A (M.idMat ι)
  mul_mem : ∀ {ι κ μ} {A : Obj ι} {B : Obj κ} {C : Obj μ}
    {s : M.Mat μ κ} {t : M.Mat κ ι},
    hom B C s → hom A B t → hom A C (M.compMat s t)
  mem_mapSup : ∀ {ι κ μ} {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s : M.Mat μ κ} {t : M.Mat κ ι},
    hom (mapSup A t B) Y s ↔ hom A Y (M.compMat s t) ∧ hom B Y s
  mem_infComap : ∀ {ι κ μ} {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s : M.Mat ι μ} {t : M.Mat κ ι},
    hom X (infComap A t B) s ↔ hom X A s ∧ hom X B (M.compMat t s)
  val_mono : ∀ {ι} {A B : Obj ι}, hom A B (M.idMat ι) → val A ≤ val B
  modular : ∀ {ι κ} (A : Obj ι) (t : M.Mat κ ι) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B

namespace BarePremodule

variable {M : MatrixAction} (C : BarePremodule M)

/-- Inclusion preorder on objects of a fixed arity: `A <= B` iff the identity maps `A` into `B`. -/
def le {ι : M.Arity} (A B : C.Obj ι) : Prop :=
  C.hom A B (M.idMat ι)

/-- Join `A + B = mapSup A id B`. -/
def sup {ι : M.Arity} (A B : C.Obj ι) : C.Obj ι :=
  C.mapSup A (M.idMat ι) B

/-- Meet `A ∩ B = infComap A id B`. -/
def inf {ι : M.Arity} (A B : C.Obj ι) : C.Obj ι :=
  C.infComap A (M.idMat ι) B

/-- Lattice pseudometric `d(A, A') = 2 val(A + A') - val A - val A'`. -/
def dist {ι : M.Arity} (A A' : C.Obj ι) : Rat :=
  2 * C.val (C.sup A A') - C.val A - C.val A'

theorem le_refl {ι} (A : C.Obj ι) : C.le A A :=
  C.one_mem A

theorem le_trans {ι} {A B D : C.Obj ι} (h1 : C.le A B) (h2 : C.le B D) : C.le A D := by
  have h := C.mul_mem h2 h1
  rw [M.id_comp] at h
  exact h

theorem mem_mapSup_self {ι κ} (A : C.Obj ι) (t : M.Mat κ ι) (B : C.Obj κ) :
    C.hom A (C.mapSup A t B) t ∧ C.le B (C.mapSup A t B) := by
  have h := (C.mem_mapSup (A := A) (B := B) (Y := C.mapSup A t B)
    (s := M.idMat κ) (t := t)).mp (C.one_mem _)
  rw [M.id_comp] at h
  exact h

theorem mem_infComap_self {ι κ} (A : C.Obj ι) (t : M.Mat κ ι) (B : C.Obj κ) :
    C.le (C.infComap A t B) A ∧ C.hom (C.infComap A t B) B t := by
  have h := (C.mem_infComap (A := A) (B := B) (X := C.infComap A t B)
    (s := M.idMat ι) (t := t)).mp (C.one_mem _)
  rw [M.comp_id] at h
  exact h

theorem mapSup_mono {ι κ} {A A' : C.Obj ι} {B B' : C.Obj κ} {t : M.Mat κ ι}
    (hA : C.le A A') (hB : C.le B B') :
    C.le (C.mapSup A t B) (C.mapSup A' t B') := by
  rw [le, C.mem_mapSup, M.id_comp]
  obtain ⟨ht, hB'⟩ := C.mem_mapSup_self A' t B'
  refine ⟨?_, C.le_trans hB hB'⟩
  have h := C.mul_mem ht hA
  rw [M.comp_id] at h
  exact h

theorem infComap_mono {ι κ} {A A' : C.Obj ι} {B B' : C.Obj κ} {t : M.Mat κ ι}
    (hA : C.le A A') (hB : C.le B B') :
    C.le (C.infComap A t B) (C.infComap A' t B') := by
  rw [le, C.mem_infComap, M.comp_id]
  obtain ⟨hA0, ht⟩ := C.mem_infComap_self A t B
  refine ⟨C.le_trans hA0 hA, ?_⟩
  have h := C.mul_mem hB ht
  rw [M.id_comp] at h
  exact h

theorem val_sup_le {ι} {A A' D : C.Obj ι} (h : C.le A D) (h' : C.le A' D) :
    C.val (C.sup A A') ≤ C.val D := by
  apply C.val_mono
  rw [sup, C.mem_mapSup, M.id_comp]
  exact ⟨h, h'⟩

theorem dist_eq_sub_inf {ι} (A A' : C.Obj ι) :
    C.dist A A' = C.val (C.sup A A') - C.val (C.inf A A') := by
  have hm := C.modular A (M.idMat ι) A'
  unfold dist sup inf
  grind

theorem dist_self {ι} (A : C.Obj ι) : C.dist A A = 0 := by
  have h1 : C.val (C.sup A A) ≤ C.val A := C.val_sup_le (C.le_refl A) (C.le_refl A)
  have h2 : C.val A ≤ C.val (C.sup A A) := C.val_mono (C.mem_mapSup_self A (M.idMat ι) A).2
  unfold dist
  grind

theorem dist_nonneg {ι} (A A' : C.Obj ι) : 0 ≤ C.dist A A' := by
  obtain ⟨h1, h2⟩ := C.mem_mapSup_self A (M.idMat ι) A'
  have v1 : C.val A ≤ C.val (C.sup A A') := C.val_mono h1
  have v2 : C.val A' ≤ C.val (C.sup A A') := C.val_mono h2
  unfold dist
  grind

theorem dist_comm {ι} (A A' : C.Obj ι) : C.dist A A' = C.dist A' A := by
  obtain ⟨h1, h2⟩ := C.mem_mapSup_self A (M.idMat ι) A'
  obtain ⟨h3, h4⟩ := C.mem_mapSup_self A' (M.idMat ι) A
  have le1 : C.val (C.sup A' A) ≤ C.val (C.sup A A') := C.val_sup_le h2 h1
  have le2 : C.val (C.sup A A') ≤ C.val (C.sup A' A) := C.val_sup_le h4 h3
  unfold dist
  grind

theorem dist_triangle {ι} (A B D : C.Obj ι) :
    C.dist A D ≤ C.dist A B + C.dist B D := by
  obtain ⟨hA, hB⟩ := C.mem_mapSup_self A (M.idMat ι) B
  obtain ⟨hB', hD⟩ := C.mem_mapSup_self B (M.idMat ι) D
  have meet : C.le B (C.inf (C.sup A B) (C.sup B D)) := by
    rw [le, inf, C.mem_infComap, M.comp_id]
    exact ⟨hB, hB'⟩
  have sum : C.le (C.sup A D) (C.sup (C.sup A B) (C.sup B D)) :=
    C.mapSup_mono hA hD
  have vm := C.val_mono meet
  have vs := C.val_mono sum
  have hm := C.modular (C.sup A B) (M.idMat ι) (C.sup B D)
  unfold dist sup inf at *
  grind

/-- Contraction of the two operations (`Premodule.dist_mapSup_add_dist_infComap_le`).
Every matrix action simultaneously contracts the pseudometric on `mapSup` and `infComap`. -/
theorem dist_mapSup_add_dist_infComap_le {ι κ}
    (A A' : C.Obj ι) (t : M.Mat κ ι) (B B' : C.Obj κ) :
    C.dist (C.mapSup A t B) (C.mapSup A' t B') +
      C.dist (C.infComap A t B) (C.infComap A' t B') ≤
      C.dist A A' + C.dist B B' := by
  obtain ⟨hA, hA'⟩ := C.mem_mapSup_self A (M.idMat ι) A'
  obtain ⟨hB, hB'⟩ := C.mem_mapSup_self B (M.idMat κ) B'
  have image : C.val (C.sup (C.mapSup A t B) (C.mapSup A' t B')) ≤
      C.val (C.mapSup (C.sup A A') t (C.sup B B')) :=
    C.val_sup_le (C.mapSup_mono hA hB) (C.mapSup_mono hA' hB')
  have preimage : C.val (C.sup (C.infComap A t B) (C.infComap A' t B')) ≤
      C.val (C.infComap (C.sup A A') t (C.sup B B')) :=
    C.val_sup_le (C.infComap_mono hA hB) (C.infComap_mono hA' hB')
  have m1 := C.modular A t B
  have m2 := C.modular A' t B'
  have m3 := C.modular (C.sup A A') t (C.sup B B')
  unfold dist sup at *
  grind

/-- Both meet and join are jointly 1-Lipschitz in the lattice pseudometric
(the contraction input required by `lipschitz_submodularity_formula`). -/
theorem dist_inf_and_sup_le {ι} (x y ξ η : C.Obj ι) :
    C.dist (C.inf x y) (C.inf ξ η) ≤ C.dist x ξ + C.dist y η ∧
      C.dist (C.sup x y) (C.sup ξ η) ≤ C.dist x ξ + C.dist y η := by
  have h := C.dist_mapSup_add_dist_infComap_le x ξ (M.idMat ι) y η
  have h1 := C.dist_nonneg (C.sup x y) (C.sup ξ η)
  have h2 := C.dist_nonneg (C.inf x y) (C.inf ξ η)
  unfold sup inf at *
  constructor <;> grind

/-- Valuation is 1-Lipschitz with respect to the lattice pseudometric. -/
theorem val_sub_le_dist {ι} (A A' : C.Obj ι) :
    C.val A - C.val A' ≤ C.dist A A' := by
  have h1 : C.val A ≤ C.val (C.sup A A') := C.val_mono (C.mem_mapSup_self A (M.idMat ι) A').1
  unfold dist
  grind

end BarePremodule

/-- A premodule whose valuation is strictly increasing on inclusions: `dist` becomes a true metric. -/
structure BareValuedModule (M : MatrixAction) extends BarePremodule M where
  eq_of_val_le : ∀ {ι} {A B : Obj ι}, hom A B (M.idMat ι) → val B ≤ val A → A = B

namespace BareValuedModule

variable {M : MatrixAction} (V : BareValuedModule M)

theorem le_antisymm {ι} {A B : V.Obj ι} (h1 : V.le A B) (h2 : V.le B A) : A = B :=
  V.eq_of_val_le h1 (V.val_mono h2)

theorem eq_of_dist_eq_zero {ι} {A B : V.Obj ι} (hz : V.dist A B = 0) : A = B := by
  obtain ⟨hA, hB⟩ := V.mem_mapSup_self A (M.idMat ι) B
  have vA : V.val A ≤ V.val (V.sup A B) := V.val_mono hA
  have vB : V.val B ≤ V.val (V.sup A B) := V.val_mono hB
  have leA : V.val (V.sup A B) ≤ V.val A := by unfold BarePremodule.dist at hz; grind
  have leB : V.val (V.sup A B) ≤ V.val B := by unfold BarePremodule.dist at hz; grind
  exact (V.eq_of_val_le hA leA).trans (V.eq_of_val_le hB leB).symm

/-- Composition collapse for `mapSup` (`ValuedModule.Sub.mapSup_mapSup`,
`Place/Basic.lean:74`): if `u B ≤ D`, then `u (t A + B) + D = (u t) A + D`. -/
theorem mapSup_mapSup {ι κ ρ} {A : V.Obj ι} {B : V.Obj κ} {D : V.Obj ρ}
    {t : M.Mat κ ι} {u : M.Mat ρ κ} (hBD : V.hom B D u) :
    V.mapSup (V.mapSup A t B) u D = V.mapSup A (M.compMat u t) D := by
  apply V.le_antisymm
  · rw [BarePremodule.le, V.mem_mapSup, M.id_comp]
    obtain ⟨hA, hD⟩ := V.mem_mapSup_self A (M.compMat u t) D
    refine ⟨?_, hD⟩
    rw [V.mem_mapSup]
    refine ⟨hA, ?_⟩
    have h := V.mul_mem hD hBD
    rw [M.id_comp] at h
    exact h
  · rw [BarePremodule.le, V.mem_mapSup, M.id_comp]
    obtain ⟨hAB, hD⟩ := V.mem_mapSup_self (V.mapSup A t B) u D
    refine ⟨?_, hD⟩
    have hAt := (V.mem_mapSup_self A t B).1
    exact V.mul_mem hAB hAt

end BareValuedModule

/-- A valued module with bounded arity lattices normalized by `val(0) = 0` and `val(W ^ ι) = |ι|`. -/
structure BareRankModule (M : MatrixAction) extends BareValuedModule M where
  bot : (ι : M.Arity) → Obj ι
  top : (ι : M.Arity) → Obj ι
  bot_le : ∀ {ι} (A : Obj ι), hom (bot ι) A (M.idMat ι)
  le_top : ∀ {ι} (A : Obj ι), hom A (top ι) (M.idMat ι)
  val_bot : ∀ (ι : M.Arity), val (bot ι) = 0
  val_top : ∀ (ι : M.Arity), val (top ι) = M.card ι

namespace BareRankModule

variable {M : MatrixAction} (R : BareRankModule M)

/-- Image `t A = t A + 0`. -/
def map {ι κ} (t : M.Mat κ ι) (A : R.Obj ι) : R.Obj κ :=
  R.mapSup A t (R.bot κ)

/-- Relative kernel `A ∩ ker t = A ∩ t⁻¹ 0`. -/
def infKer {ι κ} (A : R.Obj ι) (t : M.Mat κ ι) : R.Obj ι :=
  R.infComap A t (R.bot κ)

/-- Preimage `t⁻¹ B = W ^ ι ∩ t⁻¹ B`. -/
def comap {ι κ} (t : M.Mat κ ι) (B : R.Obj κ) : R.Obj ι :=
  R.infComap (R.top ι) t B

/-- Rank-nullity in any bare rank module: `dim(t A) + dim(A ∩ ker t) = dim A`. -/
theorem rank_nullity {ι κ} (t : M.Mat κ ι) (A : R.Obj ι) :
    R.val (R.map t A) + R.val (R.infKer A t) = R.val A := by
  have hm := R.modular A t (R.bot κ)
  rw [R.val_bot κ] at hm
  unfold map infKer
  grind

theorem val_nonneg {ι} (A : R.Obj ι) : 0 ≤ R.val A := by
  have h := R.val_mono (R.bot_le A)
  rw [R.val_bot] at h
  exact h

theorem val_le_card {ι} (A : R.Obj ι) : R.val A ≤ M.card ι := by
  have h := R.val_mono (R.le_top A)
  rw [R.val_top] at h
  exact h

theorem val_map_le {ι κ} (t : M.Mat κ ι) (A : R.Obj ι) : R.val (R.map t A) ≤ R.val A := by
  have rn := R.rank_nullity t A
  have hk := R.val_nonneg (R.infKer A t)
  grind

theorem val_infKer_le {ι κ} (A : R.Obj ι) (t : M.Mat κ ι) : R.val (R.infKer A t) ≤ R.val A := by
  have rn := R.rank_nullity t A
  have hm := R.val_nonneg (R.map t A)
  grind

/-- The image of `⊥` under any matrix is `⊥` (`ValuedModule.Sub.map_bot`). -/
theorem map_bot {ι κ} (t : M.Mat κ ι) : R.map t (R.bot ι) = R.bot κ := by
  have hle := R.val_map_le t (R.bot ι)
  rw [R.val_bot ι] at hle
  exact (R.eq_of_val_le (R.bot_le (R.map t (R.bot ι))) (by rw [R.val_bot κ]; exact hle)).symm

/-- Functoriality of matrix images (`ValuedModule.Sub.map_map`): `(u t) S = u (t S)`. -/
theorem map_comp {ι κ ρ} (u : M.Mat ρ κ) (t : M.Mat κ ι) (S : R.Obj ι) :
    R.map (M.compMat u t) S = R.map u (R.map t S) := by
  have hbot : R.hom (R.bot κ) (R.bot ρ) u := by
    have h := (R.mem_mapSup_self (R.bot κ) u (R.bot ρ)).1
    change R.hom (R.bot κ) (R.map u (R.bot κ)) u at h
    rw [R.map_bot u] at h
    exact h
  exact (R.toBareValuedModule.mapSup_mapSup hbot).symm

end BareRankModule

end BareDefinition
