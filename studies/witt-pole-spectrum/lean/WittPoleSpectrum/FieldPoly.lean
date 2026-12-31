/-!
# Commutative rings and a reflective normaliser

A minimal commutative-ring class `CRing` and a proof-producing normaliser `cring`
(reflection into integer-coefficient polynomial normal forms, checked by kernel
evaluation).  Everything is axiom-clean: no `Classical.choice`.
-/

namespace WittPoleSpectrum

/-- Commutative ring with an integer cast. -/
class CRing (R : Type u) extends Add R, Mul R, Neg R, Sub R, HPow R Nat R where
  [ofNat : ∀ n, OfNat R n]
  intCast : Int → R
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + intCast 0 = a
  add_neg : ∀ a : R, a + -a = intCast 0
  sub_eq : ∀ a b : R, a - b = a + -b
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_one : ∀ a : R, a * intCast 1 = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  pow_zero : ∀ a : R, a ^ 0 = intCast 1
  pow_succ : ∀ (a : R) (n : Nat), a ^ (n + 1) = a ^ n * a
  ofNat_eq : ∀ n : Nat, (OfNat.ofNat n : R) = intCast n
  intCast_add : ∀ m n : Int, intCast (m + n) = intCast m + intCast n
  intCast_mul : ∀ m n : Int, intCast (m * n) = intCast m * intCast n

attribute [instance_reducible, instance] CRing.ofNat

namespace CRing
variable {R : Type u} [CRing R]

theorem zero_eq : (0 : R) = intCast 0 := ofNat_eq 0
theorem one_eq : (1 : R) = intCast 1 := ofNat_eq 1

@[simp] theorem add_zero' (a : R) : a + 0 = a := by rw [zero_eq]; exact add_zero a
@[simp] theorem zero_add (a : R) : 0 + a = a := by rw [add_comm]; exact add_zero' a
@[simp] theorem mul_one' (a : R) : a * 1 = a := by rw [one_eq]; exact mul_one a
@[simp] theorem one_mul (a : R) : 1 * a = a := by rw [mul_comm]; exact mul_one' a
theorem add_neg' (a : R) : a + -a = 0 := by rw [zero_eq]; exact add_neg a
theorem neg_add' (a : R) : -a + a = 0 := by rw [add_comm]; exact add_neg' a
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  calc b = -a + (a + b) := by rw [← add_assoc, neg_add', zero_add]
    _ = -a + (a + c) := by rw [h]
    _ = c := by rw [← add_assoc, neg_add', zero_add]
theorem add_right_cancel {a b c : R} (h : b + a = c + a) : b = c := by
  rw [add_comm b, add_comm c] at h; exact add_left_cancel h
@[simp] theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← mul_add, add_zero', add_zero']
  exact add_left_cancel h
@[simp] theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a
theorem neg_eq_of_add {a b : R} (h : a + b = 0) : -a = b := by
  have : a + -a = a + b := by rw [add_neg', h]
  exact add_left_cancel this
@[simp] theorem neg_neg (a : R) : - -a = a := neg_eq_of_add (neg_add' a)
theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  apply Eq.symm; apply neg_eq_of_add
  rw [← add_mul, add_neg', zero_mul]
theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add
  rw [add_assoc, add_comm (-a), ← add_assoc b, add_neg', zero_add, add_neg']
@[simp] theorem neg_zero : -(0 : R) = 0 := neg_eq_of_add (add_zero' 0)
@[simp] theorem sub_self (a : R) : a - a = 0 := by rw [sub_eq, add_neg']
theorem intCast_zero : (intCast 0 : R) = 0 := zero_eq.symm
theorem intCast_one : (intCast 1 : R) = 1 := one_eq.symm
theorem intCast_neg (n : Int) : (intCast (-n) : R) = -intCast n := by
  apply Eq.symm; apply neg_eq_of_add
  rw [← intCast_add, Int.add_right_neg, intCast_zero]
theorem intCast_sub (m n : Int) : (intCast (m - n) : R) = intCast m - intCast n := by
  rw [Int.sub_eq_add_neg, intCast_add, intCast_neg, sub_eq]
theorem intCast_natCast_succ (n : Nat) :
    (intCast ((n + 1 : Nat) : Int) : R) = intCast (n : Int) + 1 := by
  rw [Int.natCast_add, intCast_add, Int.natCast_one, intCast_one]
@[simp] theorem pow_zero' (a : R) : a ^ 0 = 1 := by rw [pow_zero, intCast_one]
theorem pow_one (a : R) : a ^ 1 = a := by rw [pow_succ, pow_zero', one_mul]
theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]
theorem pow_mul (a : R) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]
theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, mul_assoc, mul_assoc, ← mul_assoc (b ^ n),
      mul_comm (b ^ n) a, mul_assoc]
theorem one_pow (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, one_mul]
theorem zero_pow (n : Nat) : (0 : R) ^ (n + 1) = 0 := by
  rw [pow_succ, mul_zero]
theorem intCast_pow (m : Int) (n : Nat) : (intCast (m ^ n) : R) = intCast m ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, intCast_one, pow_zero']
  | succ n ih => rw [Int.pow_succ, intCast_mul, ih, pow_succ]

end CRing

/-! ## Reflection -/

namespace RingNF

/-- Syntactic ring expressions over atoms indexed by naturals. -/
inductive RE where
  | atom (i : Nat)
  | lit (n : Nat)
  | int (z : Int)
  | add (a b : RE)
  | mul (a b : RE)
  | neg (a : RE)
  | sub (a b : RE)
  | pow (a : RE) (n : Nat)

open CRing

variable {R : Type u} [CRing R]

/-- Atom lookup. -/
def getAtom (env : List R) (i : Nat) : R := env.getD i 0

/-- Denotation of a syntactic expression. -/
def RE.denote (env : List R) : RE → R
  | .atom i => getAtom env i
  | .lit n => OfNat.ofNat n
  | .int z => intCast z
  | .add a b => a.denote env + b.denote env
  | .mul a b => a.denote env * b.denote env
  | .neg a => -a.denote env
  | .sub a b => a.denote env - b.denote env
  | .pow a n => a.denote env ^ n

/-- Monomials: sorted lists of atom indices. -/
abbrev Mon := List Nat

/-- Insert an atom index into a sorted monomial. -/
def minsert (x : Nat) : Mon → Mon
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: minsert x ys

/-- Product of monomials. -/
def mmul (a b : Mon) : Mon := a.foldr minsert b

/-- Lexicographic strict order on monomials. -/
def mlt : Mon → Mon → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x = y then mlt xs ys else false

/-- Normal forms: lists of (coefficient, monomial). -/
abbrev NF := List (Int × Mon)

/-- Insert a term, merging equal monomials. -/
def pins (t : Int × Mon) : NF → NF
  | [] => if t.1 = 0 then [] else [t]
  | s :: l =>
    if t.2 = s.2 then
      (if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l)
    else if mlt t.2 s.2 then
      (if t.1 = 0 then s :: l else t :: s :: l)
    else s :: pins t l

def padd (a b : NF) : NF := a.foldr pins b

def tmul (t s : Int × Mon) : Int × Mon := (t.1 * s.1, mmul t.2 s.2)

def pmulTerm (t : Int × Mon) (b : NF) (acc : NF) : NF := b.foldr (fun s acc => pins (tmul t s) acc) acc

def pmul (a b : NF) : NF := a.foldr (fun t acc => pmulTerm t b acc) []

def pneg (a : NF) : NF := a.map (fun t => (-t.1, t.2))

def ppow (a : NF) : Nat → NF
  | 0 => [(1, [])]
  | n + 1 => pmul (ppow a n) a

def pconst (z : Int) : NF := if z = 0 then [] else [(z, [])]

def RE.norm : RE → NF
  | .atom i => [(1, [i])]
  | .lit n => pconst n
  | .int z => pconst z
  | .add a b => padd a.norm b.norm
  | .mul a b => pmul a.norm b.norm
  | .neg a => pneg a.norm
  | .sub a b => padd a.norm (pneg b.norm)
  | .pow a n => ppow a.norm n

def mden (env : List R) (m : Mon) : R := m.foldr (fun i acc => getAtom env i * acc) 1

def nden (env : List R) (l : NF) : R := l.foldr (fun t acc => intCast t.1 * mden env t.2 + acc) 0

theorem mden_minsert (env : List R) (x : Nat) (m : Mon) :
    mden env (minsert x m) = getAtom env x * mden env m := by
  induction m with
  | nil => rfl
  | cons y ys ih =>
    unfold minsert
    split
    · rfl
    · show getAtom env y * mden env (minsert x ys) = getAtom env x * (getAtom env y * mden env ys)
      rw [ih, ← mul_assoc, ← mul_assoc, mul_comm (getAtom env y)]

theorem mden_mmul (env : List R) (a b : Mon) : mden env (mmul a b) = mden env a * mden env b := by
  induction a with
  | nil => show mden env b = 1 * mden env b; rw [one_mul]
  | cons x xs ih =>
    show mden env (minsert x (mmul xs b)) = (getAtom env x * mden env xs) * mden env b
    rw [mden_minsert, ih, mul_assoc]

theorem nden_cons (env : List R) (t : Int × Mon) (l : NF) :
    nden env (t :: l) = intCast t.1 * mden env t.2 + nden env l := rfl

theorem nden_pins (env : List R) (t : Int × Mon) (l : NF) :
    nden env (pins t l) = intCast t.1 * mden env t.2 + nden env l := by
  induction l with
  | nil =>
    unfold pins
    split
    · next h => rw [h, intCast_zero, zero_mul, zero_add]
    · rfl
  | cons s l ih =>
    unfold pins
    split
    · next h =>
      split
      · next h2 =>
        rw [nden_cons, h, ← add_assoc, ← add_mul, ← intCast_add, h2, intCast_zero, zero_mul,
          zero_add]
      · next h2 =>
        rw [nden_cons, nden_cons, intCast_add, add_mul, h, add_assoc]
    · split
      · split
        · next h3 => rw [h3, intCast_zero, zero_mul, zero_add]
        · rfl
      · rw [nden_cons, nden_cons, ih, ← add_assoc, ← add_assoc, add_comm (intCast s.1 * _)]

theorem nden_padd (env : List R) (a b : NF) : nden env (padd a b) = nden env a + nden env b := by
  induction a with
  | nil => show nden env b = 0 + nden env b; rw [zero_add]
  | cons t a ih =>
    show nden env (pins t (padd a b)) = _
    rw [nden_pins, ih, nden_cons, add_assoc]

theorem nden_pmulTerm (env : List R) (t : Int × Mon) (b acc : NF) :
    nden env (pmulTerm t b acc) = intCast t.1 * mden env t.2 * nden env b + nden env acc := by
  induction b with
  | nil => show nden env acc = _ * 0 + nden env acc; rw [mul_zero, zero_add]
  | cons s b ih =>
    show nden env (pins (tmul t s) (pmulTerm t b acc)) = _
    rw [nden_pins, ih, nden_cons]
    show intCast (t.1 * s.1) * mden env (mmul t.2 s.2) + _ = _
    rw [intCast_mul, mden_mmul, mul_add, add_assoc]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, mul_comm (intCast s.1)]

theorem nden_pmul (env : List R) (a b : NF) : nden env (pmul a b) = nden env a * nden env b := by
  induction a with
  | nil => show (0 : R) = 0 * nden env b; rw [zero_mul]
  | cons t a ih =>
    show nden env (pmulTerm t b (pmul a b)) = _
    rw [nden_pmulTerm, ih, nden_cons, add_mul]

theorem nden_pneg (env : List R) (a : NF) : nden env (pneg a) = -nden env a := by
  induction a with
  | nil => show (0 : R) = -0; rw [neg_zero]
  | cons t a ih =>
    show intCast (-t.1) * mden env t.2 + nden env (pneg a) = _
    rw [ih, nden_cons, neg_add, intCast_neg, neg_mul]

theorem nden_ppow (env : List R) (a : NF) (n : Nat) : nden env (ppow a n) = nden env a ^ n := by
  induction n with
  | zero =>
    show intCast 1 * (1 : R) + 0 = _
    rw [intCast_one, one_mul, add_zero', pow_zero']
  | succ n ih =>
    show nden env (pmul (ppow a n) a) = _
    rw [nden_pmul, ih, pow_succ]

theorem nden_pconst (env : List R) (z : Int) : nden env (pconst z) = intCast z := by
  unfold pconst
  split
  · next h => rw [h, intCast_zero]; rfl
  · show intCast z * (1 : R) + 0 = _
    rw [mul_one', add_zero']

theorem nden_norm (env : List R) (e : RE) : nden env e.norm = e.denote env := by
  induction e with
  | atom i =>
    show intCast 1 * (getAtom env i * 1) + 0 = getAtom env i
    rw [intCast_one, one_mul, mul_one', add_zero']
  | lit n => show nden env (pconst n) = OfNat.ofNat n; rw [nden_pconst, ofNat_eq]
  | int z => exact nden_pconst env z
  | add a b iha ihb => show nden env (padd _ _) = _; rw [nden_padd, iha, ihb]; rfl
  | mul a b iha ihb => show nden env (pmul _ _) = _; rw [nden_pmul, iha, ihb]; rfl
  | neg a iha => show nden env (pneg _) = _; rw [nden_pneg, iha]; rfl
  | sub a b iha ihb =>
    show nden env (padd _ (pneg _)) = _
    rw [nden_padd, nden_pneg, iha, ihb]; exact (sub_eq _ _).symm
  | pow a n iha => show nden env (ppow _ n) = _; rw [nden_ppow, iha]; rfl

theorem eq_of_norm_eq (env : List R) (a b : RE) (h : a.norm = b.norm) :
    a.denote env = b.denote env := by
  rw [← nden_norm, ← nden_norm, h]

/-! ### Reification by type-class resolution (no meta code) -/

/-- `AtomIdx x c i c'`: atom `x` sits at index `i` of the extended context `c'`. -/
class AtomIdx (x : R) (c : List R) (i : outParam Nat) (c' : outParam (List R)) : Prop where
  ext : ∃ t, c' = c ++ t
  get : ∀ t, getAtom (c' ++ t) i = x

instance (priority := high) AtomIdx.head (x : R) (l : List R) : AtomIdx x (x :: l) 0 (x :: l) where
  ext := ⟨[], (List.append_nil _).symm⟩
  get _ := rfl

instance (priority := low) AtomIdx.nil (x : R) : AtomIdx x [] 0 [x] where
  ext := ⟨[x], rfl⟩
  get _ := rfl

instance AtomIdx.tail (x y : R) (l l' : List R) (i : Nat) [h : AtomIdx x l i l'] :
    AtomIdx x (y :: l) (i + 1) (y :: l') where
  ext := by
    obtain ⟨t, ht⟩ := h.ext
    exact ⟨t, by rw [ht]; rfl⟩
  get t := h.get t

/-- Marker for numeral exponents (symbolic exponents are treated as atoms). -/
class IsNatLit (n : Nat) : Prop where

instance isNatLit_0 : IsNatLit 0 := ⟨⟩
instance isNatLit_1 : IsNatLit 1 := ⟨⟩
instance isNatLit_2 : IsNatLit 2 := ⟨⟩
instance isNatLit_3 : IsNatLit 3 := ⟨⟩
instance isNatLit_4 : IsNatLit 4 := ⟨⟩
instance isNatLit_5 : IsNatLit 5 := ⟨⟩
instance isNatLit_6 : IsNatLit 6 := ⟨⟩
instance isNatLit_7 : IsNatLit 7 := ⟨⟩
instance isNatLit_8 : IsNatLit 8 := ⟨⟩
instance isNatLit_9 : IsNatLit 9 := ⟨⟩
instance isNatLit_10 : IsNatLit 10 := ⟨⟩
instance isNatLit_11 : IsNatLit 11 := ⟨⟩
instance isNatLit_12 : IsNatLit 12 := ⟨⟩
instance isNatLit_13 : IsNatLit 13 := ⟨⟩
instance isNatLit_14 : IsNatLit 14 := ⟨⟩
instance isNatLit_15 : IsNatLit 15 := ⟨⟩
instance isNatLit_16 : IsNatLit 16 := ⟨⟩
instance isNatLit_17 : IsNatLit 17 := ⟨⟩
instance isNatLit_18 : IsNatLit 18 := ⟨⟩
instance isNatLit_19 : IsNatLit 19 := ⟨⟩
instance isNatLit_20 : IsNatLit 20 := ⟨⟩
instance isNatLit_21 : IsNatLit 21 := ⟨⟩
instance isNatLit_22 : IsNatLit 22 := ⟨⟩
instance isNatLit_23 : IsNatLit 23 := ⟨⟩
instance isNatLit_24 : IsNatLit 24 := ⟨⟩
instance isNatLit_25 : IsNatLit 25 := ⟨⟩
instance isNatLit_26 : IsNatLit 26 := ⟨⟩
instance isNatLit_27 : IsNatLit 27 := ⟨⟩
instance isNatLit_28 : IsNatLit 28 := ⟨⟩
instance isNatLit_29 : IsNatLit 29 := ⟨⟩
instance isNatLit_30 : IsNatLit 30 := ⟨⟩
instance isNatLit_31 : IsNatLit 31 := ⟨⟩
instance isNatLit_32 : IsNatLit 32 := ⟨⟩
instance isNatLit_33 : IsNatLit 33 := ⟨⟩
instance isNatLit_34 : IsNatLit 34 := ⟨⟩
instance isNatLit_35 : IsNatLit 35 := ⟨⟩
instance isNatLit_36 : IsNatLit 36 := ⟨⟩
instance isNatLit_37 : IsNatLit 37 := ⟨⟩
instance isNatLit_38 : IsNatLit 38 := ⟨⟩
instance isNatLit_39 : IsNatLit 39 := ⟨⟩
instance isNatLit_40 : IsNatLit 40 := ⟨⟩
instance isNatLit_41 : IsNatLit 41 := ⟨⟩
instance isNatLit_42 : IsNatLit 42 := ⟨⟩
instance isNatLit_43 : IsNatLit 43 := ⟨⟩
instance isNatLit_44 : IsNatLit 44 := ⟨⟩
instance isNatLit_45 : IsNatLit 45 := ⟨⟩
instance isNatLit_46 : IsNatLit 46 := ⟨⟩
instance isNatLit_47 : IsNatLit 47 := ⟨⟩
instance isNatLit_48 : IsNatLit 48 := ⟨⟩
instance isNatLit_49 : IsNatLit 49 := ⟨⟩
instance isNatLit_50 : IsNatLit 50 := ⟨⟩
instance isNatLit_51 : IsNatLit 51 := ⟨⟩
instance isNatLit_52 : IsNatLit 52 := ⟨⟩
instance isNatLit_53 : IsNatLit 53 := ⟨⟩
instance isNatLit_54 : IsNatLit 54 := ⟨⟩
instance isNatLit_55 : IsNatLit 55 := ⟨⟩
instance isNatLit_56 : IsNatLit 56 := ⟨⟩
instance isNatLit_57 : IsNatLit 57 := ⟨⟩
instance isNatLit_58 : IsNatLit 58 := ⟨⟩
instance isNatLit_59 : IsNatLit 59 := ⟨⟩
instance isNatLit_60 : IsNatLit 60 := ⟨⟩
instance isNatLit_61 : IsNatLit 61 := ⟨⟩
instance isNatLit_62 : IsNatLit 62 := ⟨⟩
instance isNatLit_63 : IsNatLit 63 := ⟨⟩
instance isNatLit_64 : IsNatLit 64 := ⟨⟩
instance isNatLit_65 : IsNatLit 65 := ⟨⟩
instance isNatLit_66 : IsNatLit 66 := ⟨⟩
instance isNatLit_67 : IsNatLit 67 := ⟨⟩
instance isNatLit_68 : IsNatLit 68 := ⟨⟩
instance isNatLit_69 : IsNatLit 69 := ⟨⟩
instance isNatLit_70 : IsNatLit 70 := ⟨⟩
instance isNatLit_71 : IsNatLit 71 := ⟨⟩
instance isNatLit_72 : IsNatLit 72 := ⟨⟩
instance isNatLit_73 : IsNatLit 73 := ⟨⟩
instance isNatLit_74 : IsNatLit 74 := ⟨⟩
instance isNatLit_75 : IsNatLit 75 := ⟨⟩
instance isNatLit_76 : IsNatLit 76 := ⟨⟩
instance isNatLit_77 : IsNatLit 77 := ⟨⟩
instance isNatLit_78 : IsNatLit 78 := ⟨⟩
instance isNatLit_79 : IsNatLit 79 := ⟨⟩
instance isNatLit_80 : IsNatLit 80 := ⟨⟩
instance isNatLit_81 : IsNatLit 81 := ⟨⟩
instance isNatLit_82 : IsNatLit 82 := ⟨⟩
instance isNatLit_83 : IsNatLit 83 := ⟨⟩
instance isNatLit_84 : IsNatLit 84 := ⟨⟩
instance isNatLit_85 : IsNatLit 85 := ⟨⟩
instance isNatLit_86 : IsNatLit 86 := ⟨⟩
instance isNatLit_87 : IsNatLit 87 := ⟨⟩
instance isNatLit_88 : IsNatLit 88 := ⟨⟩
instance isNatLit_89 : IsNatLit 89 := ⟨⟩
instance isNatLit_90 : IsNatLit 90 := ⟨⟩
instance isNatLit_91 : IsNatLit 91 := ⟨⟩
instance isNatLit_92 : IsNatLit 92 := ⟨⟩
instance isNatLit_93 : IsNatLit 93 := ⟨⟩
instance isNatLit_94 : IsNatLit 94 := ⟨⟩
instance isNatLit_95 : IsNatLit 95 := ⟨⟩
instance isNatLit_96 : IsNatLit 96 := ⟨⟩
instance isNatLit_97 : IsNatLit 97 := ⟨⟩
instance isNatLit_98 : IsNatLit 98 := ⟨⟩
instance isNatLit_99 : IsNatLit 99 := ⟨⟩
instance isNatLit_100 : IsNatLit 100 := ⟨⟩
instance isNatLit_101 : IsNatLit 101 := ⟨⟩
instance isNatLit_102 : IsNatLit 102 := ⟨⟩
instance isNatLit_103 : IsNatLit 103 := ⟨⟩
instance isNatLit_104 : IsNatLit 104 := ⟨⟩
instance isNatLit_105 : IsNatLit 105 := ⟨⟩
instance isNatLit_106 : IsNatLit 106 := ⟨⟩
instance isNatLit_107 : IsNatLit 107 := ⟨⟩
instance isNatLit_108 : IsNatLit 108 := ⟨⟩
instance isNatLit_109 : IsNatLit 109 := ⟨⟩
instance isNatLit_110 : IsNatLit 110 := ⟨⟩
instance isNatLit_111 : IsNatLit 111 := ⟨⟩
instance isNatLit_112 : IsNatLit 112 := ⟨⟩
instance isNatLit_113 : IsNatLit 113 := ⟨⟩
instance isNatLit_114 : IsNatLit 114 := ⟨⟩
instance isNatLit_115 : IsNatLit 115 := ⟨⟩
instance isNatLit_116 : IsNatLit 116 := ⟨⟩
instance isNatLit_117 : IsNatLit 117 := ⟨⟩
instance isNatLit_118 : IsNatLit 118 := ⟨⟩
instance isNatLit_119 : IsNatLit 119 := ⟨⟩
instance isNatLit_120 : IsNatLit 120 := ⟨⟩
instance isNatLit_121 : IsNatLit 121 := ⟨⟩
instance isNatLit_122 : IsNatLit 122 := ⟨⟩
instance isNatLit_123 : IsNatLit 123 := ⟨⟩
instance isNatLit_124 : IsNatLit 124 := ⟨⟩
instance isNatLit_125 : IsNatLit 125 := ⟨⟩
instance isNatLit_126 : IsNatLit 126 := ⟨⟩
instance isNatLit_127 : IsNatLit 127 := ⟨⟩
instance isNatLit_128 : IsNatLit 128 := ⟨⟩

/-- `Reify x c e c'`: `e` denotes `x` in every extension of the context `c'`, which extends `c`. -/
class Reify (x : R) (c : List R) (e : outParam RE) (c' : outParam (List R)) : Prop where
  ext : ∃ t, c' = c ++ t
  den : ∀ t, e.denote (c' ++ t) = x

omit [CRing R] in
theorem reify_trans {c c1 c2 : List R} (h1 : ∃ t, c1 = c ++ t) (h2 : ∃ t, c2 = c1 ++ t) :
    ∃ t, c2 = c ++ t := by
  obtain ⟨t1, rfl⟩ := h1
  obtain ⟨t2, rfl⟩ := h2
  exact ⟨t1 ++ t2, List.append_assoc _ _ _⟩

theorem reify_lift {e : RE} {x : R} {c1 c2 : List R} (h : ∀ t, e.denote (c1 ++ t) = x)
    (h2 : ∃ t, c2 = c1 ++ t) (t : List R) : e.denote (c2 ++ t) = x := by
  obtain ⟨t2, rfl⟩ := h2
  rw [List.append_assoc]; exact h _

instance (priority := low) Reify.atom (x : R) (c c' : List R) (i : Nat) [h : AtomIdx x c i c'] :
    Reify x c (.atom i) c' where
  ext := h.ext
  den t := h.get t

instance Reify.add (a b : R) (c c1 c2 : List R) (e1 e2 : RE) [h1 : Reify a c e1 c1]
    [h2 : Reify b c1 e2 c2] : Reify (a + b) c (.add e1 e2) c2 where
  ext := reify_trans h1.ext h2.ext
  den t := by
    show e1.denote _ + e2.denote _ = _
    rw [reify_lift h1.den h2.ext, h2.den]

instance Reify.mul (a b : R) (c c1 c2 : List R) (e1 e2 : RE) [h1 : Reify a c e1 c1]
    [h2 : Reify b c1 e2 c2] : Reify (a * b) c (.mul e1 e2) c2 where
  ext := reify_trans h1.ext h2.ext
  den t := by
    show e1.denote _ * e2.denote _ = _
    rw [reify_lift h1.den h2.ext, h2.den]

instance Reify.sub (a b : R) (c c1 c2 : List R) (e1 e2 : RE) [h1 : Reify a c e1 c1]
    [h2 : Reify b c1 e2 c2] : Reify (a - b) c (.sub e1 e2) c2 where
  ext := reify_trans h1.ext h2.ext
  den t := by
    show e1.denote _ - e2.denote _ = _
    rw [reify_lift h1.den h2.ext, h2.den]

instance Reify.neg (a : R) (c c1 : List R) (e1 : RE) [h1 : Reify a c e1 c1] :
    Reify (-a) c (.neg e1) c1 where
  ext := h1.ext
  den t := by
    show -e1.denote _ = _
    rw [h1.den]

instance Reify.pow (a : R) (n : Nat) (c c1 : List R) (e1 : RE) [IsNatLit n]
    [h1 : Reify a c e1 c1] : Reify (a ^ n) c (.pow e1 n) c1 where
  ext := h1.ext
  den t := by
    show e1.denote _ ^ n = _
    rw [h1.den]

instance Reify.lit (n : Nat) (c : List R) [IsNatLit n] :
    Reify (no_index (OfNat.ofNat n : R)) c (.lit n) c where
  ext := ⟨[], (List.append_nil _).symm⟩
  den _ := rfl

theorem cring_eq {x y : R} {c1 c2 : List R} {e1 e2 : RE} [h1 : Reify x [] e1 c1]
    [h2 : Reify y c1 e2 c2] (h : e1.norm = e2.norm) : x = y := by
  have hx : e1.denote c2 = x := by
    have := reify_lift h1.den h2.ext []
    rwa [List.append_nil] at this
  have hy : e2.denote c2 = y := by
    have := h2.den []
    rwa [List.append_nil] at this
  rw [← hx, ← hy]
  exact eq_of_norm_eq c2 e1 e2 h

end RingNF

/-- `cring` proves polynomial identities (integer coefficients, numeral exponents) in any
`CRing`, by type-class reification and kernel evaluation of normal forms. -/
macro "cring" : tactic => `(tactic| (apply RingNF.cring_eq; set_option maxRecDepth 100000 in rfl))

end WittPoleSpectrum

/-!
# Prime fields `Fp p := Fin p`, binomial sums, Frobenius and Fermat
-/

namespace WittPoleSpectrum
open CRing

instance instCRingInt : CRing Int where
  intCast z := z
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  sub_eq a b := Int.sub_eq_add_neg (a := a) (b := b)
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  pow_zero a := Int.pow_zero a
  pow_succ a n := Int.pow_succ a n
  ofNat_eq _ := rfl
  intCast_add _ _ := rfl
  intCast_mul _ _ := rfl

theorem intCast_int (z : Int) : (CRing.intCast z : Int) = z := rfl

/-! ## Finite sums -/

/-- `sumR f n = f 0 + ⋯ + f (n-1)`. -/
def sumR {R : Type u} [CRing R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumR f n + f n

section Sums
variable {R : Type u} [CRing R]

@[simp] theorem sumR_zero (f : Nat → R) : sumR f 0 = 0 := rfl
theorem sumR_succ (f : Nat → R) (n : Nat) : sumR f (n + 1) = sumR f n + f n := rfl

theorem sumR_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR_succ, sumR_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumR_add (f g : Nat → R) (n : Nat) :
    sumR (fun i => f i + g i) n = sumR f n + sumR g n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumR_succ, sumR_succ, sumR_succ, ih]; cring

theorem mul_sumR (c : R) (f : Nat → R) (n : Nat) :
    c * sumR f n = sumR (fun i => c * f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumR_succ, sumR_succ, ← ih, mul_add]

theorem sumR_mul (c : R) (f : Nat → R) (n : Nat) :
    sumR f n * c = sumR (fun i => f i * c) n := by
  rw [mul_comm, mul_sumR]; exact sumR_congr (fun i _ => mul_comm _ _)

theorem sumR_neg (f : Nat → R) (n : Nat) : sumR (fun i => -f i) n = -sumR f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumR_succ, sumR_succ, ih, neg_add]

theorem sumR_const_zero (n : Nat) : sumR (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumR_succ, ih, zero_add]

theorem sumR_zero_fun {f : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = 0) : sumR f n = 0 := by
  rw [sumR_congr h, sumR_const_zero]

theorem sumR_shift (f : Nat → R) (n : Nat) :
    sumR f (n + 1) = f 0 + sumR (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumR_succ]
  | succ n ih => rw [sumR_succ, ih, sumR_succ, add_assoc]

theorem intCast_sumR (f : Nat → Int) (n : Nat) :
    (intCast (sumR f n) : R) = sumR (fun i => intCast (f i)) n := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih => rw [sumR_succ, sumR_succ, intCast_add, ih]

/-- Single nonzero term. -/
theorem sumR_single {f : Nat → R} {n j : Nat} (hj : j < n) (h : ∀ i, i < n → i ≠ j → f i = 0) :
    sumR f n = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rw [sumR_succ]
    by_cases hjn : j = n
    · subst hjn
      rw [sumR_zero_fun (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · rw [h n (Nat.lt_succ_self n) (fun e => hjn e.symm), add_zero',
        ih (by omega) (fun i hi hij => h i (Nat.lt_succ_of_lt hi) hij)]

end Sums

/-! ## Binomial coefficients -/

/-- Binomial coefficients (Pascal recursion). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega : n < k),
      choose_eq_zero_of_lt (by omega : n < k + 1)]
  | _, 0, h => absurd h (Nat.not_lt_zero _)

@[simp] theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_one_right n, choose_zero_right]; omega

theorem succ_mul_choose : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by rw [choose_succ_succ]; simp
  | n + 1, 0 => by rw [choose_one_right, choose_zero_right]; omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    rw [choose_succ_succ (n + 1) (k + 1), Nat.mul_add, choose_succ_succ n k]
    rw [choose_succ_succ n k] at h1
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at h1 h2 ⊢
    omega

/-! ## Binomial theorem -/

section Binom
variable {R : Type u} [CRing R]

theorem add_pow (a b : R) (n : Nat) :
    (a + b) ^ n = sumR (fun j => intCast (choose n j : Int) * a ^ j * b ^ (n - j)) (n + 1) := by
  induction n with
  | zero => simp [sumR_succ, intCast_one]
  | succ n ih =>
    rw [pow_succ, ih, mul_add, sumR_mul, sumR_mul]
    -- RHS: split off j = 0 and shift
    rw [sumR_shift (fun j => intCast (choose (n + 1) j : Int) * a ^ j * b ^ (n + 1 - j)) (n + 1)]
    have hshift : sumR (fun i => intCast (choose (n + 1) (i + 1) : Int) * a ^ (i + 1) *
        b ^ (n + 1 - (i + 1))) (n + 1) =
        sumR (fun i => intCast (choose n i : Int) * a ^ i * b ^ (n - i) * a) (n + 1) +
        sumR (fun i => intCast (choose n (i + 1) : Int) * a ^ (i + 1) * b ^ (n - i)) (n + 1) := by
      rw [← sumR_add]
      apply sumR_congr
      intro i _
      rw [choose_succ_succ, Nat.add_sub_add_right, Int.natCast_add, intCast_add, pow_succ a i]
      cring
    have hlow : sumR (fun i => intCast (choose n i : Int) * a ^ i * b ^ (n - i) * b) (n + 1) =
        b ^ (n + 1) +
        sumR (fun i => intCast (choose n (i + 1) : Int) * a ^ (i + 1) * b ^ (n - i)) (n + 1) := by
      rw [sumR_shift, sumR_succ (fun i => intCast (choose n (i + 1) : Int) * a ^ (i + 1) *
        b ^ (n - i)) n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      have : sumR (fun i => intCast (choose n (i + 1) : Int) * a ^ (i + 1) * b ^ (n - (i + 1)) * b) n
          = sumR (fun i => intCast (choose n (i + 1) : Int) * a ^ (i + 1) * b ^ (n - i)) n := by
        apply sumR_congr
        intro i hi
        rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ b (n - (i + 1))]
        cring
      rw [this, choose_zero_right, Nat.sub_zero, pow_succ]
      simp only [Int.natCast_zero, intCast_zero, Int.natCast_one, intCast_one]
      cring
    rw [hshift, hlow, choose_zero_right, Nat.sub_zero]
    simp only [Int.natCast_one, intCast_one]
    cring

/-- First-order binomial expansion: `(x+y)^(n+1) = x^(n+1) + (n+1) x^n y + y^2 c`. -/
theorem add_pow_first_order (x y : R) (n : Nat) :
    ∃ c : R, (x + y) ^ (n + 1) = x ^ (n + 1) + intCast ((n + 1 : Nat) : Int) * x ^ n * y + y ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by simp [pow_one, intCast_one]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨x * c + intCast ((n + 1 : Nat) : Int) * x ^ n + y * c, ?_⟩
    rw [pow_succ, hc, intCast_natCast_succ (n + 1), pow_succ x (n + 1), pow_succ x n]
    cring

end Binom

/-! ## Primes -/

/-- `p` is prime. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `p` is an odd prime. -/
def IsOddPrime (p : Nat) : Prop := IsPrime p ∧ p % 2 = 1

theorem isPrime_iff_bounded (p : Nat) :
    IsPrime p ↔ 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0 := by
  constructor
  · intro ⟨h2, h⟩
    refine ⟨h2, fun d hd h2d hmod => ?_⟩
    rcases h d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega
  · intro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases hd0 : d = 0
    · subst hd0; rw [Nat.zero_dvd] at hd; omega
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases hdp : d = p
    · exact Or.inr hdp
    exact absurd (Nat.mod_eq_zero_of_dvd hd) (h d (by omega) (by omega))

instance decIsPrime (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff _ (isPrime_iff_bounded p).symm

instance decIsOddPrime (p : Nat) : Decidable (IsOddPrime p) :=
  inferInstanceAs (Decidable (IsPrime p ∧ p % 2 = 1))

/-- Typeclass wrapper: `p` is prime. -/
class PrimeP (p : Nat) : Prop where
  prime : IsPrime p

/-- Typeclass wrapper: `p` is an odd prime. -/
class OddPrime (p : Nat) : Prop extends PrimeP p where
  odd : p % 2 = 1

theorem OddPrime.isOddPrime (p : Nat) [h : OddPrime p] : IsOddPrime p := ⟨h.prime, h.odd⟩

theorem isPrime_3 : IsPrime 3 := by decide
theorem isPrime_5 : IsPrime 5 := by decide
theorem isPrime_7 : IsPrime 7 := by decide
theorem isPrime_11 : IsPrime 11 := by decide
theorem isOddPrime_3 : IsOddPrime 3 := by decide
theorem isOddPrime_5 : IsOddPrime 5 := by decide
theorem isOddPrime_7 : IsOddPrime 7 := by decide
theorem isOddPrime_11 : IsOddPrime 11 := by decide

instance oddPrime_3 : OddPrime 3 := { prime := isPrime_3, odd := rfl }
instance oddPrime_5 : OddPrime 5 := { prime := isPrime_5, odd := rfl }
instance oddPrime_7 : OddPrime 7 := { prime := isPrime_7, odd := rfl }
instance oddPrime_11 : OddPrime 11 := { prime := isPrime_11, odd := rfl }

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hg h

theorem IsPrime.not_dvd_of_pos_lt {p a : Nat} (_hp : IsPrime p) (h0 : 0 < a) (h1 : a < p) :
    ¬ p ∣ a := fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem IsPrime.dvd_choose {p j : Nat} (hp : IsPrime p) (h0 : 0 < j) (h1 : j < p) :
    p ∣ choose p j := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h := succ_mul_choose p' j'
  have hd : p' + 1 ∣ (j' + 1) * choose (p' + 1) (j' + 1) := ⟨choose p' j', h⟩
  rcases hp.dvd_mul hd with h2 | h2
  · exact absurd h2 (hp.not_dvd_of_pos_lt h0 h1)
  · exact h2

theorem IsPrime.int_dvd_mul {p : Nat} {a b : Int} (hp : IsPrime p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [← Int.natAbs_dvd, Int.natAbs_natCast] at h ⊢
  rw [← Int.natAbs_dvd, Int.natAbs_natCast]
  have h' : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp h
  rcases hp.dvd_mul h' with h2 | h2
  · exact Or.inl (Int.ofNat_dvd_left.mpr h2)
  · exact Or.inr (Int.ofNat_dvd_left.mpr h2)

/-! ## Extended Euclid -/

/-- Extended Euclid with fuel: returns `(x, y, g)` with `x*a + y*b = g`. -/
def xgcdAux : Nat → Nat → Nat → Int × Int × Nat
  | 0, a, _ => (1, 0, a)
  | fuel + 1, a, b =>
    if b = 0 then (1, 0, a) else
      let r := xgcdAux fuel b (a % b)
      (r.2.1, r.1 - ((a / b : Nat) : Int) * r.2.1, r.2.2)

/-- Extended Euclid. -/
def extGcd (a b : Nat) : Int × Int × Nat := xgcdAux (b + 1) a b

theorem xgcdAux_succ (fuel a b : Nat) : xgcdAux (fuel + 1) a b =
    if b = 0 then (1, 0, a) else
      let r := xgcdAux fuel b (a % b)
      (r.2.1, r.1 - ((a / b : Nat) : Int) * r.2.1, r.2.2) := rfl

theorem xgcdAux_spec : ∀ (fuel a b : Nat), b < fuel →
    (xgcdAux fuel a b).1 * a + (xgcdAux fuel a b).2.1 * b = (xgcdAux fuel a b).2.2 ∧
    (xgcdAux fuel a b).2.2 ∣ a ∧ (xgcdAux fuel a b).2.2 ∣ b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, b, h => by
    rw [xgcdAux_succ]
    split
    · next hb => subst hb; simp
    · next hb =>
      have hlt : a % b < fuel := by have := Nat.mod_lt a (Nat.pos_of_ne_zero hb); omega
      obtain ⟨h1, h2, h3⟩ := xgcdAux_spec fuel b (a % b) hlt
      refine ⟨?_, ?_, h2⟩
      · simp only
        have hdiv : ((a : Int)) = ((a % b : Nat) : Int) + ((a / b : Nat) : Int) * (b : Int) := by
          have := Nat.mod_add_div a b
          rw [← Int.natCast_mul, ← Int.natCast_add]
          exact congrArg _ (by rw [Nat.mul_comm]; omega)
        rw [← h1, hdiv]
        cring
      · have := (Nat.dvd_mod_iff h2).mp h3
        exact this

theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 * a + (extGcd a b).2.1 * b = (extGcd a b).2.2 ∧
    (extGcd a b).2.2 ∣ a ∧ (extGcd a b).2.2 ∣ b :=
  xgcdAux_spec (b + 1) a b (Nat.lt_succ_self b)

/-! ## The prime field -/

/-- The prime field `𝔽_p`, as `Fin p`. -/
def Fp (p : Nat) := Fin p

namespace Fp
variable {p : Nat} [hp : PrimeP p]

theorem p_pos : 0 < p := hp.prime.pos
theorem p_int_pos : (0 : Int) < p := Int.ofNat_lt.mpr p_pos
theorem p_int_ne : (p : Int) ≠ 0 := Int.ne_of_gt p_int_pos

instance instDecEq : DecidableEq (Fp p) := inferInstanceAs (DecidableEq (Fin p))

/-- Underlying natural number. -/
def val (a : Fp p) : Nat := Fin.val a

omit hp in
theorem val_lt (a : Fp p) : a.val < p := Fin.isLt a

omit hp in
theorem ext {a b : Fp p} (h : a.val = b.val) : a = b := Fin.ext h

/-- Reduction of an integer modulo `p`. -/
def ofInt (z : Int) : Fp p :=
  ⟨(z % p).toNat, by
    have h1 := Int.emod_nonneg z (p_int_ne (p := p))
    have h2 := Int.emod_lt_of_pos z (p_int_pos (p := p))
    exact (Int.toNat_lt h1).mpr h2⟩

theorem val_ofInt (z : Int) : ((ofInt z : Fp p).val : Int) = z % p :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (p_int_ne (p := p)))

theorem ofInt_val (a : Fp p) : ofInt (a.val : Int) = a := by
  apply ext
  have h := val_ofInt (p := p) (a.val : Int)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (val_lt a))] at h
  exact Int.ofNat_inj.mp h

theorem ofInt_eq_iff {a b : Int} : (ofInt a : Fp p) = ofInt b ↔ a % p = b % p := by
  constructor
  · intro h
    rw [← val_ofInt (p := p), ← val_ofInt (p := p), h]
  · intro h
    apply ext
    apply Int.ofNat_inj.mp
    rw [val_ofInt, val_ofInt, h]

theorem ofInt_emod (z : Int) : (ofInt (z % p) : Fp p) = ofInt z :=
  ofInt_eq_iff.mpr (Int.emod_emod z p)

theorem ofInt_eq_zero_iff {z : Int} : (ofInt z : Fp p) = ofInt 0 ↔ (p : Int) ∣ z := by
  rw [ofInt_eq_iff, Int.zero_emod, Int.dvd_iff_emod_eq_zero]

instance instAdd : Add (Fp p) := ⟨fun a b => ofInt ((a.val : Int) + b.val)⟩
instance instMul : Mul (Fp p) := ⟨fun a b => ofInt ((a.val : Int) * b.val)⟩
instance instNeg : Neg (Fp p) := ⟨fun a => ofInt (-(a.val : Int))⟩
instance instSub : Sub (Fp p) := ⟨fun a b => ofInt ((a.val : Int) - b.val)⟩
instance instOfNat (n : Nat) : OfNat (Fp p) n := ⟨ofInt n⟩

/-- Exponentiation by repeated multiplication. -/
def npow (a : Fp p) : Nat → Fp p
  | 0 => ofInt 1
  | n + 1 => npow a n * a

instance instHPow : HPow (Fp p) Nat (Fp p) := ⟨npow⟩

theorem add_def (a b : Fp p) : a + b = ofInt ((a.val : Int) + b.val) := rfl
theorem mul_def (a b : Fp p) : a * b = ofInt ((a.val : Int) * b.val) := rfl

theorem ofInt_add (x y : Int) : (ofInt (x + y) : Fp p) = ofInt x + ofInt y := by
  rw [add_def]; apply ofInt_eq_iff.mpr
  rw [val_ofInt, val_ofInt, Int.emod_add_emod, Int.add_emod_emod]

theorem ofInt_mul (x y : Int) : (ofInt (x * y) : Fp p) = ofInt x * ofInt y := by
  rw [mul_def]; apply ofInt_eq_iff.mpr
  rw [val_ofInt, val_ofInt, Int.mul_emod]

theorem ofInt_neg (x : Int) : (ofInt (-x) : Fp p) = -ofInt x := by
  show _ = ofInt (-((ofInt x : Fp p).val : Int))
  apply ofInt_eq_iff.mpr
  rw [val_ofInt]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.dvd_iff_emod_eq_zero.mp
  exact ⟨-(x / p), by rw [Int.emod_def]; cring⟩

theorem sub_def (a b : Fp p) : a - b = ofInt ((a.val : Int) - b.val) := rfl

theorem ofInt_sub (x y : Int) : (ofInt (x - y) : Fp p) = ofInt x - ofInt y := by
  rw [sub_def]; apply ofInt_eq_iff.mpr
  rw [val_ofInt, val_ofInt, Int.sub_emod]

instance instCRing : CRing (Fp p) where
  intCast := ofInt
  add_assoc a b c := by
    rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c, ← ofInt_add, ← ofInt_add, ← ofInt_add,
      ← ofInt_add, Int.add_assoc]
  add_comm a b := by rw [← ofInt_val a, ← ofInt_val b, ← ofInt_add, ← ofInt_add, Int.add_comm]
  add_zero a := by rw [← ofInt_val a, ← ofInt_add, Int.add_zero]
  add_neg a := by rw [← ofInt_val a, ← ofInt_neg, ← ofInt_add, Int.add_right_neg]
  sub_eq a b := by
    rw [← ofInt_val a, ← ofInt_val b, ← ofInt_neg, ← ofInt_add, ← ofInt_sub, Int.sub_eq_add_neg]
  mul_assoc a b c := by
    rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c, ← ofInt_mul, ← ofInt_mul, ← ofInt_mul,
      ← ofInt_mul, Int.mul_assoc]
  mul_comm a b := by rw [← ofInt_val a, ← ofInt_val b, ← ofInt_mul, ← ofInt_mul, Int.mul_comm]
  mul_one a := by rw [← ofInt_val a, ← ofInt_mul, Int.mul_one]
  mul_add a b c := by
    rw [← ofInt_val a, ← ofInt_val b, ← ofInt_val c, ← ofInt_add, ← ofInt_mul, ← ofInt_mul,
      ← ofInt_mul, ← ofInt_add, Int.mul_add]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_eq _ := rfl
  intCast_add := ofInt_add
  intCast_mul := ofInt_mul

theorem intCast_eq (z : Int) : (CRing.intCast z : Fp p) = ofInt z := rfl

theorem zero_eq_ofInt : (0 : Fp p) = ofInt 0 := rfl
theorem one_eq_ofInt : (1 : Fp p) = ofInt 1 := rfl

theorem intCast_eq_zero_iff (z : Int) : (CRing.intCast z : Fp p) = 0 ↔ (p : Int) ∣ z :=
  ofInt_eq_zero_iff

theorem char_eq_zero : (CRing.intCast (p : Int) : Fp p) = 0 :=
  (intCast_eq_zero_iff _).mpr (Int.dvd_refl _)

theorem val_eq_zero_iff (a : Fp p) : a = 0 ↔ a.val = 0 := by
  constructor
  · intro h; subst h; show ((ofInt 0 : Fp p).val) = 0
    have := val_ofInt (p := p) 0
    rw [Int.zero_emod] at this
    exact Int.ofNat_inj.mp this
  · intro h; rw [← ofInt_val a, h]; rfl

/-- Multiplicative inverse via the extended Euclidean algorithm. -/
def inv (a : Fp p) : Fp p := ofInt (extGcd a.val p).1

theorem mul_inv_cancel {a : Fp p} (ha : a ≠ 0) : a * inv a = 1 := by
  obtain ⟨h1, h2, h3⟩ := extGcd_spec a.val p
  have hg : (extGcd a.val p).2.2 = 1 := by
    rcases hp.prime.2 _ h3 with hg | hg
    · exact hg
    · exfalso
      rw [hg] at h2
      have hlt := val_lt a
      have h0 : a.val = 0 := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact h
        · exact absurd (Nat.le_of_dvd h h2) (by omega)
      exact ha ((val_eq_zero_iff a).mpr h0)
  rw [hg] at h1
  show ofInt ((a.val : Int) * ((ofInt (extGcd a.val p).1 : Fp p).val : Int)) = ofInt 1
  apply ofInt_eq_iff.mpr
  rw [Int.mul_emod, val_ofInt, Int.emod_emod, ← Int.mul_emod, Int.mul_comm]
  have : (extGcd a.val p).1 * (a.val : Int) = 1 - (extGcd a.val p).2.1 * p := by
    have := h1; simp only [Int.natCast_one] at this; omega
  rw [this, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]

theorem inv_mul_cancel {a : Fp p} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [CRing.mul_comm]; exact mul_inv_cancel ha

theorem mul_eq_zero {a b : Fp p} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = inv a * a * b := by rw [inv_mul_cancel ha, CRing.one_mul]
      _ = inv a * (a * b) := CRing.mul_assoc _ _ _
      _ = 0 := by rw [h, CRing.mul_zero]

theorem mul_ne_zero {a b : Fp p} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  (mul_eq_zero h).elim ha hb

theorem one_ne_zero : (1 : Fp p) ≠ 0 := by
  intro h
  have e := (ofInt_eq_iff (p := p) (a := 1) (b := 0)).mp h
  rw [Int.zero_emod, Int.emod_eq_of_lt (by decide) (by have := hp.prime.two_le; omega)] at e
  exact absurd e (by decide)

theorem inv_ne_zero {a : Fp p} (ha : a ≠ 0) : inv a ≠ 0 := fun h => by
  have := mul_inv_cancel ha
  rw [h, CRing.mul_zero] at this
  exact one_ne_zero this.symm

theorem pow_ne_zero {a : Fp p} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [CRing.pow_zero']; exact one_ne_zero
  | n + 1 => by rw [CRing.pow_succ]; exact mul_ne_zero (pow_ne_zero ha n) ha

end Fp

/-! ## Frobenius and Fermat -/

section Frob
variable {R : Type u} [CRing R]

theorem intCast_choose_prime_eq_zero {p j : Nat} (hp : IsPrime p)
    (hchar : (intCast (p : Int) : R) = 0) (h0 : 0 < j) (h1 : j < p) :
    (intCast (choose p j : Int) : R) = 0 := by
  obtain ⟨m, hm⟩ := hp.dvd_choose h0 h1
  rw [hm, Int.natCast_mul, intCast_mul, hchar, zero_mul]

/-- Frobenius: `(a+b)^p = a^p + b^p` in characteristic `p`. -/
theorem frobenius {p : Nat} (hp : IsPrime p) (hchar : (intCast (p : Int) : R) = 0) (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [add_pow, sumR_succ, sumR_shift, sumR_zero_fun]
  · rw [choose_zero_right, choose_self, Nat.sub_zero, Nat.sub_self]
    simp only [Int.natCast_one, intCast_one, pow_zero', add_zero', one_mul, mul_one']
    exact add_comm _ _
  · intro i hi
    rw [intCast_choose_prime_eq_zero hp hchar (by omega) (by omega), zero_mul, zero_mul]

/-- Frobenius for differences. -/
theorem frobenius_sub {p : Nat} (hp : IsPrime p) (hchar : (intCast (p : Int) : R) = 0)
    (a b : R) : (a - b) ^ p = a ^ p - b ^ p := by
  have h := frobenius hp hchar (a - b) b
  have hab : a - b + b = a := by cring
  rw [hab] at h
  rw [h]; cring

/-- `(-a)^p = -a^p` for odd `p`. -/
theorem neg_pow_odd {p : Nat} (hodd : p % 2 = 1) (a : R) : (-a) ^ p = -(a ^ p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
  rw [pow_succ, pow_mul, pow_succ a, pow_mul]
  have : (-a) ^ 2 = a ^ 2 := by cring
  rw [this]
  cring

theorem zero_pow_pos {n : Nat} (h : 0 < n) : (0 : R) ^ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact zero_pow m

end Frob

namespace Fp
variable {p : Nat} [hp : PrimeP p]

/-- Fermat's little theorem in `𝔽_p`: `a^p = a`. -/
theorem pow_char (a : Fp p) : a ^ p = a := by
  have key : ∀ n : Nat, (CRing.intCast (n : Int) : Fp p) ^ p = CRing.intCast (n : Int) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, CRing.intCast_zero, zero_pow_pos hp.prime.pos]
    | succ n ih =>
      rw [CRing.intCast_natCast_succ, frobenius hp.prime char_eq_zero, ih, CRing.one_pow]
  have := key a.val
  rwa [intCast_eq, ofInt_val] at this

theorem pow_char_mul (a : Fp p) (n : Nat) : a ^ (p * n) = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, CRing.pow_add, ih, pow_char, CRing.pow_succ]

end Fp

/-- Fermat over the integers: `p ∣ k - k^p`. -/
theorem int_dvd_sub_pow {p : Nat} (hp : IsPrime p) (k : Int) : (p : Int) ∣ k - k ^ p := by
  haveI : PrimeP p := ⟨hp⟩
  have h : (CRing.intCast (k ^ p) : Fp p) = CRing.intCast k := by
    rw [CRing.intCast_pow]; exact Fp.pow_char _
  rw [← Fp.intCast_eq_zero_iff, CRing.intCast_sub, h, CRing.sub_self]

/-- The integer Witt carry `(k - k^p)/p` (exact division). -/
def carryInt (p : Nat) (k : Int) : Int := (k - k ^ p) / p

theorem mul_carryInt {p : Nat} (hp : IsPrime p) (k : Int) : (p : Int) * carryInt p k = k - k ^ p :=
  Int.mul_ediv_cancel' (int_dvd_sub_pow hp k)

/-- `(s - p)^p ≡ s^p (mod p^2)`. -/
theorem sub_p_pow_modsq {p : Nat} (hp : IsPrime p) (s : Int) :
    ((p : Int) * p) ∣ (s - p) ^ p - s ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨c, hc⟩ := add_pow_first_order s (-((q + 1 : Nat) : Int)) q
  refine ⟨c - s ^ q, ?_⟩
  have e : s - ((q + 1 : Nat) : Int) = s + -((q + 1 : Nat) : Int) := Int.sub_eq_add_neg
  rw [e, hc, intCast_int]
  cring

/-- `c_{s-p} ≡ c_s - 1 (mod p)`. -/
theorem carryInt_sub_p {p : Nat} (hp : IsPrime p) (s : Int) :
    carryInt p (s - p) % p = (carryInt p s - 1) % p := by
  obtain ⟨m, hm⟩ := sub_p_pow_modsq hp s
  have h1 := mul_carryInt hp (s - p)
  have h2 := mul_carryInt hp s
  have hp0 : (p : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hp.pos)
  have key : carryInt p (s - p) - (carryInt p s - 1) = -((p : Int) * m) := by
    apply Int.eq_of_mul_eq_mul_left hp0
    have : (p : Int) * (carryInt p (s - p) - (carryInt p s - 1)) =
        (p : Int) * carryInt p (s - p) - (p : Int) * carryInt p s + p := by cring
    rw [this, h1, h2]
    have : (p : Int) * -((p : Int) * m) = -((p : Int) * p * m) := by cring
    rw [this, ← hm]
    cring
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [key]
  exact Int.dvd_iff_emod_eq_zero.mp ⟨-m, by cring⟩

/-! ## The carry polynomial `T(a,b) = ((a+b)^p - a^p - b^p)/p` -/

/-- `τ_j = C(p,j)/p`. -/
def tau (p j : Nat) : Nat := choose p j / p

theorem p_mul_tau {p j : Nat} (hp : IsPrime p) (h0 : 0 < j) (h1 : j < p) :
    p * tau p j = choose p j := Nat.mul_div_cancel' (hp.dvd_choose h0 h1)

section CarryPoly
variable {R : Type u} [CRing R]

/-- Witt carry polynomial `T(a,b) = Σ_{j=1}^{p-1} (C(p,j)/p) a^j b^{p-j}`. -/
def carryPoly (p : Nat) (a b : R) : R :=
  sumR (fun i => intCast (tau p (i + 1) : Int) * a ^ (i + 1) * b ^ (p - (i + 1))) (p - 1)

theorem p_mul_carryPoly {p : Nat} (hp : IsPrime p) (a b : R) :
    intCast (p : Int) * carryPoly p a b = (a + b) ^ p - a ^ p - b ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [add_pow, sumR_succ, sumR_shift, carryPoly, Nat.add_sub_cancel, mul_sumR]
  have hs : sumR (fun i => intCast ((q + 1 : Nat) : Int) * (intCast (tau (q + 1) (i + 1) : Int) *
      a ^ (i + 1) * b ^ (q + 1 - (i + 1)))) q =
      sumR (fun i => intCast (choose (q + 1) (i + 1) : Int) * a ^ (i + 1) *
      b ^ (q + 1 - (i + 1))) q := by
    apply sumR_congr
    intro i hi
    rw [← p_mul_tau hp (by omega) (by omega), Int.natCast_mul, intCast_mul]
    cring
  rw [hs, choose_zero_right, choose_self, Nat.sub_zero, Nat.sub_self]
  simp only [Int.natCast_one, intCast_one, pow_zero', one_mul, mul_one']
  cring

/-- Homogeneity: `T(c a, c b) = c^p T(a,b)`. -/
theorem carryPoly_homog (p : Nat) (c a b : R) :
    carryPoly p (c * a) (c * b) = c ^ p * carryPoly p a b := by
  unfold carryPoly
  rw [mul_sumR]
  apply sumR_congr
  intro i hi
  rw [mul_pow, mul_pow]
  have : c ^ p = c ^ (i + 1) * c ^ (p - (i + 1)) := by rw [← pow_add]; congr 1; omega
  rw [this]; cring

theorem intCast_carryPoly (p : Nat) (a b : Int) :
    (intCast (carryPoly p a b) : R) = carryPoly p (intCast a) (intCast b) := by
  unfold carryPoly
  rw [intCast_sumR]
  apply sumR_congr
  intro i _
  rw [intCast_mul, intCast_mul, intCast_pow, intCast_pow, intCast_int]

/-- `T(k a, a) = t_k a^p` with `t_k = T_ℤ(k, 1)`. -/
theorem carryPoly_scale_left (p : Nat) (k : Int) (a : R) :
    carryPoly p (intCast k * a) a = intCast (carryPoly p k 1) * a ^ p := by
  have := carryPoly_homog p a (intCast k) (1 : R)
  rw [mul_comm a, mul_one'] at this
  rw [this, intCast_carryPoly, intCast_one]
  exact mul_comm _ _

/-- Integer identity `p · T_ℤ(k,1) = (k+1)^p - k^p - 1`. -/
theorem p_mul_carryPoly_int {p : Nat} (hp : IsPrime p) (k : Int) :
    (p : Int) * carryPoly p k 1 = (k + 1) ^ p - k ^ p - 1 := by
  have := p_mul_carryPoly (R := Int) hp k 1
  rw [intCast_int, CRing.one_pow] at this
  exact this

end CarryPoly

end WittPoleSpectrum

/-!
# Univariate polynomials over a commutative ring with decidable equality

Trimmed coefficient lists (lowest degree first).  Ring axioms are proved through
coefficient formulas (convolution sums).
-/

namespace WittPoleSpectrum
open CRing

section CoeffList
variable {R : Type u} [CRing R]

/-- Coefficient of a list (lowest degree first), `0` beyond the end. -/
def cf : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => cf l n

@[simp] theorem cf_nil (n : Nat) : cf ([] : List R) n = 0 := by cases n <;> rfl
@[simp] theorem cf_cons_zero (a : R) (l : List R) : cf (a :: l) 0 = a := rfl
@[simp] theorem cf_cons_succ (a : R) (l : List R) (n : Nat) : cf (a :: l) (n + 1) = cf l n := rfl

/-- Pointwise sum of lists. -/
def addL : List R → List R → List R
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

theorem cf_addL (l m : List R) (n : Nat) : cf (addL l m) n = cf l n + cf m n := by
  induction l generalizing m n with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m =>
      cases n with
      | zero => rfl
      | succ n => exact ih m n

/-- Scalar multiple of a list. -/
def scaleL (c : R) (l : List R) : List R := l.map (c * ·)

theorem cf_scaleL (c : R) (l : List R) (n : Nat) : cf (scaleL c l) n = c * cf l n := by
  induction l generalizing n with
  | nil => simp [scaleL]
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

/-- Product of lists. -/
def mulL : List R → List R → List R
  | [], _ => []
  | a :: l, m => addL (scaleL a m) (0 :: mulL l m)

/-- Convolution of coefficient functions. -/
def conv (f g : Nat → R) (n : Nat) : R := sumR (fun i => f i * g (n - i)) (n + 1)

theorem cf_mulL (l m : List R) (n : Nat) : cf (mulL l m) n = conv (cf l) (cf m) n := by
  induction l generalizing n with
  | nil =>
    show cf [] n = _
    rw [cf_nil]; unfold conv
    exact (sumR_zero_fun (fun i _ => by rw [cf_nil, zero_mul])).symm
  | cons a l ih =>
    show cf (addL (scaleL a m) (0 :: mulL l m)) n = _
    rw [cf_addL, cf_scaleL]
    unfold conv
    rw [sumR_shift]
    cases n with
    | zero => simp
    | succ n =>
      rw [cf_cons_succ, ih n]
      simp only [cf_cons_zero, cf_cons_succ, Nat.sub_zero, Nat.add_sub_add_right]
      rfl

/-- Negation of a list. -/
def negL (l : List R) : List R := l.map (fun a => -a)

theorem cf_negL (l : List R) (n : Nat) : cf (negL l) n = -cf l n := by
  induction l generalizing n with
  | nil => simp [negL]
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

end CoeffList

section ListOps
variable {R : Type u} [CRing R] [DecidableEq R]

/-- Remove trailing zeros. -/
def trimL : List R → List R
  | [] => []
  | a :: l =>
    match trimL l with
    | [] => if a = 0 then [] else [a]
    | b :: t => a :: b :: t

theorem trimL_cons_of_nil {a : R} {l : List R} (h : trimL l = []) :
    trimL (a :: l) = if a = 0 then [] else [a] := by
  show (match trimL l with
    | [] => if a = 0 then [] else [a]
    | b :: t => a :: b :: t) = _
  rw [h]

theorem trimL_cons_of_ne {a : R} {l : List R} (h : trimL l ≠ []) :
    trimL (a :: l) = a :: trimL l := by
  show (match trimL l with
    | [] => if a = 0 then [] else [a]
    | b :: t => a :: b :: t) = _
  cases hl : trimL l with
  | nil => exact absurd hl h
  | cons b t => rfl

theorem cf_trimL (l : List R) (n : Nat) : cf (trimL l) n = cf l n := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    by_cases h : trimL l = []
    · have hz : ∀ m, cf l m = 0 := fun m => by rw [← ih m, h]; exact cf_nil m
      rw [trimL_cons_of_nil h]
      by_cases ha : a = 0
      · rw [ite_eq_left ha]
        cases n with
        | zero => rw [ha]; rfl
        | succ n => simp only [cf_cons_succ, cf_nil]; rw [hz]
      · rw [ite_eq_right ha]
        cases n with
        | zero => rfl
        | succ n => simp only [cf_cons_succ, cf_nil]; rw [hz]
    · rw [trimL_cons_of_ne h]
      cases n with
      | zero => rfl
      | succ n => simp only [cf_cons_succ]; exact ih n

theorem trimL_eq_nil_of_cf {l : List R} (h : ∀ n, cf l n = 0) : trimL l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl : trimL l = [] := ih (fun n => h (n + 1))
    rw [trimL_cons_of_nil hl, ite_eq_left (show a = 0 from h 0)]

theorem trimL_cons_of_trim {a : R} {l : List R} (h : trimL (a :: l) = a :: l) : trimL l = l := by
  by_cases hl : trimL l = []
  · rw [trimL_cons_of_nil hl] at h
    by_cases ha : a = 0
    · rw [ite_eq_left ha] at h; exact absurd h.symm (List.cons_ne_nil a l)
    · rw [ite_eq_right ha] at h
      injection h with _ h3
      rw [hl, ← h3]
  · rw [trimL_cons_of_ne hl] at h
    injection h

theorem trimL_ext {l m : List R} (hl : trimL l = l) (hm : trimL m = m)
    (h : ∀ n, cf l n = cf m n) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m =>
      have : ∀ n, cf (b :: m) n = 0 := fun n => by rw [← h n]; exact cf_nil n
      have := (trimL_eq_nil_of_cf this).symm.trans hm
      exact absurd this.symm (List.cons_ne_nil b m)
  | cons a l ih =>
    cases m with
    | nil =>
      have : ∀ n, cf (a :: l) n = 0 := fun n => by rw [h n]; exact cf_nil n
      have := (trimL_eq_nil_of_cf this).symm.trans hl
      exact absurd this.symm (List.cons_ne_nil a l)
    | cons b m =>
      have hab : a = b := h 0
      rw [hab, ih (trimL_cons_of_trim hl) (trimL_cons_of_trim hm) (fun n => h (n + 1))]

theorem trimL_trimL (l : List R) : trimL (trimL l) = trimL l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : trimL l = []
    · rw [trimL_cons_of_nil h]
      by_cases ha : a = 0
      · rw [ite_eq_left ha]; rfl
      · rw [ite_eq_right ha, trimL_cons_of_nil rfl, ite_eq_right ha]
    · rw [trimL_cons_of_ne h, trimL_cons_of_ne (by rw [ih]; exact h), ih]

end ListOps

/-! ## Convolution algebra -/

section Conv
variable {R : Type u} [CRing R]

theorem sumR_reverse (F : Nat → R) (n : Nat) :
    sumR F (n + 1) = sumR (fun i => F (n - i)) (n + 1) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [sumR_shift, ih (fun i => F (i + 1)), sumR_succ (fun i => F (n + 1 - i)) (n + 1),
      Nat.sub_self, add_comm]
    congr 1
    apply sumR_congr
    intro i hi
    congr 1; omega

theorem conv_comm (f g : Nat → R) (n : Nat) : conv f g n = conv g f n := by
  unfold conv
  rw [sumR_reverse]
  apply sumR_congr
  intro i hi
  rw [mul_comm, show n - (n - i) = i by omega]

theorem conv_add_right (f g h : Nat → R) (n : Nat) :
    conv f (fun i => g i + h i) n = conv f g n + conv f h n := by
  unfold conv; rw [← sumR_add]; apply sumR_congr; intro i _; exact mul_add _ _ _

theorem sum_triangle (F : Nat → Nat → R) (n : Nat) :
    sumR (fun i => sumR (fun j => F j i) (i + 1)) (n + 1) =
    sumR (fun j => sumR (fun l => F j (j + l)) (n - j + 1)) (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumR_succ (fun i => sumR (fun j => F j i) (i + 1)) (n + 1), ih,
      sumR_succ (fun j => sumR (fun l => F j (j + l)) (n + 1 - j + 1)) (n + 1)]
    have h1 : sumR (fun j => sumR (fun l => F j (j + l)) (n + 1 - j + 1)) (n + 1) =
        sumR (fun j => sumR (fun l => F j (j + l)) (n - j + 1)) (n + 1) +
        sumR (fun j => F j (n + 1)) (n + 1) := by
      rw [← sumR_add]
      apply sumR_congr
      intro j hj
      rw [show n + 1 - j + 1 = (n - j + 1) + 1 by omega, sumR_succ,
        show j + (n - j + 1) = n + 1 by omega]
    rw [h1, sumR_succ (fun j => F j (n + 1)) (n + 1), Nat.sub_self]
    show _ = _ + _ + (0 + F (n + 1) (n + 1 + 0))
    rw [zero_add, Nat.add_zero, add_assoc]

theorem conv_assoc (f g h : Nat → R) (n : Nat) :
    conv (conv f g) h n = conv f (conv g h) n := by
  unfold conv
  have lhs : sumR (fun i => sumR (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
      sumR (fun i => sumR (fun j => f j * g (i - j) * h (n - i)) (i + 1)) (n + 1) := by
    apply sumR_congr; intro i _; rw [sumR_mul]
  have rhs : sumR (fun j => f j * sumR (fun l => g l * h (n - j - l)) (n - j + 1)) (n + 1) =
      sumR (fun j => sumR (fun l => f j * g (j + l - j) * h (n - (j + l))) (n - j + 1)) (n + 1) := by
    apply sumR_congr; intro j _; rw [mul_sumR]; apply sumR_congr; intro l _
    rw [show j + l - j = l by omega, show n - (j + l) = n - j - l by omega, mul_assoc]
  rw [lhs, rhs]
  exact sum_triangle (fun j i => f j * g (i - j) * h (n - i)) n

/-- Kronecker delta at `0`. -/
def delta0 (c : R) (n : Nat) : R := if n = 0 then c else 0

theorem conv_delta0 (f : Nat → R) (c : R) (n : Nat) : conv f (delta0 c) n = f n * c := by
  unfold conv delta0
  rw [sumR_single (j := n) (Nat.lt_succ_self n)]
  · simp
  · intro i hi hin
    rw [ite_eq_right (by omega), mul_zero]

end Conv

/-! ## Polynomials -/

/-- Polynomials over `R`: trimmed coefficient lists, lowest degree first. -/
structure Poly (R : Type u) [CRing R] [DecidableEq R] where
  mkRaw ::
  toList : List R
  isTrim : trimL toList = toList

namespace Poly
variable {R : Type u} [CRing R] [DecidableEq R]

theorem ext_list {f g : Poly R} (h : f.toList = g.toList) : f = g := by
  cases f; cases g; cases h; rfl

instance instDecEq : DecidableEq (Poly R) := fun f g =>
  if h : f.toList = g.toList then isTrue (ext_list h) else isFalse (fun e => h (e ▸ rfl))

/-- Coefficient. -/
def coeff (f : Poly R) (n : Nat) : R := cf f.toList n

theorem ext {f g : Poly R} (h : ∀ n, f.coeff n = g.coeff n) : f = g :=
  ext_list (trimL_ext f.isTrim g.isTrim h)

/-- Build a polynomial from any list. -/
def mk (l : List R) : Poly R := ⟨trimL l, trimL_trimL l⟩

@[simp] theorem coeff_mk (l : List R) (n : Nat) : (mk l).coeff n = cf l n := cf_trimL l n

instance instAdd : Add (Poly R) := ⟨fun f g => mk (addL f.toList g.toList)⟩
instance instMul : Mul (Poly R) := ⟨fun f g => mk (mulL f.toList g.toList)⟩
instance instNeg : Neg (Poly R) := ⟨fun f => mk (negL f.toList)⟩
instance instSub : Sub (Poly R) := ⟨fun f g => f + -g⟩

/-- Constant polynomial from an integer. -/
def ofInt (z : Int) : Poly R := mk [intCast z]

instance instOfNat (n : Nat) : OfNat (Poly R) n := ⟨ofInt n⟩

/-- Exponentiation by repeated multiplication. -/
def npow (f : Poly R) : Nat → Poly R
  | 0 => ofInt 1
  | n + 1 => npow f n * f

instance instHPow : HPow (Poly R) Nat (Poly R) := ⟨npow⟩

@[simp] theorem coeff_add (f g : Poly R) (n : Nat) : (f + g).coeff n = f.coeff n + g.coeff n := by
  show (mk _).coeff n = _; rw [coeff_mk, cf_addL]; rfl

@[simp] theorem coeff_neg (f : Poly R) (n : Nat) : (-f).coeff n = -f.coeff n := by
  show (mk _).coeff n = _; rw [coeff_mk, cf_negL]; rfl

@[simp] theorem coeff_sub (f g : Poly R) (n : Nat) : (f - g).coeff n = f.coeff n - g.coeff n := by
  show (f + -g).coeff n = _; rw [coeff_add, coeff_neg, sub_eq]

theorem coeff_mul (f g : Poly R) (n : Nat) : (f * g).coeff n = conv f.coeff g.coeff n := by
  show (mk _).coeff n = _; rw [coeff_mk, cf_mulL]; rfl

theorem coeff_ofInt (z : Int) (n : Nat) : (ofInt z : Poly R).coeff n = delta0 (intCast z) n := by
  show (mk _).coeff n = _
  rw [coeff_mk]; cases n <;> rfl

instance instCRing : CRing (Poly R) where
  intCast := ofInt
  add_assoc f g h := ext fun n => by simp only [coeff_add]; exact add_assoc _ _ _
  add_comm f g := ext fun n => by simp only [coeff_add]; exact add_comm _ _
  add_zero f := ext fun n => by
    simp only [coeff_add, coeff_ofInt, delta0]; split <;> simp [intCast_zero]
  add_neg f := ext fun n => by
    simp only [coeff_add, coeff_neg, coeff_ofInt, delta0, add_neg', intCast_zero]
    split <;> rfl
  sub_eq _ _ := rfl
  mul_assoc f g h := ext fun n => by
    rw [coeff_mul, coeff_mul]
    have e1 : (f * g).coeff = conv f.coeff g.coeff := funext (coeff_mul f g)
    have e2 : (g * h).coeff = conv g.coeff h.coeff := funext (coeff_mul g h)
    rw [e1, e2, conv_assoc]
  mul_comm f g := ext fun n => by rw [coeff_mul, coeff_mul, conv_comm]
  mul_one f := ext fun n => by
    rw [coeff_mul]
    have : (ofInt 1 : Poly R).coeff = delta0 (intCast 1) := funext (coeff_ofInt 1)
    rw [this, conv_delta0, intCast_one, mul_one']
  mul_add f g h := ext fun n => by
    rw [coeff_mul, coeff_add, coeff_mul, coeff_mul]
    have : (g + h).coeff = fun i => g.coeff i + h.coeff i := funext (coeff_add g h)
    rw [this, conv_add_right]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_eq _ := rfl
  intCast_add m n := ext fun k => by
    simp only [coeff_add, coeff_ofInt, delta0]; split <;> simp [intCast_add]
  intCast_mul m n := ext fun k => by
    rw [coeff_mul]
    have h1 : (ofInt n : Poly R).coeff = delta0 (intCast n) := funext (coeff_ofInt n)
    rw [h1, conv_delta0, coeff_ofInt, coeff_ofInt]
    unfold delta0; split <;> simp [intCast_mul]

theorem coeff_intCast (z : Int) (n : Nat) :
    (CRing.intCast z : Poly R).coeff n = delta0 (intCast z) n := coeff_ofInt z n

theorem coeff_zero' (n : Nat) : (0 : Poly R).coeff n = 0 := by
  show (ofInt 0 : Poly R).coeff n = 0
  rw [coeff_ofInt]; unfold delta0; split <;> simp [intCast_zero]

theorem coeff_one (n : Nat) : (1 : Poly R).coeff n = delta0 1 n := by
  show (ofInt 1 : Poly R).coeff n = _
  rw [coeff_ofInt, intCast_one]

theorem zero_toList : (0 : Poly R).toList = [] := by
  show trimL [intCast 0] = []
  unfold trimL; simp only [trimL]; rw [ite_eq_left intCast_zero]

theorem eq_zero_iff (f : Poly R) : f = 0 ↔ f.toList = [] := by
  constructor
  · intro h; rw [h]; exact zero_toList
  · intro h; exact ext_list (h.trans zero_toList.symm)

/-- Constant polynomial. -/
def C (c : R) : Poly R := mk [c]

/-- The variable. -/
def X : Poly R := mk [0, 1]

theorem coeff_C (c : R) (n : Nat) : (C c).coeff n = delta0 c n := by
  show (mk _).coeff n = _; rw [coeff_mk]; cases n <;> rfl

theorem coeff_X (n : Nat) : (X : Poly R).coeff n = if n = 1 then 1 else 0 := by
  show (mk _).coeff n = _
  rw [coeff_mk]
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp

theorem coeff_C_mul (c : R) (f : Poly R) (n : Nat) : (C c * f).coeff n = c * f.coeff n := by
  rw [coeff_mul, conv_comm]
  have : (C c).coeff = delta0 c := funext (coeff_C c)
  rw [this, conv_delta0, mul_comm]

theorem coeff_X_mul_zero (f : Poly R) : (X * f).coeff 0 = 0 := by
  rw [coeff_mul]; unfold conv; simp [sumR_succ, coeff_X]

theorem coeff_X_mul_succ (f : Poly R) (n : Nat) : (X * f).coeff (n + 1) = f.coeff n := by
  rw [coeff_mul]
  unfold conv
  rw [sumR_single (j := 1) (by omega)]
  · rw [coeff_X, ite_eq_left rfl, one_mul]; rfl
  · intro i _ hi; rw [coeff_X, ite_eq_right hi, zero_mul]

theorem coeff_X_pow_mul (f : Poly R) (k n : Nat) :
    (X ^ k * f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  induction k generalizing n with
  | zero => rw [pow_zero', one_mul]; simp
  | succ k ih =>
    rw [pow_succ, mul_comm (X ^ k) X, mul_assoc]
    cases n with
    | zero => rw [coeff_X_mul_zero, ite_eq_right (by omega)]
    | succ n =>
      rw [coeff_X_mul_succ, ih]
      by_cases h : k ≤ n
      · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_sub_add_right]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem coeff_X_pow (k n : Nat) : ((X : Poly R) ^ k).coeff n = if n = k then 1 else 0 := by
  have := coeff_X_pow_mul (1 : Poly R) k n
  rw [mul_one'] at this
  rw [this, coeff_one]
  unfold delta0
  by_cases h : k ≤ n
  · rw [ite_eq_left h]; by_cases h2 : n = k
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem C_add (a b : R) : C (a + b) = C a + C b := ext fun n => by
  simp only [coeff_add, coeff_C, delta0]; split <;> simp

theorem C_mul (a b : R) : C (a * b) = C a * C b := ext fun n => by
  rw [coeff_C_mul, coeff_C, coeff_C]; unfold delta0; split <;> simp

theorem C_neg (a : R) : C (-a) = -C a := ext fun n => by
  rw [coeff_neg, coeff_C, coeff_C]; unfold delta0; split <;> simp

theorem C_intCast (z : Int) : C (intCast z : R) = intCast z := rfl

theorem C_one : C (1 : R) = 1 := by
  rw [one_eq, C_intCast]; exact (one_eq).symm

theorem C_zero : C (0 : R) = 0 := by
  rw [zero_eq, C_intCast]; exact (zero_eq).symm

/-- `f = C a₀ + X * tail`. -/
def tail (f : Poly R) : Poly R := mk f.toList.tail

theorem coeff_tail (f : Poly R) (n : Nat) : f.tail.coeff n = f.coeff (n + 1) := by
  show (mk _).coeff n = _
  rw [coeff_mk]
  unfold coeff
  cases f.toList <;> simp

theorem eq_C_add_X_mul (f : Poly R) : f = C (f.coeff 0) + X * f.tail := ext fun n => by
  rw [coeff_add, coeff_C]
  cases n with
  | zero => rw [coeff_X_mul_zero]; simp [delta0]
  | succ n => rw [coeff_X_mul_succ, coeff_tail]; simp [delta0]

theorem tail_length (f : Poly R) : f.tail.toList.length = f.toList.length - 1 := by
  show (trimL f.toList.tail).length = _
  have h := f.isTrim
  cases hf : f.toList with
  | nil => rfl
  | cons a l =>
    rw [hf] at h
    simp only [List.tail_cons, List.length_cons, Nat.add_sub_cancel]
    rw [trimL_cons_of_trim h]

theorem tail_lt (f : Poly R) (hf : f ≠ 0) : f.tail.toList.length < f.toList.length := by
  rw [tail_length]
  have : f.toList ≠ [] := fun h => hf ((eq_zero_iff f).mpr h)
  cases hl : f.toList with
  | nil => exact absurd hl this
  | cons _ _ => simp

end Poly

/-! ## Ring homomorphisms -/

/-- Ring homomorphisms between `CRing`s. -/
structure RHom (R : Type u) (S : Type v) [CRing R] [CRing S] where
  toFun : R → S
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_intCast : ∀ z, toFun (intCast z) = intCast z

namespace RHom
variable {R : Type u} {S : Type v} {T : Type w} [CRing R] [CRing S] [CRing T]

theorem map_zero (φ : RHom R S) : φ.toFun 0 = 0 := by
  rw [zero_eq, φ.map_intCast, ← zero_eq]

theorem map_one (φ : RHom R S) : φ.toFun 1 = 1 := by
  rw [one_eq, φ.map_intCast, ← one_eq]

theorem map_neg (φ : RHom R S) (a : R) : φ.toFun (-a) = -φ.toFun a := by
  apply Eq.symm; apply neg_eq_of_add
  rw [← φ.map_add, add_neg', map_zero]

theorem map_sub (φ : RHom R S) (a b : R) : φ.toFun (a - b) = φ.toFun a - φ.toFun b := by
  rw [sub_eq, φ.map_add, map_neg, ← sub_eq]

theorem map_pow (φ : RHom R S) (a : R) (n : Nat) : φ.toFun (a ^ n) = φ.toFun a ^ n := by
  induction n with
  | zero => rw [pow_zero', pow_zero', map_one]
  | succ n ih => rw [pow_succ, φ.map_mul, ih, pow_succ]

theorem map_ofNat (φ : RHom R S) (n : Nat) : φ.toFun (OfNat.ofNat n) = OfNat.ofNat n := by
  rw [ofNat_eq, φ.map_intCast, ← ofNat_eq]

theorem map_sumR (φ : RHom R S) (f : Nat → R) (n : Nat) :
    φ.toFun (sumR f n) = sumR (fun i => φ.toFun (f i)) n := by
  induction n with
  | zero => exact map_zero φ
  | succ n ih => rw [sumR_succ, φ.map_add, ih, sumR_succ]

/-- Composition. -/
def comp (ψ : RHom S T) (φ : RHom R S) : RHom R T where
  toFun a := ψ.toFun (φ.toFun a)
  map_add a b := by rw [φ.map_add, ψ.map_add]
  map_mul a b := by rw [φ.map_mul, ψ.map_mul]
  map_intCast z := by rw [φ.map_intCast, ψ.map_intCast]

/-- Identity. -/
def id (R : Type u) [CRing R] : RHom R R where
  toFun a := a
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_intCast _ := rfl

/-- The canonical map from `ℤ`. -/
def ofIntHom (R : Type u) [CRing R] : RHom Int R where
  toFun z := intCast z
  map_add := intCast_add
  map_mul := intCast_mul
  map_intCast _ := rfl

end RHom

namespace Poly
variable {R : Type u} {S : Type v} [CRing R] [DecidableEq R] [CRing S]

/-- The constant embedding as a ring homomorphism. -/
def Chom : RHom R (Poly R) where
  toFun := C
  map_add := C_add
  map_mul := C_mul
  map_intCast := C_intCast

/-- Horner evaluation of a list. -/
def evalL (φ : RHom R S) (x : S) : List R → S
  | [] => 0
  | a :: l => φ.toFun a + x * evalL φ x l

omit [DecidableEq R] in
theorem evalL_zero_of_cf (φ : RHom R S) (x : S) {l : List R} (h : ∀ n, cf l n = 0) :
    evalL φ x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show φ.toFun a + x * evalL φ x l = 0
    rw [ih (fun n => h (n + 1)), show a = 0 from h 0, φ.map_zero, mul_zero, add_zero']

theorem evalL_trimL (φ : RHom R S) (x : S) (l : List R) : evalL φ x (trimL l) = evalL φ x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : trimL l = []
    · have hz : ∀ n, cf l n = 0 := fun n => by rw [← cf_trimL, h]; exact cf_nil n
      rw [trimL_cons_of_nil h]
      show _ = φ.toFun a + x * evalL φ x l
      rw [evalL_zero_of_cf φ x hz, mul_zero, add_zero']
      by_cases ha : a = 0
      · rw [ite_eq_left ha, ha, φ.map_zero]; rfl
      · rw [ite_eq_right ha]; show φ.toFun a + x * 0 = _; rw [mul_zero, add_zero']
    · rw [trimL_cons_of_ne h]
      show φ.toFun a + x * evalL φ x (trimL l) = φ.toFun a + x * evalL φ x l
      rw [ih]

omit [DecidableEq R] in
theorem evalL_addL (φ : RHom R S) (x : S) (l m : List R) :
    evalL φ x (addL l m) = evalL φ x l + evalL φ x m := by
  induction l generalizing m with
  | nil => show evalL φ x m = 0 + _; rw [zero_add]
  | cons a l ih =>
    cases m with
    | nil => show _ = _ + 0; rw [add_zero']; rfl
    | cons b m =>
      show φ.toFun (a + b) + x * evalL φ x (addL l m) = (φ.toFun a + x * evalL φ x l) +
        (φ.toFun b + x * evalL φ x m)
      rw [ih, φ.map_add]; cring

omit [DecidableEq R] in
theorem evalL_scaleL (φ : RHom R S) (x : S) (c : R) (l : List R) :
    evalL φ x (scaleL c l) = φ.toFun c * evalL φ x l := by
  induction l with
  | nil => show (0 : S) = _ * 0; rw [mul_zero]
  | cons a l ih =>
    show φ.toFun (c * a) + x * evalL φ x (scaleL c l) = _
    rw [ih, φ.map_mul]; show _ = φ.toFun c * (φ.toFun a + x * evalL φ x l); cring

omit [DecidableEq R] in
theorem evalL_mulL (φ : RHom R S) (x : S) (l m : List R) :
    evalL φ x (mulL l m) = evalL φ x l * evalL φ x m := by
  induction l with
  | nil => show (0 : S) = 0 * _; rw [zero_mul]
  | cons a l ih =>
    show evalL φ x (addL (scaleL a m) (0 :: mulL l m)) = (φ.toFun a + x * evalL φ x l) * _
    rw [evalL_addL, evalL_scaleL]
    show _ + (φ.toFun 0 + x * evalL φ x (mulL l m)) = _
    rw [ih, φ.map_zero]; cring

omit [DecidableEq R] in
theorem evalL_negL (φ : RHom R S) (x : S) (l : List R) : evalL φ x (negL l) = -evalL φ x l := by
  induction l with
  | nil => show (0 : S) = -0; rw [neg_zero]
  | cons a l ih =>
    show φ.toFun (-a) + x * evalL φ x (negL l) = -(φ.toFun a + x * evalL φ x l)
    rw [ih, φ.map_neg]; cring

/-- Evaluation along a ring homomorphism (`X ↦ x`). -/
def eval₂ (φ : RHom R S) (x : S) (f : Poly R) : S := evalL φ x f.toList

theorem eval₂_mk (φ : RHom R S) (x : S) (l : List R) : eval₂ φ x (mk l) = evalL φ x l :=
  evalL_trimL φ x l

/-- Evaluation as a ring homomorphism. -/
def eval₂Hom (φ : RHom R S) (x : S) : RHom (Poly R) S where
  toFun := eval₂ φ x
  map_add f g := by
    show eval₂ φ x (mk _) = _; rw [eval₂_mk, evalL_addL]; rfl
  map_mul f g := by
    show eval₂ φ x (mk _) = _; rw [eval₂_mk, evalL_mulL]; rfl
  map_intCast z := by
    show eval₂ φ x (mk _) = _; rw [eval₂_mk]
    show φ.toFun (intCast z) + x * 0 = _
    rw [mul_zero, add_zero', φ.map_intCast]

theorem eval₂_add (φ : RHom R S) (x : S) (f g : Poly R) :
    eval₂ φ x (f + g) = eval₂ φ x f + eval₂ φ x g := (eval₂Hom φ x).map_add f g
theorem eval₂_mul (φ : RHom R S) (x : S) (f g : Poly R) :
    eval₂ φ x (f * g) = eval₂ φ x f * eval₂ φ x g := (eval₂Hom φ x).map_mul f g

theorem eval₂_sub (φ : RHom R S) (x : S) (f g : Poly R) :
    eval₂ φ x (f - g) = eval₂ φ x f - eval₂ φ x g := (eval₂Hom φ x).map_sub f g
theorem eval₂_neg (φ : RHom R S) (x : S) (f : Poly R) :
    eval₂ φ x (-f) = -eval₂ φ x f := (eval₂Hom φ x).map_neg f
theorem eval₂_pow (φ : RHom R S) (x : S) (f : Poly R) (n : Nat) :
    eval₂ φ x (f ^ n) = eval₂ φ x f ^ n := (eval₂Hom φ x).map_pow f n
theorem eval₂_one (φ : RHom R S) (x : S) : eval₂ φ x (1 : Poly R) = 1 := (eval₂Hom φ x).map_one
theorem eval₂_zero (φ : RHom R S) (x : S) : eval₂ φ x (0 : Poly R) = 0 := (eval₂Hom φ x).map_zero
theorem eval₂_intCast (φ : RHom R S) (x : S) (z : Int) :
    eval₂ φ x (intCast z : Poly R) = intCast z := (eval₂Hom φ x).map_intCast z

theorem eval₂_C (φ : RHom R S) (x : S) (c : R) : eval₂ φ x (C c) = φ.toFun c := by
  show eval₂ φ x (mk _) = _; rw [eval₂_mk]
  show φ.toFun c + x * 0 = _; rw [mul_zero, add_zero']

theorem eval₂_X (φ : RHom R S) (x : S) : eval₂ φ x X = x := by
  show eval₂ φ x (mk _) = _; rw [eval₂_mk]
  show φ.toFun 0 + x * (φ.toFun 1 + x * 0) = x
  rw [φ.map_zero, φ.map_one]; cring

/-- Ring homomorphisms out of `Poly R` agreeing on constants and `X` agree. -/
theorem hom_ext (Ψ₁ Ψ₂ : RHom (Poly R) S) (hC : ∀ c, Ψ₁.toFun (C c) = Ψ₂.toFun (C c))
    (hX : Ψ₁.toFun X = Ψ₂.toFun X) (f : Poly R) : Ψ₁.toFun f = Ψ₂.toFun f := by
  have key : ∀ n (f : Poly R), f.toList.length ≤ n → Ψ₁.toFun f = Ψ₂.toFun f := by
    intro n
    induction n with
    | zero =>
      intro f hf
      have : f = 0 := (eq_zero_iff f).mpr (List.eq_nil_of_length_eq_zero (by omega))
      rw [this, Ψ₁.map_zero, Ψ₂.map_zero]
    | succ n ih =>
      intro f hf
      by_cases h0 : f = 0
      · rw [h0, Ψ₁.map_zero, Ψ₂.map_zero]
      · rw [eq_C_add_X_mul f, Ψ₁.map_add, Ψ₂.map_add, Ψ₁.map_mul, Ψ₂.map_mul, hC, hX,
          ih f.tail (by have := tail_lt f h0; omega)]
  exact key _ f (Nat.le_refl _)

/-- Substitution `f ↦ f(g)`. -/
def comp (f g : Poly R) : Poly R := eval₂ Chom g f

/-- Substitution as a ring homomorphism. -/
def compHom (g : Poly R) : RHom (Poly R) (Poly R) := eval₂Hom Chom g

theorem comp_C (c : R) (g : Poly R) : comp (C c) g = C c := eval₂_C _ _ _
theorem comp_add (f g L : Poly R) : comp (f + g) L = comp f L + comp g L := eval₂_add _ _ _ _
theorem comp_sub (f g L : Poly R) : comp (f - g) L = comp f L - comp g L := eval₂_sub _ _ _ _
theorem comp_mul (f g L : Poly R) : comp (f * g) L = comp f L * comp g L := eval₂_mul _ _ _ _
theorem comp_pow (f L : Poly R) (n : Nat) : comp (f ^ n) L = (comp f L) ^ n := eval₂_pow _ _ _ _
theorem comp_one (L : Poly R) : comp (1 : Poly R) L = 1 := eval₂_one _ _
theorem C_pow (a : R) (n : Nat) : C (a ^ n) = C a ^ n := Chom.map_pow a n
theorem C_sub (a b : R) : C (a - b) = C a - C b := Chom.map_sub a b
theorem comp_X (g : Poly R) : comp X g = g := eval₂_X _ _

theorem comp_comp (f g h : Poly R) : comp (comp f g) h = comp f (comp g h) := by
  have := hom_ext ((compHom h).comp (compHom g)) (compHom (comp g h))
    (fun c => by
      show comp (comp (C c) g) h = comp (C c) (comp g h)
      rw [comp_C, comp_C, comp_C])
    (by show comp (comp X g) h = comp X (comp g h); rw [comp_X, comp_X]) f
  exact this

theorem comp_X_right (f : Poly R) : comp f X = f := by
  have := hom_ext (compHom X) (RHom.id _) (fun c => comp_C c X) (comp_X X) f
  exact this

/-- `eval₂` after substitution. -/
theorem eval₂_comp (φ : RHom R S) (x : S) (f g : Poly R) :
    eval₂ φ x (comp f g) = eval₂ φ (eval₂ φ x g) f := by
  have := hom_ext ((eval₂Hom φ x).comp (compHom g)) (eval₂Hom φ (eval₂ φ x g))
    (fun c => by
      show eval₂ φ x (comp (C c) g) = eval₂ φ _ (C c)
      rw [comp_C, eval₂_C, eval₂_C])
    (by show eval₂ φ x (comp X g) = eval₂ φ _ X; rw [comp_X, eval₂_X]) f
  exact this

/-! ### Length, leading coefficient -/

/-- Number of coefficients (degree + 1, and `0` for the zero polynomial). -/
def len (f : Poly R) : Nat := f.toList.length

/-- Leading coefficient. -/
def lead (f : Poly R) : R := f.coeff (f.len - 1)

omit [DecidableEq R] in
theorem cf_eq_zero_of_length_le {l : List R} {n : Nat} (h : l.length ≤ n) : cf l n = 0 := by
  induction l generalizing n with
  | nil => exact cf_nil n
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ih (by simp at h; omega)

theorem coeff_eq_zero_of_len_le {f : Poly R} {n : Nat} (h : f.len ≤ n) : f.coeff n = 0 :=
  cf_eq_zero_of_length_le h

theorem cf_last_ne_zero {l : List R} (h : trimL l = l) (hl : l ≠ []) : cf l (l.length - 1) ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    by_cases ht : t = []
    · subst ht
      intro ha
      have : trimL [a] = [] := by
        rw [trimL_cons_of_nil rfl, ite_eq_left (show a = 0 from ha)]
      rw [this] at h; exact absurd h (List.cons_ne_nil a []).symm
    · have := ih (trimL_cons_of_trim h) ht
      have hlen : t.length ≠ 0 := fun e => ht (List.eq_nil_of_length_eq_zero e)
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show t.length = (t.length - 1) + 1 by omega, cf_cons_succ]
      exact this

theorem lead_ne_zero {f : Poly R} (hf : f ≠ 0) : f.lead ≠ 0 :=
  cf_last_ne_zero f.isTrim (fun h => hf ((eq_zero_iff f).mpr h))

theorem len_le_of_coeff {f : Poly R} {n : Nat} (h : ∀ m, n ≤ m → f.coeff m = 0) : f.len ≤ n := by
  apply Decidable.byContradiction
  intro hn
  have hf : f ≠ 0 := fun e => by
    rw [e] at hn; exact hn (by show (0 : Poly R).toList.length ≤ n; rw [zero_toList]; simp)
  exact lead_ne_zero hf (h _ (by omega))

theorem len_eq_of {f : Poly R} {m : Nat} (h1 : f.coeff m ≠ 0) (h2 : ∀ n, m < n → f.coeff n = 0) :
    f.len = m + 1 := by
  have hle : f.len ≤ m + 1 := len_le_of_coeff (fun n hn => h2 n (by omega))
  have hge : m + 1 ≤ f.len := by
    apply Decidable.byContradiction; intro h
    exact h1 (coeff_eq_zero_of_len_le (by omega))
  omega

theorem len_zero_iff (f : Poly R) : f.len = 0 ↔ f = 0 := by
  rw [eq_zero_iff]; unfold len; exact List.length_eq_zero_iff

theorem len_C_le (c : R) : (C c).len ≤ 1 :=
  len_le_of_coeff (fun m hm => by rw [coeff_C]; unfold delta0; rw [ite_eq_right (by omega)])

theorem len_add_le (f g : Poly R) : (f + g).len ≤ max f.len g.len :=
  len_le_of_coeff (fun m hm => by
    rw [coeff_add, coeff_eq_zero_of_len_le (by omega), coeff_eq_zero_of_len_le (n := m) (by omega),
      add_zero'])

theorem len_neg (f : Poly R) : (-f).len ≤ f.len :=
  len_le_of_coeff (fun m hm => by rw [coeff_neg, coeff_eq_zero_of_len_le hm, neg_zero])

theorem len_sub_le (f g : Poly R) : (f - g).len ≤ max f.len g.len :=
  len_le_of_coeff (fun m hm => by
    rw [coeff_sub, coeff_eq_zero_of_len_le (by omega), coeff_eq_zero_of_len_le (n := m) (by omega),
      sub_self])

theorem coeff_mul_top (f g : Poly R) :
    (f * g).coeff ((f.len - 1) + (g.len - 1)) = f.lead * g.lead := by
  rw [coeff_mul]
  unfold conv
  rw [sumR_single (j := f.len - 1) (by omega)]
  · unfold lead; congr 2; omega
  · intro i _ hi
    by_cases h : f.len ≤ i
    · rw [coeff_eq_zero_of_len_le h, zero_mul]
    · rw [coeff_eq_zero_of_len_le (f := g) (by omega), mul_zero]

theorem coeff_mul_above (f g : Poly R) (n : Nat) (hn : f.len + g.len ≤ n + 1) :
    (f * g).coeff n = 0 := by
  rw [coeff_mul]
  unfold conv
  apply sumR_zero_fun
  intro i _
  by_cases h : f.len ≤ i
  · rw [coeff_eq_zero_of_len_le h, zero_mul]
  · rw [coeff_eq_zero_of_len_le (f := g) (by omega), mul_zero]

theorem len_mul_le (f g : Poly R) : (f * g).len ≤ f.len + g.len - 1 := by
  apply len_le_of_coeff
  intro m hm
  by_cases h : f.len + g.len ≤ m + 1
  · exact coeff_mul_above f g m h
  · have : f.len = 0 ∨ g.len = 0 := by omega
    rcases this with h0 | h0
    · rw [(len_zero_iff f).mp h0, zero_mul, coeff_zero']
    · rw [(len_zero_iff g).mp h0, mul_zero, coeff_zero']

theorem len_mul_of_lead {f g : Poly R} (hf : f ≠ 0) (hg : g ≠ 0) (h : f.lead * g.lead ≠ 0) :
    (f * g).len = f.len + g.len - 1 := by
  have hfl : f.len ≠ 0 := fun e => hf ((len_zero_iff f).mp e)
  have hgl : g.len ≠ 0 := fun e => hg ((len_zero_iff g).mp e)
  have := len_eq_of (f := f * g) (m := (f.len - 1) + (g.len - 1))
    (by rw [coeff_mul_top f g]; exact h)
    (fun n hn => coeff_mul_above f g n (by omega))
  rw [this]; omega

theorem lead_mul_of {f g : Poly R} (hf : f ≠ 0) (hg : g ≠ 0) (h : f.lead * g.lead ≠ 0) :
    (f * g).lead = f.lead * g.lead := by
  unfold lead
  rw [len_mul_of_lead hf hg h]
  have hfl : f.len ≠ 0 := fun e => hf ((len_zero_iff f).mp e)
  have hgl : g.len ≠ 0 := fun e => hg ((len_zero_iff g).mp e)
  rw [show f.len + g.len - 1 - 1 = (f.len - 1) + (g.len - 1) by omega]
  exact coeff_mul_top f g

/-- Monic polynomials. -/
def Monic (q : Poly R) : Prop := q.lead = 1

/-! ### Divisibility -/

instance instDvd : Dvd (Poly R) := ⟨fun a b => ∃ c, b = a * c⟩

theorem dvd_refl (a : Poly R) : a ∣ a := ⟨1, (mul_one' a).symm⟩
theorem dvd_trans {a b c : Poly R} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; exact ⟨d * e, mul_assoc _ _ _⟩
theorem dvd_mul_right (a b : Poly R) : a ∣ a * b := ⟨b, rfl⟩
theorem dvd_mul_left (a b : Poly R) : a ∣ b * a := ⟨b, mul_comm _ _⟩
theorem dvd_add {a b c : Poly R} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; exact ⟨d + e, (mul_add _ _ _).symm⟩
theorem dvd_zero (a : Poly R) : a ∣ 0 := ⟨0, (mul_zero a).symm⟩
theorem dvd_mul_of_dvd {a b : Poly R} (c : Poly R) (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨d, rfl⟩ := h; exact ⟨c * d, by cring⟩

theorem RHom_dvd (Ψ : RHom (Poly R) (Poly R)) {a b : Poly R} (h : a ∣ b) :
    Ψ.toFun a ∣ Ψ.toFun b := by
  obtain ⟨c, rfl⟩ := h; exact ⟨Ψ.toFun c, Ψ.map_mul a c⟩

/-- Shift down by `r` (drop the first `r` coefficients). -/
def shiftDown (h : Poly R) (r : Nat) : Poly R := mk (h.toList.drop r)

omit [DecidableEq R] in
theorem cf_drop (l : List R) (r n : Nat) : cf (l.drop r) n = cf l (n + r) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [List.drop_succ_cons]
      rw [ih r, show n + (r + 1) = (n + r) + 1 by omega, cf_cons_succ]

theorem X_pow_dvd_iff (h : Poly R) (r : Nat) : X ^ r ∣ h ↔ ∀ i, i < r → h.coeff i = 0 := by
  constructor
  · intro ⟨c, hc⟩ i hi
    rw [hc, coeff_X_pow_mul, ite_eq_right (by omega)]
  · intro hz
    refine ⟨shiftDown h r, ext fun n => ?_⟩
    rw [coeff_X_pow_mul]
    by_cases hn : r ≤ n
    · rw [ite_eq_left hn]
      show _ = (mk _).coeff _
      rw [coeff_mk, cf_drop, Nat.sub_add_cancel hn]; rfl
    · rw [ite_eq_right hn, hz n (by omega)]

/-! ### Division by a monic polynomial -/

/-- Long division with fuel. -/
def divModAux (q : Poly R) : Nat → Poly R → Poly R × Poly R
  | 0, f => (0, f)
  | fuel + 1, f =>
    if f.len < q.len then (0, f) else
      let t := C f.lead * X ^ (f.len - q.len)
      let r := divModAux q fuel (f - t * q)
      (r.1 + t, r.2)

/-- Quotient and remainder by a monic polynomial. -/
def divModMonic (f q : Poly R) : Poly R × Poly R := divModAux q (f.len + 1) f

theorem divModAux_succ (q : Poly R) (fuel : Nat) (f : Poly R) : divModAux q (fuel + 1) f =
    if f.len < q.len then (0, f) else
      let t := C f.lead * X ^ (f.len - q.len)
      let r := divModAux q fuel (f - t * q)
      (r.1 + t, r.2) := rfl

theorem divModAux_eq (q : Poly R) : ∀ (fuel : Nat) (f : Poly R),
    f = q * (divModAux q fuel f).1 + (divModAux q fuel f).2
  | 0, f => by show f = q * 0 + f; rw [mul_zero, zero_add]
  | fuel + 1, f => by
    rw [divModAux_succ]
    split
    · show f = q * 0 + f; rw [mul_zero, zero_add]
    · have ih := divModAux_eq q fuel (f - C f.lead * X ^ (f.len - q.len) * q)
      simp only
      generalize divModAux q fuel (f - C f.lead * X ^ (f.len - q.len) * q) = r at ih ⊢
      generalize C f.lead * X ^ (f.len - q.len) = t at ih ⊢
      calc f = (f - t * q) + t * q := by cring
        _ = q * (r.1 + t) + r.2 := by rw [ih]; cring

theorem len_sub_step {q f : Poly R} (hq : q.Monic) (hql : 0 < q.len) (hf : q.len ≤ f.len) :
    (f - C f.lead * X ^ (f.len - q.len) * q).len < f.len := by
  have hfl : 0 < f.len := by omega
  have : (f - C f.lead * X ^ (f.len - q.len) * q).len ≤ f.len - 1 := by
    apply len_le_of_coeff
    intro m hm
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul, ite_eq_left (by omega)]
    by_cases hm2 : m = f.len - 1
    · subst hm2
      rw [show f.len - 1 - (f.len - q.len) = q.len - 1 by omega]
      unfold Monic lead at hq
      rw [hq, mul_one']; unfold lead; exact sub_self _
    · rw [coeff_eq_zero_of_len_le (f := f) (by omega), coeff_eq_zero_of_len_le (f := q) (by omega),
        mul_zero, sub_self]
  omega

theorem divModAux_len (q : Poly R) (hq : q.Monic) (hql : 0 < q.len) : ∀ (fuel : Nat) (f : Poly R),
    f.len < fuel + q.len → (divModAux q fuel f).2.len < q.len
  | 0, f, h => by show f.len < q.len; omega
  | fuel + 1, f, h => by
    rw [divModAux_succ]
    split
    · next h1 => exact h1
    · next h1 =>
      exact divModAux_len q hq hql fuel _ (by have := len_sub_step (f := f) hq hql (by omega); omega)

theorem divModMonic_eq (f q : Poly R) : f = q * (divModMonic f q).1 + (divModMonic f q).2 :=
  divModAux_eq q _ f

theorem divModMonic_len (f q : Poly R) (hq : q.Monic) (hql : 0 < q.len) :
    (divModMonic f q).2.len < q.len :=
  divModAux_len q hq hql _ f (by omega)

theorem Monic.ne_zero {q : Poly R} (hq : q.Monic) (h10 : (1 : R) ≠ 0) : q ≠ 0 := by
  intro h; unfold Monic lead at hq; rw [h, coeff_zero'] at hq; exact h10 hq.symm

theorem Monic.len_pos {q : Poly R} (hq : q.Monic) (h10 : (1 : R) ≠ 0) : 0 < q.len := by
  have := hq.ne_zero h10
  apply Nat.pos_of_ne_zero; intro e; exact this ((len_zero_iff q).mp e)

/-- Uniqueness of division by a monic polynomial. -/
theorem div_unique {q h r h' r' : Poly R} (hq : q.Monic) (h10 : (1 : R) ≠ 0)
    (hr : r.len < q.len) (hr' : r'.len < q.len) (e : q * h + r = q * h' + r') : h = h' ∧ r = r' := by
  have hhh : h = h' := by
    apply Decidable.byContradiction
    intro hne
    have hd : h - h' ≠ 0 := fun e2 => hne (by
      have : h = h - h' + h' := by cring
      rw [this, e2, zero_add])
    have e3 : q * (h - h') = r' - r := by
      have : q * (h - h') = (q * h + r) - (q * h' + r) := by cring
      rw [this, e]; cring
    have hlead : q.lead * (h - h').lead ≠ 0 := by
      unfold Monic at hq; rw [hq, one_mul]; exact lead_ne_zero hd
    have hl := len_mul_of_lead (hq.ne_zero h10) hd hlead
    have hl2 := len_sub_le r' r
    have hdl : (h - h').len ≠ 0 := fun e4 => hd ((len_zero_iff _).mp e4)
    rw [e3] at hl
    omega
  refine ⟨hhh, ?_⟩
  rw [hhh] at e
  exact add_left_cancel e

/-- Exact quotient by a monic polynomial. -/
def divMonic (f q : Poly R) : Poly R := (divModMonic f q).1

theorem divMonic_of_eq {q h : Poly R} (hq : q.Monic) (h10 : (1 : R) ≠ 0) :
    divMonic (q * h) q = h := by
  have e := divModMonic_eq (q * h) q
  have := div_unique hq h10 (divModMonic_len (q * h) q hq (hq.len_pos h10))
    (show (0 : Poly R).len < q.len by
      have : (0 : Poly R).len = 0 := (len_zero_iff 0).mpr rfl
      rw [this]; exact hq.len_pos h10)
    (show q * (divModMonic (q * h) q).1 + (divModMonic (q * h) q).2 = q * h + 0 by
      rw [add_zero']; exact e.symm)
  exact this.1

theorem mul_divMonic_of_dvd {q f : Poly R} (hq : q.Monic) (h10 : (1 : R) ≠ 0) (hd : q ∣ f) :
    q * divMonic f q = f := by
  obtain ⟨h, rfl⟩ := hd
  rw [divMonic_of_eq hq h10]

end Poly
end WittPoleSpectrum

/-!
# Polynomials over `𝔽_p`: root multiplicities and exact subspace dimension
-/

namespace WittPoleSpectrum
open CRing Poly

/-- Polynomials over `𝔽_p`. -/
abbrev PolyF (p : Nat) [PrimeP p] := Poly (Fp p)

section
variable {p : Nat} [hp : PrimeP p]

theorem coeff_sumR (F : Nat → PolyF p) (n m : Nat) :
    (sumR F n).coeff m = sumR (fun i => (F i).coeff m) n := by
  induction n with
  | zero => exact coeff_zero' m
  | succ n ih => rw [sumR_succ, coeff_add, ih, sumR_succ]

theorem polyF_mul_ne_zero {f g : PolyF p} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  intro h
  have hl := len_mul_of_lead hf hg (Fp.mul_ne_zero (lead_ne_zero hf) (lead_ne_zero hg))
  rw [h, (len_zero_iff 0).mpr rfl] at hl
  have h1 : f.len ≠ 0 := fun e => hf ((len_zero_iff f).mp e)
  have h2 : g.len ≠ 0 := fun e => hg ((len_zero_iff g).mp e)
  omega

theorem polyF_mul_left_cancel {a b c : PolyF p} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  apply Decidable.byContradiction
  intro hne
  have hd : b - c ≠ 0 := fun e => hne (by
    have : b = b - c + c := by cring
    rw [this, e, zero_add])
  apply polyF_mul_ne_zero ha hd
  have : a * (b - c) = a * b - a * c := by cring
  rw [this, h, sub_self]

/-! ### Monic polynomials -/

theorem monic_mul {f g : PolyF p} (hf : f.Monic) (hg : g.Monic) :
    (f * g).Monic ∧ (f * g).len = f.len + g.len - 1 := by
  have hf0 := hf.ne_zero Fp.one_ne_zero
  have hg0 := hg.ne_zero Fp.one_ne_zero
  have hl : f.lead * g.lead ≠ 0 := by
    unfold Monic at hf hg; rw [hf, hg, one_mul]; exact Fp.one_ne_zero
  refine ⟨?_, len_mul_of_lead hf0 hg0 hl⟩
  unfold Monic
  rw [lead_mul_of hf0 hg0 hl]
  unfold Monic at hf hg; rw [hf, hg, one_mul]

theorem monic_one : (1 : PolyF p).Monic := by
  unfold Monic lead
  have : (1 : PolyF p).len = 1 :=
    len_eq_of (m := 0) (by rw [coeff_one]; exact Fp.one_ne_zero)
      (fun n hn => by rw [coeff_one]; unfold delta0; rw [ite_eq_right (by omega)])
  rw [this, coeff_one]; rfl

theorem len_one : (1 : PolyF p).len = 1 :=
  len_eq_of (m := 0) (by rw [coeff_one]; exact Fp.one_ne_zero)
    (fun n hn => by rw [coeff_one]; unfold delta0; rw [ite_eq_right (by omega)])

theorem monic_pow {f : PolyF p} (hf : f.Monic) (r : Nat) :
    (f ^ r).Monic ∧ (f ^ r).len = r * (f.len - 1) + 1 := by
  induction r with
  | zero => rw [pow_zero']; exact ⟨monic_one, by rw [len_one]; omega⟩
  | succ r ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := monic_mul ih.1 hf
    refine ⟨h1, ?_⟩
    rw [h2, ih.2]
    have := hf.len_pos Fp.one_ne_zero
    rw [Nat.succ_mul]; omega

/-- Linear factor `X - c`. -/
def linFactor (c : Fp p) : PolyF p := X - C c

theorem coeff_linFactor (c : Fp p) (n : Nat) :
    (linFactor c).coeff n = if n = 1 then 1 else if n = 0 then -c else 0 := by
  unfold linFactor
  rw [coeff_sub, coeff_X, coeff_C]
  unfold delta0
  match n with
  | 0 =>
    rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
    cring
  | 1 => rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, sub_eq, neg_zero, add_zero']
  | n + 2 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), sub_self]

theorem linFactor_len (c : Fp p) : (linFactor c).len = 2 :=
  len_eq_of (m := 1) (by rw [coeff_linFactor, ite_eq_left rfl]; exact Fp.one_ne_zero)
    (fun n hn => by rw [coeff_linFactor, ite_eq_right (by omega), ite_eq_right (by omega)])

theorem linFactor_monic (c : Fp p) : (linFactor c).Monic := by
  unfold Monic lead; rw [linFactor_len, coeff_linFactor]; rfl

theorem linFactor_pow_monic (c : Fp p) (r : Nat) :
    ((linFactor c) ^ r).Monic ∧ ((linFactor c) ^ r).len = r + 1 := by
  have := monic_pow (linFactor_monic c) r
  rw [linFactor_len] at this
  exact ⟨this.1, by rw [this.2]; omega⟩

/-! ### Evaluation and constant coefficient -/

/-- Evaluation at a point. -/
def peval (f : PolyF p) (c : Fp p) : Fp p := eval₂ (RHom.id _) c f

/-- Constant coefficient as a ring homomorphism. -/
def coeff0Hom : RHom (PolyF p) (Fp p) where
  toFun f := f.coeff 0
  map_add f g := coeff_add f g 0
  map_mul f g := by rw [coeff_mul]; unfold conv; simp [sumR_succ]
  map_intCast z := by rw [coeff_intCast]; rfl

theorem coeff_zero_comp_shift (f : PolyF p) (c : Fp p) :
    (comp f (X + C c)).coeff 0 = peval f c := by
  have := hom_ext (coeff0Hom.comp (compHom (X + C c))) (eval₂Hom (RHom.id _) c)
    (fun a => by
      show (comp (C a) (X + C c)).coeff 0 = eval₂ _ c (C a)
      rw [comp_C, coeff_C, eval₂_C]; rfl)
    (by
      show (comp X (X + C c)).coeff 0 = eval₂ _ c X
      rw [comp_X, eval₂_X, coeff_add, coeff_X, coeff_C]; simp [delta0]) f
  exact this

theorem peval_mul (f g : PolyF p) (c : Fp p) : peval (f * g) c = peval f c * peval g c :=
  eval₂_mul _ _ _ _

theorem peval_pow (f : PolyF p) (c : Fp p) (n : Nat) : peval (f ^ n) c = peval f c ^ n :=
  (eval₂Hom (RHom.id _) c).map_pow f n

theorem peval_linFactor (a c : Fp p) : peval (linFactor a) c = c - a := by
  unfold peval linFactor
  rw [eval₂_sub, eval₂_X, eval₂_C]; rfl

theorem sub_ne_zero_of_ne {a b : Fp p} (h : a ≠ b) : a - b ≠ 0 := fun e => h (by
  have : a = a - b + b := by cring
  rw [this, e, zero_add])

/-! ### Cancelling a unit constant term -/

theorem X_pow_dvd_of_mul {u v : PolyF p} (hu : u.coeff 0 ≠ 0) (r : Nat) (h : X ^ r ∣ u * v) :
    X ^ r ∣ v := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  induction j using Nat.strongRecOn with
  | _ j ih =>
    have hc := h j hj
    rw [coeff_mul, conv_comm] at hc
    unfold conv at hc
    rw [sumR_succ, sumR_zero_fun (fun i hi => by rw [ih i hi (by omega), zero_mul]), zero_add,
      Nat.sub_self] at hc
    rcases Fp.mul_eq_zero hc with h1 | h1
    · exact h1
    · exact absurd h1 hu

/-! ### Affine transport of root multiplicity -/

theorem comp_linFactor (b : Fp p) (L : PolyF p) : comp (linFactor b) L = L - C b := by
  unfold linFactor
  rw [comp_sub, comp_X, comp_C]

/-- `(X - b)^r ∣ g ↔ X^r ∣ g(aX + b)` for `a ≠ 0`. -/
theorem affine_dvd_iff {a : Fp p} (b : Fp p) (ha : a ≠ 0) (g : PolyF p) (r : Nat) :
    (linFactor b) ^ r ∣ g ↔ X ^ r ∣ comp g (C a * X + C b) := by
  constructor
  · intro ⟨h, hh⟩
    refine ⟨C (a ^ r) * comp h (C a * X + C b), ?_⟩
    rw [hh, comp_mul, comp_pow, comp_linFactor]
    have : C a * X + C b - C b = C a * X := by cring
    rw [this, mul_pow, C_pow]
    cring
  · intro ⟨k, hk⟩
    have hL : comp (C a * X + C b) (C (Fp.inv a) * linFactor b) = X := by
      rw [comp_add, comp_mul, comp_C, comp_C, comp_X]
      unfold linFactor
      have h1 : C a * (C (Fp.inv a) * (X - C b)) + C b = C (a * Fp.inv a) * X - C (a * Fp.inv a) * C b + C b := by
        rw [C_mul]; cring
      rw [h1, Fp.mul_inv_cancel ha, C_one]; cring
    have hg : g = comp g (comp (C a * X + C b) (C (Fp.inv a) * linFactor b)) := by
      rw [hL, comp_X_right]
    rw [← comp_comp, hk, comp_mul, comp_pow, comp_X] at hg
    refine ⟨C (Fp.inv a) ^ r * comp k (C (Fp.inv a) * linFactor b), ?_⟩
    rw [hg, mul_pow]; cring

/-! ### Products of linear powers and coprime divisibility -/

/-- `∏ (X - c)^r` over a list of (root, multiplicity). -/
def rootProd (cs : List (Fp p × Nat)) : PolyF p :=
  cs.foldr (fun cr acc => (linFactor cr.1) ^ cr.2 * acc) 1

/-- Total multiplicity `∑ r`. -/
def totalMult (cs : List (Fp p × Nat)) : Nat := cs.foldr (fun cr acc => cr.2 + acc) 0

/-- Roots pairwise distinct. -/
def DistinctRoots (cs : List (Fp p × Nat)) : Prop := (cs.map Prod.fst).Pairwise (· ≠ ·)

theorem rootProd_monic (cs : List (Fp p × Nat)) :
    (rootProd cs).Monic ∧ (rootProd cs).len = totalMult cs + 1 := by
  induction cs with
  | nil => exact ⟨monic_one, len_one⟩
  | cons cr cs ih =>
    have e : rootProd (cr :: cs) = (linFactor cr.1) ^ cr.2 * rootProd cs := rfl
    have e2 : totalMult (cr :: cs) = cr.2 + totalMult cs := rfl
    rw [e, e2]
    obtain ⟨h1, h2⟩ := monic_mul (linFactor_pow_monic cr.1 cr.2).1 ih.1
    refine ⟨h1, ?_⟩
    rw [h2, (linFactor_pow_monic cr.1 cr.2).2, ih.2]; omega

theorem peval_rootProd_ne (cs : List (Fp p × Nat)) (c : Fp p) (h : ∀ cr ∈ cs, cr.1 ≠ c) :
    peval (rootProd cs) c ≠ 0 := by
  induction cs with
  | nil =>
    show peval 1 c ≠ 0
    unfold peval; rw [eval₂_one]; exact Fp.one_ne_zero
  | cons cr cs ih =>
    show peval ((linFactor cr.1) ^ cr.2 * rootProd cs) c ≠ 0
    rw [peval_mul, peval_pow, peval_linFactor]
    apply Fp.mul_ne_zero
    · exact Fp.pow_ne_zero (sub_ne_zero_of_ne (fun e => h cr (List.mem_cons_self) e.symm)) _
    · exact ih (fun cr' hm => h cr' (List.mem_cons_of_mem _ hm))

theorem linFactor_pow_dvd_rootProd (cs : List (Fp p × Nat)) (cr : Fp p × Nat) (hm : cr ∈ cs) :
    (linFactor cr.1) ^ cr.2 ∣ rootProd cs := by
  induction cs with
  | nil => exact absurd hm List.not_mem_nil
  | cons cr' cs ih =>
    show _ ∣ (linFactor cr'.1) ^ cr'.2 * rootProd cs
    rcases List.mem_cons.mp hm with h | h
    · rw [h]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd _ (ih h)

/-- **Coprime linear-power divisibility.** For pairwise distinct roots, `g` is divisible by
every `(X - c_s)^{r_s}` iff it is divisible by `∏_s (X - c_s)^{r_s}`. -/
theorem root_mult_dvd_iff (cs : List (Fp p × Nat)) (hd : DistinctRoots cs) (g : PolyF p) :
    (∀ cr ∈ cs, (linFactor cr.1) ^ cr.2 ∣ g) ↔ rootProd cs ∣ g := by
  constructor
  · intro h
    induction cs generalizing g with
    | nil => exact ⟨g, (one_mul g).symm⟩
    | cons cr cs ih =>
      have hd' : DistinctRoots cs := (List.pairwise_cons.mp hd).2
      have hne : ∀ cr' ∈ cs, cr'.1 ≠ cr.1 := fun cr' hm e =>
        (List.pairwise_cons.mp hd).1 cr'.1 (List.mem_map_of_mem hm) e.symm
      obtain ⟨h1, hh1⟩ := ih hd' g (fun cr' hm => h cr' (List.mem_cons_of_mem _ hm))
      have hc := h cr List.mem_cons_self
      rw [affine_dvd_iff cr.1 Fp.one_ne_zero, hh1, comp_mul] at hc
      have hu : (comp (rootProd cs) (C 1 * X + C cr.1)).coeff 0 ≠ 0 := by
        rw [C_one, one_mul, coeff_zero_comp_shift]
        exact peval_rootProd_ne cs cr.1 hne
      have hk := X_pow_dvd_of_mul hu cr.2 hc
      rw [← affine_dvd_iff cr.1 Fp.one_ne_zero] at hk
      obtain ⟨m, hm⟩ := hk
      refine ⟨m, ?_⟩
      show g = (linFactor cr.1) ^ cr.2 * rootProd cs * m
      rw [hh1, hm]; cring
  · intro h cr hm
    exact dvd_trans (linFactor_pow_dvd_rootProd cs cr hm) h

/-! ### Explicit `𝔽_p`-linear isomorphisms -/

/-- Minimal vector-space operations (an explicit linear isomorphism transports everything). -/
class FpVec (p : Nat) [PrimeP p] (V : Type) where
  vadd : V → V → V
  vsmul : Fp p → V → V

instance finVec (n : Nat) : FpVec p (Fin n → Fp p) where
  vadd v w i := v i + w i
  vsmul c v i := c * v i

/-- `𝔽_p`-linear isomorphism. -/
structure FpLinEquiv (p : Nat) [PrimeP p] (V W : Type) [FpVec p V] [FpVec p W] where
  toFun : V → W
  invFun : W → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ w, toFun (invFun w) = w
  map_add : ∀ v w, toFun (FpVec.vadd (p := p) v w) = FpVec.vadd (p := p) (toFun v) (toFun w)
  map_smul : ∀ (c : Fp p) v, toFun (FpVec.vsmul c v) = FpVec.vsmul c (toFun v)

/-- Degree bound `deg g ≤ d` (the zero polynomial satisfies every bound). -/
def DegBound (g : PolyF p) (d : Nat) : Prop := g.len ≤ d + 1

/-- The subspace of polynomials of degree `≤ d` with prescribed root multiplicities. -/
def RootSpace (p : Nat) [PrimeP p] (cs : List (Fp p × Nat)) (d : Nat) : Type :=
  {g : PolyF p // DegBound g d ∧ ∀ cr ∈ cs, (linFactor cr.1) ^ cr.2 ∣ g}

theorem len_C_mul_le (c : Fp p) (g : PolyF p) : (C c * g).len ≤ g.len :=
  len_le_of_coeff (fun m hm => by rw [coeff_C_mul, coeff_eq_zero_of_len_le hm, mul_zero])

instance rootSpaceVec (cs : List (Fp p × Nat)) (d : Nat) : FpVec p (RootSpace p cs d) where
  vadd g h := ⟨g.1 + h.1, by
    refine ⟨?_, fun cr hm => dvd_add (g.2.2 cr hm) (h.2.2 cr hm)⟩
    have := len_add_le g.1 h.1
    have h1 := g.2.1; have h2 := h.2.1
    unfold DegBound at h1 h2 ⊢; omega⟩
  vsmul c g := ⟨C c * g.1, ⟨Nat.le_trans (len_C_mul_le c g.1) g.2.1,
    fun cr hm => dvd_mul_of_dvd _ (g.2.2 cr hm)⟩⟩

/-- Polynomial with coefficient vector `v` (indices `< n`). -/
def ofVec {n : Nat} (v : Fin n → Fp p) : PolyF p :=
  sumR (fun i => C (if h : i < n then v ⟨i, h⟩ else 0) * X ^ i) n

theorem coeff_ofVec {n : Nat} (v : Fin n → Fp p) (m : Nat) :
    (ofVec v).coeff m = if h : m < n then v ⟨m, h⟩ else 0 := by
  unfold ofVec
  rw [coeff_sumR]
  by_cases hm : m < n
  · rw [sumR_single (j := m) hm, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one']
    intro i _ hne
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
  · rw [dite_eq_right hm]
    apply sumR_zero_fun
    intro i hi
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

theorem len_ofVec {n : Nat} (v : Fin n → Fp p) : (ofVec v).len ≤ n :=
  len_le_of_coeff (fun m hm => by rw [coeff_ofVec, dite_eq_right (by omega)])

theorem ofVec_coeff_eq {n : Nat} (h : PolyF p) (hl : h.len ≤ n) :
    ofVec (fun i : Fin n => h.coeff i.1) = h := ext fun m => by
  rw [coeff_ofVec]
  by_cases hm : m < n
  · rw [dite_eq_left hm]
  · rw [dite_eq_right hm, coeff_eq_zero_of_len_le (by omega)]

theorem divMonic_add {q f g : PolyF p} (hq : q.Monic) (hf : q ∣ f) (hg : q ∣ g) :
    divMonic (f + g) q = divMonic f q + divMonic g q := by
  have e : f + g = q * (divMonic f q + divMonic g q) := by
    rw [mul_add, mul_divMonic_of_dvd hq Fp.one_ne_zero hf, mul_divMonic_of_dvd hq Fp.one_ne_zero hg]
  rw [e, divMonic_of_eq hq Fp.one_ne_zero]

theorem divMonic_C_mul {q f : PolyF p} (hq : q.Monic) (hf : q ∣ f) (c : Fp p) :
    divMonic (C c * f) q = C c * divMonic f q := by
  have hf' := mul_divMonic_of_dvd hq Fp.one_ne_zero hf
  have e : C c * f = q * (C c * divMonic f q) := by
    calc C c * f = C c * (q * divMonic f q) := by rw [hf']
      _ = q * (C c * divMonic f q) := by cring
  rw [e, divMonic_of_eq hq Fp.one_ne_zero]

/-- The explicit isomorphism `RootSpace ≅ 𝔽_p^{d+1-∑ r}`: `g ↦ coefficients of g / ∏ (X-c)^r`. -/
def rootSpaceEquiv (cs : List (Fp p × Nat)) (hd : DistinctRoots cs) (d : Nat) :
    FpLinEquiv p (RootSpace p cs d) (Fin (d + 1 - totalMult cs) → Fp p) where
  toFun g i := (divMonic g.1 (rootProd cs)).coeff i.1
  invFun v := ⟨rootProd cs * ofVec v, by
    refine ⟨?_, fun cr hm => dvd_trans (linFactor_pow_dvd_rootProd cs cr hm) (dvd_mul_right _ _)⟩
    unfold DegBound
    have h1 := len_mul_le (rootProd cs) (ofVec v)
    have h2 := len_ofVec v
    have h3 := (rootProd_monic cs).2
    by_cases hn : d + 1 - totalMult cs = 0
    · have : ofVec v = 0 := (len_zero_iff _).mp (by omega)
      rw [this, mul_zero, (len_zero_iff 0).mpr rfl]; omega
    · omega⟩
  left_inv g := by
    apply Subtype.ext
    show rootProd cs * ofVec (fun i => (divMonic g.1 (rootProd cs)).coeff i.1) = g.1
    have hQ := rootProd_monic cs
    have hdv : rootProd cs ∣ g.1 := (root_mult_dvd_iff cs hd g.1).mp g.2.2
    have he := mul_divMonic_of_dvd hQ.1 Fp.one_ne_zero hdv
    rw [ofVec_coeff_eq]
    · exact he
    · by_cases h0 : divMonic g.1 (rootProd cs) = 0
      · rw [h0, (len_zero_iff 0).mpr rfl]; exact Nat.zero_le _
      · have hl := len_mul_of_lead (hQ.1.ne_zero Fp.one_ne_zero) h0
          (by unfold Monic at hQ; rw [hQ.1, one_mul]; exact lead_ne_zero h0)
        rw [he] at hl
        have hg := g.2.1
        unfold DegBound at hg
        rw [hQ.2] at hl
        omega
  right_inv v := by
    funext i
    show (divMonic (rootProd cs * ofVec v) (rootProd cs)).coeff i.1 = v i
    rw [divMonic_of_eq (rootProd_monic cs).1 Fp.one_ne_zero, coeff_ofVec, dite_eq_left i.2]
  map_add g h := by
    funext i
    show (divMonic (g.1 + h.1) (rootProd cs)).coeff i.1 = _ + _
    rw [divMonic_add (rootProd_monic cs).1 ((root_mult_dvd_iff cs hd g.1).mp g.2.2)
      ((root_mult_dvd_iff cs hd h.1).mp h.2.2), coeff_add]
  map_smul c g := by
    funext i
    show (divMonic (C c * g.1) (rootProd cs)).coeff i.1 = c * _
    rw [divMonic_C_mul (rootProd_monic cs).1 ((root_mult_dvd_iff cs hd g.1).mp g.2.2), coeff_C_mul]

/-- **Exact basis dimension.** For pairwise distinct roots `c_s` with multiplicities `r_s`,
the space `{g : deg g ≤ d, (X - c_s)^{r_s} ∣ g ∀ s}` is `𝔽_p`-linearly isomorphic to
`𝔽_p^{d + 1 - ∑ r_s}` (truncated subtraction = `max 0 (d + 1 - ∑ r_s)`). -/
theorem root_mult_subspace_dim (cs : List (Fp p × Nat)) (hd : DistinctRoots cs) (d : Nat) :
    Nonempty (FpLinEquiv p (RootSpace p cs d) (Fin (d + 1 - totalMult cs) → Fp p)) :=
  ⟨rootSpaceEquiv cs hd d⟩

end
end WittPoleSpectrum
