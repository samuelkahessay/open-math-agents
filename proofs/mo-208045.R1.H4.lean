import OMAReductions.R_mo_208045_R1
import Mathlib

-- Adapted from the Apache-2.0 merged proof proofs/mo-208045.lean.

open OMA.S_mo_208045 Finset

namespace Mo208045H4
noncomputable section

section GroupHelpers
variable {G H : Type} [Group G] [Group H]

lemma gc {S : G → Prop} {D : Subgroup' H} (f : G →* H)
    (h : ∀ x, S x → D.mem (f x)) {x} (hx : GenClosure S x) : D.mem (f x) := by
  induction hx with
  | of h' => exact h _ h'
  | one => rw [map_one]; exact D.one_mem
  | mul _ _ a b => rw [map_mul]; exact D.mul_mem a b
  | inv _ a => rw [map_inv]; exact D.inv_mem a

lemma gc' {S : G → Prop} {D : Subgroup' G}
    (h : ∀ x, S x → D.mem x) {x} (hx : GenClosure S x) : D.mem x :=
  gc (D := D) (MonoidHom.id G) h hx

lemma gen {A B : Subgroup' G} {a b} (ha : A.mem a) (hb : B.mem b) :
    (commSubgroup A B).mem (a * b * a⁻¹ * b⁻¹) :=
  GenClosure.of ⟨a, b, ha, hb, rfl⟩

lemma cm {A B : Subgroup' G} {C D : Subgroup' H} (f : G →* H)
    (h : ∀ x, A.mem x → C.mem (f x)) (k : ∀ x, B.mem x → D.mem (f x))
    {x} (hx : (commSubgroup A B).mem x) : (commSubgroup C D).mem (f x) := by
  refine gc f ?_ hx
  rintro _ ⟨a, b, ha, hb, rfl⟩
  simp only [map_mul, map_inv]
  exact gen (h _ ha) (k _ hb)

lemma incl (A : Subgroup' G) (h : IsPerfect A) (x) (hx : A.mem x) :
    (perfectRadical G).mem x := GenClosure.of ⟨A, h, hx⟩

lemma perf (G : Type) [Group G] : IsPerfect (perfectRadical G) := by
  intro x hx
  refine gc' ?_ hx
  rintro y ⟨A, h, k⟩
  exact cm (MonoidHom.id G) (C := perfectRadical G) (D := perfectRadical G)
    (incl A h) (incl A h) (h y k)

def proj (G : Type) [Group G] : G →* QuillenPi1 G where
  toFun := Quotient.mk _
  map_one' := rfl
  map_mul' _ _ := rfl

lemma sur (q : QuillenPi1 G) : ∃ a : G, proj G a = q :=
  Quotient.exists_rep q

lemma ker (x : G) : proj G x = 1 ↔ (perfectRadical G).mem x := by
  rw [eq_comm]
  change Quotient.mk (cosetSetoid (perfectRadical G)) (1 : G) = Quotient.mk _ x ↔ _
  rw [Quotient.eq]
  change (perfectRadical G).mem (1⁻¹ * x) ↔ _
  simp

def img (f : G →* H) (A : Subgroup' G) : Subgroup' H where
  mem y := ∃ x, A.mem x ∧ f x = y
  one_mem := ⟨1, A.one_mem, map_one f⟩
  mul_mem := by
    rintro _ _ ⟨x, h, rfl⟩ ⟨y, k, rfl⟩
    exact ⟨_, A.mul_mem h k, map_mul f x y⟩
  inv_mem := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨_, A.inv_mem h, map_inv f x⟩

lemma img_perfect (f : G →* H) {A : Subgroup' G} (hA : IsPerfect A) :
    IsPerfect (img f A) := by
  rintro _ ⟨a, ha, rfl⟩
  have h' : ∀ x, A.mem x → (img f A).mem (f x) := fun x hx => ⟨x, hx, rfl⟩
  exact cm f h' h' (hA a ha)

abbrev P (G : Type) [Group G] := SubgroupCarrier (perfectRadical G)

end GroupHelpers

section Chains
variable {X Y : Type} {G H : Type} [Group G] [Group H]

def mk (l : List (ℤ × X)) : FreeAb X := Quotient.mk _ l
def unitC (x : X) := mk [(1, x)]

lemma mk_cons (k : ℤ) (x : X) (l : List (ℤ × X)) :
    mk ((k, x) :: l) = k • unitC x + mk l := by
  have t : ∀ n : ℕ, (n : ℤ) • unitC x = mk [(n, x)] := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_smul]
      apply Quotient.sound
      intro y
      simp [evalChain]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, ih, one_smul]
      apply Quotient.sound
      intro y
      by_cases h : y = x <;> simp [evalChain, h]
  have z : k • unitC x = mk [(k, x)] := by
    cases k with
    | ofNat n => exact t n
    | negSucc n =>
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, t]
      rfl
  rw [z]
  rfl

lemma chain_ind {P : FreeAb X → Prop} (z : P 0)
    (a : ∀ x y, P x → P y → P (x + y)) (s : ∀ k : ℤ, ∀ x, P x → P (k • x))
    (u : ∀ x, P (unitC x)) (c : FreeAb X) : P c := by
  refine Quotient.inductionOn c ?_
  intro l
  change P (mk l)
  induction l with
  | nil => exact z
  | cons p l ih =>
    obtain ⟨k, x⟩ := p
    rw [mk_cons]
    exact a _ _ (s k _ (u x)) ih

def extC (f : X → List (ℤ × Y)) : FreeAb X →+ FreeAb Y :=
  AddMonoidHom.mk' (freeAbExtend f) (by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro l r
    change mk (listExtend f (l ++ r)) = mk (listExtend f l ++ listExtend f r)
    congr 1
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨k, x⟩ := p; simp [listExtend, ih])

lemma ext_u (f : X → List (ℤ × Y)) (x : X) : extC f (unitC x) = mk (f x) := by
  change mk (listExtend f [(1, x)]) = _
  simp [listExtend]

def D (n : ℕ) : BarChain G (n + 1) →+ BarChain G n := extC (barBoundaryList n)
def F (f : G → H) (n : ℕ) : BarChain G n →+ BarChain H n :=
  extC (fun t => [(1, fun i => f (t i))])

omit [Group G] [Group H] in
lemma F_u (f : G → H) (n : ℕ) (t : Fin n → G) :
    F f n (unitC t) = unitC (fun i => f (t i)) := ext_u _ _

lemma D_u (n : ℕ) (t : Fin (n + 1) → G) :
    D n (unitC t) = mk (barBoundaryList n t) := ext_u _ _

def pairC (x y : G) := unitC (![x, y] : Fin 2 → G)
def single (x : G) := unitC (fun _ : Fin 1 => x)

lemma D_pair (x y : G) : D 1 (pairC x y) = single x - single (x * y) + single y := by
  rw [pairC, D_u]
  have e (i : Fin 3) : barFace 1 i (![x, y] : Fin 2 → G) =
      fun _ => ![y, x * y, x] i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [barBoundaryList, barBoundaryList.go, e]
  change mk [(1, fun _ : Fin 1 => x), (-1, fun _ : Fin 1 => x * y), (1, fun _ : Fin 1 => y)] = _
  rw [mk_cons, mk_cons, one_smul, neg_one_smul]
  unfold single unitC
  abel

lemma D_three (x y z : G) :
    D 2 (unitC (![x, y, z] : Fin 3 → G)) =
      -pairC x y + (pairC x (y * z) + (-pairC (x * y) z + pairC y z)) := by
  rw [D_u]
  have e (i : Fin 4) : barFace 2 i (![x, y, z] : Fin 3 → G) =
      ![![y, z], ![x * y, z], ![x, y * z], ![x, y]] i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [barBoundaryList, barBoundaryList.go, e]
  change mk [(-1, ![x, y]), (1, ![x, y * z]), (-1, ![x * y, z]), (1, ![y, z])] = _
  rw [mk_cons, mk_cons, mk_cons, one_smul, neg_one_smul, neg_one_smul]
  rfl

def value (f : X → ZMod 2) : List (ℤ × X) → ZMod 2
  | [] => 0
  | (k, x) :: xs => k • f x + value f xs

lemma value_sum (f : X → ZMod 2) (l : List (ℤ × X)) (U : Finset X)
    (h : ∀ p ∈ l, p.2 ∈ U) :
    value f l = ∑ x ∈ U, evalChain l x • f x := by
  classical
  induction l with
  | nil => simp [value, evalChain]
  | cons p l ih =>
    obtain ⟨k, y⟩ := p
    have hy : y ∈ U := h (k, y) (by simp)
    rw [value, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [evalChain, add_smul, sum_add_distrib, ite_smul, zero_smul]
    simp [hy]

def evaluate (f : X → ZMod 2) : FreeAb X →+ ZMod 2 :=
  AddMonoidHom.mk' (Quotient.lift (value f) (by
    classical
    intro l r e
    let U := (l.map Prod.snd ++ r.map Prod.snd).toFinset
    rw [value_sum f l U (fun p hp => List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map_of_mem hp))),
      value_sum f r U (fun p hp => List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map_of_mem hp)))]
    exact sum_congr rfl fun x _ => by rw [e x])) (by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro l r
      change value f (l ++ r) = value f l + value f r
      induction l with
      | nil => simp [value]
      | cons p l ih => obtain ⟨k, x⟩ := p; simp [value, ih, add_assoc])

lemma eval_u (f : X → ZMod 2) (x : X) : evaluate f (unitC x) = f x := by
  change value f [(1, x)] = f x
  simp [value]

end Chains

section PSL2F5
open Matrix MatrixGroups

abbrev F5 := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev SL := SpecialLinearGroup (Fin 2) F5

lemma sl_perfect : IsPerfect (topSubgroup SL) := by
  let B := derivedSubgroup (topSubgroup SL)
  let T : Subgroup SL := ⟨⟨⟨B.mem, B.mul_mem⟩, B.one_mem⟩, B.inv_mem⟩
  have ht : commutator SL ≤ T := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [commutatorElement_def]
    exact gen (A := topSubgroup SL) (B := topSubgroup SL) trivial trivial
  have e : commutator SL = ⊤ :=
    SL2.commutator_eq_top (a := (2 : F5)) (by decide) (by decide)
  rw [e] at ht
  exact fun a _ => ht (Subgroup.mem_top a)

def negI : SL := ⟨-(1 : Matrix (Fin 2) (Fin 2) F5), by decide⟩

lemma negI_sq : negI * negI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma negI_comm (A : SL) : negI * A = A * negI := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) F5) * A.1 = A.1 * (-1)
  simp

lemma negI_ne_one : negI ≠ 1 := by
  intro h
  have h00 : negI.1 0 0 = (1 : SL).1 0 0 := congrArg (fun M : SL => M.1 0 0) h
  revert h00; decide

def pslSetoid : Setoid SL where
  r A B := A = B ∨ A = negI * B
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro A B (rfl | rfl)
        · exact Or.inl rfl
        · right; rw [← mul_assoc, negI_sq, one_mul]
      trans := by
        rintro A B C (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; rw [← mul_assoc, negI_sq, one_mul] }

abbrev K := Quotient pslSetoid

instance : Group K where
  mul := Quotient.lift₂ (fun A B => Quotient.mk pslSetoid (A * B)) (by
    rintro A₁ B₁ A₂ B₂ (rfl | rfl) (rfl | rfl)
    · rfl
    · apply Quotient.sound; right
      rw [← mul_assoc, ← negI_comm A₁, mul_assoc]
    · apply Quotient.sound; right
      rw [mul_assoc]
    · apply Quotient.sound; left
      calc (negI * A₂) * (negI * B₂) = negI * (A₂ * negI) * B₂ := by simp [mul_assoc]
        _ = negI * (negI * A₂) * B₂ := by rw [negI_comm A₂]
        _ = (negI * negI) * (A₂ * B₂) := by simp [mul_assoc]
        _ = A₂ * B₂ := by rw [negI_sq, one_mul])
  one := Quotient.mk pslSetoid 1
  inv := Quotient.lift (fun A => Quotient.mk pslSetoid A⁻¹) (by
    rintro A B (rfl | rfl)
    · rfl
    · apply Quotient.sound; right
      have hinv : negI⁻¹ = negI := inv_eq_of_mul_eq_one_right negI_sq
      rw [_root_.mul_inv_rev, hinv, negI_comm])
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro A B C; apply Quotient.sound; left; exact mul_assoc A B C
  one_mul a := by
    refine Quotient.inductionOn a ?_
    intro A; apply Quotient.sound; left; exact one_mul A
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro A; apply Quotient.sound; left; exact mul_one A
  inv_mul_cancel a := by
    refine Quotient.inductionOn a ?_
    intro A; apply Quotient.sound; left; exact inv_mul_cancel A

def mkK : SL →* K where
  toFun := Quotient.mk pslSetoid
  map_one' := rfl
  map_mul' _ _ := rfl

lemma mkK_surj (x : K) : ∃ A : SL, mkK A = x := Quotient.exists_rep x

lemma mkK_negI : mkK negI = 1 := by
  apply Quotient.sound; right; rw [mul_one]

lemma K_perfect : IsPerfect (topSubgroup K) := by
  have himg := img_perfect mkK sl_perfect
  intro x _
  obtain ⟨A, rfl⟩ := mkK_surj x
  have hmem : (img mkK (topSubgroup SL)).mem (mkK A) := ⟨A, trivial, rfl⟩
  refine gc' ?_ (himg _ hmem)
  rintro _ ⟨a, b, _, _, rfl⟩
  exact gen (A := topSubgroup K) (B := topSubgroup K) trivial trivial

def signSL (s : ZMod 2) : SL := if s = 0 then 1 else negI

lemma signSL_add (s t : ZMod 2) : signSL (s + t) = signSL s * signSL t := by
  fin_cases s <;> fin_cases t
  · change signSL 0 = signSL 0 * signSL 0; simp [signSL]
  · change signSL 1 = signSL 0 * signSL 1; simp [signSL]
  · change signSL 1 = signSL 1 * signSL 0; simp [signSL]
  · change signSL 0 = signSL 1 * signSL 1; simp [signSL, negI_sq]

lemma signSL_comm (s : ZMod 2) (A : SL) : signSL s * A = A * signSL s := by
  fin_cases s <;> simp [signSL, negI_comm]

lemma signSL_inj {s t : ZMod 2} {A : SL} (h : signSL s * A = signSL t * A) : s = t := by
  have h' : signSL s = signSL t := mul_right_cancel h
  fin_cases s <;> fin_cases t
  · rfl
  · exfalso; exact negI_ne_one h'.symm
  · exfalso; exact negI_ne_one h'
  · rfl

def rep (x : K) : SL := Quotient.out x

lemma rep_out (x : K) : mkK (rep x) = x := Quotient.out_eq x

lemma rep_eq_of_mkK (x : K) (A : SL) (h : mkK A = x) :
    ∃ s : ZMod 2, rep x = signSL s * A := by
  have heq : Quotient.mk pslSetoid (rep x) = Quotient.mk pslSetoid A :=
    (rep_out x).trans h.symm
  rcases Quotient.exact heq with h1 | h2
  · exact ⟨0, by simp [signSL, h1]⟩
  · exact ⟨1, by simp [signSL, h2]⟩

def fK (x y : K) : ZMod 2 :=
  @ite _ (rep x * rep y = rep (x * y)) (Classical.propDecidable _) 0 1

lemma rep_mul (x y : K) : rep x * rep y = signSL (fK x y) * rep (x * y) := by
  have heq : Quotient.mk pslSetoid (rep x * rep y) = Quotient.mk pslSetoid (rep (x * y)) := by
    change mkK (rep x) * mkK (rep y) = mkK (rep (x * y))
    rw [rep_out, rep_out, rep_out]
  rcases Quotient.exact heq with h1 | h2
  · have hpos : fK x y = 0 := if_pos h1
    rw [hpos]; simp [signSL, h1]
  · have hne : rep x * rep y ≠ rep (x * y) := by
      intro h1
      have : (1 : SL) * rep (x * y) = negI * rep (x * y) :=
        (one_mul _).trans (h1.symm.trans h2)
      exact negI_ne_one (mul_right_cancel this).symm
    have hneg : fK x y = 1 := if_neg hne
    rw [hneg]; simp [signSL, h2]

lemma cocycleK (x y z : K) :
    -fK x y + (fK x (y * z) + (-fK (x * y) z + fK y z)) = 0 := by
  have assoc : (rep x * rep y) * rep z = rep x * (rep y * rep z) := mul_assoc _ _ _
  have lhs : (rep x * rep y) * rep z =
      signSL (fK x y + fK (x * y) z) * rep (x * y * z) := by
    rw [rep_mul x y, mul_assoc, rep_mul (x * y) z, ← mul_assoc, ← signSL_add]
  have rhs : rep x * (rep y * rep z) =
      signSL (fK y z + fK x (y * z)) * rep (x * y * z) := by
    calc rep x * (rep y * rep z)
        = rep x * (signSL (fK y z) * rep (y * z)) := by rw [rep_mul y z]
      _ = (rep x * signSL (fK y z)) * rep (y * z) := (mul_assoc _ _ _).symm
      _ = (signSL (fK y z) * rep x) * rep (y * z) := by rw [signSL_comm]
      _ = signSL (fK y z) * (rep x * rep (y * z)) := mul_assoc _ _ _
      _ = signSL (fK y z) * (signSL (fK x (y * z)) * rep (x * (y * z))) := by rw [rep_mul x (y * z)]
      _ = (signSL (fK y z) * signSL (fK x (y * z))) * rep (x * y * z) := by simp [mul_assoc]
      _ = signSL (fK y z + fK x (y * z)) * rep (x * y * z) := by rw [signSL_add]
  rw [lhs, rhs] at assoc
  have heq := signSL_inj assoc
  calc -fK x y + (fK x (y * z) + (-fK (x * y) z + fK y z))
      = (fK y z + fK x (y * z)) - (fK x y + fK (x * y) z) := by abel
    _ = 0 := by rw [heq, sub_self]

def matA : SL := ⟨Matrix.of ![![0, 4], ![1, 0]], by decide⟩
def matB : SL := ⟨Matrix.of ![![2, 0], ![0, 3]], by decide⟩

lemma matA_sq : matA * matA = negI := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma matB_sq : matB * matB = negI := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma matAB : matA * matB = negI * (matB * matA) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def uK : K := mkK matA
def vK : K := mkK matB

lemma uK_sq : uK * uK = 1 := by
  change mkK matA * mkK matA = 1
  rw [← map_mul, matA_sq, mkK_negI]

lemma vK_sq : vK * vK = 1 := by
  change mkK matB * mkK matB = 1
  rw [← map_mul, matB_sq, mkK_negI]

lemma uvK_comm : uK * vK = vK * uK := by
  change mkK matA * mkK matB = mkK matB * mkK matA
  rw [← map_mul, ← map_mul, matAB, map_mul, mkK_negI, one_mul]

lemma fK_uv_diff : fK uK vK - fK vK uK = 1 := by
  obtain ⟨s, hs⟩ := rep_eq_of_mkK uK matA rfl
  obtain ⟨t, ht⟩ := rep_eq_of_mkK vK matB rfl
  have hab : rep uK * rep vK = signSL 1 * (rep vK * rep uK) := by
    rw [hs, ht]
    fin_cases s <;> fin_cases t <;>
      (ext i j; fin_cases i <;> fin_cases j <;> decide)
  rw [rep_mul uK vK, rep_mul vK uK, ← uvK_comm, ← mul_assoc, ← signSL_add] at hab
  have heq := signSL_inj hab
  rw [heq, add_sub_cancel_right]

end PSL2F5

section Wreath
abbrev K3 := K × K × K

def shift1 (x : K3) : K3 := (x.2.2, x.1, x.2.1)

def shift (s : ZMod 3) (x : K3) : K3 :=
  if s = 0 then x else if s = 1 then shift1 x else shift1 (shift1 x)

lemma shift_zero (x : K3) : shift 0 x = x := rfl

lemma shift_add (s t : ZMod 3) (x : K3) : shift (s + t) x = shift s (shift t x) := by
  rcases x with ⟨a, b, c⟩
  fin_cases s <;> fin_cases t <;> rfl

lemma shift_one (s : ZMod 3) : shift s (1 : K3) = 1 := by
  fin_cases s <;> rfl

lemma shift_mul (s : ZMod 3) (x y : K3) : shift s (x * y) = shift s x * shift s y := by
  fin_cases s <;> rfl

structure G3 where
  k : K3
  s : ZMod 3

instance : One G3 := ⟨⟨1, 0⟩⟩
instance : Mul G3 := ⟨fun x y => ⟨x.k * shift x.s y.k, x.s + y.s⟩⟩
instance : Inv G3 := ⟨fun x => ⟨shift (-x.s) x.k⁻¹, -x.s⟩⟩

lemma g3_one : (1 : G3) = ⟨1, 0⟩ := rfl
lemma g3_mul (x y : G3) : x * y = ⟨x.k * shift x.s y.k, x.s + y.s⟩ := rfl
lemma g3_inv (x : G3) : x⁻¹ = ⟨shift (-x.s) x.k⁻¹, -x.s⟩ := rfl

instance : Group G3 where
  mul_assoc x y z := by
    simp only [g3_mul, shift_mul, shift_add, mul_assoc, add_assoc]
  one_mul x := by
    cases x; simp [g3_one, g3_mul, shift_zero]
  mul_one x := by
    cases x; simp [g3_one, g3_mul, shift_one]
  inv_mul_cancel x := by
    cases x with | mk k s =>
    simp only [g3_inv, g3_mul, g3_one, ← shift_mul, inv_mul_cancel, shift_one, neg_add_cancel]

def emb1 : K →* G3 where
  toFun a := ⟨(a, 1, 1), 0⟩
  map_one' := rfl
  map_mul' a b := by simp [g3_mul, shift_zero]

def emb2 : K →* G3 where
  toFun a := ⟨(1, a, 1), 0⟩
  map_one' := rfl
  map_mul' a b := by simp [g3_mul, shift_zero]

def emb3 : K →* G3 where
  toFun a := ⟨(1, 1, a), 0⟩
  map_one' := rfl
  map_mul' a b := by simp [g3_mul, shift_zero]

lemma emb1_rad (a : K) : (perfectRadical G3).mem (emb1 a) :=
  incl (img emb1 (topSubgroup K)) (img_perfect emb1 K_perfect) _ ⟨a, trivial, rfl⟩

lemma emb2_rad (a : K) : (perfectRadical G3).mem (emb2 a) :=
  incl (img emb2 (topSubgroup K)) (img_perfect emb2 K_perfect) _ ⟨a, trivial, rfl⟩

lemma emb3_rad (a : K) : (perfectRadical G3).mem (emb3 a) :=
  incl (img emb3 (topSubgroup K)) (img_perfect emb3 K_perfect) _ ⟨a, trivial, rfl⟩

lemma k3_rad (x : K3) : (perfectRadical G3).mem ⟨x, 0⟩ := by
  rcases x with ⟨a, b, c⟩
  have heq : (⟨(a, b, c), 0⟩ : G3) = emb1 a * emb2 b * emb3 c := by
    simp [emb1, emb2, emb3, g3_mul, shift_zero]
  rw [heq]
  exact (perfectRadical G3).mul_mem
    ((perfectRadical G3).mul_mem (emb1_rad a) (emb2_rad b)) (emb3_rad c)

lemma rad_s_zero {x : G3} (hx : (perfectRadical G3).mem x) : x.s = 0 := by
  have hx' := perf G3 _ hx
  clear hx
  change GenClosure _ x at hx'
  induction hx' with
  | of u =>
    obtain ⟨a, b, _, _, rfl⟩ := u
    show a.s + b.s + -a.s + -b.s = 0
    abel
  | one => rfl
  | mul _ _ ha hb => show _ + _ = 0; rw [ha, hb, add_zero]
  | inv _ ha => show -_ = 0; rw [ha, neg_zero]

lemma g3_ab (x y : QuillenPi1 G3) : x * y = y * x := by
  have e (a : G3) : proj G3 a = proj G3 ⟨1, a.s⟩ := by
    have d : (⟨a.k, 0⟩ : G3) * ⟨1, a.s⟩ = a := by
      cases a; simp [g3_mul, shift_zero]
    have hrad : proj G3 ⟨a.k, 0⟩ = 1 := (ker _).mpr (k3_rad a.k)
    exact (congrArg (proj G3) d).symm.trans (by rw [map_mul, hrad, one_mul])
  obtain ⟨a, rfl⟩ := sur x
  obtain ⟨b, rfl⟩ := sur y
  rw [e a, e b, ← map_mul, ← map_mul]
  simp [g3_mul, shift_one, add_comm a.s b.s]

def fstP : P G3 →* K where
  toFun p := p.val.k.1
  map_one' := rfl
  map_mul' p q := by
    have hs : p.val.s = 0 := rad_s_zero p.property
    change (p.val.k * shift p.val.s q.val.k).1 = p.val.k.1 * q.val.k.1
    rw [hs, shift_zero]
    rfl

def areaPG (p q : P G3) : ZMod 2 := fK (fstP p) (fstP q)

lemma cocyclePG (p q r : P G3) :
    -areaPG p q + (areaPG p (q * r) + (-areaPG (p * q) r + areaPG q r)) = 0 := by
  simp only [areaPG, map_mul]
  exact cocycleK _ _ _

def measureC : BarChain (P G3) 2 →+ ZMod 2 := evaluate (fun t => areaPG (t 0) (t 1))

lemma measure_pair (p q : P G3) : measureC (pairC p q) = areaPG p q := by
  rw [measureC, pairC, eval_u]; rfl

lemma kills (b : BarChain (P G3) 3) : measureC (D 2 b) = 0 := by
  induction b using chain_ind with
  | z => simp
  | a _ _ h k => rw [map_add, map_add, h, k, zero_add]
  | s _ _ h => rw [map_zsmul, map_zsmul, h, smul_zero]
  | u t =>
    have e : t = ![t 0, t 1, t 2] := by funext i; fin_cases i <;> rfl
    rw [e, D_three]
    simp only [map_add, map_neg, measure_pair, cocyclePG]

def measureH : GroupHomology (P G3) 2 →+ ZMod 2 :=
  AddMonoidHom.mk' (Quotient.lift (fun c : BarCycle (P G3) 2 => measureC c.val) (by
    rintro x y ⟨b, hb⟩
    apply sub_eq_zero.mp
    rw [← map_sub, ← hb]
    exact kills b)) (by
      intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b
      exact map_add measureC a.val b.val)

def cyc {H : Type} [Group H] (a b : H) : BarChain H 2 := pairC a b - pairC b a

lemma isCycle_cyc {H : Type} [Group H] (a b : H) (hab : a * b = b * a) :
    IsBarCycle 2 (cyc a b) := by
  change D 1 (pairC a b - pairC b a) = 0
  rw [map_sub, D_pair, D_pair, hab]
  abel

def cls (a b : P G3) (hab : a * b = b * a) : GroupHomology (P G3) 2 :=
  Quotient.mk (homologySetoid (P G3) 2) ⟨cyc a b, isCycle_cyc a b hab⟩

lemma cls_two (a b : P G3) (hb : b * b = 1) (hab : a * b = b * a) :
    cls a b hab + cls a b hab = 0 := by
  apply Quotient.sound
  refine ⟨-unitC (![a, b, b] : Fin 3 → P G3) + unitC ![b, a, b] - unitC ![b, b, a] -
          unitC ![a, 1, 1] - unitC ![1, 1, a], ?_⟩
  change D 2 (-unitC (![a, b, b] : Fin 3 → P G3) + unitC ![b, a, b] - unitC ![b, b, a] -
              unitC ![a, 1, 1] - unitC ![1, 1, a]) = (cyc a b + cyc a b) - 0
  simp only [map_sub, map_add, map_neg, D_three, hb, ← hab, mul_one, one_mul, cyc, sub_zero]
  abel

lemma act_cls (g : G3) (a b : P G3) (hab : a * b = b * a)
    (hab' : conjOnPerfectRadical g a * conjOnPerfectRadical g b =
            conjOnPerfectRadical g b * conjOnPerfectRadical g a) :
    (conjHomologyAction G3 2).act g (cls a b hab) =
      cls (conjOnPerfectRadical g a) (conjOnPerfectRadical g b) hab' := by
  apply Quotient.sound
  refine ⟨0, ?_⟩
  have hmap : barChainMap (conjOnPerfectRadical g) 2 (cyc a b) =
      cyc (conjOnPerfectRadical g a) (conjOnPerfectRadical g b) := by
    change F (conjOnPerfectRadical g) 2 (pairC a b - pairC b a) = _
    rw [map_sub, pairC, pairC, F_u, F_u]
    have e1 : (fun i => conjOnPerfectRadical g (![a, b] i)) =
        ![conjOnPerfectRadical g a, conjOnPerfectRadical g b] := by
      funext i; fin_cases i <;> rfl
    have e2 : (fun i => conjOnPerfectRadical g (![b, a] i)) =
        ![conjOnPerfectRadical g b, conjOnPerfectRadical g a] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
    rfl
  change D 2 0 = barChainMap (conjOnPerfectRadical g) 2 (cyc a b) -
    cyc (conjOnPerfectRadical g a) (conjOnPerfectRadical g b)
  rw [map_zero, hmap, sub_self]

def in1P : K →* P G3 where
  toFun a := ⟨emb1 a, emb1_rad a⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (emb1.map_mul a b)

def in2P : K →* P G3 where
  toFun a := ⟨emb2 a, emb2_rad a⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (emb2.map_mul a b)

def in3P : K →* P G3 where
  toFun a := ⟨emb3 a, emb3_rad a⟩
  map_one' := Subtype.ext rfl
  map_mul' a b := Subtype.ext (emb3.map_mul a b)

def gRot : G3 := ⟨1, 1⟩

lemma conj_gRot_1 (a : K) : conjOnPerfectRadical gRot (in1P a) = in2P a := by
  apply Subtype.ext
  change gRot * emb1 a * gRot⁻¹ = emb2 a
  simp [gRot, emb1, emb2, g3_mul, g3_inv, shift, shift1]

lemma conj_gRot_2 (a : K) : conjOnPerfectRadical gRot (in2P a) = in3P a := by
  apply Subtype.ext
  change gRot * emb2 a * gRot⁻¹ = emb3 a
  simp [gRot, emb2, emb3, g3_mul, g3_inv, shift, shift1]

lemma conj_gRot_3 (a : K) : conjOnPerfectRadical gRot (in3P a) = in1P a := by
  apply Subtype.ext
  change gRot * emb3 a * gRot⁻¹ = emb1 a
  simp [gRot, emb3, emb1, g3_mul, g3_inv, shift, shift1]

lemma comm_in (φ : K →* P G3) : φ uK * φ vK = φ vK * φ uK := by
  rw [← map_mul, ← map_mul, uvK_comm]

lemma sq_u_in (φ : K →* P G3) : φ uK * φ uK = 1 := by
  rw [← map_mul, uK_sq, map_one]

lemma sq_v_in (φ : K →* P G3) : φ vK * φ vK = 1 := by
  rw [← map_mul, vK_sq, map_one]

def z1 : GroupHomology (P G3) 2 := cls (in1P uK) (in1P vK) (comm_in in1P)
def z2 : GroupHomology (P G3) 2 := cls (in2P uK) (in2P vK) (comm_in in2P)
def z3 : GroupHomology (P G3) 2 := cls (in3P uK) (in3P vK) (comm_in in3P)

lemma z1_two : z1 + z1 = 0 := cls_two _ _ (sq_v_in in1P) (comm_in in1P)
lemma z2_two : z2 + z2 = 0 := cls_two _ _ (sq_v_in in2P) (comm_in in2P)
lemma z3_two : z3 + z3 = 0 := cls_two _ _ (sq_v_in in3P) (comm_in in3P)

lemma act_z1 : (conjHomologyAction G3 2).act gRot z1 = z2 := by
  have h := act_cls gRot (in1P uK) (in1P vK) (comm_in in1P) (by
    rw [conj_gRot_1, conj_gRot_1]; exact comm_in in2P)
  simpa only [z1, z2, conj_gRot_1] using h

lemma act_z2 : (conjHomologyAction G3 2).act gRot z2 = z3 := by
  have h := act_cls gRot (in2P uK) (in2P vK) (comm_in in2P) (by
    rw [conj_gRot_2, conj_gRot_2]; exact comm_in in3P)
  simpa only [z2, z3, conj_gRot_2] using h

lemma act_z3 : (conjHomologyAction G3 2).act gRot z3 = z1 := by
  have h := act_cls gRot (in3P uK) (in3P vK) (comm_in in3P) (by
    rw [conj_gRot_3, conj_gRot_3]; exact comm_in in1P)
  simpa only [z3, z1, conj_gRot_3] using h

lemma measure_z1 : measureH z1 = 1 := by
  change measureC (pairC (in1P uK) (in1P vK) - pairC (in1P vK) (in1P uK)) = 1
  rw [map_sub, measure_pair, measure_pair]
  change fK uK vK - fK vK uK = 1
  exact fK_uv_diff

lemma measure_z2 : measureH z2 = 0 := by
  change measureC (pairC (in2P uK) (in2P vK) - pairC (in2P vK) (in2P uK)) = 0
  rw [map_sub, measure_pair, measure_pair]
  change fK 1 1 - fK 1 1 = 0
  exact sub_self _

end Wreath
end
end Mo208045H4

open Mo208045H4

theorem OMA.solution : OMA.R_mo_208045_R1.H4 := by
  unfold OMA.R_mo_208045_R1.H4
  refine ⟨G3, inferInstance, g3_ab, gRot, z1 + z2, z2 + z3, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    have hm : measureH (z1 + z2) = 0 := by rw [hx, map_zero]
    rw [map_add, measure_z1, measure_z2, add_zero] at hm
    exact one_ne_zero hm
  · calc (z1 + z2) + (z1 + z2) = (z1 + z1) + (z2 + z2) := by abel
      _ = 0 := by rw [z1_two, z2_two, add_zero]
  · calc (z2 + z3) + (z2 + z3) = (z2 + z2) + (z3 + z3) := by abel
      _ = 0 := by rw [z2_two, z3_two, add_zero]
  · rw [(conjHomologyAction G3 2).act_add, act_z1, act_z2]
  · rw [(conjHomologyAction G3 2).act_add, act_z2, act_z3]
    calc z3 + z1 = z1 + 0 + z3 := by abel
      _ = z1 + (z2 + z2) + z3 := by rw [z2_two]
      _ = (z1 + z2) + (z2 + z3) := by abel
