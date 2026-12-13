import OMAStatements.S_mo_126941

/-!
# A finite interaction system for βη-normalization

We check finite lists of rule instances, proving soundness and completeness
for the inductively generated relation. Minimizing over codes of certificates
gives a partial recursive search. Mathlib compiles it to a stack machine.
We translate each stack instruction into a single active pair, using the
finite instruction support of the compiler to bound the control signature.
The simulation includes termination with the entire prescribed output net.

The general sequential approach was suggested in desk note #1682739.
The inference calculus and compiler proof below are independent.
-/
open OMA.S_mo_126941

namespace NormalSearch

abbrev Table := List OMA.S_mo_126941.Fact
abbrev Line := List ℕ × ℕ

def has (d : Table) (f : OMA.S_mo_126941.Fact) : Bool :=
  d.foldr (fun x acc => (x == f) || acc) false

def covers (d : Table) (fs : Table) : Bool :=
  fs.foldr (fun x acc => has d x && acc) true

theorem has_iff (d : Table) (f : OMA.S_mo_126941.Fact) : has d f = true ↔ f ∈ d := by
  unfold has
  induction d with
  | nil => simp
  | cons a d ih => simp only [List.foldr_cons, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]; rw [eq_comm (a := a)]

theorem covers_iff (d fs : Table) : covers d fs = true ↔ ∀ x ∈ fs, x ∈ d := by
  unfold covers
  induction fs with
  | nil => simp
  | cons a fs ih => simp [ih, has_iff]

/-- An unavailable rule index uses an idle rule with an unmet circular premise. -/
def fetch (l : Line) : Rule := (rules l.1).getD l.2 ([[]], [])

def extend (d : Table) (l : Line) : Table :=
  if covers d (fetch l).1 then (fetch l).2 :: d else d

def checkList (d : Table) (ls : List Line) : Table := ls.foldl extend d

theorem grows (d : Table) (ls : List Line) : d ⊆ checkList d ls := by
  induction ls generalizing d with
  | nil => exact List.Subset.refl _
  | cons l ls ih =>
    have h : d ⊆ extend d l := by unfold extend; split <;> simp
    exact fun _ hx => ih _ (h hx)

theorem larger {a b : Table} (h : a ⊆ b) (ls : List Line) :
    checkList a ls ⊆ checkList b ls := by
  induction ls generalizing a b with
  | nil => exact h
  | cons l ls ih =>
    apply ih
    unfold extend
    by_cases hc : covers a (fetch l).1 = true
    · have hd := (covers_iff b _).mpr fun x hx => h ((covers_iff a _).mp hc x hx)
      rw [if_pos hc, if_pos hd]
      exact List.cons_subset_cons _ h
    · rw [if_neg hc]
      split
      · exact fun _ hx => List.mem_cons_of_mem _ (h hx)
      · exact h

theorem sound {D : OMA.S_mo_126941.Fact → Prop}
    (closed : ∀ v r, r ∈ rules v → (∀ p ∈ r.1, D p) → D r.2)
    (ls : List Line) (d : Table) (hd : ∀ p ∈ d, D p) : ∀ p ∈ checkList d ls, D p := by
  induction ls generalizing d with
  | nil => exact hd
  | cons l ls ih =>
    apply ih
    unfold extend
    split
    next hc =>
      have hs : ∀ p ∈ (fetch l).1, D p := fun p hp => hd _ ((covers_iff d _).mp hc _ hp)
      have hres : D (fetch l).2 := by
        unfold fetch List.getD at *
        cases hq : (rules l.1)[l.2]? with
        | none => simp [hq] at hs ⊢; exact hs
        | some r =>
          simp only [hq, Option.getD_some] at hs ⊢
          exact closed _ _ (List.mem_of_getElem? hq) hs
      exact fun p hp => (List.mem_cons.mp hp).elim (fun he => he.symm ▸ hres) (hd p)
    next => exact hd

theorem together (ps : Table) (h : ∀ p ∈ ps, ∃ ls, p ∈ checkList [] ls) :
    ∃ ls, ps ⊆ checkList [] ls := by
  induction ps with
  | nil => exact ⟨[], List.nil_subset _⟩
  | cons p ps ih =>
    obtain ⟨l, hl⟩ := h p (by simp)
    obtain ⟨r, hr⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨l ++ r, ?_⟩
    rw [checkList, List.foldl_append]
    exact List.cons_subset.mpr ⟨grows _ r hl, fun _ hx => larger (List.nil_subset _) r (hr hx)⟩

theorem certified (f : OMA.S_mo_126941.Fact) : derives f ↔ ∃ ls, f ∈ checkList [] ls := by
  constructor
  · intro h
    apply h (fun p => ∃ ls, p ∈ checkList [] ls)
    intro v r hr hs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨ls, inc⟩ := together r.1 hs
    have hq : fetch (v, i) = r := by simp [fetch, List.getD, hi]
    refine ⟨ls ++ [(v,i)], ?_⟩
    have hc := (covers_iff (checkList [] ls) r.1).mpr fun _ hx => inc hx
    change r.2 ∈ (ls ++ [(v,i)]).foldl extend []
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, extend, hq]
    unfold checkList at hc
    rw [if_pos hc]
    exact List.mem_cons_self
  · rintro ⟨ls, hls⟩ D closed
    exact sound closed ls [] (by simp) f hls

end NormalSearch

namespace NormalSearch

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem pr_rules : Primrec rules := by
  unfold rules
  dsimp only [up, sub, occurs, safe, normal, neutral, reduct, answer, varC, lamC, appC]
  repeat' first
    | exact Primrec.id
    | exact Primrec.const _
    | apply Primrec.pair
    | apply Primrec.list_cons.comp
    | apply Primrec.nat_add.comp
    | apply Primrec.nat_mul.comp
    | apply Primrec₂.natPair.comp
    | apply (Primrec.list_getD 0).comp

end NormalSearch

namespace NormalSearch

theorem pr_has : Primrec₂ has := by
  change Primrec (fun p : Table × List ℕ => has p.1 p.2)
  have he : Primrec₂ (fun x y : List ℕ => x == y) := by
    change Primrec (fun p : List ℕ × List ℕ => p.1 == p.2)
    apply Primrec.of_eq ((Primrec.beq (α := List ℕ)).comp Primrec.fst Primrec.snd)
    intro p
    exact Bool.eq_iff_iff.mpr (by simp)
  exact Primrec.list_foldr (f := Prod.fst) (g := fun _ => false)
    (h := fun p t => (t.1 == p.2) || t.2) Primrec.fst (Primrec.const false)
    (Primrec.or.comp
      (he.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

theorem pr_covers : Primrec₂ covers := by
  change Primrec (fun p : Table × Table => covers p.1 p.2)
  exact Primrec.list_foldr (f := Prod.snd) (g := fun _ => true)
    (h := fun p t => has p.1 t.1 && t.2) Primrec.snd (Primrec.const true)
    (Primrec.and.comp
      (pr_has.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

theorem pr_fetch : Primrec fetch :=
  (Primrec.list_getD ([[]], [])).comp (pr_rules.comp Primrec.fst) Primrec.snd

theorem pr_extend : Primrec₂ extend := by
  change Primrec (fun p : Table × Line => extend p.1 p.2)
  have hf : Primrec (fun p : Table × Line => fetch p.2) := pr_fetch.comp Primrec.snd
  apply Primrec.of_eq (Primrec.cond (pr_covers.comp Primrec.fst (Primrec.fst.comp hf))
    (Primrec.list_cons.comp (Primrec.snd.comp hf) Primrec.fst) Primrec.fst)
  intro p
  simp only [Bool.cond_eq_ite, extend]

theorem pr_check : Primrec (checkList []) :=
  Primrec.list_foldl (f := id) (g := fun _ => ([] : Table)) (h := fun _ t => extend t.1 t.2)
    Primrec.id (Primrec.const [])
    (pr_extend.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

def unpack (m : ℕ) : List Line × ℕ := (Encodable.decode (α := List Line × ℕ) m).getD ([], 0)

def probe (n m : ℕ) : Option ℕ :=
  bif has (checkList [] (unpack m).1) (answer n (unpack m).2)
  then some (unpack m).2 else none

theorem pr_probe : Primrec₂ probe := by
  have hu : Primrec (fun p : ℕ × ℕ => unpack p.2) :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const ([], 0))).comp Primrec.snd
  have ha : Primrec (fun p : ℕ × ℕ => answer p.1 (unpack p.2).2) :=
    Primrec.list_cons.comp (Primrec.const 7) (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp hu) (Primrec.const [])))
  exact Primrec.cond (pr_has.comp (pr_check.comp (Primrec.fst.comp hu)) ha)
    (Primrec.option_some.comp (Primrec.snd.comp hu)) (Primrec.const none)

def seek (n : ℕ) := Nat.rfindOpt (probe n)

theorem part_seek : Partrec seek := Partrec.rfindOpt pr_probe.to_comp

theorem returned {n b : ℕ} (h : b ∈ seek n) : derives (answer n b) := by
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec h
  unfold probe at hm
  rw [Bool.cond_eq_ite] at hm
  split at hm
  next he =>
    have hb : (unpack m).2 = b := Option.some.inj hm
    rw [← hb]
    exact (certified _).mpr ⟨_, (has_iff _ _).mp he⟩
  next => cases hm

theorem domain (n : ℕ) : (seek n).Dom ↔ ∃ b, derives (answer n b) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
    exact ⟨b, returned hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨ls, hl⟩ := (certified _).mp hb
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode (ls, b), b, ?_⟩
    simp [probe, unpack, (has_iff _ _).mpr hl]

theorem program : ∃ c : Turing.ToPartrec.Code, ∀ n : ℕ,
    c.eval [n] = (fun b => [b]) <$> seek n := by
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr part_seek)
  exact ⟨c, fun n => hc ⟨[n], rfl⟩⟩

end NormalSearch

namespace NormalSearch
open Turing StateTransition Turing.PartrecToTM2

abbrev Instr := TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')
abbrev Label := Instr × Option Γ'

def port : Instr → K'
  | .push k _ _ | .peek k _ _ | .pop k _ _ => k
  | _ => .main

/-- The right hand side of an active pair of the control and the data agent.
A read without a pop includes a copy of the top agent in the replacement. -/
def ruleAux : Instr → Option Γ' → Option Γ' → Option Label × List Γ'
  | .push _ f q, v, a => (some (q, v), f v :: a.toList)
  | .peek _ f q, v, a => (some (q, f v a), a.toList)
  | .pop _ f q, v, a => (some (q, f v a), [])
  | .load f q, v, a => (some (q, f v), a.toList)
  | .branch f q r, v, a => (some ((bif f v then q else r), v), a.toList)
  | .goto f, v, a => (some (tr (f v), v), a.toList)
  | .halt, _, a => (none, a.toList)

def machine (c : ToPartrec.Code) : System Label where
  start := (tr (trNormal c Cont'.halt), none)
  port q := port q.1
  rule q := ruleAux q.1 q.2

def encodeCfg (x : TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) : Net Label :=
  (x.l.map (fun l => (tr l, x.var)), x.stk)

theorem restore (xs : List Γ') : xs.head?.toList ++ xs.tail = xs := by cases xs <;> rfl

theorem micro (c : ToPartrec.Code) (q : Instr) (v : Option Γ') (s : Chains) :
    Reaches₁ (interact (machine c)) (some (q, v), s) (encodeCfg (TM2.stepAux q v s)) := by
  induction q generalizing v s with
  | push k f q ih =>
    rw [TM2.stepAux]
    refine Relation.TransGen.head ?_ (ih _ _)
    simp only [Option.mem_def, interact, machine, port, ruleAux, List.cons_append, restore]
  | peek k f q ih =>
    rw [TM2.stepAux]
    refine Relation.TransGen.head ?_ (ih _ _)
    simp only [Option.mem_def, interact, machine, port, ruleAux, restore, Function.update_eq_self]
  | pop k f q ih =>
    rw [TM2.stepAux]
    refine Relation.TransGen.head ?_ (ih _ _)
    rfl
  | load f q ih =>
    rw [TM2.stepAux]
    refine Relation.TransGen.head ?_ (ih _ _)
    simp only [Option.mem_def, interact, machine, port, ruleAux, restore, Function.update_eq_self]
  | branch f q r iq ir =>
    rw [TM2.stepAux]
    cases h : f v
    · refine Relation.TransGen.head ?_ (ir v s)
      simp only [Option.mem_def, interact, machine, port, ruleAux, h, cond_false, restore,
        Function.update_eq_self]
    · refine Relation.TransGen.head ?_ (iq v s)
      simp only [Option.mem_def, interact, machine, port, ruleAux, h, cond_true, restore,
        Function.update_eq_self]
  | goto f =>
    apply Relation.TransGen.single
    simp only [Option.mem_def, interact, machine, port, ruleAux, TM2.stepAux, encodeCfg,
      Option.map_some, restore, Function.update_eq_self]
  | halt =>
    apply Relation.TransGen.single
    simp only [Option.mem_def, interact, machine, port, ruleAux, TM2.stepAux, encodeCfg,
      Option.map_none, restore, Function.update_eq_self]

theorem simulation (c : ToPartrec.Code) :
    Respects (TM2.step tr) (interact (machine c)) (fun x y => encodeCfg x = y) := by
  apply fun_respects.mpr
  rintro ⟨_ | l, v, s⟩
  · rfl
  · exact micro c (tr l) v s

end NormalSearch

namespace NormalSearch
open Turing StateTransition Turing.PartrecToTM2

/-- A subinstruction either advances to a smaller instruction or jumps to a
label from the finite support of the compiler. The register has five states. -/
theorem finite_machine (c : ToPartrec.Code) : finiteSystem (machine c) := by
  classical
  let s := codeSupp c Cont'.halt
  let u : Finset Instr := s.biUnion fun l => TM2.stmts₁ (tr l)
  have hs := tr_supports c Cont'.halt
  have root : ∀ l ∈ s, (tr l : Instr) ∈ u := by
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨l, hl, TM2.stmts₁_self⟩
  refine ⟨u ×ˢ Finset.univ, Finset.mem_product.mpr ⟨root _ hs.1, Finset.mem_univ _⟩, ?_⟩
  rintro ⟨q,v⟩ h a ⟨q',v'⟩ e
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  have hu : q ∈ u := (Finset.mem_product.mp h).1
  obtain ⟨l, hl, hq⟩ := Finset.mem_biUnion.mp hu
  have step : ∀ r ∈ TM2.stmts₁ q, r ∈ u := fun r hr =>
    Finset.mem_biUnion.mpr ⟨l, hl, TM2.stmts₁_trans hq hr⟩
  have sup := TM2.stmts₁_supportsStmt_mono hq (hs.2 l hl)
  change (ruleAux q v a).1 = some (q', v') at e
  cases q with
  | goto f =>
    have ee : (tr (f v) : Instr) = q' := congrArg Prod.fst (Option.some.inj e)
    rw [← ee]
    exact root _ (sup v)
  | halt => cases e
  | branch f r t =>
    simp only [ruleAux, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]
    apply step
    cases f v <;> simp [TM2.stmts₁, TM2.stmts₁_self]
  | push _ _ r | peek _ _ r | pop _ _ r | load _ r =>
    simp only [ruleAux, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]
    apply step
    simp [TM2.stmts₁, TM2.stmts₁_self]

theorem run (c : ToPartrec.Code) (hc : ∀ n : ℕ, c.eval [n] = (fun b => [b]) <$> seek n)
    (n : ℕ) : result (machine c) n = (fun b => (none, tape b)) <$> seek n := by
  change eval (interact (machine c)) (encodeCfg (init c [n])) = _
  refine Eq.trans (StateTransition.tr_eval' _ _ _ (simulation c) (init c [n])) ?_
  refine Eq.trans (congrArg (fun p => encodeCfg <$> p) (Turing.PartrecToTM2.tr_eval c [n])) ?_
  rw [hc]
  simp only [Part.map_eq_map, Part.map_map]
  rfl

end NormalSearch

open NormalSearch

theorem OMA.solution : type_of% @OMA.S_mo_126941.main := by
  obtain ⟨c, hc⟩ := program
  refine ⟨Label, machine c, finite_machine c, fun n => ?_⟩
  rw [run c hc n, Part.map_eq_map]
  refine ⟨domain n, ?_⟩
  intro z hz
  obtain ⟨b, hb, he⟩ := (Part.mem_map_iff _).mp hz
  exact ⟨b, returned hb, he.symm⟩

