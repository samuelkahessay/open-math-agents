import OMAStatements.S_mo_509980

/-!
Straightening in a context proves spanning. The prescribed Schur
decomposition then gives a test for independence by counting, without
assuming the existence of a defining quadratic presentation in advance.

For the obstruction, multiply each homogeneous tensor map by coeff.
Scalars commute with all degree-preserving maps. The unit and associativity
equations for these scalars give coherence of the lax modification. This
leaves the additive functor and every decomposition unchanged, and can
leave arbitrarily many initial degrees unchanged as well. The new
multiplication on the given graded pieces is checked explicitly below.
-/

open OMA.S_mo_509980 Set Submodule

namespace OMA.P_mo_509980

variable {R : Type} [AddCommGroup R] [Module ℂ R] {d t : ℕ}
  {P : Product R} {A : ℕ → Submodule ℂ R} {g : Fin d → R} {o : OrderData d}
  {s φ : Sizes}

lemma word_mem (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (u : List (Fin d)) :
    word P g u ∈ A u.length := by
  induction u with
  | nil => exact hP.1
  | cons x u ih =>
    simpa only [word,List.length_cons,Nat.add_comm 1] using hP.2.1 1 u.length (g x) (hg x) _ ih

lemma append_word (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (u v : List (Fin d)) :
    word P g (u ++ v) = P.mul u.length v.length (word P g u) (word P g v) := by
  induction u with
  | nil => exact (hP.2.2.1 v.length _ (word_mem hP hg v)).1.symm
  | cons x u ih =>
    rw [List.cons_append,word,word,ih,List.length_append,List.length_cons,Nat.add_comm u.length 1]
    exact (hP.2.2.2 _ _ _ _ (hg x) _ (word_mem hP hg u) _ (word_mem hP hg v)).symm

lemma in_context (hP : Graded P A) (hg : ∀ x, g x ∈ A 1)
    (a b v : List (Fin d)) (hv : v.length = 2) :
    P.mul (a.length + 2) b.length
        (P.mul a.length 2 (word P g a) (word P g v)) (word P g b) =
      word P g (a ++ v ++ b) := by
  rw [append_word hP hg,append_word hP hg,List.length_append,hv]

lemma lower (P : Product R) (g : Fin d → R) (o : OrderData d) (n : ℕ) :
    span ℂ (range (evalNormal P g o n)) ≤ span ℂ (word P g '' {w | w.length = n}) := by
  apply span_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨w.val,w.property.1,rfl⟩

/-- Straighten the first chosen forbidden pair in its context. Rank drops
even after reinserting both the prefix and the suffix. -/
lemma straight (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (hq : Quadratic P g o)
    (n : ℕ) (w : List (Fin d)) (hw : w.length = n) :
    word P g w ∈ span ℂ (range (evalNormal P g o n)) := by
  let B := span ℂ (range (evalNormal P g o n))
  induction hr : o.rank w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hn : Normal o w
    · exact subset_span (show word P g w ∈ range (evalNormal P g o n) from ⟨⟨w,hw,hn⟩,rfl⟩)
    unfold OMA.S_mo_509980.Normal at hn
    push Not at hn
    obtain ⟨a,b,x,y,rfl,hxy⟩ := hn
    rw [← in_context hP hg a b [x,y] rfl]
    have hs := hq x y hxy
    generalize word P g [x,y] = t at hs ⊢
    induction hs using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,⟨hv,_,hsmall⟩,rfl⟩ := hz
      rw [in_context hP hg a b v hv]
      have hlt := o.compat a b v [x,y] hv hsmall
      rw [hr] at hlt
      apply ih _ hlt _ _ rfl
      simpa only [List.length_append,List.length_cons,List.length_nil,hv] using hw
    | zero => simp
    | add z z' _ _ hz hz' =>
      simp only [map_add, LinearMap.add_apply]
      exact B.add_mem hz hz'
    | smul c z _ hz =>
      simp only [map_smul, LinearMap.smul_apply]
      exact B.smul_mem c hz

lemma cut_graded (hP : Graded P A) (t : ℕ) : Graded (cut P t) A := by
  refine ⟨hP.1,?_,?_,?_⟩
  · intro i j x hx y hy
    simp only [cut]
    split
    · exact hP.2.1 i j x hx y hy
    · simp
  · intro i x hx
    simpa [cut] using hP.2.2.1 i x hx
  · intro i j k x hx y hy z hz
    have hh := hP.2.2.2 i j k x hx y hy z hz
    simp only [cut]
    split_ifs <;> first | omega | exact hh | simp

lemma cut_same (P : Product R) (t : ℕ) (i j : ℕ) (h : i+j ≤ t) :
    (cut P t).mul i j = P.mul i j := by simp [cut,h]

lemma cut_word (P : Product R) (g : Fin d → R) (w : List (Fin d)) (h : w.length ≤ t) :
    word (cut P t) g w = word P g w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at h
    rw [word,word,cut_same P t 1 w.length (by omega),ih (by omega)]

lemma cut_quad (P : Product R) (g : Fin d → R) (o : OrderData d) (ht : 2 ≤ t) :
    Quadratic (cut P t) g o ↔ Quadratic P g o := by
  unfold Quadratic
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have h : Set.EqOn (word (cut P t) g) (word P g)
      {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x,y]} :=
    fun v hv => cut_word P g v (le_trans (le_of_eq hv.1) ht)
  rw [h.image_eq,cut_word P g [x,y] ht]

lemma cut_zero (P : Product R) (g : Fin d → R) (ht : 2 ≤ t)
    (w : List (Fin d)) (hw : w.length = t+1) : word (cut P t) g w = 0 := by
  cases w with
  | nil => simp at hw
  | cons x w =>
    have he : w.length = t := Nat.succ.inj hw
    rw [word]
    simp [cut,he,show t ≠ 0 by omega, show ¬1+t ≤ t by omega]

lemma cut_no_gen (P : Product R) (g : Fin d → R) (ht : 2 ≤ t) (hA : A (t+1) ≠ ⊥) :
    ¬ Generated (cut P t) A g := by
  intro h
  apply hA
  rw [← h (t+1)]
  apply bot_unique
  apply span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact cut_zero P g ht w hw

lemma dim_A (hD : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) (n : ℕ) :
    Module.finrank ℂ (A n) = hilbert s φ n := by
  obtain ⟨e⟩ := hD n
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]
  simp [BasisIx,hilbert,Fintype.card_sigma]

lemma normal_span (hq : Quadratic P g o) (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (n : ℕ) :
    span ℂ (range (evalNormal P g o n)) = span ℂ (word P g '' {w | w.length = n}) := by
  refine le_antisymm (lower P g o n) (span_le.mpr ?_)
  rintro _ ⟨w,hw,rfl⟩
  exact straight hP hg hq n w hw

lemma count_test (hD : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) (n : ℕ)
    (he : span ℂ (range (evalNormal P g o n)) = A n) :
    LinearIndependent ℂ (evalNormal P g o n) ↔
      Nat.card (NormalWords o n) = hilbert s φ n := by
  classical
  have hf : Finite (NormalWords o n) :=
    ((List.finite_length_eq (Fin d) n).subset
      (show {w : List (Fin d) | w.length = n ∧ Normal o w} ⊆ {w | w.length = n}
        from fun _ h => h.1)).to_subtype
  let _ := Fintype.ofFinite (NormalWords o n)
  rw [linearIndependent_iff_card_eq_finrank_span,Nat.card_eq_fintype_card]
  change (Fintype.card _ = Module.finrank ℂ ↥(span ℂ (range (evalNormal P g o n)))) ↔ _
  rw [he,dim_A hD]

lemma criterion (hD : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ)))
    (hP : Graded P A) (hg : ∀ x, g x ∈ A 1) (o : OrderData d) :
    PBW P A g o ↔ Quadratic P g o ∧ Generated P A g ∧
      ∀ n, Nat.card (NormalWords o n) = hilbert s φ n := by
  constructor
  · rintro ⟨hq,h⟩
    refine ⟨hq,fun n => ?_, fun n => (count_test hD n (h n).2).mp (h n).1⟩
    rw [← normal_span hq hP hg n]
    exact (h n).2
  · rintro ⟨hq,gen,h⟩
    refine ⟨hq,fun n => ?_⟩
    have he := (normal_span hq hP hg n).trans (gen n)
    exact ⟨(count_test hD n he).mpr (h n),he⟩

end OMA.P_mo_509980

open OMA.P_mo_509980

theorem OMA.solution : type_of% @OMA.S_mo_509980.main := by
  intro s φ R _ _ A hD P hP
  refine ⟨fun _ _ hg o => criterion hD hP hg o,?_⟩
  intro t ht hpos
  have hA : A (t+1) ≠ ⊥ := by
    intro h
    rw [← dim_A hD,h] at hpos
    simp at hpos
  refine ⟨?_,?_,?_,cut_graded hP t,rfl,cut_same P t,fun _ g o => cut_quad P g o ht,?_⟩
  · intro i
    simp [coeff]
  · intro i j k
    unfold coeff
    split_ifs <;> first | omega | simp
  · intro i j
    simp only [cut,coeff]
    split <;> simp
  intro d g
  refine ⟨cut_no_gen P g ht hA,?_⟩
  intro o h
  have he := (h.2 (t+1)).2
  apply hA
  rw [← he]
  apply bot_unique
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact cut_zero P g ht w.val w.property.1
