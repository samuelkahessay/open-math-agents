import OMAStatements.S_mo_500856

/-!
Specializing the numerical instance by the parameter theorem turns it into
an oracle program. In the reverse direction a single universal numerical
problem suffices, and gives even a primitive recursive translator of codes.
-/

namespace NumericalProblems

open Denumerable Encodable OMA.S_mo_500856

lemma uniform_program : Partrec₂ program :=
  Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp Computable.fst) Computable.snd

lemma specialize {F : ℕ → ℕ →. ℕ} (h : Partrec₂ F) :
    ∃ t : ℕ → ℕ, Primrec t ∧ ∀ n, program (t n) = F n := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h
  refine ⟨fun n => encode (c.curry n),
    Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id), ?_⟩
  intro n
  funext h
  simp [program, Nat.Partrec.Code.eval_curry, hc, Part.map_id']

lemma translate {A B : Set Oracle} (h : Simulation A B) (P : ℕ → Set ℕ)
    (hP : BelowConstant P A) : BelowConstant P B := by
  obtain ⟨ρ, hρ, hs⟩ := h
  obtain ⟨F, hF, hf⟩ := hP
  obtain ⟨t, ht, eq⟩ := specialize hF
  let G (n h : ℕ) := (ρ (t n)).bind fun d => program d h
  have hG : Partrec₂ G :=
    (hρ.comp (ht.to_comp.comp Computable.fst)).bind
      (uniform_program.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  refine ⟨G, hG, ?_⟩
  intro n hn
  obtain ⟨htot, hres⟩ := hf n hn
  rw [← eq n] at htot hres
  obtain ⟨d, hd, hterm, hsub⟩ := hs (t n) htot
  have g : G n = program d := by
    funext h
    exact Part.bind_of_mem hd (fun d => program d h)
  rw [g]
  exact ⟨hterm, hsub.trans hres⟩

/-- The legitimate inputs are precisely the programs that terminate on
all of A, provided that A is inhabited. -/
def universal (A : Set Oracle) (e : ℕ) : Set ℕ :=
  {y | Terminates A (program e) ∧ y ∈ Results A (program e)}

lemma below (A : Set Oracle) : BelowConstant (universal A) A := by
  refine ⟨program, uniform_program, ?_⟩
  rintro e ⟨_, he, _⟩
  exact ⟨he, fun _ hy => ⟨he, hy⟩⟩

lemma compile {A B : Set Oracle} (ha : A.Nonempty) (hb : BelowConstant (universal A) B) :
    ∃ t : ℕ → ℕ, Primrec t ∧ ∀ e, Terminates A (program e) →
      Terminates B (program (t e)) ∧ Results B (program (t e)) ⊆ Results A (program e) := by
  obtain ⟨F, hF, h⟩ := hb
  obtain ⟨t, ht, eq⟩ := specialize hF
  refine ⟨t, ht, ?_⟩
  intro e he
  obtain ⟨f, hf⟩ := ha
  obtain ⟨y, hy⟩ := he f hf
  have hn : (universal A e).Nonempty := ⟨y, he, f, hf, hy⟩
  obtain ⟨hterm, hsub⟩ := h e hn
  rw [eq]
  exact ⟨hterm, fun _ hz => (hsub hz).2⟩

end NumericalProblems

theorem OMA.solution : type_of% @OMA.S_mo_500856.main := by
  intro A B ha _
  refine ⟨NumericalProblems.translate, ?_⟩
  intro h
  obtain ⟨t, ht, hsim⟩ :=
    NumericalProblems.compile ha (h _ (NumericalProblems.below A))
  refine ⟨(t : ℕ →. ℕ), ht.to_comp.partrec, ?_⟩
  exact fun e he => ⟨t e, Part.mem_some_iff.mpr rfl, hsim e he⟩
