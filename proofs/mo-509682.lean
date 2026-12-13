import OMAStatements.S_mo_509682
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
Use the Jaccard distance on sets of unfolded lemma identifiers, as suggested
in the question. For the triangle inequality, put all three sets into one
ambient union. Submodularity gives an upper bound for the middle overlap.
A common prefix can only shrink the symmetric difference and grow the union.
-/

namespace ProofStrategy

open Quiver OMA.S_mo_509682

variable {L : Type*} [DecidableEq L]

def delta (A B : Finset L) : ℕ := ((A ∪ B) \ (A ∩ B)).card

noncomputable def jaccard (A B : Finset L) : ℝ :=
  (delta A B : ℝ) / ((A ∪ B).card : ℝ)

lemma splitCard (A B : Finset L) :
    delta A B + (A ∩ B).card = (A ∪ B).card :=
  Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left.trans Finset.subset_union_left)

lemma delta_le (A B : Finset L) : delta A B ≤ (A ∪ B).card := by
  have := splitCard A B
  omega

lemma zero_iff (A B : Finset L) : jaccard A B = 0 ↔ A = B := by
  constructor
  · intro h
    have hz : delta A B = 0 := by
      rcases div_eq_zero_iff.mp h with h₀ | h₀
      · exact_mod_cast h₀
      · have hu : (A ∪ B).card = 0 := by exact_mod_cast h₀
        have := delta_le A B
        omega
    have he : A ∩ B = A ∪ B := by
      apply Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left.trans Finset.subset_union_left)
      have := splitCard A B
      omega
    apply Finset.Subset.antisymm
    · calc
        A ⊆ A ∪ B := Finset.subset_union_left
        _ = A ∩ B := he.symm
        _ ⊆ B := Finset.inter_subset_right
    · calc
        B ⊆ A ∪ B := Finset.subset_union_right
        _ = A ∩ B := he.symm
        _ ⊆ A := Finset.inter_subset_left
  · rintro rfl
    simp [jaccard, delta]

lemma triangle_count (A B C : Finset L) :
    (A ∪ B ∪ C).card ≤ delta A B + delta B C + (A ∩ C).card := by
  have h₁ : A ∪ B ∪ C ⊆ (A ∪ B) ∪ (B ∪ C) := by
    intro x hx
    simp only [Finset.mem_union] at *
    tauto
  have h₂ : B ⊆ (A ∪ B) ∩ (B ∪ C) := by
    intro x hx
    simp [hx]
  have h₃ : (A ∩ B) ∪ (B ∩ C) ⊆ B := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at *
    tauto
  have h₄ : (A ∩ B) ∩ (B ∩ C) ⊆ A ∩ C := by
    intro x hx
    simp only [Finset.mem_inter] at *
    tauto
  have a := Finset.card_le_card h₁
  have b := Finset.card_le_card h₂
  have c := Finset.card_le_card h₃
  have d := Finset.card_le_card h₄
  have e := Finset.card_union_add_card_inter (A ∪ B) (B ∪ C)
  have f := Finset.card_union_add_card_inter (A ∩ B) (B ∩ C)
  have g := splitCard A B
  have h := splitCard B C
  omega

lemma common_denominator (A B : Finset L) (n : ℕ) (h : (A ∪ B).card ≤ n) :
    (delta A B : ℝ) / (n : ℝ) ≤ jaccard A B := by
  by_cases h₀ : (A ∪ B).card = 0
  · have hz : delta A B = 0 := by have := delta_le A B; omega
    simp [jaccard, hz]
  · have hp : 0 < (A ∪ B).card := Nat.pos_of_ne_zero h₀
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp) (by exact_mod_cast h)

lemma bound_triangle (A B C : Finset L) :
    jaccard A C ≤ jaccard A B + jaccard B C := by
  let n := (A ∪ B ∪ C).card
  have hab : (A ∪ B).card ≤ n := Finset.card_le_card Finset.subset_union_left
  have hbc : (B ∪ C).card ≤ n := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union] at *
    tauto
  have hac : (A ∪ C).card ≤ n := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union] at *
    tauto
  refine le_trans ?_ (add_le_add (common_denominator A B n hab) (common_denominator B C n hbc))
  rw [← add_div]
  by_cases hz : (A ∪ C).card = 0
  · simp only [jaccard, hz, Nat.cast_zero, div_zero]
    positivity
  have hp : 0 < ((A ∪ C).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hn : 0 < (n : ℝ) := hp.trans_le (by exact_mod_cast hac)
  have hi : ((A ∩ C).card : ℝ) / (n : ℝ) ≤ ((A ∩ C).card : ℝ) / ((A ∪ C).card : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hac)
  have hsum : jaccard A C + ((A ∩ C).card : ℝ) / ((A ∪ C).card : ℝ) = 1 := by
    unfold jaccard
    rw [← add_div, ← Nat.cast_add, splitCard, div_self hp.ne']
  have hsum' : 1 ≤ ((delta A B : ℝ) + delta B C) / (n : ℝ) + ((A ∩ C).card : ℝ) / (n : ℝ) := by
    rw [← add_div, le_div_iff₀ hn, one_mul]
    exact_mod_cast triangle_count A B C
  linarith only [hi, hsum, hsum']

lemma contract (R A B : Finset L) :
    jaccard (R ∪ A) (R ∪ B) ≤ jaccard A B := by
  have hu : (A ∪ B).card ≤ ((R ∪ A) ∪ (R ∪ B)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_union] at *
    tauto
  have hd : delta (R ∪ A) (R ∪ B) ≤ delta A B := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at *
    tauto
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity))
    (common_denominator A B _ hu)

lemma sharing (A B S T : Finset L) (h : (A ∩ B).Nonempty)
    (hd : Disjoint S T) (hn : (S ∪ T).Nonempty) : jaccard A B < jaccard S T := by
  have ha : 0 < (A ∩ B).card := Finset.card_pos.mpr h
  have hb : delta A B < (A ∪ B).card := by have := splitCard A B; omega
  have ht : 0 < ((S ∪ T).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have he : jaccard S T = 1 := by
    simp [jaccard, delta, Finset.disjoint_iff_inter_eq_empty.mp hd, ht.ne']
  rw [he]
  exact (div_lt_one (by exact_mod_cast (Nat.zero_le _).trans_lt hb)).mpr (by exact_mod_cast hb)

noncomputable abbrev dependencySpace (L : Type*) [DecidableEq L] : PseudoMetricSpace (Finset L) where
  dist := jaccard
  dist_self A := (zero_iff A A).mpr rfl
  dist_comm A B := by
    simp only [jaccard, delta, Finset.union_comm B A, Finset.inter_comm B A]
  dist_triangle := bound_triangle

variable {V : Type*} [Quiver V]

lemma keys_comp (label : ∀ {a b : V}, (a ⟶ b) → Finset L)
    {a b c : V} (r : Quiver.Path a b) (p : Quiver.Path b c) :
    keys label (r.comp p) = keys label r ∪ keys label p := by
  induction p with
  | nil => simp [keys]
  | cons p e ih => simp [keys, ih, Finset.union_assoc]

end ProofStrategy

open ProofStrategy OMA.S_mo_509682

theorem OMA.solution : type_of% @OMA.S_mo_509682.main := by
  intro V inst L dec label E hE
  let supp (a b : V) : Quotient (E a b) → Finset L :=
    Quotient.lift (keys label) (hE a b)
  refine ⟨fun a b => PseudoMetricSpace.induced (supp a b) (dependencySpace L), ?_, ?_, ?_⟩
  · intro a b p q
    exact zero_iff (keys label p) (keys label q)
  · intro a b p q s t hpq hst hn
    exact sharing (keys label p) (keys label q) (keys label s) (keys label t) hpq hst hn
  · intro a b c r p q
    change jaccard (keys label (r.comp p)) (keys label (r.comp q)) ≤
      jaccard (keys label p) (keys label q)
    rw [keys_comp, keys_comp]
    exact contract _ _ _
