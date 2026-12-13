import OMAStatements.S_mo_426353

/-!
A symmetric group with too many star transpositions forces every test
to identify all of them. Taking the intersection of the kernels produces
a proper quotient on which precomposition is a bijection for all tests.

For the positive result, the truncation of the unit remains invertible
even after product with an arbitrary parameter. The coskeleton adjunction
then gives unique extension of the parametrized maps. Cancellation of
that same unit after changing parameter fixes prescribed endpoints.
-/

open CategoryTheory MonoidalCategory
namespace OMA.P_mo_426353

universe u

open Equiv in
lemma move_swap {A : Type u} [DecidableEq A] (e : Perm A) (x y : A) :
    e * swap x y = swap (e x) (e y) * e := by
  ext z
  simp only [Perm.mul_apply, swap_apply_def, e.injective.eq_iff, apply_ite e]

open Equiv in
lemma identify {A B : Type u} [DecidableEq (Set A)] [Group B] (j : B → A)
    (hj : Function.Injective j) (f : Perm (Option (Set A)) →* B)
    (a b : Set A) :
    f (swap none (some a)) = f (swap none (some b)) := by
  classical
  obtain ⟨x,y,hxy,ne⟩ := Function.not_injective_iff.mp
    (Function.cantor_injective (fun z => j (f (swap none (some z)))))
  have same : f (swap none (some x)) = f (swap none (some y)) := hj hxy
  have aux (z : Set A) : f (swap none (some z)) = f (swap none (some y)) := by
    by_cases e : z = y
    · rw [e]
    let σ := swap (some x) (some z)
    have fixed : σ (some y) = some y :=
      swap_apply_of_ne_of_ne (by simpa using ne.symm) (by simpa using Ne.symm e)
    have zero : σ none = none := swap_apply_of_ne_of_ne (by simp) (by simp)
    have move : σ (some x) = some z := swap_apply_left _ _
    have h : f (σ * swap none (some x)) = f (σ * swap none (some y)) := by
      rw [map_mul, map_mul, same]
    rw [move_swap, move_swap σ none (some y), zero, fixed, move, map_mul, map_mul] at h
    exact mul_right_cancel h
  exact (aux a).trans (aux b).symm

lemma invisible (ι : Type u) (S : ι → GrpCat.{u}) :
    ∃ (A B : GrpCat.{u}) (q : A ⟶ B), ¬ IsIso q ∧
      ∀ i, Function.Bijective (fun f : B ⟶ S i => q ≫ f) := by
  classical
  let T := Option (Σ i, S i)
  let P := Equiv.Perm (Option (Set T))
  let N : Subgroup P := ⨅ (i : ι) (f : P →* S i), f.ker
  have : N.Normal := Subgroup.normal_iInf_normal (fun _ =>
    Subgroup.normal_iInf_normal (fun _ => inferInstance))
  let q := QuotientGroup.mk' N
  refine ⟨GrpCat.of P, GrpCat.of (P ⧸ N), GrpCat.ofHom q, ?_, ?_⟩
  · intro h
    have inj : Function.Injective q :=
      (ConcreteCategory.bijective_of_isIso (GrpCat.ofHom q)).1
    let a : P := Equiv.swap none (some (∅ : Set T))
    let b : P := Equiv.swap none (some (Set.univ : Set T))
    have hn : a * b⁻¹ ∈ N := by
      refine Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mpr fun f => ?_
      have hi : Function.Injective (fun v : S i => (some ⟨i,v⟩ : T)) := by
        intro x y he
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2
      have he : f a = f b := identify _ hi f ∅ Set.univ
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    have hab : a * b⁻¹ = 1 := inj (by
      rw [map_one]
      exact (QuotientGroup.eq_one_iff _).mpr hn)
    have he : a none = b none := congrArg (fun p : P => p none) (mul_inv_eq_one.mp hab)
    have hset : (∅ : Set T) = Set.univ := by
      exact Option.some.inj ((Equiv.swap_apply_left _ _).symm.trans
        (he.trans (Equiv.swap_apply_left _ _)))
    exact Set.empty_ne_univ hset
  · intro i
    constructor
    · intro f g he
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro y
      change P ⧸ N at y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom he) x
    · intro f
      have hf : N ≤ f.hom.ker := (iInf_le _ i).trans (iInf_le _ f.hom)
      refine ⟨GrpCat.ofHom (QuotientGroup.lift N f.hom hf), ?_⟩
      rfl

lemma unit_trunc (n : ℕ) (X : SSet.{u}) :
    IsIso ((SSet.truncation n).map ((SSet.coskAdj n).unit.app X)) := by
  infer_instance

lemma cosk_target (n : ℕ) (X : SSet.{u}) :
    SimplicialObject.IsCoskeletal ((SSet.cosk n).obj X) n := by
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  change IsIso ((SSet.coskAdj n).unit.app
    ((SSet.Truncated.cosk n).obj ((SSet.truncation n).obj X)))
  infer_instance

lemma parameter_iso (n : ℕ) (X K : SSet.{u}) :
    IsIso ((SSet.truncation n).map (((SSet.coskAdj n).unit.app X) ▷ K)) := by
  have hu := unit_trunc n X
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro j
  have hj := (NatTrans.isIso_iff_isIso_app _).mp hu j
  apply (isIso_iff_bijective _).mpr
  exact ((isIso_iff_bijective _).mp hj).prodMap
    (Function.bijective_id (α := K.obj ((SimplexCategory.Truncated.inclusion n).op.obj j)))

lemma extend {n : ℕ} {U V Y : SSet.{u}} [SimplicialObject.IsCoskeletal Y n]
    (p : U ⟶ V) (hp : IsIso ((SSet.truncation n).map p)) :
    Function.Bijective (fun g : V ⟶ Y => p ≫ g) := by
  let E := SimplicialObject.isoCoskOfIsCoskeletal Y n
  let test (W : SSet.{u}) : (W ⟶ Y) ≃
      ((SSet.truncation n).obj W ⟶ (SSet.truncation n).obj Y) :=
    (Iso.homCongr (Iso.refl W) E).trans ((SSet.coskAdj n).homEquiv W _).symm
  have natural (g : V ⟶ Y) :
      test U (p ≫ g) = (SSet.truncation n).map p ≫ test V g := by
    simp only [test, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
      Category.id_comp, Category.assoc]
    exact (SSet.coskAdj n).homEquiv_naturality_left_symm p (g ≫ E.hom)
  constructor
  · intro g h eq
    apply (test V).injective
    apply (cancel_epi ((SSet.truncation n).map p)).mp
    rw [← natural, ← natural]
    exact congrArg (test U) eq
  · intro g
    refine ⟨(test V).symm (inv ((SSet.truncation n).map p) ≫ test U g), ?_⟩
    apply (test U).injective
    rw [natural, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]

end OMA.P_mo_426353

open OMA.P_mo_426353

theorem OMA.solution : type_of% @OMA.S_mo_426353.main := by
  refine ⟨invisible, ?_⟩
  intro n X P p
  refine ⟨cosk_target (n+1) X, ?_⟩
  intro Y hY
  have fam (K : SSet) : Function.Bijective (fun g : P ⊗ K ⟶ Y => (p ▷ K) ≫ g) :=
    extend _ (parameter_iso (n+1) X K)
  refine ⟨extend _ (unit_trunc (n+1) X), fam, ?_⟩
  intro A K L a j f b e hb he
  obtain ⟨F, hF⟩ := (fam K).2 f
  change (p ▷ K) ≫ F = f at hF
  refine ⟨F, ⟨hF, ?_, ?_⟩, fun G hg => (fam K).1 (hg.1.trans hF.symm)⟩
  · rw [comp_whiskerRight, Category.assoc, hF, hb]
  · apply (fam L).1
    change (p ▷ L) ≫ (P ◁ j) ≫ F = (p ▷ L) ≫ e
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, hF, he]

