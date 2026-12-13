import OMAStatements.S_mo_480283
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

open CategoryTheory CategoryTheory.Limits OMA.S_mo_480283
open scoped ZeroObject

namespace OMA.P_mo_480283

private noncomputable def shear (t : ℝ) : Plane ≃ₗ[ℝ] Plane where
  toFun v := (v.1 + t * v.2, v.2)
  invFun v := (v.1 - t * v.2, v.2)
  left_inv v := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv v := Prod.ext (sub_add_cancel _ _) rfl
  map_add' v w := by simp [mul_add]; abel
  map_smul' c v := by simp; ring

private theorem obstruction : Obstruction := by
  refine ⟨shear, ?_, ?_, ?_⟩
  · let T := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have he : (fun t => (shear t).toLinearMap.toContinuousLinearMap) =
        fun t : ℝ => ContinuousLinearMap.id ℝ Plane + t • T := by
      funext t
      apply ContinuousLinearMap.ext
      intro v
      change (v.1 + t * v.2, v.2) = (v.1 + t * v.2, v.2 + t * 0)
      simp
    rw [he]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · apply LinearEquiv.ext
    intro v
    change (v.1 + 0 * v.2, v.2) = v
    simp
  · intro W Z hW p q e he hr
    obtain ⟨r, hr⟩ := hr
    obtain ⟨w⟩ := hW
    obtain ⟨h₁,h₂⟩ := hr (0,1) w
    have h := congrArg (fun a : Plane × W => a.1.1) (he (h₁.trans h₂.symm))
    change (0 : ℝ) = 0 + 1 * 1 - 1 * (-1) at h
    norm_num at h

variable {C A : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryBiproducts C] [AddCommGroup A]

private noncomputable def negValue (w : Values C A) (P N : C) : A :=
  w P N 0 (P ⊞ N) (isoZeroBiprod (isZero_zero _))

/-- Isomorphism invariance erases the entire target identification
when the positive target summand is zero. -/
private theorem fold {w : Values C A} (hw : TripleLaws w) {P N Z T P' N' : C}
    (hZ : IsZero Z) (f : P ⊞ N ≅ Z ⊞ T) (a : P ≅ P') (b : N ≅ N') :
    w P N Z T f = negValue w P' N' := by
  let d : T ≅ P' ⊞ N' := isoZeroBiprod hZ ≪≫ f.symm ≪≫ biprod.mapIso a b
  unfold negValue
  apply hw.1 _ _ _ _ _ _ _ _ _ _ a b (hZ.iso (isZero_zero _)) d
  apply biprod.hom_ext
  · exact (isZero_zero _).eq_of_tgt _ _
  · have hs : (biprod.snd : Z ⊞ T ⟶ T) ≫ biprod.inr = 𝟙 _ :=
      (isoZeroBiprod hZ : T ≅ Z ⊞ T).inv_hom_id
    simp only [Category.assoc, biprod.mapIso_hom, biprod.map_snd, isoZeroBiprod_hom,
      biprod.inr_snd, Category.comp_id]
    dsimp [d]
    rw [isoZeroBiprod_hom, ← Category.assoc (biprod.snd : Z ⊞ T ⟶ T), hs, Category.id_comp,
      Iso.hom_inv_id_assoc, biprod.mapIso_hom]


private theorem universal (w : Values C A) (hw : TripleLaws w) :
    ∃! k : C → A, SplitAdditive k ∧
      ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
  let k (P : C) := negValue w P 0
  have zeroIso := isZero_zero C
  have negIso {P N P' N' : C} (a : P ≅ P') (b : N ≅ N') :
      negValue w P N = negValue w P' N' :=
    fold hw zeroIso (isoZeroBiprod zeroIso) a b
  have negZero (N : C) : negValue w 0 N = 0 := by
    have h := hw.2.2 0 N 0 N 0 N (Iso.refl _) (Iso.refl _)
    have h' := fold hw zeroIso (Iso.refl ((0 : C) ⊞ N)) (Iso.refl _) (Iso.refl _)
    have h'' := fold hw zeroIso (Iso.refl ((0 : C) ⊞ N) ≪≫ Iso.refl _) (Iso.refl _) (Iso.refl _)
    rw [h', h''] at h
    exact add_eq_left.mp h
  have negAdd (P N R S : C) :
      negValue w (P ⊞ R) (N ⊞ S) = negValue w P N + negValue w R S := by
    have hz := (biprod_isZero_iff (0 : C) (0 : C)).mpr ⟨zeroIso, zeroIso⟩
    have h := hw.2.1 P N 0 (P ⊞ N) R S 0 (R ⊞ S)
      (isoZeroBiprod zeroIso) (isoZeroBiprod zeroIso)
    rw [fold hw hz _ (Iso.refl _) (Iso.refl _)] at h
    exact h
  have pos (P N : C) : negValue w P N = k P := by
    calc
      _ = negValue w (P ⊞ 0) (0 ⊞ N) := negIso (isoBiprodZero zeroIso) (isoZeroBiprod zeroIso)
      _ = k P := by rw [negAdd, negZero, add_zero]
  refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun X Y a => negIso a (Iso.refl _)
  · intro X Y
    exact (pos _ _).symm.trans (negAdd X 0 Y 0)
  · intro P N Q M f
    have h := hw.2.2 P N Q M 0 (Q ⊞ M) f (isoZeroBiprod zeroIso)
    rw [fold hw zeroIso _ (Iso.refl Q) (Iso.refl M),
        fold hw zeroIso _ (Iso.refl P) (Iso.refl N), pos, pos] at h
    exact eq_sub_of_add_eq h
  · intro g hg
    have hg0 : g 0 = 0 := by
      have h : g 0 = g 0 + g 0 :=
        (hg.1.1 _ _ (isoZeroBiprod zeroIso)).trans (hg.1.2 _ _)
      exact add_eq_left.mp h.symm
    funext P
    have h := hg.2 P 0 0 (P ⊞ 0) (isoZeroBiprod zeroIso)
    rw [hg0, sub_zero] at h
    exact h.symm

end OMA.P_mo_480283

open OMA.P_mo_480283

theorem OMA.solution : type_of% @OMA.S_mo_480283.main := by
  refine ⟨obstruction, ?_⟩
  intro C A _ _ _ _ _ w
  refine ⟨universal w, ?_⟩
  rintro ⟨k, ⟨hk, hw⟩, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P N Q M P' N' Q' M' f f' a b c d _
    rw [hw, hw, hk.1 _ _ a, hk.1 _ _ c]
  · intro P N Q M R S T U f g
    rw [hw, hw, hw, hk.2, hk.2]
    abel
  · intro P N Q M R S f g
    rw [hw, hw, hw]
    abel
