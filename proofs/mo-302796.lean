import OMAStatements.S_mo_302796
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Isomorphisms

open Module Filter Topology OMA.S_mo_302796

namespace OMA.P_mo_302796

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dforms (j v w : Jet E) :
    exterior contact j v w = w.2.1 v.1 - v.2.1 w.1 ∧
      exterior liouville j v w = -exterior contact j v w := by
  let ev (u : Jet E) : Jet E →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ u.1).comp
      ((ContinuousLinearMap.fst ℝ (Cov E) ℝ).comp (ContinuousLinearMap.snd ℝ E (Cov E × ℝ)))
  have h (u : Jet E) : HasFDerivAt (fun y => liouville y u) (ev u) j :=
    (ev u).hasFDerivAt
  have hc (u : Jet E) : HasFDerivAt (fun y => contact y u) (0 - ev u) j :=
    (hasFDerivAt_const (𝕜 := ℝ) u.2.2 j).sub (h u)
  unfold exterior
  rw [(hc w).fderiv, (hc v).fderiv, (h w).fderiv, (h v).fderiv]
  simp [ev, sub_eq_add_neg, add_comm]

end OMA.P_mo_302796

open OMA.P_mo_302796

theorem OMA.solution : type_of% @OMA.S_mo_302796.main := by
  intro E _ _ _
  let split : Cov (E × ℝ) ≃ₗ[ℝ] Cov E × ℝ :=
    { toFun := fun p => (restrictCov p, p (0, 1))
      invFun := fun j => extendCov j.1 j.2
      left_inv := by
        intro p
        apply ContinuousLinearMap.ext
        rintro ⟨x,r⟩
        calc
          _ = p (x,0) + r • p (0,1) := by simp [extendCov, restrictCov, mul_comm]
          _ = p (x,r) := by rw [← map_smul, ← map_add]; simp
      right_inv := by
        rintro ⟨p,r⟩
        apply Prod.ext
        · apply ContinuousLinearMap.ext
          intro x
          simp [restrictCov, extendCov]
        · simp [extendCov]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨⟨split,fun _ => rfl,fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x,t⟩,p⟩
    constructor
    · intro ht
      change t = 0 at ht
      subst t
      refine ⟨(x,split p), Prod.ext rfl (split.symm_apply_apply p), ?_⟩
      rintro ⟨y,q⟩ h
      exact Prod.ext (congrArg (fun z : Cot E => z.1.1) h)
        (split.symm.injective ((congrArg Prod.snd h).trans (split.symm_apply_apply p).symm))
    · rintro ⟨j,h,_⟩
      exact congrArg (fun z : Cot E => z.1.2) h.symm
  · intro L
    let n : Cot E := ((0,1),0)
    constructor
    · intro h
      refine ⟨L n, fun v => ?_, fun c hc => ?_⟩
      · have e := h (v - v.1.2 • n) (by simp [n])
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at e
        exact e
      · simpa [n] using (hc n).symm
    · rintro ⟨c,hc,_⟩ v hv
      rw [hc, hv, mul_zero]
  · intro g hg k
    constructor
    · intro h
      exact hg k (by simpa using h ((0,0),k) rfl)
    · rintro rfl v hv
      simp [hv]
  · intro F x hf hpos hx hs
    have hmin : IsLocalMin (fun y => (F y).1.2) x := by
      change ∀ᶠ y in 𝓝 x, (F x).1.2 ≤ (F y).1.2
      rwa [hx]
    obtain ⟨v,hv⟩ := hs ((0,1),0)
    have h := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hf.hasFDerivAt.fst.snd) v
    change (fderiv ℝ F x v).1.2 = 0 at h
    rw [hv] at h
    exact one_ne_zero h
  · intro j
    refine ⟨fun v => ?_, dforms j, fun v => ?_, ?_, ?_⟩
    · simp [includeJet, extendCov, liouville]
    · simp only [(dforms j v _).1]
      constructor
      · intro h
        refine ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_, ?_⟩
        · simpa using h (0,f,0)
        · apply ContinuousLinearMap.ext
          intro x
          simpa using h (x,0,0)
      · rintro ⟨h,k⟩ w
        simp [h,k]
    · simp [contact,liouville]
    · simp [liouville]
  · intro W _ _ Ω _ i hi hl
    let L := i.dualMap.comp Ω.toLinearMap
    have hs : Function.Surjective L :=
      (LinearMap.dualMap_surjective_of_injective hi).comp Ω.surjective
    have he : LinearMap.range i = LinearMap.ker L := by
      ext w
      rw [← hl, LinearMap.mem_ker]
      exact ⟨fun h => LinearMap.ext h, fun h v => DFunLike.congr_fun h v⟩
    refine ⟨((Submodule.quotEquivOfEq _ _ he).trans (L.quotKerEquivOfSurjective hs)).trans
      LinearMap.toContinuousLinearMap, fun w v => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
