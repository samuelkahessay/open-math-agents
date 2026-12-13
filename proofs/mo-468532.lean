import OMAStatements.S_mo_468532
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.Congr

open Set Matrix ComplexConjugate OMA.S_mo_468532

namespace OMA.P_mo_468532

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem pr (p : V →L[ℂ] ℂ) (w v : V) :
    project p w v = v - (p v / p w) • w := by
  simp [project,div_eq_mul_inv,mul_comm]

private theorem move {p q : V →L[ℂ] ℂ} {w : V} (hp : p w ≠ 0) (hq : q w ≠ 0)
    (v : V) (h : p v = 0) :
    q (project q w v) = 0 ∧ project p w (project q w v) = v := by
  have e : project p w w = 0 := by rw [pr,div_self hp,one_smul,sub_self]
  have f : project p w v = v := by rw [pr,h,zero_div,zero_smul,sub_zero]
  rw [pr q, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hq, sub_self,
    map_sub, map_smul, e, f, smul_zero, sub_zero]
  exact ⟨rfl,rfl⟩

end OMA.P_mo_468532

open OMA.P_mo_468532

theorem OMA.solution : type_of% @OMA.S_mo_468532.main := by
  refine ⟨?_,?_,fun n => ⟨?_,?_,?_⟩⟩
  · intro E _ _ π u s t x P U hx hs hu he hU hP
    have h : P.comp U = ContinuousLinearMap.id ℝ ℂ :=
      hs.eq ((hP.comp x hU hu).congr' he.symm hx) (hasFDerivWithinAt_id x s)
    exact ⟨h,fun y => ⟨U y, DFunLike.congr_fun h y⟩⟩
  · intro V _ _ X _ p a hp hs
    obtain ⟨w, hw⟩ := hs 1
    have ha : p a w ≠ 0 := hw.symm ▸ one_ne_zero
    let U := {x | p x w ≠ 0}
    refine ⟨U,w,isOpen_ne_fun (hp.clm_apply continuous_const) continuous_const,
      ha, ?_, (project (p a) w).continuous.comp continuous_snd, ?_⟩
    · simp only [pr]
      have h := hp.comp (continuous_fst (Y := V))
      exact continuous_snd.continuousOn.sub
        (((h.clm_apply continuous_snd).continuousOn.div
          (h.clm_apply continuous_const).continuousOn (fun z hz => hz.1)).smul
            continuous_const.continuousOn)
    · intro x hx
      have e : p x w ≠ 0 := hx
      refine ⟨fun z => ⟨(z / p x w) • w, ?_⟩, move ha e, move e ha⟩
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ e]
  · intro X _ A b hA hb ha hc
    have h : Continuous (fun x => relative (A x) (b x)) := hA.matrix_det.div hb hc
    have eh (x : X) : relative (A x) (b x) ≠ 0 := div_ne_zero (ha x) (hc x)
    refine ⟨h,h.div (Complex.continuous_conj.comp h) (fun x => ?_), fun x => ⟨eh x,?_⟩⟩
    · simpa using eh x
    · rw [doubled,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (eh x))]
  · intro A B b c
    have h : relative (A * B) (b*c) = relative A b * relative B c := by
      rw [relative,Matrix.det_mul,relative,relative,div_mul_div_comm]
    exact ⟨h,by rw [h,doubled,map_mul,doubled,doubled,div_mul_div_comm]⟩
  · intro B C hB
    have h (D : Matrix (Fin n) (Fin n) ℂ) :
        relative (fromBlocks B 0 C D) B.det = D.det := by
      rw [relative,det_fromBlocks_zero₁₂,mul_div_cancel_left₀ _ hB]
    refine ⟨h,fun R hR => ?_⟩
    rw [h,← RingHom.map_det]
    change doubled (R.det : ℂ) = 1
    rw [doubled,Complex.conj_ofReal,div_self (Complex.ofReal_ne_zero.mpr hR)]
