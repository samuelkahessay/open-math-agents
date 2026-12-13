import OMAStatements.S_mo_269404
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open OMA.S_mo_269404 Set Filter Topology MeasureTheory
namespace OMA.P_mo_269404
variable {R : ℝ}

private def q (z : ℂ) (y : Box R) : ℂ := z^2 + 2*z*y.val.1 + y.val.2
private def good (R : ℝ) : Set ℂ := {z | ∀ y : Box R, q z y ∈ Complex.slitPlane}
private def p : ℂ := ((-(1/2) : ℝ) : ℂ)
private def K (z : ℂ) (y : Box R) := q z y ^ p
private def D (z : ℂ) (y : Box R) :=
  p * q z y ^ (p-1) * (2*z + 2*y.val.1)

private theorem open_good (R : ℝ) : IsOpen (good R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : Continuous (fun a : ℂ × Box R => q a.1 a.2) := by unfold q; fun_prop
  obtain ⟨U,V,hu,_,hzU,hV,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z)) (isCompact_univ (X := Box R))
    (Complex.isOpen_slitPlane.preimage hc) (by
      rintro ⟨w,y⟩ ⟨hw,_⟩
      change w = z at hw
      subst w
      exact hz y)
  have hu0 : z ∈ U := hzU (mem_singleton z)
  refine mem_of_superset (hu.mem_nhds hu0) ?_
  intro w hw y
  exact @h (w,y) ⟨hw,hV (mem_univ y)⟩

private theorem dK {z : ℂ} (hz : z ∈ good R) (y : Box R) :
    HasDerivAt (fun w => K w y) (D z y) z := by
  have h := (hasDerivAt_id' z)
  have dh : HasDerivAt (fun w => q w y) (2*z+2*y.val.1) z := by
    simpa [q,pow_two, two_mul] using
      ((h.mul h).add ((h.const_mul 2).mul_const (y.val.1 : ℂ))).add_const (y.val.2 : ℂ)
  exact dh.cpow_const (hz y)

private theorem holomorphic (μ : Measure (Box R)) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (fun z => ∫ y, K z y ∂μ) (good R) := by
  intro z hz
  have hn := (open_good R).mem_nhds hz
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let S := Metric.closedBall z r
  have hc : IsCompact (S ×ˢ (univ : Set (Box R))) :=
    (isCompact_closedBall z r).prod isCompact_univ
  have hD : ContinuousOn (fun a : ℂ × Box R => D a.1 a.2) (S ×ˢ univ) := by
    have hq : Continuous (fun a : ℂ × Box R => q a.1 a.2) := by unfold q; fun_prop
    exact (continuousOn_const.mul (hq.continuousOn.cpow_const
      (fun a ha => hs ha.1 a.2))).mul (by fun_prop)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hD
  have hK (w : ℂ) (hw : w ∈ good R) : Continuous (K w : Box R → ℂ) := by
    have hq : Continuous (fun y : Box R => q w y) := by unfold q; fun_prop
    exact continuousOn_univ.mp (hq.continuousOn.cpow_const (fun y _ => hw y))
  have hd : Continuous (D z : Box R → ℂ) := by
    have hq : Continuous (fun y : Box R => q z y) := by unfold q; fun_prop
    exact continuousOn_univ.mp ((continuousOn_const.mul (hq.continuousOn.cpow_const
      (fun y _ => hz y))).mul (by fun_prop))
  have hi : Integrable (K z) μ := integrableOn_univ.mp
    ((hK z hz).continuousOn.integrableOn_compact isCompact_univ)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K) (F' := D) (bound := fun _ => C) (μ := μ)
    (Metric.closedBall_mem_nhds z hr)
    (Filter.eventually_of_mem hn fun w hw => (hK w hw).aestronglyMeasurable) hi
    hd.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y w hw => hC (w,y) ⟨hw,mem_univ _⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y _ hw => dK (hs hw) y)
  exact h.2.differentiableAt.differentiableWithinAt

private theorem pos (hR : 1 ≤ R) (t : ℝ) (ht : -1 / (4*R) < t) (y : Box R) :
    0 < t^2 + 2*t*y.val.1 + y.val.2 := by
  have hb : 1 ≤ y.val.2 := y.property.1.2
  have hd : 0 ≤ y.val.1 := y.property.1.1
  have hh : y.val.1 ≤ R := y.property.2.1
  have hr : 0 < 4*R := by linarith
  have h := (div_lt_iff₀ hr).mp ht
  rcases le_total 0 t with h0|h0
  · nlinarith
  · nlinarith [mul_le_mul_of_nonpos_left hh h0]

private theorem realQ (t : ℝ) (y : Box R) :
    q t y = ((t^2 + 2*t*y.val.1 + y.val.2 : ℝ) : ℂ) := by
  simp [q]

private theorem analytic (hR : 1 ≤ R) (μ : Measure (Box R)) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℝ (remainder μ) (Ioi (-1/(4*R))) := by
  intro t ht
  have hg : (t : ℂ) ∈ good R := by
    intro y
    rw [realQ,Complex.mem_slitPlane_iff]
    exact Or.inl (pos hR t ht y)
  have ha := ((holomorphic μ).analyticAt ((open_good R).mem_nhds hg)).re_ofReal
  apply ha.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  have heq (y : Box R) :
      K x y = ((1 / Real.sqrt (x^2 + 2*x*y.val.1 + y.val.2) : ℝ) : ℂ) := by
    have hp := (pos hR x hx y).le
    rw [K,p,realQ,← Complex.ofReal_cpow hp,Real.rpow_neg hp,Real.sqrt_eq_rpow]
    simp only [one_div]
  simp_rw [heq]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  rfl

private theorem disk_formula (t : ℝ) (ht : t < 0) :
    disk t = Real.sqrt (1 + t^2) + t := by
  have hp (r : ℝ) : 0 < r^2 + t^2 := by nlinarith [sq_pos_of_ne_zero ht.ne]
  have hh (r : ℝ) : HasDerivAt (fun u : ℝ => Real.sqrt (u^2 + t^2))
      (r / Real.sqrt (r^2 + t^2)) r := by
    have dh : HasDerivAt (fun u : ℝ => u^2 + t^2) (2*r) r := by
      simpa [pow_two,two_mul] using
        ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).add_const (t^2)
    simpa only [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using (dh.sqrt (hp r).ne')
  have hc : Continuous (fun r : ℝ => r / Real.sqrt (r^2 + t^2)) :=
    continuous_id.div (by fun_prop) (fun r => (Real.sqrt_pos.mpr (hp r)).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hh r)
    (hc.intervalIntegrable 0 1)
  simpa [disk, Real.sqrt_sq_eq_abs,abs_of_neg ht] using h

private theorem positive_axis (μ : Measure (Box R)) [IsFiniteMeasure μ] (t : ℝ) (ht : 0 < t) :
    0 ≤ remainder μ t ∧ remainder μ t ≤ μ.real univ / t := by
  have hp (y : Box R) : t ≤ Real.sqrt (t^2 + 2*t*y.val.1 + y.val.2) := by
    have h : t^2 ≤ t^2 + 2*t*y.val.1 + y.val.2 := by
      have hd : 0 ≤ y.val.1 := y.property.1.1
      have hb : 1 ≤ y.val.2 := y.property.1.2
      nlinarith
    simpa [Real.sqrt_sq_eq_abs,abs_of_pos ht] using Real.sqrt_le_sqrt h
  have hc : Continuous (fun y : Box R => 1 / Real.sqrt (t^2 + 2*t*y.val.1 + y.val.2)) :=
    continuous_const.div (by fun_prop) (fun y => (ht.trans_le (hp y)).ne')
  refine ⟨integral_nonneg (fun y => one_div_nonneg.mpr (Real.sqrt_nonneg _)),?_⟩
  have hi : Integrable (fun y : Box R => 1 / Real.sqrt (t^2 + 2*t*y.val.1 + y.val.2)) μ :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have h := integral_mono hi (integrable_const (1 / t))
    (fun y => one_div_le_one_div_of_le ht (hp y))
  simpa [remainder,integral_const,smul_eq_mul,div_eq_mul_inv] using h

private theorem root_analytic (t : ℝ) : AnalyticAt ℝ (fun x => Real.sqrt (1 + x^2)) t := by
  have hp (x : ℝ) : 0 < 1 + x^2 := by nlinarith
  have ha : AnalyticAt ℝ (fun x => 1+x^2) t := analyticAt_const.add (analyticAt_id.pow 2)
  apply (((ha.log (hp t)).mul (analyticAt_const (v := (1/2:ℝ)))).rexp').congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [Pi.mul_apply]
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (hp x)]

end OMA.P_mo_269404
open OMA.P_mo_269404

theorem OMA.solution : type_of% @OMA.S_mo_269404.main := by
  intro R hR μ _ V a hV ha
  rintro ⟨c,hc,h⟩
  have hb : -1/(4*R) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  let U := Ioi (-1/(4*R))
  let f := fun t : ℝ => remainder μ t + c * (Real.sqrt (1+t^2) + t)
  have hf : AnalyticOnNhd ℝ f U := fun t ht =>
    (analytic hR μ t ht).add (analyticAt_const.mul ((root_analytic t).add analyticAt_id))
  have he : EqOn f (fun _ => V) U := by
    obtain ⟨u,hu,hu0⟩ := exists_between (max_lt (neg_lt_zero.mpr ha) hb)
    apply hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioi
      (show u ∈ U from (max_lt_iff.mp hu).2)
    filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo (-a) 0 from ⟨(max_lt_iff.mp hu).1,hu0⟩)]
      with t ht
    dsimp only [f]
    rw [← disk_formula t ht.2]
    exact h t ht
  rcases hc.eq_or_lt with heq|hc'
  · subst c
    obtain ⟨t,ht⟩ := exists_gt (max (μ.real univ / V) 0)
    have ht0 := (max_lt_iff.mp ht).2
    have heq := he (show t ∈ U from hb.trans ht0)
    have hl : μ.real univ / t < V := by
      rw [div_lt_iff₀ ht0,mul_comm]
      exact (div_lt_iff₀ hV).mp (max_lt_iff.mp ht).1
    have := (positive_axis μ t ht0).2.trans_lt hl
    simp [f] at heq
    exact this.ne heq
  obtain ⟨t,ht⟩ := exists_gt (V / c)
  have ht0 := (div_pos hV hc').trans ht
  have heq := he (show t ∈ U from hb.trans ht0)
  have hg := (div_lt_iff₀ hc').mp ht
  dsimp [f] at heq
  nlinarith [(positive_axis μ t ht0).1, mul_nonneg hc (Real.sqrt_nonneg (1+t^2))]
