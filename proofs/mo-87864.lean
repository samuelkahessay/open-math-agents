import OMAStatements.S_mo_87864
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_87864 ProbabilityTheory MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace OMA.P_mo_87864

variable {X : Type} [MeasurableSpace X] {p : X} {A : X → ℝ → X}

private theorem meas (h : action A p) (x : X) : Measurable (A x) :=
  h.1.comp (measurable_const.prodMk measurable_id)

private theorem hprob (t : ℝ≥0) : 0 ≤ 1 - Real.exp (-t : ℝ) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2))

private theorem mass (t : ℝ≥0) : survive t + jump t = 1 := by
  rw [survive,jump,← ENNReal.ofReal_add (Real.exp_pos _).le (hprob t)]
  simp

private theorem weights (s t : ℝ≥0) :
    survive (s+t) = survive s * survive t ∧ jump (s+t) = survive s * jump t + jump s := by
  unfold survive jump
  rw [NNReal.coe_add,neg_add,Real.exp_add,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (hprob t)) (hprob s)]
  constructor
  · rfl
  congr 1
  ring

private theorem expect (h : action A p) (t : ℝ≥0) (x : X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂law A p t x) =
      survive t * (∫⁻ u, f (A x u) ∂gaussianReal 0 t) + jump t * f p := by
  rw [law,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map hf (meas h x),lintegral_dirac' p hf]
  rfl

private theorem obs (h : action A p) (t : ℝ≥0) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ u, f (A x u) ∂gaussianReal 0 t) :=
  Measurable.lintegral_prod_right (hf.comp h.1)

private theorem isKernel (h : action A p) (t : ℝ≥0) : Measurable (law A p t) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hI : Measurable (S.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hS
  simp_rw [← lintegral_indicator_one hS, expect h t _ hI]
  exact (measurable_const.mul (obs h t hI)).add measurable_const

private theorem ck (h : action A p) (s t : ℝ≥0) (x : X) :
    (law A p s x).bind (law A p t) = law A p (s+t) x := by
  ext S hS
  let f := S.indicator (1 : X → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hS
  have hm : Measurable (fun y => ∫⁻ z, f z ∂law A p t y) :=
    (Measure.measurable_lintegral hf).comp (isKernel h t)
  rw [← lintegral_indicator_one hS,← lintegral_indicator_one (μ := law A p (s+t) x) hS,
    Measure.lintegral_bind (isKernel h t).aemeasurable hf.aemeasurable,
    expect h s x hm, expect h (s+t) x hf]
  have hp : (∫⁻ z, f z ∂law A p t p) = f p := by
    rw [expect h t p hf]
    simp_rw [h.2.2.2]
    simp [← add_mul,mass]
  rw [hp]
  have hu : Measurable (fun u => ∫⁻ v, f (A (A x u) v) ∂gaussianReal 0 t) :=
    (obs h t hf).comp (meas h x)
  simp_rw [expect h t _ hf]
  have hmu : Measurable (fun u => survive t * ∫⁻ v, f (A (A x u) v) ∂gaussianReal 0 t) :=
    measurable_const.mul hu
  rw [lintegral_add_left hmu,lintegral_const_mul _ hu,
    lintegral_const,measure_univ,mul_one]
  have hg : gaussianReal 0 (s+t) = (gaussianReal 0 s).conv (gaussianReal 0 t) := by
    rw [gaussianReal_conv_gaussianReal,zero_add]
  have hfx : Measurable (fun u => f (A x u)) := hf.comp (meas h x)
  rw [hg,Measure.lintegral_conv hfx,(weights s t).1,(weights s t).2]
  simp_rw [h.2.2.1]
  ring

private theorem transitions_of (h : action A p) : transitions (law A p) := by
  refine ⟨isKernel h,?_,?_,ck h⟩
  · intro t x
    constructor
    have hh := Measure.isProbabilityMeasure_map (μ := gaussianReal 0 t) (meas h x).aemeasurable
    simp [law,mass]
  · intro x
    rw [law,gaussianReal_zero_var,Measure.map_dirac' (meas h x),h.2.1]
    simp [survive,jump]

private theorem law_path (h : action A p) (x : X) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hb : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∀ t, ν (Ioi t) = survive t ∧ ν (Iic t) = jump t) (t : ℝ≥0) :
    HasLaw (path A p x B t) (law A p t x) (P.prod ν) := by
  have hpath : Measurable (path A p x B t) :=
    Measurable.ite (measurable_snd measurableSet_Ioi)
      ((meas h x).comp ((hm t).comp measurable_fst)) measurable_const
  refine ⟨hpath.aemeasurable,?_⟩
  ext S hS
  let U := (A x ∘ B t) ⁻¹' S
  let W := (fun _ : Ω => p) ⁻¹' S
  have heu : P U = (gaussianReal 0 t).map (A x) S := by
    rw [Measure.map_apply (meas h x) hS,← (hb.hasLaw_eval t).map_eq,
      Measure.map_apply (hm t) ((meas h x) hS)]
    rfl
  have hew : P W = Measure.dirac p S := by
    rw [← Measure.map_apply (μ := P) (measurable_const (a := p)) hS,Measure.map_const,measure_univ,one_smul]
  have he : path A p x B t ⁻¹' S = (U ×ˢ Ioi t) ∪ (W ×ˢ Iic t) := by
    ext ⟨w,r⟩
    by_cases hr : t < r
    · simp [path,U,W,hr,not_le.mpr hr]
    · simp [path,U,W,hr,le_of_not_gt hr]
  have hd : Disjoint (U ×ˢ Ioi t) (W ×ˢ Iic t) :=
    Set.disjoint_left.mpr fun w hu hw => (not_lt.mpr (show w.2 ≤ t from hw.2)) hu.2
  have hw : MeasurableSet W := measurable_const hS
  rw [Measure.map_apply hpath hS,he,measure_union hd (hw.prod measurableSet_Iic),
    Measure.prod_prod,Measure.prod_prod,heu,hew,(hν t).1,(hν t).2,law,Measure.add_apply,
    Measure.smul_apply,Measure.smul_apply]
  simp only [smul_eq_mul,mul_comm]

end OMA.P_mo_87864
open OMA.P_mo_87864

theorem OMA.solution : type_of% @OMA.S_mo_87864.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X _ p
    exact ⟨⟨measurable_fst,fun _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩,
      fun _ h => transitions_of h⟩
  · intro X _ _ p A h hc Ω _ P _ B hb hm ν _ hν x
    refine ⟨law_path h x P B hb hm ν hν,?_⟩
    filter_upwards [hb.cont] with w hw
    intro τ
    have hg : Continuous (fun t => A x (B t w)) := (hc x).comp hw
    have he : EqOn (fun t => path A p x B t (w,τ)) (fun t => A x (B t w)) (Iio τ) :=
      fun t ht => if_pos ht
    refine ⟨hg.continuousOn.congr he,?_,fun _ ht => if_neg (not_lt.mpr ht)⟩
    exact (hg.continuousAt.continuousWithinAt.tendsto).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht => (he ht).symm)
  · intro X _ _ _ _ p f hf hi hp
    classical
    have he := hf.measurableEmbedding hi
    let A := fun (x : X) (v : ℝ) => if x ∈ range f then f (he.invFun x + v) else x
    have h1 (u v : ℝ) : A (f u) v = f (u+v) := by
      simp [A,he.leftInverse_invFun u]
    have h2 (x : X) (hx : x ∉ range f) (v : ℝ) : A x v = x := if_neg hx
    refine ⟨A,⟨?_,?_,?_,h2 p hp⟩,?_,h1⟩
    · exact Measurable.ite (measurable_fst he.measurableSet_range)
        (hf.measurable.comp ((he.measurable_invFun.comp measurable_fst).add measurable_snd))
        measurable_fst
    · intro x
      by_cases hx : x ∈ range f
      · obtain ⟨u,rfl⟩ := hx
        rw [h1,add_zero]
      exact h2 x hx _
    · intro x u v
      by_cases hx : x ∈ range f
      · obtain ⟨r,rfl⟩ := hx
        rw [h1,h1,h1,add_assoc]
      rw [h2 x hx,h2 x hx,h2 x hx]
    · intro x
      by_cases hx : x ∈ range f
      · obtain ⟨u,rfl⟩ := hx
        rw [show A (f u) = fun v => f (u+v) from funext (h1 u)]
        exact hf.comp (continuous_const.add continuous_id)
      rw [show A x = fun _ => x from funext (h2 x hx)]
      exact continuous_const
  · intro X _ _ f hf u v
    exact (isPreconnected_univ.image f hf.continuousOn).subsingleton
      (Set.mem_image_of_mem f (mem_univ u)) (Set.mem_image_of_mem f (mem_univ v))
