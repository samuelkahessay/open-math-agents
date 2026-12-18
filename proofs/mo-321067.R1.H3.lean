import OMAReductions.R_mo_321067_R1

-- Proof of mo-321067.R1.H3, adapting the Fubini lemmas from proofs/mo-321067.lean (Apache-2.0).

namespace OMA.P_mo_321067_R1_H3

open Complex MeasureTheory OMA.S_mo_321067

noncomputable section

private theorem intRight {k : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hk : Measurable (Function.uncurry k)) (hG : Integrable G)
    (hkb : ∀ x y, ‖k x y‖ ≤ G (y - x)) (x : ℂ) :
    Integrable (k x) := by
  have h : Integrable (fun y : ℂ => G (y - x)) := hG.comp_sub_right x
  exact h.mono' (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (hkb x))

private theorem rowMass {k : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hk : Measurable (Function.uncurry k)) (hG : Integrable G)
    (hkb : ∀ x y, ‖k x y‖ ≤ G (y - x)) (x : ℂ) :
    (∫ y : ℂ, ‖k x y‖) ≤ ∫ z : ℂ, G z := by
  have h : Integrable (fun y : ℂ => G (y - x)) := hG.comp_sub_right x
  calc
    (∫ y : ℂ, ‖k x y‖) ≤ ∫ y : ℂ, G (y - x) :=
      integral_mono (intRight hk hG hkb x).norm h (hkb x)
    _ = ∫ z : ℂ, G z := integral_sub_right_eq_self G x

private theorem boundedMulInt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) : Integrable (fun x => f x * g x) μ := by
  refine (hf.norm.const_mul B).mono' (hf.1.mul hg) ?_
  filter_upwards with x
  rw [norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

private theorem intPair {k : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hk : Measurable (Function.uncurry k)) (hG : Integrable G)
    (hkb : ∀ x y, ‖k x y‖ ≤ G (y - x)) {f : ℂ → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℂ × ℂ => f p.1 * k p.1 p.2) := by
  change Integrable _ ((volume : Measure ℂ).prod volume)
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => f p.1 * k p.1 p.2)
      ((volume : Measure ℂ).prod volume) :=
    hf.1.comp_fst.mul hk.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun x =>
    (intRight hk hG hkb x).const_mul (f x), ?_⟩
  refine (hf.norm.const_mul (∫ z, G z)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with x
  simp_rw [norm_mul, integral_const_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)), mul_comm (∫ z, G z)]
  exact mul_le_mul_of_nonneg_left (rowMass hk hG hkb x) (norm_nonneg (f x))

private theorem applyAssoc {k l : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {o : ℂ}
    (h : Integrable (fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * f p.2)) :
    Integrable (fun w => kernelProduct k l o w * f w) ∧
      applyKernel (kernelProduct k l) f o = applyKernel k (applyKernel l f) o := by
  let H (x w : ℂ) := (k o x * l x w) * f w
  change Integrable (Function.uncurry H) ((volume : Measure ℂ).prod volume) at h
  have h₁ (w : ℂ) : kernelProduct k l o w * f w = ∫ x, H x w :=
    (integral_mul_const _ _).symm
  have h₂ (x : ℂ) : k o x * applyKernel l f x = ∫ w, H x w := by
    simp_rw [H, mul_assoc, integral_const_mul, applyKernel]
  exact ⟨by
      have hr := h.integral_prod_right
      change Integrable (fun w => ∫ x, H x w) at hr
      simpa only [← h₁] using hr,
    by
      simp only [applyKernel] at h₂
      change (∫ w, kernelProduct k l o w * f w) =
        ∫ x, k o x * (∫ y, l x y * f y)
      simp_rw [h₁, h₂]
      exact (integral_integral_swap h).symm⟩

private theorem weightedPair {k l : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hk : Measurable (Function.uncurry k)) (hl : Measurable (Function.uncurry l))
    (hG : Integrable G)
    (hkb : ∀ x y, ‖k x y‖ ≤ G (y - x)) (hlb : ∀ x y, ‖l x y‖ ≤ G (y - x))
    {f : ℂ → ℂ} (hf : Measurable f) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) (o : ℂ) :
    Integrable (fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * f p.2) :=
  boundedMulInt (intPair hl hG hlb (intRight hk hG hkb o))
    (hf.comp measurable_snd).aestronglyMeasurable (fun p => hfB p.2)

private theorem kernelProduct_stronglyMeasurable {l m : ℂ → ℂ → ℂ}
    (hl : Measurable (Function.uncurry l)) (hm : Measurable (Function.uncurry m)) :
    StronglyMeasurable (Function.uncurry (kernelProduct l m)) := by
  have hmeas : StronglyMeasurable (fun p : (ℂ × ℂ) × ℂ => l p.1.1 p.2 * m p.2 p.1.2) :=
    ((hl.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
  exact hmeas.integral_prod_right'

private theorem kernelProduct_rowInt_and_mass {l m : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hl : Measurable (Function.uncurry l)) (hm : Measurable (Function.uncurry m))
    (hG : Integrable G)
    (hlb : ∀ x y, ‖l x y‖ ≤ G (y - x)) (hmb : ∀ x y, ‖m x y‖ ≤ G (y - x)) (x : ℂ) :
    Integrable (kernelProduct l m x) ∧ (∫ w : ℂ, ‖kernelProduct l m x w‖) ≤ (∫ u : ℂ, G u) ^ 2 := by
  have hp : Integrable (fun p : ℂ × ℂ => l x p.1 * m p.1 p.2) :=
    intPair hm hG hmb (intRight hl hG hlb x)
  have hint : Integrable (kernelProduct l m x) := hp.integral_prod_right
  refine ⟨hint, ?_⟩
  have hGnn : 0 ≤ ∫ u : ℂ, G u :=
    integral_nonneg fun u => (norm_nonneg (l 0 u)).trans (by simpa using hlb 0 u)
  have hleft : Integrable (fun z : ℂ => ‖l x z‖ * ∫ w : ℂ, ‖m z w‖) := by
    simpa only [norm_mul, integral_const_mul] using hp.norm.integral_prod_left
  calc
    (∫ w : ℂ, ‖kernelProduct l m x w‖)
        ≤ ∫ w : ℂ, ∫ z : ℂ, ‖l x z * m z w‖ :=
          integral_mono hint.norm hp.norm.integral_prod_right fun w =>
            norm_integral_le_integral_norm _
    _ = ∫ z : ℂ, ∫ w : ℂ, ‖l x z * m z w‖ := (integral_integral_swap hp.norm).symm
    _ = ∫ z : ℂ, ‖l x z‖ * ∫ w : ℂ, ‖m z w‖ := by
          congr 1; funext z; simp_rw [norm_mul, integral_const_mul]
    _ ≤ ∫ z : ℂ, ‖l x z‖ * ∫ u : ℂ, G u :=
          integral_mono hleft ((intRight hl hG hlb x).norm.mul_const _) fun z =>
            mul_le_mul_of_nonneg_left (rowMass hm hG hmb z) (norm_nonneg _)
    _ = (∫ z : ℂ, ‖l x z‖) * ∫ u : ℂ, G u := integral_mul_const _ _
    _ ≤ (∫ u : ℂ, G u) * ∫ u : ℂ, G u :=
          mul_le_mul_of_nonneg_right (rowMass hl hG hlb x) hGnn
    _ = (∫ u : ℂ, G u) ^ 2 := (pow_two _).symm

private theorem weightedTriple {k l m : ℂ → ℂ → ℂ} {G : ℂ → ℝ}
    (hk : Measurable (Function.uncurry k)) (hl : Measurable (Function.uncurry l))
    (hm : Measurable (Function.uncurry m)) (hG : Integrable G)
    (hkb : ∀ x y, ‖k x y‖ ≤ G (y - x)) (hlb : ∀ x y, ‖l x y‖ ≤ G (y - x))
    (hmb : ∀ x y, ‖m x y‖ ≤ G (y - x))
    {f : ℂ → ℂ} (hf : Measurable f) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) (o : ℂ) :
    Integrable (fun p : ℂ × ℂ => (k o p.1 * kernelProduct l m p.1 p.2) * f p.2) := by
  have hpair : Integrable (fun p : ℂ × ℂ => k o p.1 * kernelProduct l m p.1 p.2) := by
    change Integrable _ ((volume : Measure ℂ).prod volume)
    have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ => k o p.1 * kernelProduct l m p.1 p.2)
        ((volume : Measure ℂ).prod volume) :=
      (intRight hk hG hkb o).1.comp_fst.mul
        (kernelProduct_stronglyMeasurable hl hm).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).2 ⟨Filter.Eventually.of_forall fun x =>
      (kernelProduct_rowInt_and_mass hl hm hG hlb hmb x).1.const_mul (k o x), ?_⟩
    refine ((intRight hk hG hkb o).norm.const_mul ((∫ u : ℂ, G u) ^ 2)).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards with x
    simp_rw [norm_mul, integral_const_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)), mul_comm ((∫ u : ℂ, G u) ^ 2)]
    exact mul_le_mul_of_nonneg_left (kernelProduct_rowInt_and_mass hl hm hG hlb hmb x).2
      (norm_nonneg (k o x))
  exact boundedMulInt hpair (hf.comp measurable_snd).aestronglyMeasurable (fun p => hfB p.2)

theorem h3_proved : OMA.R_mo_321067_R1.H3 := by
  intro k l m G hk hl hm hG ⟨C, hC⟩ hbound
  have hkb : ∀ x y, ‖k x y‖ ≤ G (y - x) := fun x y => (hbound x y).1
  have hlb : ∀ x y, ‖l x y‖ ≤ G (y - x) := fun x y => (hbound x y).2.1
  have hmb : ∀ x y, ‖m x y‖ ≤ G (y - x) := fun x y => (hbound x y).2.2
  dsimp only
  constructor
  · intro o w
    have h1 : Integrable (fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * m p.2 w) :=
      weightedPair hk hl hG hkb hlb
        (hm.comp (measurable_id.prodMk measurable_const)) (fun z => (hmb z w).trans (hC _)) o
    have h2 : Integrable (fun p : ℂ × ℂ => (k o p.1 * m p.1 p.2) * l p.2 w) :=
      weightedPair hk hm hG hkb hmb
        (hl.comp (measurable_id.prodMk measurable_const)) (fun z => (hlb z w).trans (hC _)) o
    have hp : Integrable (fun p : ℂ × ℂ => k o p.1 * (l p.1 p.2 * m p.2 w - m p.1 p.2 * l p.2 w)) := by
      have heq : (fun p : ℂ × ℂ => k o p.1 * (l p.1 p.2 * m p.2 w - m p.1 p.2 * l p.2 w)) =
          fun p : ℂ × ℂ => (k o p.1 * l p.1 p.2) * m p.2 w - (k o p.1 * m p.1 p.2) * l p.2 w := by
        funext p; ring
      rw [heq]
      exact h1.sub h2
    refine ⟨hp, ?_⟩
    change kernelProduct k (fun x y => kernelProduct l m x y - kernelProduct m l x y) o w =
      ∫ p : ℂ × ℂ, k o p.1 * (l p.1 p.2 * m p.2 w - m p.1 p.2 * l p.2 w)
        ∂((volume : Measure ℂ).prod volume)
    rw [integral_prod _ hp]
    unfold kernelProduct
    congr 1
    funext x
    have hlm : Integrable (fun z => l x z * m z w) :=
      boundedMulInt (intRight hl hG hlb x)
        (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (fun z => (hmb z w).trans (hC _))
    have hml : Integrable (fun z => m x z * l z w) :=
      boundedMulInt (intRight hm hG hmb x)
        (hl.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (fun z => (hlb z w).trans (hC _))
    dsimp only
    rw [← integral_sub hlm hml, ← integral_const_mul]
  · intro f hf ⟨B, hB⟩ o
    let d := fun x y => kernelProduct l m x y - kernelProduct m l x y
    have htr1 := weightedTriple hk hl hm hG hkb hlb hmb hf hB o
    have htr2 := weightedTriple hk hm hl hG hkb hmb hlb hf hB o
    have htr : Integrable (fun p : ℂ × ℂ => (k o p.1 * d p.1 p.2) * f p.2) := by
      have heq : (fun p : ℂ × ℂ => (k o p.1 * d p.1 p.2) * f p.2) =
          fun p : ℂ × ℂ => (k o p.1 * kernelProduct l m p.1 p.2) * f p.2 -
            (k o p.1 * kernelProduct m l p.1 p.2) * f p.2 := by
        funext p; dsimp only [d]; ring
      rw [heq]
      exact htr1.sub htr2
    rw [(applyAssoc htr).2]
    have hinner (x : ℂ) :
        applyKernel d f x =
          applyKernel l (applyKernel m f) x - applyKernel m (applyKernel l f) x := by
      have ha1 := applyAssoc (weightedPair hl hm hG hlb hmb hf hB x)
      have ha2 := applyAssoc (weightedPair hm hl hG hmb hlb hf hB x)
      rw [← ha1.2, ← ha2.2]
      unfold applyKernel d
      simp_rw [sub_mul]
      exact integral_sub ha1.1 ha2.1
    exact congrArg (fun q : ℂ → ℂ => applyKernel k q o) (funext hinner)

end

end OMA.P_mo_321067_R1_H3

theorem OMA.solution : OMA.R_mo_321067_R1.H3 :=
  OMA.P_mo_321067_R1_H3.h3_proved
