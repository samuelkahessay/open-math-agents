import OMAStatements.S_mo_346936
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
The seam is null, so solution germs only need to agree locally off it.
For classical fields the conserved quantity u(t) cos(t) − v(t) sin(t)
forces opposite values at the ends of a half-period. On the two halves
separately, cos(t) and −cos(t) have matching traces and equal outer values.
-/

namespace ValueTraces

open MeasureTheory Filter Set OMA.S_mo_346936
open scoped Topology Manifold ContDiff Real

lemma carry {P : Type} [TopologicalSpace P] [MeasurableSpace P]
    {n : ℕ} {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (Model (n + 1)) H}
    [ChartedSpace H P] {μ : Measure P}
    {D : Set P} {L : Law P} {u w : P → ℝ} (hu : Satisfies I μ D L u)
    (he : ∀ᵐ p ∂μ, p ∈ D → w =ᶠ[𝓝 p] u) : Satisfies I μ D L w := by
  filter_upwards [hu, he] with p hp h pD
  obtain ⟨hs, hl⟩ := hp pD
  refine ⟨hs.congr_of_eventuallyEq (h pD), ?_⟩
  rwa [(h pD).germ_eq]

lemma paste (n : ℕ) : TraceComposition n := by
  classical
  intro H _ I P _ _ _ X Y Z _ _ _ _ _ _ μ D E L R s m t hD hE cover null hs hm ht f g
  constructor
  · rintro ⟨w, hc, hl, hr, hb, h1, h2⟩
    exact ⟨⟨w ∘ m, hb⟩, ⟨w, hc.mono subset_union_left, hl, h1, rfl⟩,
      ⟨w, hc.mono subset_union_right, hr, rfl, h2⟩⟩
  rintro ⟨b, ⟨u, hu, hl, h1, h2⟩, ⟨v, hv, hr, h3, h4⟩⟩
  let w := D.piecewise u v
  have left : EqOn w u D := fun _ hp => D.piecewise_eq_of_mem u v hp
  have right : EqOn w v E := by
    intro p hp
    by_cases hd : p ∈ D
    · obtain ⟨y, hy⟩ := hm.symm.subset (show p ∈ D ∩ E from ⟨hd, hp⟩)
      rw [left hd, ← hy]
      exact congrFun (h2.trans h3.symm) y
    exact D.piecewise_eq_of_notMem u v hd
  -- Away from the seam one of the two closed pieces is a neighborhood.
  have outside : ∀ᵐ p ∂μ, p ∉ D ∩ E := by
    rw [ae_iff]
    simpa using null
  have lm : w ∘ m = b.val := by
    rw [← h2]
    exact funext fun y => left (show m y ∈ D ∩ E by rw [← hm]; exact mem_range_self y).1
  refine ⟨w, (hu.congr left).union_of_isClosed (hv.congr right) hD hE,
    carry hl ?_, carry hr ?_, lm.symm ▸ b.property, ?_, ?_⟩
  · filter_upwards [outside] with p hp hd
    have ne : p ∈ Eᶜ := fun he => hp ⟨hd, he⟩
    filter_upwards [hE.isOpen_compl.mem_nhds ne] with q hq
    have qde : q ∈ D ∪ E := cover.symm.subset (mem_univ q)
    exact left (qde.resolve_right hq)
  · filter_upwards [outside] with p hp he
    have nd : p ∈ Dᶜ := fun hd => hp ⟨hd, he⟩
    filter_upwards [hD.isOpen_compl.mem_nhds nd] with q hq
    exact D.piecewise_eq_of_notMem u v hq
  · rw [← h1]
    exact funext fun x => left (hs (mem_range_self x))
  · rw [← h4]
    exact funext fun z => right (ht (mem_range_self z))

lemma half_period {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 π))
    (hv : ContinuousOn v (Icc 0 π))
    (h : ∀ t ∈ Ioo 0 π, HasDerivAt u (v t) t ∧ HasDerivAt v (-u t) t) :
    u π = -u 0 := by
  let F := u * Real.cos - v * Real.sin
  have c : ContinuousOn F (Icc 0 π) :=
    (hu.mul Real.continuous_cos.continuousOn).sub (hv.mul Real.continuous_sin.continuousOn)
  have d : ∀ t ∈ Ioo 0 π, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨h1, h2⟩ := h t ht
    have h0 := (h1.mul (Real.hasDerivAt_cos t)).sub (h2.mul (Real.hasDerivAt_sin t))
    rw [show v t * Real.cos t + u t * -Real.sin t -
      (-u t * Real.sin t + v t * Real.cos t) = 0 by ring] at h0
    exact h0
  obtain ⟨t, _, e⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) Real.pi_pos c d
  have step := (div_eq_zero_iff.mp e.symm).resolve_right (by simp [Real.pi_ne_zero])
  have eq : -u π = u 0 := by simpa [F] using sub_eq_zero.mp step
  rw [← eq, neg_neg]

lemma obstruction (n : ℕ) : ClassicalObstruction n := by
  intro M _ _ hM
  let one : Trace n M := ⟨fun _ => 1, contMDiff_const⟩
  let zero : Trace n M := ⟨fun _ => 0, contMDiff_const⟩
  refine ⟨one, zero, one, ?_, ?_, ?_⟩
  · refine ⟨fun t _ => Real.cos t, fun t _ => -Real.sin t,
      (Real.continuous_cos.comp continuous_fst).continuousOn,
      (Real.continuous_sin.comp continuous_fst).neg.continuousOn,
      fun _ _ => contMDiff_const, fun t _ _ => ⟨Real.hasDerivAt_cos t,
        (Real.hasDerivAt_sin t).neg⟩, ?_, ?_⟩
    · simp [one]
    · simp [zero]
  · refine ⟨fun t _ => -Real.cos t, fun t _ => Real.sin t,
      (Real.continuous_cos.comp continuous_fst).neg.continuousOn,
      (Real.continuous_sin.comp continuous_fst).continuousOn,
      fun _ _ => contMDiff_const, ?_, ?_, ?_⟩
    · intro t _ _
      constructor
      · simpa only [neg_neg] using! (Real.hasDerivAt_cos t).neg
      · simpa only [neg_neg] using Real.hasDerivAt_sin t
    · simp [zero]
    · simp [one]
  · rintro ⟨u, v, hu, hv, _, h, hl, hr⟩
    obtain ⟨x⟩ := hM
    have slice : ContinuousOn (fun t : ℝ => (t, x)) (Icc 0 π) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have mem : MapsTo (fun t : ℝ => (t, x)) (Icc 0 π) (Icc 0 π ×ˢ univ) :=
      fun _ ht => ⟨ht, mem_univ _⟩
    have bad := half_period (u := fun t => u t x) (v := fun t => v t x)
      (hu.comp slice mem) (hv.comp slice mem) (fun t ht => h t ht x)
    norm_num [hl, hr, one] at bad

end ValueTraces

theorem OMA.solution : type_of% @OMA.S_mo_346936.main := by
  exact fun n => ⟨ValueTraces.paste n, ValueTraces.obstruction n⟩
