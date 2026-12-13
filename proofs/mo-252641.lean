import OMAStatements.S_mo_252641

/-!
The direction from cycles to functionals uses the pointwise topology,
not algebraic reflexivity. Applying the same argument after a linear
family of test functions connects it directly to the Riesz pairing.
The conceptual motivation comes from F. W. Lawvere, Categories of Space
and of Quantity, in particular the discussion on page 22.
-/

open Module MeasureTheory CompactlySupportedContinuousMap OMA.S_mo_252641
open scoped CompactlySupported Topology

namespace OMA.P_mo_252641

/-- A basic zero neighbourhood mentions only finitely many coordinates.
A functional continuous there must kill the intersection of their kernels:
a nonzero value could otherwise be rescaled to 1. -/
lemma tested_iff {E Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    (P : E →ₗ[ℝ] Dual ℝ Z) (L : Dual ℝ E) :
    Tested P L ↔ ∃ z, ∀ e, L e = P e z := by
  classical
  let j : E → (Z → ℝ) := fun e z => P e z
  let _ : TopologicalSpace E := TopologicalSpace.induced j inferInstance
  change Continuous L ↔ _
  constructor
  · intro hL
    have h : L ⁻¹' ({1}ᶜ : Set ℝ) ∈ 𝓝 (0 : E) :=
      (isOpen_compl_singleton.preimage hL).mem_nhds (by simp)
    rw [nhds_induced,Filter.mem_comap] at h
    obtain ⟨B,hB,hs⟩ := h
    rw [nhds_pi,Filter.mem_pi] at hB
    obtain ⟨I,hI,V,hV,hb⟩ := hB
    have hf := hI.to_subtype
    let ℓ : I → Dual ℝ E := fun i => P.flip i.val
    have hk : ⨅ i, LinearMap.ker (ℓ i) ≤ LinearMap.ker L := by
      intro e he
      have hi := (Submodule.mem_iInf _).mp he
      rw [LinearMap.mem_ker]
      by_contra hn
      have hm : j ((L e)⁻¹ • e) ∈ I.pi V := by
        intro z hz
        have hz' : P e z = 0 := hi ⟨z,hz⟩
        have h0 : j 0 z ∈ V z := mem_of_mem_nhds (hV z)
        simpa [j,hz'] using h0
      have hne : L ((L e)⁻¹ • e) ≠ 1 := hs (hb hm)
      exact hne (by simp [hn])
    have hr : L ∈ LinearMap.range P.flip := by
      apply (Submodule.span_le.mpr (show Set.range ℓ ⊆ LinearMap.range P.flip from ?_))
        (mem_span_of_iInf_ker_le_ker hk)
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    obtain ⟨z,hz⟩ := hr
    exact ⟨z,fun e => (LinearMap.congr_fun hz e).symm⟩
  · rintro ⟨z,hz⟩
    have he : (⇑L) = (fun f : Z → ℝ => f z) ∘ j := funext hz
    rw [he]
    exact (continuous_apply z).comp continuous_induced_dom

variable {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  (b : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W)

lemma vanishes (a : ClosedForms b) (x : V) (hx : x ∈ LinearMap.range b) : a.val x = 0 :=
  (Submodule.mem_dualAnnihilator _).mp a.property x hx

lemma extend (h : d.comp b = 0) (ℓ : Dual ℝ ↥(LinearMap.ker d)) :
    (∀ z : LinearMap.ker d, z.val ∈ LinearMap.range b → ℓ z = 0) ↔
      ∃ a : ClosedForms b, pairing b d a = ℓ := by
  constructor
  · intro hℓ
    obtain ⟨a,ha⟩ := ℓ.exists_extend
    have hm : a ∈ ClosedForms b := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      have hv' : v ∈ LinearMap.ker d := by
        obtain ⟨u,rfl⟩ := hv
        exact LinearMap.congr_fun h u
      exact (LinearMap.congr_fun ha ⟨v,hv'⟩).trans (hℓ ⟨v,hv'⟩ hv)
    exact ⟨⟨a,hm⟩,ha⟩
  · rintro ⟨a,rfl⟩ z hz
    exact vanishes b a _ hz

lemma coboundary (a a' : ClosedForms b) : pairing b d a = pairing b d a' ↔
    ∃ η : Dual ℝ W, a.val - a'.val = η.comp d := by
  constructor
  · intro h
    have hm : a.val - a'.val ∈ LinearMap.range d.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      exact sub_eq_zero.mpr (LinearMap.congr_fun h ⟨x,hx⟩)
    obtain ⟨η,hη⟩ := hm
    exact ⟨η,hη.symm⟩
  · rintro ⟨η,hη⟩
    apply LinearMap.ext
    intro x
    have hx : d x.val = 0 := x.property
    change a.val x.val = a'.val x.val
    apply sub_eq_zero.mp
    exact (LinearMap.congr_fun hη x.val).trans (by simp [hx])

lemma same_class (z z' : LinearMap.ker d) :
    (∀ a : ClosedForms b, pairing b d a z = pairing b d a z') ↔
      z.val - z'.val ∈ LinearMap.range b := by
  constructor
  · intro e
    by_contra hn
    obtain ⟨φ,hφ,h⟩ := Submodule.exists_le_ker_of_notMem hn
    have hm : φ ∈ ClosedForms b :=
      (Submodule.mem_dualAnnihilator _).mpr (fun _ hx => h hx)
    exact hφ ((map_sub φ _ _).trans (sub_eq_zero.mpr (e ⟨φ,hm⟩)))
  · intro h a
    have hx := vanishes b a _ h
    rw [map_sub] at hx
    exact sub_eq_zero.mp hx

lemma positive {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ℓ : Dual ℝ C_c(X, ℝ)) :
    (∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ ℓ f) ↔
      ∃! μ : Measure X, μ.Regular ∧ ∀ f : C_c(X, ℝ), (∫ x, f x ∂μ) = ℓ f := by
  constructor
  · intro hp
    let Λ := PositiveLinearMap.mk₀ ℓ hp
    refine ⟨RealRMK.rieszMeasure Λ,⟨inferInstance,RealRMK.integral_rieszMeasure Λ⟩,?_⟩
    rintro μ ⟨hμ,h⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    exact (h f).trans (RealRMK.integral_rieszMeasure Λ f).symm
  · rintro ⟨μ,⟨_,h⟩,_⟩ f hf
    rw [← h f]
    exact integral_nonneg (fun x => hf x)

end OMA.P_mo_252641

open OMA.P_mo_252641

theorem OMA.solution : type_of% @OMA.S_mo_252641.main := by
  intro U V W _ _ _ _ _ _ b d h
  refine ⟨extend b d h,coboundary b d,tested_iff (E := ↥(ClosedForms b)) (Z := ↥(LinearMap.ker d)) (pairing b d),same_class b d,?_⟩
  intro X _ _ _ _ _ T
  let P := (pairing b d).comp T
  refine ⟨fun z => positive (P.flip z),fun μ _ => tested_iff (E := C_c(X, ℝ)) (Z := ↥(LinearMap.ker d)) P (integralPositiveLinearMap μ).toLinearMap,?_⟩
  intro μ z z' g hm
  constructor
  · intro h f
    exact (h f).trans (hm (g*f)).symm
  · intro h f
    exact (h f).trans (hm (g*f))
