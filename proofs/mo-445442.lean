import OMAStatements.S_mo_445442
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Compactness.Lindelof

open Set MeasureTheory ContDiff OMA.S_mo_445442

namespace OMA.P_mo_445442

private theorem separating {n : ℕ} {u v : Smooth n}
    (h : ∀ φ, pair u φ = pair v φ) : u = v := by
  apply Subtype.ext
  apply (u.2.continuous.ae_eq_iff_eq volume v.2.continuous).mp
  apply ae_eq_of_integral_contDiff_smul_eq u.2.continuous.locallyIntegrable
    v.2.continuous.locallyIntegrable
  intro g hg hc
  exact h ⟨g,hg,hc⟩

private theorem sequence {n : ℕ} {F : Type*} [TopologicalSpace F] [PolishSpace F]
    (u : F ≃ Smooth n) (h : ∀ φ, Continuous (fun f => pair (u f) φ)) :
    ∃ φ : ℕ → Test n, Function.Injective (fun f i => pair (u f) (φ i)) := by
  let U (φ : Test n) : Set (F × F) := {p | pair (u p.1) φ ≠ pair (u p.2) φ}
  have ho (φ) : IsOpen (U φ) :=
    isOpen_ne_fun ((h φ).comp continuous_fst) ((h φ).comp continuous_snd)
  let D : Set (F × F) := {p | p.1 ≠ p.2}
  have cov : D ⊆ ⋃ φ, U φ := by
    rintro ⟨a,b⟩ hne
    apply mem_iUnion.mpr
    by_contra hn
    apply hne
    apply u.injective
    exact separating fun φ => by_contra fun hφ => hn ⟨φ,hφ⟩
  let : Nonempty (Test n) :=
    ⟨⟨fun _ => 0,contDiff_const,HasCompactSupport.zero⟩⟩
  obtain ⟨φ,hφ⟩ := (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover U ho cov
  refine ⟨φ,fun {a b} e => ?_⟩
  by_contra hab
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hφ (show (a,b) ∈ D from hab))
  exact hi (congrFun e i)

end OMA.P_mo_445442

open OMA.P_mo_445442

theorem OMA.solution : type_of% @OMA.S_mo_445442.main := by
  intro n _ _ F _ _ _ _ u hc
  obtain ⟨φ,hi⟩ := sequence u hc
  let code (f : F) (i : ℕ) := pair (u f) (φ i)
  let obs (T : Ambient n) (i : ℕ) := observe T (φ i)
  have hcode : Continuous code := continuous_pi fun i => hc (φ i)
  have hobs : Continuous obs := continuous_pi fun i => continuous_eval_const _
  have he : MeasurableEmbedding code := hcode.measurableEmbedding hi
  have ne : Nonempty F := ⟨u.symm ⟨fun _ => 0,contDiff_const⟩⟩
  obtain ⟨read,hm,hl⟩ := he.exists_measurable_extend measurable_id (fun _ => ne)
  let r := read ∘ obs
  have hmr : Measurable r := hm.comp hobs.measurable
  have recover (T : Ambient n) (f : F) (hr : represents T (u f)) : r T = f := by
    have eq : obs T = code f := funext fun i => hr (φ i)
    exact (congrArg read eq).trans (congrFun hl f)
  refine ⟨r,φ,hmr,recover,?_,fun μ hμ => ⟨?_,?_⟩⟩
  · intro A hA
    exact ⟨r ⁻¹' A,hmr hA,fun T f h => by simp [recover T f h]⟩
  · intro hreg
    have a : ∀ᵐ T ∂μ, represents T (u (r T)) := by
      filter_upwards [hreg] with T hT
      obtain ⟨g,hg⟩ := hT
      obtain ⟨f,rfl⟩ := u.surjective g
      rwa [recover T f hg]
    refine ⟨Measure.isProbabilityMeasure_map hmr.aemeasurable,a,fun ν => ?_⟩
    change ν.map code = μ.map obs ↔ ν = μ.map r
    constructor
    · intro h
      have e := congrArg (Measure.map read) h
      rw [Measure.map_map hm hcode.measurable,hl, Measure.map_id,
        Measure.map_map hm hobs.measurable] at e
      exact e
    · rintro rfl
      rw [Measure.map_map hcode.measurable hmr]
      apply Measure.map_congr
      filter_upwards [a] with T hT
      exact funext fun i => (hT (φ i)).symm
  · intro hrad
    exact ⟨fun h => ⟨μ.support,Measure.isClosed_support,
      Measure.support_mem_ae_of_innerRegularWRT_isCompact_isOpen hrad,h⟩,
      fun ⟨_,hc,ha,h⟩ => (Measure.support_subset_of_isClosed hc ha).trans h⟩
