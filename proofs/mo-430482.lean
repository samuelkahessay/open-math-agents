import OMAStatements.S_mo_430482
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
At a zero of the diffusion coefficient the solution is stationary.
Its time-one value there is point evaluation, which has no Lebesgue
density. The concentrating tests below are smooth, bounded Gaussians.
-/

namespace VariableDiffusion

open Filter MeasureTheory OMA.S_mo_430482
open scoped Topology ContDiff

lemma stationary {φ f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h : HeatEvolution φ f u)
    {a : ℝ} (ha : φ a = 0) : u 1 a = f a := by
  have hc : ContinuousOn (fun t => u t a) (Set.Icc (0 : ℝ) 1) :=
    h.2.1.comp (f := fun t => (t, a))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, Set.mem_univ _⟩)
  have hz : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => u s a) 0 t := by
    intro t ht
    simpa only [ha, zero_mul] using (h.2.2 t ht).2 a
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (fun s => u s a) (fun _ => 0) zero_lt_one hc hz
  have hzero : u 1 a - u 0 a = 0 := by simpa using he.symm
  exact (sub_eq_zero.mp hzero).trans (h.1 a)

noncomputable def test (a : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) * (y - a)^2))

lemma test_le (a y : ℝ) (n : ℕ) : |test a n y| ≤ 1 := by
  unfold test
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma decay {a y : ℝ} (h : y ≠ a) :
    Tendsto (fun n : ℕ => test a n y) atTop (𝓝 0) := by
  have hy : 0 < (y - a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hy)

lemma obstruction {φ : ℝ → ℝ} {a : ℝ} (ha : φ a = 0) (K : ℝ → ℝ → ℝ) :
    ¬ Represents φ K := by
  intro h
  let F (n : ℕ) (y : ℝ) := test a n y * K a y
  have hall : ∀ n, Integrable (F n) ∧ (∫ y, F n y) = 1 := by
    intro n
    have hc : Continuous (test a n) :=
      Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).neg
    obtain ⟨u, hu, hk⟩ := h (test a n) hc ⟨1, fun y => test_le a y n⟩
    refine ⟨(hk a).1, (hk a).2.symm.trans ((stationary hu ha).trans ?_)⟩
    simp [test]
  have hi : Integrable (K a) := by simpa [F, test] using (hall 0).1
  have hb : ∀ n, ∀ᵐ y : ℝ ∂volume, ‖F n y‖ ≤ ‖K a y‖ := by
    intro n
    exact Filter.Eventually.of_forall fun y => by
      change ‖test a n y * K a y‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (test a n y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (test_le a y n)
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ a := by
    rw [ae_iff]
    simp
  have hlim : ∀ᵐ y : ℝ ∂volume, Tendsto (fun n => F n y) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hne] with y hy
    simpa only [zero_mul] using (decay hy).mul_const (K a y)
  have hconv := tendsto_integral_of_dominated_convergence (μ := volume) (F := F)
    (f := fun _ => (0 : ℝ)) (fun y => ‖K a y‖)
    (fun n => (hall n).1.aestronglyMeasurable) hi.norm hb hlim
  have hconst : Tendsto (fun n : ℕ => ∫ y, F n y) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr (fun n => (hall n).2.symm)
  have bad := tendsto_nhds_unique hconst hconv
  simp at bad

end VariableDiffusion

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (fun x => Real.sin x ^ 2) (Real.contDiff_sin.pow 2)
  exact VariableDiffusion.obstruction (φ := fun x => Real.sin x ^ 2) (a := 0) (by simp) K hK
