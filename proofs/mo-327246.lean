import OMAStatements.S_mo_327246
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_327246 Set ContDiff MeasureTheory
open scoped RealInnerProductSpace
namespace OMA.P_mo_327246

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem variation {A : ℝ → E →L[ℝ] E} {k : ℕ} {L ε s t : ℝ}
    (hs : s ∈ Icc (-L) L) (ht : t ∈ Icc (-L) L) (h : parallelBounds A k L ε)
    (j : ℕ) (hj : j < k) :
    ‖iteratedDeriv j A t - iteratedDeriv j A s‖ ≤ ε * |t-s| := by
  rw [← Real.norm_eq_abs]
  apply (convex_Icc (-L) L).norm_image_sub_le_of_norm_deriv_le _ _ hs ht
  · exact fun u hu => (h j hj u hu).1
  · intro u hu
    rw [← iteratedDeriv_succ]
    exact (h j hj u hu).2

private theorem primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = c ∧ ∀ s, HasDerivAt f (g s) s := by
  let f (s : ℝ) := c + ∫ x in (0:ℝ)..s, g x
  have h (s : ℝ) : HasDerivAt f (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable 0 s)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt).const_add c
  refine ⟨f,contDiff_infty_iff_deriv.mpr ⟨fun s => (h s).differentiableAt,?_⟩,by simp [f],h⟩
  rwa [show deriv f = g from funext fun s => (h s).deriv]

end OMA.P_mo_327246
open OMA.P_mo_327246

theorem OMA.solution : type_of% @OMA.S_mo_327246.main := by
  constructor
  · intro E _ _ A k L s t hk hs ht
    constructor
    · intro ε h
      refine ⟨variation hs ht h, ?_⟩
      intro e he
      have ha : ‖A s e‖ ≤ ε := by
        simpa [real_inner_self_eq_norm_sq,he.1] using he.2 e he.1
      constructor
      · intro hI
        have hu := hI e he.1
        rw [norm_sub_rev] at hu
        linarith only [norm_le_norm_sub_add e (A s e),ha,he.1,hu]
      intro d hd
      have hv : ‖A t - A s‖ ≤ ε * |t-s| := by simpa using variation hs ht h 0 hk
      have hg : ‖A t e - A s e‖ ≤ ε * |t-s| := by
        have := (A t - A s).le_opNorm e
        rw [he.1,mul_one] at this
        exact this.trans hv
      have hb := hd.2 e he.1
      rw [norm_sub_rev] at hb
      linarith only [norm_le_norm_sub_add (e - ⟪d,e⟫ • d) (A t e),
        norm_le_norm_sub_add (A t e) (A s e),ha,hg,hb]
    · intro h
      have h0 : parallelBounds A k L 0 := by
        intro j hj u hu
        refine ⟨(h 1 one_pos j hj u hu).1, le_of_forall_pos_lt_add ?_⟩
        intro ε hε
        linarith only [(h (ε/2) (by linarith) j hj u hu).2,hε]
      have hv := variation hs ht h0 0 hk
      simpa [sub_eq_zero] using hv
  intro δ L M hδ hhalf hL
  let N := max L (M / δ + 1)
  have hLN : L ≤ N := le_max_left _ _
  have hn : 0 < N := by linarith
  have hMN : M < δ*N := by
    rw [mul_comm,← div_lt_iff₀ hδ]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  have hq : 0 < δ / N := div_pos hδ hn
  have hd : δ / N ≤ δ := div_le_self hδ.le (by linarith)
  let θ := fun s : ℝ => δ / N * Real.cos (N*s)
  let κ := fun s : ℝ => δ * Real.sin (N*s)
  have hθ : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
  obtain ⟨x,hx,_,dx⟩ := primitive hθ.cos 0
  obtain ⟨r,hr,hr0,dr⟩ := primitive hθ.sin 1
  have dk : HasDerivAt κ (δ*N) 0 := by
    simpa [κ] using (((hasDerivAt_id' (0:ℝ)).const_mul N).sin.const_mul δ)
  have dt (s : ℝ) : HasDerivAt θ (-κ s) s := by
    have hh := ((hasDerivAt_id' s).const_mul N).cos.const_mul (δ/N)
    have heq : -κ s = δ / N * (-Real.sin (N*s) * (N*1)) := by
      unfold κ
      rw [mul_one, mul_comm _ N, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
      ring
    rw [heq]
    exact hh
  have hb (t : ℝ) : |θ t| ≤ δ / N := by
    unfold θ
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_of_le_one_right hq.le (Real.abs_cos_le_one _)
  refine ⟨x,r,θ,κ,hx,hr,hθ,hr0,dk.deriv.symm ▸ hMN,?_⟩
  intro s hs
  have hc : |Real.cos (θ s) - 1| ≤ δ := by
    simpa using (Real.abs_cos_sub_cos_le (θ s) 0).trans
      (show |θ s - 0| ≤ δ by simpa using (hb s).trans hd)
  have he : |r s - 1| ≤ δ := by
    have hu := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := r) (C := δ/N) (fun y _ => (dr y).differentiableAt)
      (fun y _ => by rw [(dr y).deriv,Real.norm_eq_abs]; exact Real.abs_sin_le_abs.trans (hb y))
      (mem_univ 0) (mem_univ s)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hr0] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (hs.trans hLN) hq.le).trans_eq
      (div_mul_cancel₀ _ hn.ne'))
  have hp : 0 < r s := by linarith [(abs_le.mp he).1]
  refine ⟨dx s,dr s,dt s,by linarith [(abs_le.mp hc).1],hp,he,?_,?_,?_⟩
  · unfold κ
    rw [abs_mul,abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  · rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h1 : 1/2 ≤ r s := by linarith [(abs_le.mp he).1]
    have h2 := abs_sub_le (Real.cos (θ s)) 1 (r s)
    rw [abs_sub_comm 1] at h2
    nlinarith
  intro F _ _ u v
  refine ⟨(dx s).prodMk ((dr s).smul_const u),?_,?_⟩
  · have h := (dt s).sin.neg.prodMk ((dt s).cos.smul_const u)
    simpa [Prod.smul_mk,smul_smul,smul_eq_mul,mul_comm] using h
  · rw [smul_smul,div_mul_cancel₀ _ hp.ne']
