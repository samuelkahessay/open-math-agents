import OMAStatements.S_mo_133996
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
The smooth-test argument is due to @alecdibble in Left to Solve desk note
1676409. The Lean implementation uses density of simple functions and pairs
two weak solutions directly, so no eigenbasis or spectral gap is needed.
-/
-- uses note #1676409

open MeasureTheory Set Filter OMA.S_mo_133996
open scoped ContDiff ENNReal

namespace OMA.P_mo_133996

variable {n : ℕ} {Ω : Set (Rn n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem symmetry (J : H →L[ℝ] Sq Ω) (C : Rn n → ℝ) (u w : H) :
    form J C u w = form J C w u := by
  unfold form
  rw [real_inner_comm]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => mul_right_comm _ _ _)

private theorem separate {u v : Sq Ω}
    (h : ∀ f : Sq Ω, MemLp ⇑f ∞ (vol Ω) → inner ℝ f u = inner ℝ f v) : u = v := by
  apply ext_inner_left ℝ
  intro f
  have hd := Lp.simpleFunc.denseRange (E := ℝ) (μ := vol Ω) (p := 2) (by simp)
  refine hd.induction_on (p := fun g => inner ℝ g u = inner ℝ g v) f ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · intro g
    exact h g.val (MemLp.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun g)
      ((Lp.simpleFunc.toSimpleFunc g).memLp_top _))

/-- Every smooth compactly supported test has bounded forcing, even when
the potential is only smooth in the open domain. -/
private theorem testDatum (ho : IsOpen Ω) (J : H →L[ℝ] Sq Ω) (hJ : dirichlet Ω J)
    (C : Rn n → ℝ) (hC : ContDiffOn ℝ ∞ C Ω) {u : H} (hu : u ∈ core Ω J) :
    ∃ g : Sq Ω, MemLp ⇑g ∞ (vol Ω) ∧ ∀ w, form J C u w = inner ℝ g (J w) := by
  obtain ⟨t, ht, hu⟩ := hu
  have hs := ht.2.1
  have hc : Continuous (negLap t) := by
    have h₂ := ((ht.1.fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).continuous
    exact (continuous_finsetSum _ (fun i _ =>
      (h₂.clm_apply (continuous_const (y := Pi.single i 1))).clm_apply
        (continuous_const (y := Pi.single i 1)))).neg
  have hcs : HasCompactSupport (negLap t) := by
    let tr := fun A : Rn n →L[ℝ] Rn n →L[ℝ] ℝ =>
      -∑ i : Fin n, A (Pi.single i 1) (Pi.single i 1)
    exact ((hs.fderiv ℝ).fderiv ℝ).comp_left (g := tr) (by simp [tr])
  have hp : Continuous (C * t) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport t
    · exact ((ho.continuousOn_iff.mp hC.continuousOn) (ht.2.2 hx)).mul
        ht.1.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  have hps : HasCompactSupport (C * t) := hs.mul_left
  have ha : MemLp (negLap t) 2 (vol Ω) := hc.memLp_of_hasCompactSupport hcs
  have hb : MemLp (C * t) 2 (vol Ω) := hp.memLp_of_hasCompactSupport hps
  have hg := ha.sub hb
  refine ⟨hg.toLp _, MemLp.ae_eq hg.coeFn_toLp.symm
    ((hc.sub hp).memLp_top_of_hasCompactSupport (hcs.sub hps) _), ?_⟩
  intro w
  unfold form
  rw [hJ.2.2.2 t ht u hu w, L2.inner_def]
  have hi : Integrable (fun x => negLap t x * (J w) x) (vol Ω) :=
    ha.integrable_mul (Lp.memLp _)
  have hj : Integrable (fun x => C x * (J u) x * (J w) x) (vol Ω) := by
    apply (hb.integrable_mul (Lp.memLp (J w))).congr
    filter_upwards [hu] with x hx
    simp [hx]
  rw [← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [hu, hg.coeFn_toLp] with x hx hgx
  simp [hx, hgx]
  rw [mul_comm _ (_ - _), sub_mul]

end OMA.P_mo_133996

open OMA.P_mo_133996

theorem OMA.solution : type_of% @OMA.S_mo_133996.main := by
  intro n _ Ω ho _ _ _ H _ _ _ J hJ C hC _ v _ _ _ _ _ solve
  have h : core Ω J ⊆ {u | inner ℝ u v = 0} := by
    intro u hu
    obtain ⟨g, hg, hgu⟩ := testDatum ho J hJ C hC hu
    obtain ⟨x, hx, hgx⟩ := solve g hg
    have hux : u = x := by
      apply hJ.1
      apply separate
      intro f hf
      obtain ⟨z, _, hz⟩ := solve f hf
      calc
        inner ℝ f (J u) = form J C z u := (hz u).2.symm
        _ = form J C u z := symmetry _ _ _ _
        _ = inner ℝ g (J z) := hgu z
        _ = form J C x z := (hgx z).2.symm
        _ = form J C z x := symmetry _ _ _ _
        _ = inner ℝ f (J x) := (hz x).2
    exact hux.symm ▸ hx
  have hcl : IsClosed {u | inner ℝ u v = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (closure_minimal h hcl (hJ.2.2.1 v))
