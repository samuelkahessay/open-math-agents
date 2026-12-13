import OMAStatements.S_mo_451026
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A disjoint geometric family of strips accumulates at the horizontal axis.
Each contains two flat bands. The x-derivative integrates on them to a
sine and a cosine of the same phase, so one of the bands is always bad.

The pointwise argument uses no simultaneous choice of partitions or
gauges. The one-dimensional partition lemma takes the supremum of the
reachable endpoints. At any point the displayed series has at most one
nonzero term. Thus the construction and the contradiction work in ordinary
ZF real analysis as well. Lean's real-analysis library itself is classical.
-/

open Real Filter Set OMA.S_mo_451026
open scoped Topology

namespace OMA.P_mo_451026
noncomputable section

private theorem partition (g δ : ℝ → ℝ) (hδ : ∀ t, 0 < δ t)
    {a b : ℝ} (hab : a ≤ b) : ∃ s, FineSum g δ a b s := by
  let S := {x : ℝ | a ≤ x ∧ x ≤ b ∧ ∃ s, FineSum g δ a x s}
  have ha : a ∈ S := ⟨le_rfl, hab, _, FineSum.single le_rfl le_rfl (by simpa using hδ a)⟩
  have hs : S.Nonempty := ⟨a, ha⟩
  have hb : BddAbove S := ⟨b, fun _ hx => hx.2.1⟩
  let z := sSup S
  have hzb : z ≤ b := csSup_le hs (fun _ hx => hx.2.1)
  obtain ⟨x, hx, hxz⟩ := exists_lt_of_lt_csSup hs (show z - δ z / 2 < z by linarith [hδ z])
  have hleft : x ≤ z := le_csSup hb hx
  let y := min b (z + δ z / 2)
  have hright : z ≤ y := le_min hzb (by linarith [hδ z])
  have hlen : y - x < δ z := by
    have hy : y ≤ z + δ z / 2 := min_le_right _ _
    linarith
  obtain ⟨s, hpart⟩ := hx.2.2
  have hy : y ∈ S := ⟨hx.1.trans (hleft.trans hright), min_le_left _ _, _,
    FineSum.join hx.1 (hleft.trans hright) hpart (FineSum.single hleft hright hlen)⟩
  have hyz : y ≤ z := le_csSup hb hy
  have heq : y = b := by
    have h' : b ≤ z := (min_le_iff.mp hyz).resolve_right (by linarith [hδ z])
    exact le_antisymm (min_le_left _ _) (h'.trans hright)
  exact heq ▸ hy.2.2

private theorem flat_sum {g δ : ℝ → ℝ} {a b s c : ℝ} (h : FineSum g δ a b s)
    (hc : ∀ y, a ≤ y → y ≤ b → g y = c) : s = (b-a) * c := by
  induction h with
  | single ha hb _ => rw [hc _ ha hb]
  | join hab hbc _ _ ih₁ ih₂ =>
    rw [ih₁ (fun y hy hy' => hc y hy (hy'.trans hbc)),
      ih₂ (fun y hy hy' => hc y (hab.trans hy) hy')]
    ring

private theorem small_bands {g : ℝ → ℝ} (hg : HK g) (hzero : g 0 = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b < d →
      (∀ y, a ≤ y → y ≤ b → g y = c) → |(b-a)*c| < 1/2 := by
  obtain ⟨L, hL⟩ := hg
  obtain ⟨δ, hδ, good⟩ := hL (1/4) (by norm_num)
  refine ⟨min 1 (δ 0), lt_min zero_lt_one (hδ _), ?_⟩
  intro a b c ha hab hb hc
  obtain ⟨hb₁, hbδ⟩ := lt_min_iff.mp hb
  obtain ⟨w, hw⟩ := partition g δ hδ hb₁.le
  obtain ⟨s, hs⟩ := partition g δ hδ hab
  have first (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ b) : FineSum g δ 0 t 0 := by
    simpa [hzero] using (FineSum.single (g := g) (δ := δ) (a := 0) le_rfl ht
      (by linarith : t - 0 < δ 0))
  have h₁ := good _ (FineSum.join (ha.trans hab) hb₁.le (first b (ha.trans hab) le_rfl) hw)
  have h₂ := good _ (FineSum.join (ha.trans hab) hb₁.le
    (FineSum.join ha hab (first a ha hab) hs) hw)
  rw [flat_sum hs hc] at h₂
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

private def r (n : ℕ) : ℝ := (1 / 8 : ℝ)^n

private theorem rpos (n : ℕ) : 0 < r n := by unfold r; positivity

private theorem rzero : Tendsto r atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem apart {m n : ℕ} (h : m < n) : 7 * r n < r m := by
  have h' : r n ≤ r (m+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hs : r (m+1) = r m * (1 / 8) := pow_succ _ _
  linarith [rpos m]

private def bump (t : ℝ) : ℝ := smoothTransition (t-1) * smoothTransition (4-t)

private theorem bump_left {t : ℝ} (ht : t ≤ 1) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), zero_mul]

private theorem bump_right {t : ℝ} (ht : 4 ≤ t) : bump t = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero]

private theorem bump_flat {t : ℝ} (h : 2 ≤ t) (h' : t ≤ 3) : bump t = 1 := by
  unfold bump
  rw [smoothTransition.one_of_one_le (show 1 ≤ t-1 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 4-t by linarith), one_mul]

private theorem bump_bound (t : ℝ) : |bump t| ≤ 1 := by
  unfold bump
  rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)

private def layer (n : ℕ) (z : ℝ × ℝ) :=
  r n ^ 2 * (bump (z.2 / r n) * sin (z.1 / r n ^ 3)
    - bump (z.2 / r n - 3) * cos (z.1 / r n ^ 3))

private def field (z : ℝ × ℝ) := ∑' n, layer n z

private theorem outside (n : ℕ) {z : ℝ × ℝ} (h : z.2 ≤ r n ∨ 7 * r n ≤ z.2) :
    layer n z = 0 := by
  unfold layer
  rcases h with h | h
  · have hx : z.2 / r n ≤ 1 := (div_le_iff₀ (rpos n)).mpr (by simpa)
    rw [bump_left hx, bump_left (show z.2 / r n - 3 ≤ 1 by linarith)]
    ring
  · have hx : 7 ≤ z.2 / r n := (le_div_iff₀ (rpos n)).mpr h
    rw [bump_right (show 4 ≤ z.2 / r n by linarith),
      bump_right (show 4 ≤ z.2 / r n - 3 by linarith)]
    ring

private theorem inside (n : ℕ) {z : ℝ × ℝ} (ha : r n ≤ z.2) (hb : z.2 ≤ 7 * r n) :
    field z = layer n z := by
  apply tsum_eq_single
  intro m h
  rcases lt_or_gt_of_ne h with h | h
  · exact outside _ (.inl (hb.trans (apart h).le))
  · exact outside _ (.inr ((apart h).le.trans ha))

private theorem field_zero (x : ℝ) : field (x,0) = 0 := by
  unfold field
  simp only [show ∀ n, layer n (x,0) = 0 from fun n => outside n (.inl (rpos n).le),
    tsum_zero]

private theorem quadratic (z : ℝ × ℝ) : |field z| ≤ 2 * z.2 ^ 2 := by
  by_cases h : ∃ n, r n ≤ z.2 ∧ z.2 ≤ 7 * r n
  · obtain ⟨n, ha, hb⟩ := h
    rw [inside n ha hb, layer, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hs (t x : ℝ) : |bump t * sin x| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (bump_bound _) (abs_nonneg _) (abs_sin_le_one _)
    have hc (t x : ℝ) : |bump t * cos x| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (bump_bound _) (abs_nonneg _) (abs_cos_le_one _)
    rw [mul_comm 2]
    apply mul_le_mul (pow_le_pow_left₀ (rpos _).le ha 2) _ (abs_nonneg _) (sq_nonneg _)
    exact (abs_sub _ _).trans ((add_le_add (hs _ _) (hc _ _)).trans (by norm_num))
  · have he : ∀ n, layer n z = 0 := by
      intro n
      apply outside
      by_cases hl : z.2 ≤ r n
      · exact .inl hl
      · exact .inr (le_of_not_ge (fun hu => h ⟨n, (not_le.mp hl).le, hu⟩))
    simp only [field, he, tsum_zero, abs_zero]
    positivity

private theorem diff_layer (n : ℕ) : Differentiable ℝ (layer n) := by
  have hd : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  unfold layer bump
  fun_prop

private theorem diff_field : Differentiable ℝ field := by
  intro z
  by_cases hz : z.2 = 0
  · have hz' : field z = 0 := by
      convert field_zero z.1 using 2
      exact Prod.ext rfl hz
    refine HasFDerivAt.differentiableAt (f' := (0 : (ℝ × ℝ) →L[ℝ] ℝ)) ?_
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds z (half_pos hc)] with w hw
    have h : |w.2| ≤ ‖w - z‖ := by simpa [hz, Real.norm_eq_abs] using norm_snd_le (w-z)
    have hsmall : ‖w - z‖ < c / 2 := by rwa [← dist_eq_norm]
    simp only [hz', sub_zero, zero_apply, Real.norm_eq_abs]
    calc
      _ ≤ 2 * w.2 ^ 2 := quadratic w
      _ = 2 * |w.2|^2 := by rw [sq_abs]
      _ ≤ 2 * ‖w-z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (by norm_num)
      _ ≤ c * ‖w-z‖ := by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · obtain ⟨N, hN⟩ := (rzero.eventually (gt_mem_nhds (show 0 < |z.2| / 7 from
      div_pos (abs_pos.mpr hz) (by norm_num)))).exists
    have hf : Differentiable ℝ (fun w => ∑ n ∈ Finset.range N, layer n w) :=
      Differentiable.fun_sum fun n _ => diff_layer n
    apply (hf z).congr_of_eventuallyEq
    have ho : 7 * r N < |z.2| := by linarith
    have ht : Tendsto (fun w : ℝ × ℝ => |w.2|) (𝓝 z) (𝓝 |z.2|) :=
      continuous_snd.abs.continuousAt
    filter_upwards [ht.eventually (lt_mem_nhds ho)] with w hw
    apply tsum_eq_sum
    intro n hn
    have hle : N ≤ n := not_lt.mp (mt Finset.mem_range.mpr hn)
    have hr : r n ≤ r N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    apply outside
    rcases le_total w.2 0 with h | h
    · exact .inl (h.trans (rpos n).le)
    · rw [abs_of_nonneg h] at hw
      exact .inr (by linarith)

private theorem band_cos (n : ℕ) (x y : ℝ) (ha : 2 * r n ≤ y) (hb : y ≤ 3 * r n) :
    deriv (fun t => field (t,y)) x = cos (x / r n ^ 3) / r n := by
  have hp := rpos n
  have hs : 2 ≤ y / r n := (le_div_iff₀ hp).mpr ha
  have ht : y / r n ≤ 3 := (div_le_iff₀ hp).mpr hb
  have h : (fun t => field (t,y)) = (fun t => r n ^ 2 * sin (t / r n ^ 3)) := by
    funext t
    rw [inside n (z := (t,y)) (show r n ≤ y by linarith) (show y ≤ 7 * r n by linarith)]
    simp [layer, bump_flat hs ht, bump_left (show y / r n - 3 ≤ 1 by linarith)]
  rw [h, (((hasDerivAt_id' x).div_const (r n ^ 3)).sin.const_mul (r n ^ 2)).deriv]
  field_simp

private theorem band_sin (n : ℕ) (x y : ℝ) (ha : 5 * r n ≤ y) (hb : y ≤ 6 * r n) :
    deriv (fun t => field (t,y)) x = sin (x / r n ^ 3) / r n := by
  have hp := rpos n
  have hs : 5 ≤ y / r n := (le_div_iff₀ hp).mpr ha
  have ht : y / r n ≤ 6 := (div_le_iff₀ hp).mpr hb
  have h : (fun t => field (t,y)) = (fun t => -(r n ^ 2) * cos (t / r n ^ 3)) := by
    funext t
    rw [inside n (z := (t,y)) (show r n ≤ y by linarith) (show y ≤ 7 * r n by linarith)]
    simp [layer, bump_flat (show 2 ≤ y / r n - 3 by linarith)
      (show y / r n - 3 ≤ 3 by linarith), bump_right (show 4 ≤ y / r n by linarith)]
  rw [h, (((hasDerivAt_id' x).div_const (r n ^ 3)).cos.const_mul (-(r n ^ 2))).deriv]
  field_simp

end
end OMA.P_mo_451026

open OMA.P_mo_451026

theorem OMA.solution : type_of% @OMA.S_mo_451026.main := by
  refine ⟨field, diff_field, ?_⟩
  intro x _ h
  obtain ⟨d, hd, small⟩ := small_bands h (by simp [field_zero])
  obtain ⟨n, hn⟩ := (rzero.eventually (gt_mem_nhds (show 0 < d / 6 from by positivity))).exists
  have hp := rpos n
  have hc := small _ _ _ (by positivity) (by linarith) (by linarith) (band_cos n x)
  have hs := small _ _ _ (by positivity) (by linarith) (by linarith) (band_sin n x)
  rw [show 3 * r n - 2 * r n = r n by ring, mul_div_cancel₀ _ hp.ne'] at hc
  rw [show 6 * r n - 5 * r n = r n by ring, mul_div_cancel₀ _ hp.ne'] at hs
  have sq (t : ℝ) (ht : |t| < 1/2) : t ^ 2 < 1/4 := by
    rw [← sq_abs]
    exact lt_of_lt_of_eq (pow_lt_pow_left₀ ht (abs_nonneg t) (by decide : (2:ℕ) ≠ 0)) (by norm_num)
  linarith [sq _ hc, sq _ hs, Real.sin_sq_add_cos_sq (x / r n ^ 3)]
