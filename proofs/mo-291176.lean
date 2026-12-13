import OMAStatements.S_mo_291176
import Mathlib.Tactic.Ring

open OMA.S_mo_291176 Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace OMA.P_mo_291176

private theorem solid {p q : ℝ≥0∞} {s : ℝ} {a y : Idx → ℝ}
    (h : besov p q s a) (c : ℝ) (hc : 0 ≤ c)
    (hy : ∀ i, ‖y i‖ ≤ c * ‖a i‖) : besov p q s y := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨_,hr.const_mul c,fun j => ?_⟩
  let f : ℤ → ℝ := fun k => row p s j * a (j,k)
  calc
    _ ≤ eLpNorm (c • f) p Measure.count := by
      apply eLpNorm_mono
      intro k
      simp only [f, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,abs_of_nonneg hc]
      rw [mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)
    _ ≤ _ := by
      rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hc,
        ENNReal.ofReal_mul hc]
      exact mul_le_mul_right (h j) _

private def pairL : Coeff →L[ℝ] Abs (Idx × Idx) →L[ℝ] ℝ :=
  lp.dualPairing ⊤ 1 (fun _ => ContinuousLinearMap.mul ℝ ℝ)
    (K := 1) (by intro i; simp)

private def synth (T : S₂ →L[ℝ] Abs (Idx × Idx)) :
    Coeff →ₗ[ℝ] StrongDual ℝ S₂ where
  toFun z := (pairL z).comp T
  map_add' u v := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  map_smul' c z := by
    apply ContinuousLinearMap.ext
    intro x
    simp

private theorem norm₁ {α : Type} (x : Abs α) : ‖x‖ = ∑' i, ‖x i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

private theorem singleLine (x : Abs Idx) (y : Abs (Idx × Idx)) (a : ℝ)
    (g : Idx → Idx × Idx) (hg : Function.Injective g)
    (onLine : ∀ i, y (g i) = a * x i) (off : ∀ i ∉ range g, y i = 0) :
    ‖y‖ = ‖a‖ * ‖x‖ := by
  have hs : Function.support (fun i => ‖y i‖) ⊆ range g := by
    intro i hi
    by_contra h
    exact hi (by simp [off i h])
  rw [norm₁,norm₁,← hg.tsum_eq hs,← tsum_mul_left]
  exact tsum_congr (fun i => by rw [onLine,norm_mul])

end OMA.P_mo_291176

open OMA.P_mo_291176

theorem OMA.solution : type_of% @OMA.S_mo_291176.main := by
  intro p q P Q s t _ _ _ _ a b ha hb hA hB ψ l r _ he hd A B T hψ hψ' hT
  have coords (z : Coeff) (i j : Idx) :
      synth T z (l (ψ i) (ψ j)) = z (i,j) * (a i * b j) := by
    change (∑' w, z w * T (l (ψ i) (ψ j)) w) = _
    rw [tsum_eq_single (i,j)]
    · simp [hT,hψ,hψ']
    · rintro ⟨k,m⟩ h
      by_cases hki : k = i
      · have hm : m ≠ j := fun h' => h (Prod.ext hki h')
        simp [hT,hψ',hm]
      · simp [hT,hψ,hki]
  have pos (i j : Idx) : 0 < a i * b j := mul_pos (ha i) (hb j)
  refine ⟨synth T,?_,coords,?_,fun z φ => ⟨?_,?_⟩⟩
  · intro x y h
    apply lp.ext
    funext w
    obtain ⟨i,j⟩ := w
    apply mul_right_cancel₀ (pos i j).ne'
    rw [← coords,← coords,h]
  · intro F
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨‖z‖,norm_nonneg _,fun i j => ?_⟩
      rw [coords,norm_mul,Real.norm_eq_abs (a i * b j),abs_of_pos (pos i j)]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) z _) (pos i j).le
    · rintro ⟨M,_,h⟩
      let c (w : Idx × Idx) := F (l (ψ w.1) (ψ w.2)) / (a w.1 * b w.2)
      have hc : Memℓp c ⊤ := by
        refine memℓp_infty_iff.mpr ⟨M,?_⟩
        rintro _ ⟨⟨i,j⟩,rfl⟩
        dsimp [c]
        rw [abs_div,abs_of_pos (pos i j)]
        exact (div_le_iff₀ (pos i j)).mpr (h i j)
      let z : Coeff := ⟨c,hc⟩
      refine ⟨z,?_⟩
      apply ContinuousLinearMap.ext
      have eq : Set.EqOn (synth T z) F
          (Submodule.span ℝ (range (fun w : Idx × Idx => l (ψ w.1) (ψ w.2))) : Set S₂) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨⟨i,j⟩,rfl⟩ := hx
          rw [coords]
          exact div_mul_cancel₀ _ (pos i j).ne'
        | zero => simp
        | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
        | smul c x _ hx => rw [map_smul,map_smul,hx]
      exact congrFun (Continuous.ext_on hd (synth T z).continuous F.continuous eq)
  · apply solid hA (‖pairL z‖ * ‖B φ‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i
    change ‖pairL z (T (r φ (ψ i)))‖ ≤ _
    rw [← he]
    have hrow : ‖T (l (ψ i) φ)‖ = ‖a i‖ * ‖B φ‖ := by
      apply singleLine _ _ _ (fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
      · intro j
        simp [hT,hψ]
      · rintro ⟨k,m⟩ h
        have ne : k ≠ i := fun e => h ⟨m,Prod.ext e.symm rfl⟩
        simp [hT,hψ,ne]
    refine ((pairL z).le_opNorm _).trans (le_of_eq ?_)
    rw [hrow]
    ring
  · apply solid hB (‖pairL z‖ * ‖A φ‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro j
    change ‖pairL z (T (l φ (ψ j)))‖ ≤ _
    have hcol : ‖T (l φ (ψ j))‖ = ‖b j‖ * ‖A φ‖ := by
      apply singleLine _ _ _ (fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)
      · intro i
        simp [hT,hψ',mul_comm]
      · rintro ⟨k,m⟩ h
        have ne : m ≠ j := fun e => h ⟨k,Prod.ext rfl e.symm⟩
        simp [hT,hψ',ne]
    refine ((pairL z).le_opNorm _).trans (le_of_eq ?_)
    rw [hcol]
    ring
