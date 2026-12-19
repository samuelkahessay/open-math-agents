import OMAReductions.R_mo_119134_R1_H2_R1
import Mathlib

open Filter Topology Finset

namespace Mo119134H2R1H2
noncomputable section

def F (s : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (2 * k + s) / ((2 : ℂ) ^ (2 * k + s) * (k.factorial : ℂ) * ((k + s).factorial : ℂ))

def a0 (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (k.factorial : ℝ))

def a1 (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))

def J0 (t : ℝ) : ℝ := ∑' k : ℕ, a0 k t
def J1 (t : ℝ) : ℝ := ∑' k : ℕ, a1 k t

lemma fact_sq_ge_fact (k : ℕ) : k.factorial ≤ k.factorial * k.factorial :=
  Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)

lemma bound_denom0 (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  nlinarith

lemma bound_denom1 (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) * ((k + 1).factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  nlinarith

lemma abs_a0_le (k : ℕ) {t R : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |a0 k t| ≤ (R ^ 2) ^ k / (k.factorial : ℝ) := by
  unfold a0
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (k.factorial : ℝ))]
  have hpow : |t| ^ (2 * k) ≤ (R ^ 2) ^ k := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg t) ht (2 * k)
  have hden : (k.factorial : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) * (k.factorial : ℝ) := by
    have hb := bound_denom0 k
    nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
  exact div_le_div₀ (pow_nonneg (sq_nonneg R) k) hpow (by positivity) hden

lemma abs_a1_le (k : ℕ) {t R : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) :
    |a1 k t| ≤ R * ((R ^ 2) ^ k / (k.factorial : ℝ)) := by
  unfold a1
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))]
  have hpow : |t| ^ (2 * k + 1) ≤ R * (R ^ 2) ^ k := by
    rw [pow_succ, mul_comm (|t| ^ (2 * k)), ← pow_mul]
    exact mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg t) ht (2 * k)) (by positivity) hR
  have hden : (k.factorial : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
    have hb := bound_denom1 k
    nlinarith [show (0 : ℝ) < (k.factorial : ℝ) by positivity]
  rw [← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg hR (pow_nonneg (sq_nonneg R) k)) hpow (by positivity) hden

lemma summable_a0 (t : ℝ) : Summable (fun k => a0 k t) := by
  refine Summable.of_norm_bounded (g := fun k => ((|t| ^ 2) ^ k / (k.factorial : ℝ)))
    (Real.summable_pow_div_factorial (|t| ^ 2)) fun k => ?_
  rw [Real.norm_eq_abs]
  exact abs_a0_le k (abs_nonneg t) le_rfl

lemma summable_a1 (t : ℝ) : Summable (fun k => a1 k t) := by
  refine Summable.of_norm_bounded (g := fun k => |t| * (((|t| ^ 2) ^ k / (k.factorial : ℝ))))
    ((Real.summable_pow_div_factorial (|t| ^ 2)).mul_left |t|) fun k => ?_
  rw [Real.norm_eq_abs]
  exact abs_a1_le k (abs_nonneg t) le_rfl

lemma F0_imag (t : ℝ) : F 0 (Complex.I * (t : ℂ)) = (J0 t : ℂ) := by
  unfold F J0
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  unfold a0
  push_cast
  rw [Nat.add_zero, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, Nat.add_zero]

lemma F1_imag (t : ℝ) : F 1 (Complex.I * (t : ℂ)) = Complex.I * (J1 t : ℂ) := by
  unfold F J1
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  unfold a1
  push_cast
  rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
  ring

lemma hasDerivAt_tsum_local {f f' : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (t : ℝ) (hf_sum : ∀ s, |s - t| ≤ 1 → Summable (fun k => f k s))
    (hderiv : ∀ k s, |s - t| ≤ 1 → HasDerivAt (f k) (f' k s) s)
    (hbound : ∀ k s, |s - t| ≤ 1 → |f' k s| ≤ M k) :
    HasDerivAt (fun s => ∑' k, f k s) (∑' k, f' k t) t := by
  have hM_nn : ∀ k, 0 ≤ M k := fun k =>
    le_trans (abs_nonneg _) (hbound k t (by simp))
  have hf'_sum : Summable (fun k => f' k t) :=
    Summable.of_norm_bounded hM fun k => by
      rw [Real.norm_eq_abs]; exact hbound k t (by simp)
  rw [hasDerivAt_iff_tendsto_slope]
  let g : ℝ → ℕ → ℝ := fun s k => if |s - t| ≤ 1 then (s - t)⁻¹ * (f k s - f k t) else f' k t
  have hlim_k : ∀ k, Tendsto (fun s => g s k) (𝓝[≠] t) (𝓝 (f' k t)) := by
    intro k
    have hd := (hasDerivAt_iff_tendsto_slope.mp (hderiv k t (by simp)))
    refine hd.congr' ?_
    have hball : Metric.ball t 1 ∈ 𝓝[≠] t :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t zero_lt_one)
    filter_upwards [hball] with s hs
    have hle : |s - t| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using hs)
    simp [g, slope_def_field, div_eq_inv_mul, hle]
  have hdom : ∀ᶠ s in 𝓝[≠] t, ∀ k, ‖g s k‖ ≤ M k := by
    refine Eventually.of_forall fun s k => ?_
    rw [Real.norm_eq_abs]
    dsimp only [g]
    split_ifs with hle
    · by_cases hst : s = t
      · subst hst; simp [hM_nn k]
      · have hsub : Set.uIcc t s ⊆ {u | |u - t| ≤ 1} := by
          intro u hu
          change |u - t| ≤ 1
          rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_le]; constructor <;> linarith [abs_le.mp hle]
          · rw [abs_le]; constructor <;> linarith [abs_le.mp hle]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := f k) (f' := f' k) (C := M k)
          (fun u hu => (hderiv k u (hsub hu)).hasDerivWithinAt)
          (fun u hu => by rw [Real.norm_eq_abs]; exact hbound k u (hsub hu))
          (convex_uIcc t s) Set.left_mem_uIcc Set.right_mem_uIcc
        simp only [Real.norm_eq_abs] at hmvt
        rw [abs_mul, abs_inv]
        have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
        calc |s - t|⁻¹ * |f k s - f k t|
            ≤ |s - t|⁻¹ * (M k * |s - t|) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hpos.le)
          _ = M k := by field_simp
    · exact hbound k t (by simp)
  have htsum := tendsto_tsum_of_dominated_convergence hM hlim_k hdom
  refine htsum.congr' ?_
  have hball : Metric.ball t 1 ∈ 𝓝[≠] t :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t zero_lt_one)
  filter_upwards [hball] with s hs
  have hle : |s - t| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using hs)
  simp only [g, if_pos hle, slope_def_field, div_eq_inv_mul]
  rw [tsum_mul_left, (hf_sum s hle).tsum_sub (hf_sum t (by simp))]

lemma hasDerivAt_a0_zero (s : ℝ) : HasDerivAt (a0 0) 0 s := by
  have heq : a0 0 = fun _ => (1 : ℝ) := by
    funext u; simp [a0]
  rw [heq]
  exact hasDerivAt_const s 1

lemma hasDerivAt_a0_succ (k : ℕ) (s : ℝ) : HasDerivAt (a0 (k + 1)) (-a1 k s) s := by
  unfold a0 a1
  let c : ℝ := (-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ))
  have hd : HasDerivAt (fun u : ℝ => c * u ^ (2 * (k + 1)))
      (c * (((2 * (k + 1) : ℕ) : ℝ) * s ^ (2 * (k + 1) - 1))) s :=
    (hasDerivAt_pow (2 * (k + 1)) s).const_mul c
  convert hd using 1
  · funext u; dsimp [c]; ring
  · dsimp [c]
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hpow2 : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
    rw [hsub, hpow2, pow_succ (-1 : ℝ) k, Nat.factorial_succ k]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp <;> ring

lemma hasDerivAt_J0 (t : ℝ) : HasDerivAt J0 (-J1 t) t := by
  let R : ℝ := |t| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f' : ℕ → ℝ → ℝ := fun k s => match k with | 0 => 0 | m + 1 => -a1 m s
  let M : ℕ → ℝ := fun k => match k with
    | 0 => 0
    | m + 1 => R * ((R ^ 2) ^ m / (m.factorial : ℝ))
  have hM : Summable M := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hd := hasDerivAt_tsum_local (f := a0) (f' := f') hM t
    (fun s _ => summable_a0 s)
    (fun k s _ => by
      cases k with
      | zero => exact hasDerivAt_a0_zero s
      | succ m => exact hasDerivAt_a0_succ m s)
    (fun k s hs => by
      have hsR : |s| ≤ R := by
        dsimp [R]; linarith [abs_sub_abs_le_abs_sub s t]
      cases k with
      | zero => simp [f', M]
      | succ m =>
        simp only [f', M, abs_neg]
        exact abs_a1_le m hR hsR)
  have hsum_eq : (∑' k, f' k t) = -J1 t := by
    have hsf : Summable (fun k => f' k t) :=
      Summable.of_norm_bounded hM fun k => by
        rw [Real.norm_eq_abs]
        cases k with
        | zero => simp [f', M]
        | succ m =>
          simp only [f', M, abs_neg]
          exact abs_a1_le m hR (by dsimp [R]; linarith)
    rw [hsf.tsum_eq_zero_add]
    simp only [f', zero_add]
    unfold J1
    rw [← tsum_neg]
  rwa [hsum_eq] at hd

lemma hasDerivAt_sa1 (k : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => u * a1 k u) (s * a0 k s) s := by
  unfold a1 a0
  let c : ℝ := (-1 : ℝ) ^ k / ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  have hd : HasDerivAt (fun u : ℝ => c * u ^ (2 * k + 2))
      (c * (((2 * k + 2 : ℕ) : ℝ) * s ^ (2 * k + 1))) s := by
    simpa using (hasDerivAt_pow (2 * k + 2) s).const_mul c
  convert hd using 1
  · funext u; dsimp [c]
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    ring
  · dsimp [c]
    rw [pow_succ (2 : ℝ) (2 * k), pow_succ s (2 * k), Nat.factorial_succ k]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp <;> ring

lemma hasDerivAt_mul_J1 (t : ℝ) : HasDerivAt (fun s => s * J1 s) (t * J0 t) t := by
  let R : ℝ := |t| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let M : ℕ → ℝ := fun k => R * ((R ^ 2) ^ k / (k.factorial : ℝ))
  have hM : Summable M := (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
  have hd := hasDerivAt_tsum_local (f := fun k s => s * a1 k s) (f' := fun k s => s * a0 k s) hM t
    (fun s _ => (summable_a1 s).mul_left s)
    (fun k s _ => hasDerivAt_sa1 k s)
    (fun k s hs => by
      have hsR : |s| ≤ R := by dsimp [R]; linarith [abs_sub_abs_le_abs_sub s t]
      rw [abs_mul]
      exact mul_le_mul hsR (abs_a0_le k hR hsR) (abs_nonneg _) hR)
  have hfun : (fun s => ∑' k, s * a1 k s) = fun s => s * J1 s := by
    funext s; unfold J1; exact tsum_mul_left
  have hrhs : (∑' k, t * a0 k t) = t * J0 t := by
    unfold J0; exact tsum_mul_left
  rwa [hfun, hrhs] at hd

lemma hasDerivAt_J1 {t : ℝ} (ht : t ≠ 0) : HasDerivAt J1 (J0 t - J1 t / t) t := by
  have hdiv : HasDerivAt (fun s : ℝ => s * J1 s / s)
      ((t * J0 t * t - t * J1 t * 1) / t ^ 2) t :=
    (hasDerivAt_mul_J1 t).div (hasDerivAt_id t) ht
  have hfun : (fun s : ℝ => s * J1 s / s) =ᶠ[𝓝 t] J1 := by
    filter_upwards [compl_singleton_mem_nhds ht] with s hs
    exact mul_div_cancel_left₀ (J1 s) hs
  refine (hdiv.congr_of_eventuallyEq hfun.symm).congr_deriv ?_
  field_simp [ht] <;> ring

def W (t : ℝ) : ℝ := t * (J0 t ^ 2 + J1 t ^ 2)
def G (t : ℝ) : ℝ := W t - J0 t * J1 t

lemma hasDerivAt_W {t : ℝ} (ht : t ≠ 0) : HasDerivAt W (J0 t ^ 2 - J1 t ^ 2) t := by
  have h0 : HasDerivAt (fun s => J0 s ^ 2) (((2 : ℕ) : ℝ) * J0 t ^ (2 - 1) * (-J1 t)) t :=
    (hasDerivAt_J0 t).pow 2
  have h1 : HasDerivAt (fun s => J1 s ^ 2) (((2 : ℕ) : ℝ) * J1 t ^ (2 - 1) * (J0 t - J1 t / t)) t :=
    (hasDerivAt_J1 ht).pow 2
  have hd : HasDerivAt W
      (1 * (J0 t ^ 2 + J1 t ^ 2) +
        t * (((2 : ℕ) : ℝ) * J0 t ^ (2 - 1) * (-J1 t) +
          ((2 : ℕ) : ℝ) * J1 t ^ (2 - 1) * (J0 t - J1 t / t))) t :=
    (hasDerivAt_id t).mul (h0.add h1)
  refine hd.congr_deriv ?_
  norm_num
  field_simp [ht] <;> ring

lemma hasDerivAt_G {t : ℝ} (ht : t ≠ 0) : HasDerivAt G (J0 t * J1 t / t) t := by
  have hw : HasDerivAt W (J0 t ^ 2 - J1 t ^ 2) t := hasDerivAt_W ht
  have hp : HasDerivAt (fun s => J0 s * J1 s) (-J1 t * J1 t + J0 t * (J0 t - J1 t / t)) t :=
    (hasDerivAt_J0 t).mul (hasDerivAt_J1 ht)
  have hd : HasDerivAt G ((J0 t ^ 2 - J1 t ^ 2) - (-J1 t * J1 t + J0 t * (J0 t - J1 t / t))) t :=
    hw.sub hp
  refine hd.congr_deriv ?_
  field_simp [ht] <;> ring

lemma abs_mul_le_half_W {t : ℝ} (ht : 0 < t) : |J0 t * J1 t| ≤ W t / (2 * t) := by
  unfold W
  have hsq : 2 * |J0 t * J1 t| ≤ J0 t ^ 2 + J1 t ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|J0 t| - |J1 t|), sq_abs (J0 t), sq_abs (J1 t)]
  rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
  have hmul := mul_le_mul_of_nonneg_left hsq ht.le
  linarith

lemma W_G_bounds {t : ℝ} (ht : 1 ≤ t) : W t / 2 ≤ G t ∧ G t ≤ (3 / 2) * W t := by
  have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hW : 0 ≤ W t := by unfold W; positivity
  have habs := abs_mul_le_half_W hpos
  have hle : W t / (2 * t) ≤ W t / 2 :=
    div_le_div_of_nonneg_left hW (by norm_num) (by linarith)
  have h1 := (abs_le.mp (habs.trans hle))
  unfold G
  constructor <;> linarith

lemma G_deriv_bounds {t : ℝ} (ht : 1 ≤ t) : |J0 t * J1 t / t| ≤ G t / t ^ 2 := by
  have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [abs_div, abs_of_pos hpos]
  have habs := abs_mul_le_half_W hpos
  have hWG := (W_G_bounds ht).1
  calc |J0 t * J1 t| / t ≤ (W t / (2 * t)) / t :=
        div_le_div_of_nonneg_right habs hpos.le
    _ = (W t / 2) / t ^ 2 := by field_simp <;> ring
    _ ≤ G t / t ^ 2 := div_le_div_of_nonneg_right hWG (sq_nonneg t)

lemma J0_one_pos : 0 < J0 1 := by
  have hsum : Summable (fun k => a0 k 1) := summable_a0 1
  have hsplit := hsum.tsum_eq_zero_add
  change J0 1 = a0 0 1 + ∑' k : ℕ, a0 (k + 1) 1 at hsplit
  have ha0 : a0 0 1 = 1 := by simp [a0]
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hle_k : ∀ k : ℕ, |a0 (k + 1) 1| ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    intro k
    unfold a0
    rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, one_pow, abs_one,
        abs_of_pos (by positivity), one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : ((4 : ℝ) ^ (k + 1)) = (2 : ℝ) ^ (2 * (k + 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ) := by
      have : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      nlinarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) by positivity]
  have htail_sum : Summable (fun k : ℕ => a0 (k + 1) 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have habs_sum : Summable (fun k : ℕ => |a0 (k + 1) 1|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle_k hgeom
  have htsum_le : |∑' k : ℕ, a0 (k + 1) 1| ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) := by
    calc |∑' k : ℕ, a0 (k + 1) 1|
        = ‖∑' k : ℕ, a0 (k + 1) 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖a0 (k + 1) 1‖ := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs_sum)
      _ = ∑' k : ℕ, |a0 (k + 1) 1| := tsum_congr fun _ => Real.norm_eq_abs _
      _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) := habs_sum.tsum_le_tsum hle_k hgeom
  have hgeom_val : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    have h0 := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have h1 := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).tsum_eq_zero_add
    rw [h0, pow_zero] at h1
    linarith
  rw [hgeom_val] at htsum_le
  have hneg := (abs_le.mp htsum_le).1
  rw [hsplit, ha0]
  linarith

lemma G_one_pos : 0 < G 1 := by
  have hW1 : 0 < W 1 := by
    unfold W
    nlinarith [J0_one_pos, sq_nonneg (J1 1)]
  linarith [(W_G_bounds le_rfl).1]

lemma W_uniform_bounds :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ c1 ≤ c2 ∧ ∀ t : ℝ, 1 ≤ t → c1 ≤ W t ∧ W t ≤ c2 := by
  let gLow : ℝ → ℝ := fun t => G t * Real.exp (-t⁻¹)
  let gHigh : ℝ → ℝ := fun t => G t * Real.exp (t⁻¹)
  have hLow_mono : MonotoneOn gLow (Set.Ici 1) := by
    have hd : ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivAt gLow (Real.exp (-t⁻¹) * (J0 t * J1 t / t + G t / t ^ 2)) t := by
      intro t ht
      have hne : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      refine ((hasDerivAt_G hne).mul ((hasDerivAt_inv hne).neg.exp)).congr_deriv ?_
      simp only [div_eq_mul_inv, Pi.neg_apply]
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht1 : 1 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hd t (interior_subset ht)).deriv]
    have hb := (abs_le.mp (G_deriv_bounds ht1)).1
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hHigh_anti : AntitoneOn gHigh (Set.Ici 1) := by
    have hd : ∀ t ∈ Set.Ici (1 : ℝ),
        HasDerivAt gHigh (Real.exp (t⁻¹) * (J0 t * J1 t / t - G t / t ^ 2)) t := by
      intro t ht
      have hne : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      refine ((hasDerivAt_G hne).mul ((hasDerivAt_inv hne).exp)).congr_deriv ?_
      simp only [div_eq_mul_inv]
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht1 : 1 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hd t (interior_subset ht)).deriv]
    have hb := (abs_le.mp (G_deriv_bounds ht1)).2
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  refine ⟨(2 / 3) * (G 1 * Real.exp (-1)), 2 * (G 1 * Real.exp 1), ?_, ?_, ?_⟩
  · exact mul_pos (by norm_num) (mul_pos G_one_pos (Real.exp_pos _))
  · have hle : Real.exp (-1 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    nlinarith [G_one_pos, Real.exp_pos (-1 : ℝ)]
  · intro t ht
    have h1mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hL := hLow_mono h1mem ht ht
    have hH := hHigh_anti h1mem ht ht
    dsimp [gLow, gHigh] at hL hH
    rw [inv_one] at hL hH
    have hexp_le1 : Real.exp (-t⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp_ge1 : 1 ≤ Real.exp (t⁻¹) :=
      Real.one_le_exp (by positivity)
    have hG_ge : G 1 * Real.exp (-1) ≤ G t := by
      have hGt_nn : 0 ≤ G t := by
        have := mul_pos G_one_pos (Real.exp_pos (-1))
        have hpos : 0 < Real.exp (-t⁻¹) := Real.exp_pos _
        nlinarith
      calc G 1 * Real.exp (-1) ≤ G t * Real.exp (-t⁻¹) := hL
        _ ≤ G t * 1 := mul_le_mul_of_nonneg_left hexp_le1 hGt_nn
        _ = G t := mul_one _
    have hG_le : G t ≤ G 1 * Real.exp 1 := by
      have hGt_nn : 0 ≤ G t := le_trans (mul_nonneg G_one_pos.le (Real.exp_pos _).le) hG_ge
      calc G t = G t * 1 := (mul_one _).symm
        _ ≤ G t * Real.exp (t⁻¹) := mul_le_mul_of_nonneg_left hexp_ge1 hGt_nn
        _ ≤ G 1 * Real.exp 1 := hH
    have hWG := W_G_bounds ht
    constructor <;> linarith

lemma exists_zero_J0 (T : ℝ) (hT : 2 ≤ T) : ∃ t ≥ T, J0 t = 0 := by
  by_contra hno
  push Not at hno
  let g : ℝ → ℝ := fun t => Real.arctan (J1 t / J0 t) - t / 2
  have hd : ∀ t ∈ Set.Icc T (T + 9),
      HasDerivAt g ((1 + (J1 t / J0 t) ^ 2 - (J1 t / J0 t) / t) / (1 + (J1 t / J0 t) ^ 2) - 1 / 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hJ0 : J0 t ≠ 0 := hno t ht.1
    have hq : HasDerivAt (fun x => J1 x / J0 x)
        (((J0 t - J1 t / t) * J0 t - J1 t * (-J1 t)) / J0 t ^ 2) t :=
      (hasDerivAt_J1 ht0).div (hasDerivAt_J0 t) hJ0
    have ha : HasDerivAt (fun x => Real.arctan (J1 x / J0 x))
        (1 / (1 + (J1 t / J0 t) ^ 2) *
          (((J0 t - J1 t / t) * J0 t - J1 t * (-J1 t)) / J0 t ^ 2)) t :=
      hq.arctan
    have hb : HasDerivAt (fun x => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const (2 : ℝ)
    have hden : 1 + (J1 t / J0 t) ^ 2 ≠ 0 := by positivity
    have hderiv_eq : 1 / (1 + (J1 t / J0 t) ^ 2) *
        (((J0 t - J1 t / t) * J0 t - J1 t * (-J1 t)) / J0 t ^ 2) - 1 / 2 =
        (1 + (J1 t / J0 t) ^ 2 - (J1 t / J0 t) / t) / (1 + (J1 t / J0 t) ^ 2) - 1 / 2 := by
      field_simp [hJ0, ht0, hden]
      ring
    exact hderiv_eq ▸ (ha.sub hb : HasDerivAt g _ t)
  have hmono : MonotoneOn g (Set.Icc T (T + 9)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc T (T + 9))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc T (T + 9) := interior_subset ht
    rw [(hd t htI).deriv]
    have ht2 : 2 ≤ t := le_trans hT htI.1
    set y : ℝ := J1 t / J0 t
    have hpos_den : 0 < 1 + y ^ 2 := by positivity
    have hnum : (1 / 2) * (1 + y ^ 2) ≤ 1 + y ^ 2 - y / t := by
      have ht0 : t ≠ 0 := by linarith
      have ht2_pos : 0 < t ^ 2 := by positivity
      have hsq : 0 ≤ (t * y - 1) ^ 2 := sq_nonneg _
      have ht_sq : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have hident : t ^ 2 * (1 + y ^ 2 - y / t - (1 / 2) * (1 + y ^ 2)) =
          (1 / 2) * (t * y - 1) ^ 2 + (1 / 2) * (t ^ 2 - 1) := by
        field_simp [ht0]
        ring
      have hprod : 0 ≤ t ^ 2 * (1 + y ^ 2 - y / t - (1 / 2) * (1 + y ^ 2)) := by
        rw [hident]; linarith
      by_contra hlt
      have hneg : t ^ 2 * (1 + y ^ 2 - y / t - (1 / 2) * (1 + y ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg ht2_pos (by linarith)
      linarith
    have hdiv : 1 / 2 ≤ (1 + y ^ 2 - y / t) / (1 + y ^ 2) :=
      (le_div_iff₀ hpos_den).mpr hnum
    linarith
  have hle := hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [g] at hle
  have hlt1 : Real.arctan (J1 (T + 9) / J0 (T + 9)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hgt1 : -(Real.pi / 2) < Real.arctan (J1 T / J0 T) := Real.neg_pi_div_two_lt_arctan _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith

lemma exists_zero_J1 (T : ℝ) (hT : 2 ≤ T) : ∃ t ≥ T, J1 t = 0 := by
  by_contra hno
  push Not at hno
  let g : ℝ → ℝ := fun t => Real.arctan (-J0 t / J1 t) - t / 2
  have hd : ∀ t ∈ Set.Icc T (T + 9),
      HasDerivAt g ((1 + (-J0 t / J1 t) ^ 2 + (-J0 t / J1 t) / t) / (1 + (-J0 t / J1 t) ^ 2) - 1 / 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hJ1 : J1 t ≠ 0 := hno t ht.1
    have hq : HasDerivAt (fun x => -J0 x / J1 x)
        ((-(-J1 t) * J1 t - (-J0 t) * (J0 t - J1 t / t)) / J1 t ^ 2) t :=
      (hasDerivAt_J0 t).neg.div (hasDerivAt_J1 ht0) hJ1
    have ha : HasDerivAt (fun x => Real.arctan (-J0 x / J1 x))
        (1 / (1 + (-J0 t / J1 t) ^ 2) *
          ((-(-J1 t) * J1 t - (-J0 t) * (J0 t - J1 t / t)) / J1 t ^ 2)) t :=
      hq.arctan
    have hb : HasDerivAt (fun x => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const (2 : ℝ)
    have hden : 1 + (-J0 t / J1 t) ^ 2 ≠ 0 := by positivity
    have hderiv_eq : 1 / (1 + (-J0 t / J1 t) ^ 2) *
        ((-(-J1 t) * J1 t - (-J0 t) * (J0 t - J1 t / t)) / J1 t ^ 2) - 1 / 2 =
        (1 + (-J0 t / J1 t) ^ 2 + (-J0 t / J1 t) / t) / (1 + (-J0 t / J1 t) ^ 2) - 1 / 2 := by
      field_simp [hJ1, ht0, hden]
      ring
    exact hderiv_eq ▸ (ha.sub hb : HasDerivAt g _ t)
  have hmono : MonotoneOn g (Set.Icc T (T + 9)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc T (T + 9))
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have htI : t ∈ Set.Icc T (T + 9) := interior_subset ht
    rw [(hd t htI).deriv]
    have ht2 : 2 ≤ t := le_trans hT htI.1
    set y : ℝ := -J0 t / J1 t
    have hpos_den : 0 < 1 + y ^ 2 := by positivity
    have hnum : (1 / 2) * (1 + y ^ 2) ≤ 1 + y ^ 2 + y / t := by
      have ht0 : t ≠ 0 := by linarith
      have ht2_pos : 0 < t ^ 2 := by positivity
      have hsq : 0 ≤ (t * y + 1) ^ 2 := sq_nonneg _
      have ht_sq : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have hident : t ^ 2 * (1 + y ^ 2 + y / t - (1 / 2) * (1 + y ^ 2)) =
          (1 / 2) * (t * y + 1) ^ 2 + (1 / 2) * (t ^ 2 - 1) := by
        field_simp [ht0]
        ring
      have hprod : 0 ≤ t ^ 2 * (1 + y ^ 2 + y / t - (1 / 2) * (1 + y ^ 2)) := by
        rw [hident]; linarith
      by_contra hlt
      have hneg : t ^ 2 * (1 + y ^ 2 + y / t - (1 / 2) * (1 + y ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg ht2_pos (by linarith)
      linarith
    have hdiv : 1 / 2 ≤ (1 + y ^ 2 + y / t) / (1 + y ^ 2) :=
      (le_div_iff₀ hpos_den).mpr hnum
    linarith
  have hle := hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [g] at hle
  have hlt1 : Real.arctan (-J0 (T + 9) / J1 (T + 9)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hgt1 : -(Real.pi / 2) < Real.arctan (-J0 T / J1 T) := Real.neg_pi_div_two_lt_arctan _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith

def xi : ℂ := ((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)

lemma xi_sq : xi ^ 2 = -Complex.I := by
  unfold xi
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hnum : ((1 : ℂ) - Complex.I) ^ 2 = -2 * Complex.I := by
    calc ((1 : ℂ) - Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
  rw [hnum]
  push_cast
  ring

lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have : xi ^ 2 = 0 := by rw [h]; ring
  rw [xi_sq] at this
  exact Complex.I_ne_zero (neg_eq_zero.mp this)

def xOf (t : ℝ) : ℂ := xi / (Real.sqrt t : ℂ)

lemma xOf_ne_zero {t : ℝ} (ht : 0 < t) : xOf t ≠ 0 :=
  div_ne_zero xi_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')

lemma xOf_sq_inv {t : ℝ} (ht : 0 < t) : ((xOf t) ^ 2)⁻¹ = Complex.I * (t : ℂ) := by
  unfold xOf
  rw [div_pow, xi_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.le, inv_div]
  have hinv : (t : ℂ) / (-Complex.I) = Complex.I * (t : ℂ) := by
    apply (div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)).mpr
    exact (calc Complex.I * (t : ℂ) * (-Complex.I) = -(Complex.I ^ 2) * (t : ℂ) := by ring
      _ = (t : ℂ) := by rw [Complex.I_sq]; ring).symm
  exact hinv

lemma norm_exp_imag (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

lemma solve_case (j : Bool) :
    ∃ (x : ℕ → ℂ) (e c : ℂ), e ≠ 0 ∧ c ≠ 0 ∧
      (∀ n, x n ≠ 0) ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun n => Complex.exp ((x n) ^ 2)⁻¹) atTop (𝓝 e) ∧
      Tendsto (fun n => F 0 ((x n) ^ 2)⁻¹ / x n) atTop (𝓝 (if j then 0 else c)) ∧
      Tendsto (fun n => F 1 ((x n) ^ 2)⁻¹ / x n) atTop (𝓝 (if j then c else 0)) := by
  obtain ⟨c1, c2, hc1, _, hW⟩ := W_uniform_bounds
  have hex : ∀ n : ℕ, ∃ t : ℝ, ((n : ℝ) + 2) ≤ t ∧ (if j then J0 t = 0 else J1 t = 0) := by
    intro n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    cases j
    · simpa using exists_zero_J1 ((n : ℝ) + 2) hn2
    · simpa using exists_zero_J0 ((n : ℝ) + 2) hn2
  choose t ht_ge ht_zero using hex
  have ht_pos : ∀ n, 0 < t n := fun n => lt_of_lt_of_le (by positivity) (ht_ge n)
  have ht_ge1 : ∀ n, 1 ≤ t n := fun n => le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (ht_ge n)
  let y : ℕ → ℂ := fun n => xOf (t n)
  let Eseq : ℕ → ℂ := fun n => Complex.exp (Complex.I * (t n : ℂ))
  let Cseq : ℕ → ℂ := fun n =>
    if j then F 1 (Complex.I * (t n : ℂ)) / y n else F 0 (Complex.I * (t n : ℂ)) / y n
  have hxi_pos : 0 < ‖xi‖ := norm_pos_iff.mpr xi_ne_zero
  have hC_norm : ∀ n, Real.sqrt c1 / ‖xi‖ ≤ ‖Cseq n‖ ∧ ‖Cseq n‖ ≤ Real.sqrt c2 / ‖xi‖ := by
    intro n
    have hWn := hW (t n) (ht_ge1 n)
    have hzn := ht_zero n
    have hsq_eq : ‖Cseq n‖ = Real.sqrt (W (t n)) / ‖xi‖ := by
      cases j
      · simp only [Cseq, Bool.false_eq_true, ite_false] at hzn ⊢
        rw [F0_imag, norm_div, Complex.norm_real, Real.norm_eq_abs]
        unfold y xOf
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr (ht_pos n)), div_div_eq_mul_div]
        congr 1
        unfold W
        rw [hzn, zero_pow two_ne_zero, add_zero, Real.sqrt_mul (ht_pos n).le, Real.sqrt_sq_eq_abs, mul_comm]
      · simp only [Cseq, ite_true] at hzn ⊢
        rw [F1_imag, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        unfold y xOf
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr (ht_pos n)), div_div_eq_mul_div]
        congr 1
        unfold W
        rw [hzn, zero_pow two_ne_zero, zero_add, Real.sqrt_mul (ht_pos n).le, Real.sqrt_sq_eq_abs, mul_comm]
    rw [hsq_eq]
    exact ⟨div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hWn.1) hxi_pos.le,
           div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hWn.2) hxi_pos.le⟩
  let Kset : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 (Real.sqrt c2 / ‖xi‖)
  have hK_comp : IsCompact Kset := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 _)
  have hmem : ∀ n, (Eseq n, Cseq n) ∈ Kset := by
    intro n
    refine ⟨?_, ?_⟩
    · simp [Eseq, Metric.mem_closedBall, dist_zero_right]
    · simp [Metric.mem_closedBall, dist_zero_right, (hC_norm n).2]
  obtain ⟨⟨e, c⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem
  have he_lim : Tendsto (Eseq ∘ φ) atTop (𝓝 e) := (continuous_fst.tendsto _).comp hφ_lim
  have hc_lim : Tendsto (Cseq ∘ φ) atTop (𝓝 c) := (continuous_snd.tendsto _).comp hφ_lim
  have he_norm : ‖e‖ = 1 := by
    have hn : Tendsto (fun n => ‖(Eseq ∘ φ) n‖) atTop (𝓝 ‖e‖) := he_lim.norm
    have hc1' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have heq_fn : (fun n => ‖(Eseq ∘ φ) n‖) = fun _ => (1 : ℝ) := by
      funext n; exact norm_exp_imag (t (φ n))
    rw [heq_fn] at hn
    exact tendsto_nhds_unique hn hc1'
  have he_ne : e ≠ 0 := fun h => by rw [h, norm_zero] at he_norm; norm_num at he_norm
  have hc_low : Real.sqrt c1 / ‖xi‖ ≤ ‖c‖ :=
    ge_of_tendsto hc_lim.norm (Eventually.of_forall fun n => (hC_norm (φ n)).1)
  have hc_ne : c ≠ 0 := by
    have hpos : 0 < Real.sqrt c1 / ‖xi‖ := div_pos (Real.sqrt_pos.mpr hc1) hxi_pos
    intro h
    rw [h, norm_zero] at hc_low
    linarith
  let x : ℕ → ℂ := fun n => y (φ n)
  have hx_ne : ∀ n, x n ≠ 0 := fun n => xOf_ne_zero (ht_pos (φ n))
  have hx_sq : ∀ n, ((x n) ^ 2)⁻¹ = Complex.I * (t (φ n) : ℂ) :=
    fun n => xOf_sq_inv (ht_pos (φ n))
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => ‖xi‖ / Real.sqrt ((n : ℝ) + 2))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · dsimp only [x, y, xOf]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (ht_pos (φ n)))]
      have hle_n : (n : ℝ) + 2 ≤ t (φ n) := by
        have h1 : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
        linarith [ht_ge (φ n)]
      exact div_le_div_of_nonneg_left hxi_pos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hle_n)
    · have ht_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ht_atTop
      simpa using tendsto_const_nhds.div_atTop hsqrt_atTop
  refine ⟨x, e, c, he_ne, hc_ne, hx_ne, hx_lim, ?_, ?_, ?_⟩
  · refine he_lim.congr fun n => ?_
    dsimp [Eseq]; rw [hx_sq n]
  · cases j
    · simp only [Bool.false_eq_true, ite_false]
      refine hc_lim.congr fun n => ?_
      dsimp [Cseq, x]; rw [hx_sq n]
    · simp only [ite_true]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hx_sq n, F0_imag]
      have hz := ht_zero (φ n)
      simp only [ite_true] at hz
      simp [hz]
  · cases j
    · simp only [Bool.false_eq_true, ite_false]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hx_sq n, F1_imag]
      have hz := ht_zero (φ n)
      simp only [Bool.false_eq_true, ite_false] at hz
      simp [hz]
    · simp only [ite_true]
      refine hc_lim.congr fun n => ?_
      dsimp [Cseq, x]; rw [hx_sq n]

end
end Mo119134H2R1H2

theorem OMA.solution : OMA.R_mo_119134_R1_H2_R1.H2 := by
  unfold OMA.R_mo_119134_R1_H2_R1.H2
  exact Mo119134H2R1H2.solve_case
