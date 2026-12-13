import OMAStatements.S_mo_467392
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Single Fourier modes force the adjoint to have the conjugate symbol.
Summing coordinate inner products proves the converse on the full domain.
There can be no cancellation of unbounded multipliers in the domain
calculation since the transport symbol is imaginary and the other is real.
Finally the two test frequencies are 1 and 2, with rates −1 and 8.
-/

namespace SpinodalDecomposition

open OMA.S_mo_467392
open scoped ComplexConjugate

noncomputable section

def mode (k : ℤ) (x : ℂ) : H := lp.single 2 k x

lemma test_mode (a : ℤ → ℂ) (k : ℤ) :
    (mode k 1, mode k (a k)) ∈ diagonal a := by
  intro j
  change mode k (a k) j = a j * mode k 1 j
  by_cases h : j = k
  · subst j
    simp only [mode, lp.single_apply_self, mul_one]
  simp only [mode, lp.single_apply_ne 2 k _ h, mul_zero]

lemma mode_pair (k : ℤ) (z : ℂ) : inner ℂ (mode k 1) (mode k z) = z := by
  simp [mode, lp.inner_single_left, RCLike.inner_apply]

lemma adjoint (a : ℤ → ℂ) :
    (diagonal a).adjoint = diagonal (fun k => conj (a k)) := by
  ext ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h k
    have e := sub_eq_zero.mp (h _ _ (test_mode a k))
    change y k = conj (a k) * x k
    simpa [mode, lp.inner_single_left, RCLike.inner_apply, mul_comm] using e.symm
  · intro h u v hv
    apply sub_eq_zero.mpr
    change inner ℂ v x = inner ℂ u y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro k
    have ev : v k = a k * u k := hv k
    have ey : y k = conj (a k) * x k := h k
    rw [RCLike.inner_apply, RCLike.inner_apply, ev, ey, map_mul]
    ring

lemma drift_adjoint (c : ℝ) : (diagonal (drift c)).adjoint = diagonal (-drift c) := by
  rw [adjoint]
  congr 1
  funext k
  simp [drift]

lemma spinodal_adjoint : (diagonal spinodal).adjoint = diagonal spinodal := by
  rw [adjoint]
  congr 1
  funext k
  simp only [spinodal, Complex.conj_ofReal]

lemma nonsymmetric {c : ℝ} (hc : c ≠ 0) :
    (diagonal (spatial c)).adjoint ≠ diagonal (spatial c) := by
  rw [adjoint]
  intro he
  have m := test_mode (spatial c) 1
  rw [← he] at m
  have h : mode 1 (spatial c 1) 1 = conj (spatial c 1) * mode 1 1 1 := m 1
  have him := congrArg Complex.im h
  simp [mode, spatial, drift, spinodal] at him
  exact hc (by linarith)

lemma split (c : ℝ) (x y : H) : (x, y) ∈ diagonal (spatial c) ↔
    ∃ v w : H, (x, v) ∈ diagonal (drift c) ∧ (x, w) ∈ diagonal spinodal ∧ y = v + w := by
  constructor
  · intro h
    have e : ∀ k, y k = (drift c k + spinodal k) * x k := h
    have hw : Memℓp (fun k => spinodal k * x k) 2 := by
      refine (lp.memℓp y).mono' ?_
      intro k
      rw [e k, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have le := Complex.abs_re_le_norm (drift c k + spinodal k)
      simpa only [spinodal, drift, Complex.norm_real, Real.norm_eq_abs,
        Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, Complex.ofReal_re,
        neg_zero, zero_add] using le
    let w : H := ⟨fun k => spinodal k * x k, hw⟩
    refine ⟨y - w, w, ?_, fun _ => rfl, (sub_add_cancel y w).symm⟩
    intro k
    change y k - spinodal k * x k = drift c k * x k
    rw [e k, add_mul, add_sub_cancel_right]
  · rintro ⟨v, w, hv, hw, rfl⟩ k
    change v k + w k = (drift c k + spinodal k) * x k
    rw [show v k = drift c k * x k from hv k,
      show w k = spinodal k * x k from hw k, add_mul]

end
end SpinodalDecomposition

open SpinodalDecomposition OMA.S_mo_467392

theorem OMA.solution : type_of% @OMA.S_mo_467392.main := by
  intro c hc
  refine ⟨drift_adjoint c, spinodal_adjoint, nonsymmetric hc, SpinodalDecomposition.split c,
    ⟨_, _, test_mode spinodal 1, ?_⟩, ⟨_, _, test_mode spinodal 2, ?_⟩,
    ⟨_, _, test_mode (spatial c) 1, ?_⟩⟩
  · rw [mode_pair]
    norm_num [spinodal]
  · rw [mode_pair]
    norm_num [spinodal]
  · rintro ⟨v, w, h, hv, hw⟩
    have hneg : (inner ℂ (mode 1 1) (mode 1 (spatial c 1))).re < 0 := by
      rw [mode_pair]
      norm_num [spatial, drift, spinodal]
    rw [h, inner_add_right, Complex.add_re, hv, zero_add] at hneg
    exact hw.not_gt hneg
