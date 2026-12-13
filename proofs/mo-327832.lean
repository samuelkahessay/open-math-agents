import OMAStatements.S_mo_327832
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Module OMA.S_mo_327832

namespace OMA.P_mo_327832

private theorem interpolate {A : Type*} [AddCommGroup A] [Module ℝ A]
    (T : A →ₗ[ℝ] Dual ℝ A) (sk : ∀ x y, T x y = -T y x) (v : Dual ℝ A) :
    (∀ z, T z = 0 → v z = 0) ↔
    ∀ (n : ℕ) (h : Fin n → A), ∃ a, ∀ i, T a (h i) = v (h i) := by
  constructor
  · intro ker n h
    let F : A →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => T.flip (h i))
    let y : Fin n → ℝ := fun i => v (h i)
    suffices hy : y ∈ LinearMap.range F by
      obtain ⟨a,ha⟩ := hy
      exact ⟨a, fun i => congrFun ha i⟩
    by_contra hnot
    obtain ⟨l,hl,hlF⟩ := Submodule.exists_le_ker_of_notMem hnot
    let e := Pi.basisFun ℝ (Fin n)
    let z := ∑ i, l (e i) • h i
    have eval (w : Dual ℝ A) : w z = l (fun i => w (h i)) := by
      have hsum := congrArg l (e.sum_repr (fun i => w (h i)))
      rw [← hsum]
      simp [z, e, mul_comm]
    have hz : T z = 0 := by
      apply LinearMap.ext
      intro a
      have ha : l (F a) = 0 := hlF (LinearMap.mem_range_self F a)
      rw [sk, eval]
      exact (congrArg Neg.neg ha).trans neg_zero
    exact hl ((eval v).symm.trans (ker _ hz))
  · intro h z hz
    obtain ⟨a,ha⟩ := h 1 (fun _ => z)
    have he : T a z = v z := ha 0
    rw [← he, sk, hz, LinearMap.zero_apply, neg_zero]

private theorem descend {A H : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup H] [Module ℝ H] (q : A →ₗ[ℝ] H) (hq : Function.Surjective q)
    (J : A → A → A → ℝ) (hj : IsThreeForm J) :
    (∃! w : H → H → H → ℝ, IsThreeForm w ∧
        ∀ a b c, w (q a) (q b) (q c) = J a b c) ↔
      ∀ a b c, q c = 0 → J a b c = 0 := by
  constructor
  · rintro ⟨w, ⟨hw, he⟩, _⟩ a b c hc
    rw [← he, hc]
    simpa using hw.2.2.2 (q a) (q b) 0 (q c)
  · intro h
    obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
    have hq' (x : H) : q (s x) = x := DFunLike.congr_fun hs x
    have last (a b c : A) : J a b (s (q c)) = J a b c := by
      have hz := h a b (s (q c) + (-1:ℝ) • c) (by simp [hq'])
      rw [hj.2.2.1, hj.2.2.2] at hz
      linarith
    let w (x y z : H) := J (s x) (s y) (s z)
    have he (a b c : A) : w (q a) (q b) (q c) = J a b c := by
      unfold w
      rw [last, hj.1, last, hj.1, last, hj.1]
    refine ⟨w, ⟨?_, he⟩, ?_⟩
    · refine ⟨fun _ _ _ => hj.1 _ _ _, fun _ _ _ => hj.2.1 _ _ _, ?_, ?_⟩
      · intro a b c d
        unfold w
        rw [map_add, hj.2.2.1]
      · intro a b t c
        unfold w
        rw [map_smul, hj.2.2.2]
    · rintro v ⟨_, hv⟩
      funext a b c
      obtain ⟨x,rfl⟩ := hq a
      obtain ⟨y,rfl⟩ := hq b
      obtain ⟨z,rfl⟩ := hq c
      exact (hv x y z).trans (he x y z).symm

end OMA.P_mo_327832

open OMA.P_mo_327832

theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p sk leib
  have alt (a b : A) : X B p a b = -X B p b a := by
    change p (B a b) = -p (B b a)
    rw [sk, map_neg]
  have calcJ (a b c : A) : jac B p a b c =
      p (B a (B b c) - B b (B a c) - B (B a b) c) := by
    unfold jac
    rw [sk c a, sk c (B a b), map_neg, sub_eq_add_neg, sub_eq_add_neg]
  have j (a b c : A) : jac B p a b c =
      commutator B p a b c - X B p (B a b) c := by
    rw [calcJ, map_sub]
    rfl
  have form : IsThreeForm (jac B p) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c
      unfold jac
      congr 1
      ring
    · intro a b c
      rw [calcJ, calcJ, sk b a, LinearMap.map_neg, LinearMap.neg_apply, ← map_neg]
      congr 1
      ring
    · intro a b c d
      rw [j, j, j, map_add, map_add]
      ring
    · intro a b t c
      rw [j, j, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  refine ⟨?_, ?_, form, ?_, ?_⟩
  · intro a v
    constructor
    · intro h
      exact LinearMap.ext fun b => (eq_neg_of_add_eq_zero_left (h b)).trans (alt a b).symm
    · rintro rfl b
      rw [alt, neg_add_cancel]
  · intro a b c
    change p (B a (b*c)) = p b * p (B a c) + p c * p (B a b)
    rw [leib, map_add, map_mul, map_mul]
  · intro a b c d
    rw [calcJ, calcJ, calcJ, ← map_mul, ← map_mul, ← map_add]
    congr 1
    simp only [leib, map_add]
    ring
  · rw [descend _ (X B p).surjective_rangeRestrict _ form]
    have hk (a b c : A) (h : X B p c = 0) :
        jac B p a b c = commutator B p a b c := by
      rw [j, alt, h, LinearMap.zero_apply, neg_zero, sub_zero]
    constructor
    · intro h a b
      apply (interpolate (X B p) alt (commutator B p a b)).mp
      intro c hc
      rw [← hk a b c hc]
      exact h a b c (Subtype.ext hc)
    · intro h a b c hc
      have h0 : X B p c = 0 := congrArg Subtype.val hc
      rw [hk a b c h0]
      exact (interpolate (X B p) alt (commutator B p a b)).mpr (h a b) c h0
