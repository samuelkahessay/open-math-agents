import OMAStatements.S_mo_476732
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Set MeasureTheory OMA.S_mo_476732
namespace OMA.P_mo_476732

private theorem bounded (c d : ℝ) (h : ∀ n : ℕ, 0 ≤ c - (n:ℝ)*d) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n,hn⟩ := exists_nat_gt (c/d)
  exact (not_lt_of_ge (sub_nonneg.mp (h n))) ((div_lt_iff₀ hd).mp hn)

private theorem separates (v : ℝ) (h : ∀ t : ℝ, (↑(v*t) : UnitAddCircle) = 0) :
    v = 0 := by
  by_contra hv
  have e := h ((1/2)/v)
  rw [mul_div_cancel₀ _ hv] at e
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
  rw [zsmul_eq_mul,mul_one] at hi
  have hp : (0:ℤ) < i := by exact_mod_cast (show (0:ℝ) < (i:ℝ) by linarith)
  have hl : i < (1:ℤ) := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
  exact (not_le.mpr hp) (Int.lt_add_one_iff.mp hl)

private theorem lines (a : ℝ) : ∃ L : AddSubgroup Phase, lagrangian L ∧
    (∀ w, w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1) ∧
    ∀ b : ℝ, (∀ w ∈ L, w.2.2.2 = b * w.2.2.1) ↔ b = a := by
  let L : AddSubgroup Phase :=
    { carrier := {w | w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        exact ⟨by simp [hx.1,hy.1],by simp [hx.2,hy.2,mul_add]⟩
      neg_mem' := by
        intro x hx
        exact ⟨by simp [hx.1],by simp [hx.2]⟩ }
  have mem (w : Phase) : w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1 := Iff.rfl
  have vec (t : ℝ) : ((0,0,t,a*t) : Phase) ∈ L := ⟨rfl,rfl⟩
  refine ⟨L, ?_,mem,fun b => ⟨fun h => ?_,?_⟩⟩
  · intro p
    constructor
    · intro h
      have h0 := h (0,1,0,0) ((mem _).mpr ⟨rfl,(mul_zero _).symm⟩)
      have h1 : p.1 = 0 := by simpa [omega] using h0
      refine (mem p).mpr ⟨h1,?_⟩
      have hd : a*p.2.2.1 - p.2.2.2 = 0 := by
        apply separates
        intro t
        rw [show (a*p.2.2.1 - p.2.2.2)*t = p.2.2.1 * (a*t) - p.2.2.2 * t by ring]
        simpa [omega] using h _ (vec t)
      exact (sub_eq_zero.mp hd).symm
    · intro hp q hq
      obtain ⟨h1,h2⟩ := (mem p).mp hp
      obtain ⟨h3,h4⟩ := (mem q).mp hq
      have hz : p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1 = 0 := by rw [h2,h4]; ring
      simp [omega,h1,h3,hz]
  · simpa using (h _ (vec 1)).symm
  · rintro rfl w hw
    exact ((mem w).mp hw).2

private theorem quad (q : ℤ → UnitAddCircle → ℝ)
    (hc : ∀ n, Continuous (q n)) (hp : ∀ n z, 0 ≤ q n z)
    (h : ∀ n m z w, q (n+m) (z+w) + q (n-m) (z-w) = 2*q n z + 2*q m w)
    (n : ℤ) (z : UnitAddCircle) : q n z = q 1 0 * (n:ℝ)^2 := by
  have hi (m : ℤ) (y : UnitAddCircle) : q m y = q m 0 := by
    obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc m).continuousOn
    have max (t : UnitAddCircle) : q m t ≤ q m s := hs (mem_univ t)
    have eq (w : UnitAddCircle) : q m (s+w) = q m s := by
      have he := h m 0 s w
      rw [add_zero,sub_zero] at he
      linarith [max (s+w),max (s-w),hp 0 w]
    simpa using (eq (y-s)).trans (eq (-s)).symm
  have hz : q 0 0 = 0 := by
    have h0 := h 0 0 0 0
    simp only [zero_add,sub_zero] at h0
    linarith
  have nat (k : ℕ) :
      q k 0 = q 1 0 * (k:ℝ)^2 ∧ q ((k:ℤ)+1) 0 = q 1 0 * ((k:ℝ)+1)^2 := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      have ha := h ((k:ℤ)+1) 1 0 0
      rw [add_sub_cancel_right,zero_add,sub_zero,ih.1,ih.2] at ha
      rw [Nat.cast_succ,Nat.cast_succ]
      exact ⟨ih.2,by linarith⟩
  rw [hi]
  cases n with
  | ofNat k => simpa using (nat k).1
  | negSucc k =>
    have he := h 0 ((k:ℤ)+1) 0 0
    simp only [zero_add,zero_sub,sub_zero,hz,(nat k).2] at he
    rw [Int.negSucc_eq]
    push_cast
    linarith

end OMA.P_mo_476732
open OMA.P_mo_476732

theorem OMA.solution : type_of% @OMA.S_mo_476732.main := by
  refine ⟨?_,lines,?_⟩
  · intro L hL p hp
    have le (w : Phase) (hw : w ∈ L) : w.2.2.2 ≤ 0 := by
      apply bounded p.2.2.2
      intro n
      simpa [sub_eq_add_neg,nsmul_eq_mul] using (hp _ (L.neg_mem (L.nsmul_mem hw n))).2
    have van (w : Phase) (hw : w ∈ L) : w.2.2.2 = 0 :=
      le_antisymm (le w hw) (by simpa using le _ (L.neg_mem hw))
    let t := -p.2.2.1 - 1
    have ht : ((0,0,t,0) : Phase) ∈ L := by
      apply (hL _).mp
      intro w hw
      simp [omega,van w hw]
    have hx := (hp _ ht).1
    change 0 ≤ p.2.2.1 + (-p.2.2.1 - 1) at hx
    linarith
  · intro μ _
    constructor
    · rintro ⟨p,q,hc,hp,h,he⟩
      exact ⟨p,q 1 0,hp 1 0,fun n z => by rw [he,quad q hc hp h]⟩
    · rintro ⟨p,a,ha,he⟩
      refine ⟨p,fun n _ => a*(n:ℝ)^2,fun _ => continuous_const,
        fun n _ => mul_nonneg ha (sq_nonneg _),?_,he⟩
      intro n m _ _
      push_cast
      ring
