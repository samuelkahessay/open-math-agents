import OMAStatements.S_mo_265272
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_265272
namespace OMA.P_mo_265272

private theorem mn (u : ℝ) : m u ≠ 0 := by
  unfold m
  exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)

private theorem momenta (d : Data) (u p q z e : ℝ) :
    px d e u p q z = p ∧ py d e u p q z = q := by
  let V := 2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u
  let C := z*((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2)
  constructor
  · have h := (((((hasDerivAt_id' p).pow 2).add_const (q^2)).div_const 2).sub_const V).add_const C
    unfold px L
    convert h.deriv using 1
    norm_num
    ring
  · have h := (((((hasDerivAt_id' q).pow 2).const_add (p^2)).div_const 2).sub_const V).add_const C
    unfold py L
    convert h.deriv using 1
    norm_num
    ring

private theorem multiplier (d : Data) (u p q z : ℝ) :
    deriv (L d 1 u p q) z = 0 ↔ codazzi d u := by
  let a := d.ax + d.by' - m u*d.Hx
  let b := d.bx - d.ay - m u*d.Hy
  have h : HasDerivAt (L d 1 u p q) (a^2+b^2) z := by
    have hh := (((hasDerivAt_id' z).mul_const (a^2+b^2)).const_add
      ((p^2+q^2)/2 - (2*m u*d.H^2 + 1*2*(d.a^2+d.b^2)/m u)))
    rw [one_mul (a^2+b^2)] at hh
    exact hh
  rw [h.deriv,show codazzi d u ↔ a = 0 ∧ b = 0 by simp [a,b,codazzi,sub_eq_zero]]
  constructor
  · intro he
    constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg a,sq_nonneg b]
  · rintro ⟨ha,hb⟩
    rw [ha,hb]
    norm_num

private theorem variation (d : Data) (e u p q z : ℝ) (h : codazzi d u ∨ z = 0) :
    deriv (fun r => L d e r p q z) u = -2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u := by
  have hm : HasDerivAt m (m u) u := by
    exact (Real.hasDerivAt_exp u).const_mul 4
  have h1 := ((hm.const_mul 2).mul_const (d.H^2)).add
    ((hasDerivAt_const u (e*2*(d.a^2+d.b^2))).div hm (mn u))
  have h2 := (((hm.mul_const d.Hx).const_sub (d.ax + d.by')).pow 2).add
    (((hm.mul_const d.Hy).const_sub (d.bx - d.ay)).pow 2)
  have ht := ((h1.const_sub ((p^2+q^2)/2)).add (h2.const_mul z)).deriv
  unfold L
  refine ht.trans ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rcases h with h|rfl
  · rw [h.1,h.2]
    field_simp [mn]
    ring
  · field_simp [mn]
    ring

private theorem geom (d : Data) (e u p q z W : ℝ) (h : codazzi d u ∨ z = 0)
    (hw : m u * W = 2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u) :
    meaning d e u p q z W := by
  have hz : z*((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2) = 0 := by
    rcases h with h|rfl
    · simp [h.1,h.2]
    simp
  have hl : L d e u p q z = (p^2+q^2)/2 - m u*W := by rw [L,hz,add_zero,hw]
  constructor
  · rw [hl,spinSq]
    field_simp [mn]
    ring
  intro X Y
  rw [stress,(momenta d u p q z e).1,(momenta d u p q z e).2,hl,spinSq]
  field_simp [mn]
  ring

end OMA.P_mo_265272
open OMA.P_mo_265272

theorem OMA.solution : type_of% @OMA.S_mo_265272.main := by
  intro d u p q z lap
  refine ⟨momenta d u p q z,?_,?_,?_⟩
  · rw [multiplier]
    apply and_congr_left
    intro h
    rw [variation d _ _ _ _ _ (Or.inl h),detS]
    have he : -2*m u*d.H^2 + 1*2*(d.a^2+d.b^2)/m u =
        -2*m u * (((m u*d.H+d.a)*(m u*d.H-d.a) - d.b^2) / (m u)^2) := by
      field_simp [mn]
      ring
    rw [he,div_eq_iff (mul_ne_zero (by norm_num) (mn u))]
    constructor <;> intro h1 <;> linarith
  · intro h
    constructor
    · apply geom _ _ _ _ _ _ _ h
      unfold shapeSq
      field_simp [mn]
      ring
    · apply geom _ _ _ _ _ _ _ h
      unfold detS
      field_simp [mn]
      ring
  intro A2 hH hA e
  rw [variation d _ _ _ _ _ (Or.inr rfl),hH,hA,m,Real.exp_neg]
  have h := Real.exp_ne_zero u
  field_simp
  constructor <;> intro h1 <;> linarith
