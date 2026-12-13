import OMAStatements.S_mo_414170

/-!
Andi Bauer's proposed edge data on an octahedron always reduce to one
class under the allowed changes at vertices. Compare the product bundle
and a two-chart clutching construction, using the standard idea of
winding number one on the equator. Mathlib's homotopy lifting theorem
for the exponential covering detects the obstruction to a section
directly, without a classification theorem for circle bundles.
-/

open OMA.S_mo_414170
open Set unitInterval Real

namespace OMA.P_mo_414170

noncomputable section

section

abbrev north : Vertex := (0, false)
abbrev south : Vertex := (0, true)
abbrev east : Vertex := (1, false)
abbrev front : Vertex := (2, false)

lemma fromNorth {x : Vertex} (hx : x ≠ south) : Together north x := by
  rcases x with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp_all [Together, north, south]

lemma adjacent_symm {i j : Vertex} : Together i j → Together j i :=
  fun h => h.elim (fun h => Or.inl (Ne.symm h)) (fun h => Or.inr h.symm)

variable {G : Type*} [Group G] {f g : Vertex → Vertex → G}

/-- Any two equatorial routes from north to south give the same product.
For adjacent equatorial vertices this follows from their two triangles,
and opposite vertices have a common equatorial neighbor. -/
lemma across (h : Valid f) (x : Vertex) (hx : x.1 ≠ 0) :
    f north x * f x south = f north east * f east south := by
  have aux (a b : Vertex) (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hab : a.1 ≠ b.1) :
      f north a * f a south = f north b * f b south := by
    rw [← h a b south (.inl hab) (.inl hb) (.inl ha), ← mul_assoc,
      h north a b (.inl ha.symm) (.inl hab) (.inl hb.symm)]
  by_cases he : x.1 = 1
  · exact (aux x front hx (by decide) (by rw [he]; decide)).trans
      (aux front east (by decide) (by decide) (by decide))
  · exact aux x east hx (by decide) he

lemma potentials (h : Valid f) :
    ∃ a : Vertex → G, ∀ i j, Together i j → a i * f i j = a j := by
  let a : Vertex → G := fun i => if i = south then f north east * f east south else f north i
  have step (i : Vertex) (hi : i ≠ south) (hij : Together i south) :
      a i * f i south = a south := by
    simp only [a, if_neg hi, ↓reduceIte]
    exact across h i (hij.resolve_right hi)
  refine ⟨a, fun i j hij => ?_⟩
  by_cases hi : i = south
  · subst i
    have hjj : Together j j := .inr rfl
    have hloop : f j j = 1 := mul_left_cancel
      ((h j j j hjj hjj hjj).trans (mul_one _).symm)
    by_cases hj : j = south
    · subst j
      rw [hloop, mul_one]
    · have hs := adjacent_symm hij
      rw [← step j hj hs, mul_assoc, h j south j hs hij hjj, hloop, mul_one]
  · by_cases hj : j = south
    · subst j
      exact step i hi hij
    simp only [a, if_neg hi, if_neg hj]
    exact h north i j (fromNorth hi) hij (fromNorth hj)

lemma allRelated (hf : Valid f) (hg : Valid g) : Related f g := by
  obtain ⟨a, ha⟩ := potentials hf
  obtain ⟨b, hb⟩ := potentials hg
  refine ⟨fun i => (a i)⁻¹ * b i, fun i j hij => ?_⟩
  rw [mul_inv_rev, inv_inv, mul_assoc (b i)⁻¹, ha i j hij, mul_assoc,
    mul_inv_cancel_left, ← hb i j hij, inv_mul_cancel_left]

end

/-- The identity loop has no continuous real argument. Uniqueness of lifts
would force that argument on exp(t) to be t plus a constant. -/
lemma noArgument (a : C(Circle, ℝ)) (ha : ∀ w : Circle, Circle.exp (a w) = w) : False := by
  have h : (fun t : ℝ => a (Circle.exp t)) = (fun t => a 1 + t) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (a.continuous.comp Circle.exp.continuous)
      (continuous_const.add continuous_id) ?_ 0 ?_
    · funext t
      simp [Circle.exp_add, ha]
    · simp
  have hb := congrFun h (2 * π)
  rw [Circle.exp_two_pi] at hb
  linarith [Real.pi_pos]

lemma noContraction (H : C(I × Circle, Circle)) (c : Circle)
    (h₀ : ∀ w, H (0, w) = c) (h₁ : ∀ w, H (1, w) = w) : False := by
  let f : C(Circle, ℝ) := ContinuousMap.const _ (Complex.arg c)
  have hc : ∀ w, H (0, w) = Circle.exp (f w) := fun w =>
    (h₀ w).trans (Circle.exp_arg c).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H f hc
  refine noArgument ⟨fun w => L (1, w), L.continuous.comp (continuous_const.prodMk continuous_id)⟩ ?_
  exact fun w => (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f hc)
    (1, w)).trans (h₁ w)

def radius (z : ℂ) : ℝ := |z.re| + |z.im|

lemma radius_pos (z : ℂ) (hz : z ≠ 0) : 0 < radius z := by
  unfold radius
  by_cases h : z.re = 0
  · have ht : z.im ≠ 0 := fun hi => hz (Complex.ext h hi)
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr ht)
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)

lemma radius_smul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) : radius (r • z) = r * radius z := by
  simp [radius, abs_mul, abs_of_nonneg hr, mul_add]

def ray (w : Circle) : ℂ := (radius w)⁻¹ • (w : ℂ)

lemma ray_cont : Continuous ray := by
  refine Continuous.smul (f := fun w : Circle => (radius w)⁻¹) (g := fun w => (w : ℂ))
    (Continuous.inv₀ ?_ (fun w => (radius_pos w w.coe_ne_zero).ne')) ?_
  · unfold radius
    fun_prop
  · fun_prop

lemma ray_norm (w : Circle) : radius (ray w) = 1 := by
  have hw := radius_pos w w.coe_ne_zero
  exact (radius_smul _ (inv_nonneg.mpr hw.le) _).trans (inv_mul_cancel₀ hw.ne')

lemma normalize_mem (z : ℂ) (h : z ≠ 0) : ‖z‖⁻¹ • z ∈ Submonoid.unitSphere ℂ := by
  simp [Submonoid.unitSphere, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def unitVec (z : ℂ) (h : z ≠ 0) : Circle := ⟨‖z‖⁻¹ • z, normalize_mem z h⟩

def direction (z : ℂ) : Circle :=
  if h : z = 0 then 1 else unitVec z h

lemma direction_ray (w : Circle) : direction (ray w) = w := by
  have h := radius_pos w w.coe_ne_zero
  have hn : ray w ≠ 0 := smul_ne_zero (inv_ne_zero h.ne') w.coe_ne_zero
  rw [direction, dif_neg hn]
  apply Circle.ext
  change ‖(radius w)⁻¹ • (w : ℂ)‖⁻¹ • ((radius w)⁻¹ • (w : ℂ)) = w
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), Circle.norm_coe,
    mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

lemma direction_cont : ContinuousOn direction {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_induced_rng.mpr
  change Continuous (fun z : {z : ℂ // z ≠ 0} => (direction z : ℂ))
  have he : (fun z : {z : ℂ // z ≠ 0} => (direction z : ℂ)) =
      fun z => ‖z.val‖⁻¹ • z.val := by
    funext z
    rw [direction, dif_neg z.property]
    rfl
  rw [he]
  exact (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property)).smul
    continuous_subtype_val

def patch : Bool → Set Base
  | false => {x | -1 < x.val.1}
  | true => {x | x.val.1 < 1}

lemma onBelt (x : Base) (h : x ∈ patch false ∩ patch true) : x.val.2 ≠ 0 := by
  intro hx
  have he := x.property
  rw [hx] at he
  simp only [Complex.zero_re, Complex.zero_im, abs_zero, add_zero] at he
  change -1 < x.val.1 ∧ x.val.1 < 1 at h
  exact (abs_lt.mpr h).ne he

def phase (i : Bool) (x : Base) : Circle := if i then direction x.val.2 else 1

lemma phase_on_overlap (k : Bool) :
    ContinuousOn (fun p : Base × Circle => phase k p.1)
      ((patch false ∩ patch true) ×ˢ univ) := by
  cases k
  · exact continuousOn_const
  · exact direction_cont.comp (f := fun p : Base × Circle => p.1.val.2)
      (by fun_prop) (fun _ h => onBelt _ h.1)

/-- The two local frames differ by multiplication by the normalized
horizontal coordinate on the belt between the poles. -/
def twisted : FiberBundleCore Bool Base Circle where
  baseSet := patch
  isOpen_baseSet i := by
    cases i
    · exact isOpen_lt continuous_const continuous_subtype_val.fst
    · exact isOpen_lt continuous_subtype_val.fst continuous_const
  indexAt x := if 0 ≤ x.val.1 then false else true
  mem_baseSet_at x := by
    split
    · change -1 < x.val.1
      linarith
    · change x.val.1 < 1
      linarith
  coordChange i j x v := phase j x * ((phase i x)⁻¹ * v)
  coordChange_self i x _ v := mul_inv_cancel_left _ _
  continuousOn_coordChange i j := by
    by_cases h : i = j
    · subst j
      simp only [mul_inv_cancel_left]
      exact continuous_snd.continuousOn
    · have H (k : Bool) : ContinuousOn (fun p : Base × Circle => phase k p.1)
          ((patch i ∩ patch j) ×ˢ univ) := by
        cases i <;> cases j <;> try contradiction
        · exact phase_on_overlap k
        · rw [inter_comm]
          exact phase_on_overlap k
      exact (H j).mul ((H i).inv.mul continuous_snd.continuousOn)
  coordChange_comp i j k x _ v := by rw [inv_mul_cancel_left]

def productCore : FiberBundleCore Unit Base Circle where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := mem_univ _
  coordChange _ _ _ v := v
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuous_snd.continuousOn
  coordChange_comp _ _ _ _ _ _ := rfl

/-- Cone paths from each pole to the common equatorial diamond. -/
def cone (i : Bool) (p : I × Circle) : Base :=
  ⟨(if i then - (1 - (p.1 : ℝ)) else 1 - (p.1 : ℝ), (p.1 : ℝ) • ray p.2), by
    change |if i then - (1 - (p.1 : ℝ)) else 1 - (p.1 : ℝ)| +
      radius ((p.1 : ℝ) • ray p.2) = 1
    rw [radius_smul _ p.1.property.1, ray_norm]
    have hp := sub_nonneg.mpr p.1.property.2
    split <;> simp only [abs_neg, abs_of_nonneg hp, mul_one] <;> ring⟩

lemma cone_cont (i : Bool) : Continuous (cone i) := by
  cases i <;> unfold cone <;> apply Continuous.subtype_mk
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Continuous.prodMk (by fun_prop) (continuous_fst.subtype_val.smul (ray_cont.comp continuous_snd))

lemma cone_mem (i : Bool) (p : I × Circle) : cone i p ∈ patch i := by
  have hp := p.1.property.2
  cases i
  · change -1 < 1 - (p.1 : ℝ)
    linarith
  · change - (1 - (p.1 : ℝ)) < 1
    linarith

lemma atPole (i : Bool) (w : Circle) : cone i (0, w) = cone i (0, 1) := by
  apply Subtype.ext
  simp [cone]

lemma equator (w : Circle) : cone true (1, w) = cone false (1, w) := by
  apply Subtype.ext
  simp [cone]

lemma equatorDir (w : Circle) : direction (cone false (1,w)).val.2 = w := by
  simp [cone, direction_ray]

/-- A section in northern and southern coordinates would give two maps
on cones whose quotient starts constant and ends at the identity. -/
lemma noSection (s : C(Base, twisted.TotalSpace)) (hs : ∀ x, twisted.proj (s x) = x) :
    False := by
  let readChart (i : Bool) (x : Base) := (twisted.localTriv i (s x)).2
  have readCont (i : Bool) : Continuous (fun p => readChart i (cone i p)) := by
    refine ((twisted.localTriv i).continuousOn.comp_continuous
      (s.continuous.comp (cone_cont i)) ?_).snd
    intro p
    apply (twisted.mem_localTriv_source i _).mpr
    change twisted.proj (s (cone i p)) ∈ patch i
    rw [hs]
    exact cone_mem i p
  let H : C(I × Circle, Circle) :=
    ⟨fun p => readChart true (cone true p) * (readChart false (cone false p))⁻¹,
      (readCont true).mul (readCont false).inv⟩
  refine noContraction H (H (0, 1)) ?_ ?_
  · intro w
    change readChart true (cone true (0, w)) * (readChart false (cone false (0, w)))⁻¹ = _
    rw [atPole true w, atPole false w]
    rfl
  · intro w
    change readChart true (cone true (1, w)) * (readChart false (cone false (1, w)))⁻¹ = w
    rw [equator]
    let x := cone false (1, w)
    have h : readChart true x = direction x.val.2 * readChart false x := by
      unfold readChart
      simp only [FiberBundleCore.localTriv_apply]
      change phase true (twisted.proj (s x)) * _ =
        direction x.val.2 * (phase false (twisted.proj (s x)) * _)
      rw [hs]
      simp [phase]
    rw [h, mul_inv_cancel_right, equatorDir]

lemma different : ¬ Isomorphic ⟨Unit, productCore⟩ ⟨Bool, twisted⟩ := by
  rintro ⟨e, he⟩
  let s : C(Base, productCore.TotalSpace) :=
    ⟨fun x => ⟨x, (1 : Circle)⟩, productCore.continuous_const_section 1 (fun _ _ _ _ => rfl)⟩
  exact noSection ⟨fun x => e (s x), e.continuous.comp s.continuous⟩ (fun x => he (s x))

end

end OMA.P_mo_414170

open OMA.P_mo_414170

theorem OMA.solution : type_of% @OMA.S_mo_414170.main := by
  rintro G _ ⟨encode, hf, he⟩
  exact different (he _ _ (allRelated (hf _) (hf _)))
