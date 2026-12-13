import OMAStatements.S_mo_489886

open OMA.S_mo_489886 Polynomial

namespace OMA.P_mo_489886

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

private abbrev I (D : Derivation K R R) : Ideal R := Ideal.span (Set.range D)

private theorem dmem (D : Derivation K R R) (a : R) : D a ∈ I D :=
  Ideal.subset_span ⟨a,rfl⟩

private theorem cmem (D : Derivation K R R) {n : ℕ} (f g : Fin n → R) :
    current D f g ∈ I D :=
  (I D).sum_mem (fun i _ => (I D).mul_mem_left _ (dmem D (f i)))

private theorem testI (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K)
    (he : ∀ x, ε (D x) = 0) (ht : ∀ x y, t (x*y) = ε x * t y + ε y * t x)
    (h2 : ∀ x, t (D (D x)) = 0) (a : R) (ha : a ∈ I D) :
    ε a = 0 ∧ t (D a) = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    exact ⟨he _,h2 _⟩
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1,hx.2,hy.1,hy.2]
  | smul c x _ hx => simp [smul_eq_mul,D.leibniz,ht,he,hx.1,hx.2]

private theorem zeroLeft (D : Derivation K R R) (B : LambdaBracket K R)
    (hr : localRules D B) (x : R) (hx : x ∈ I D) (y : R) : B x y 0 ∈ I D := by
  have right : B y x 0 ∈ I D := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z,rfl⟩ := ha
      rw [hr.2.1]
      exact dmem D _
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, Finsupp.add_apply]
      exact (I D).add_mem ha hb
    | smul c a ha ih =>
      rw [smul_eq_mul,hr.1]
      exact (I D).add_mem ((I D).mul_mem_left _ ha) ((I D).mul_mem_left _ ih)
  rw [hr.2.2.2]
  apply (I D).neg_mem
  apply (I D).sum_mem
  intro i _
  apply (I D).mul_mem_left
  cases i with
  | zero => exact right
  | succ j =>
    rw [Function.iterate_succ_apply']
    exact dmem D _

private theorem vanish (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K)
    (he : ∀ x, ε (D x) = 0) (ht : ∀ x y, t (x*y) = ε x * t y + ε y * t x)
    (h2 : ∀ x, t (D (D x)) = 0) (B : LambdaBracket K R) (hr : localRules D B)
    (x : R) (hx : x ∈ I D) (y : R) (hy : y ∈ I D) :
    ε (B x y 1) = 0 ∧ t (B x y 0) = 0 := by
  have h (z : R) := testI D ε t he ht h2 _ (zeroLeft D B hr x hx z)
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨z,rfl⟩ := ha
    rw [hr.2.2.1,hr.2.1,map_add,he,(h z).1,add_zero]
    exact ⟨rfl,(h z).2⟩
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1,ha.2,hb.1,hb.2]
  | smul c a ha ih =>
    have ea := (testI D ε t he ht h2 a ha).1
    simp [smul_eq_mul,hr.1,ht,ea,ih.1,ih.2,(h a).1,(h c).1]

end OMA.P_mo_489886

open OMA.P_mo_489886

theorem OMA.solution : type_of% @OMA.S_mo_489886.main := by
  intro K _
  constructor
  · intro R _ _ D ε t he ht h2 B hr n m l f g h k a b κ hcomm hcentral
    have hv := vanish D ε t he ht h2 B hr _ (cmem D f g) _ (cmem D h k)
    rw [hcomm,hcentral] at hv
    constructor
    · simpa using hv.1
    · simpa [current,map_sum,ht,he] using hv.2
  · rintro ⟨f,g,h,k,hf,hg,hdet⟩
    have vanishRow (p : K[X]) (hp : derivative p = -p) : p = 0 := by
      by_contra h
      have lt := degree_derivative_lt h
      rw [hp, degree_neg] at lt
      exact lt_irrefl _ lt
    simp [vanishRow f hf,vanishRow g hg] at hdet
