import OMAStatements.S_mo_470913

/-!
The cut becomes a coefficient restriction after subdivision. The boundary
of a supported chain remains on that side, since each incident face
lies in the closure of its cell. Computing the new chain from the two
sides locates its support in their intersection. The same reasoning in
one higher degree compares any two choices on the common subcomplex.
-/

open OMA.S_mo_470913 Set Topology
namespace OMA.P_mo_470913
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {A B C : Type v} {U : A → Set X} {V : B → Set X}
  {s r : Set X} {f : X → ℝ} {t : ℝ} {D : (A →₀ ℤ) →+ (B →₀ ℤ)}

lemma two_sides (hf : Continuous f) (hu : Adapted U f t) (c : A →₀ ℤ) :
    Splits U f t c (lowerCut U f t c) := by
  classical
  constructor
  · intro a ha
    by_contra h
    simp [lowerCut, h] at ha
  · intro a ha x hx
    change t ≤ f x
    by_contra! lt
    have hl : U a ⊆ {x | f x ≤ t} := by
      intro y hy
      change f y ≤ t
      by_contra! gt
      obtain ⟨z,hz,he⟩ := (hu a).1.intermediate_value hx hy hf.continuousOn
        (show t ∈ Icc (f x) (f y) from ⟨lt.le,gt.le⟩)
      exact lt.ne ((hu a).2 ⟨z,hz,he⟩ x hx)
    simp [lowerCut, hl] at ha

lemma boundary (hs : IsClosed s) (hD : Faces U V D)
    {c : A →₀ ℤ} (hc : Inside U c s) : Inside V (D c) s := by
  classical
  intro b hb
  by_contra hn
  apply hb
  have h : D c = ∑ a ∈ c.support, D (Finsupp.single a (c a)) := by
    conv => lhs; rw [← c.sum_single, map_finsuppSum]
    rfl
  rw [h, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have he : D (Finsupp.single a 1) b = 0 := by
    by_contra hne
    exact hn ((hD a b hne).trans (hs.closure_subset_iff.mpr (hc a (Finsupp.mem_support_iff.mp ha))))
  have hsingle : Finsupp.single a (c a) = c a • Finsupp.single a (1:ℤ) := by
    rw [Finsupp.smul_single]; simp
  rw [hsingle, map_zsmul, Finsupp.smul_apply, he, smul_zero]

omit [TopologicalSpace X] in
lemma add_in {c d : A →₀ ℤ} (hc : Inside U c s) (hd : Inside U d s) : Inside U (c+d) s := by
  intro a ha
  by_cases h : c a = 0
  · exact hd a (by simpa [h] using ha)
  exact hc a h

omit [TopologicalSpace X] in
lemma sub_in {c d : A →₀ ℤ} (hc : Inside U c s) (hd : Inside U d s) : Inside U (c-d) s := by
  intro a ha
  by_cases h : d a = 0
  · exact hc a (by simpa [h] using ha)
  exact hd a h

omit [TopologicalSpace X] in
lemma meet {c : A →₀ ℤ} (hl : Inside U c {x | f x ≤ t})
    (hr : Inside U c {x | t ≤ f x}) : Inside U c {x | f x = t} :=
  fun a ha _ hx => le_antisymm (hl a ha hx) (hr a ha hx)

lemma identities {d : (B →₀ ℤ) →+ (C →₀ ℤ)} {c l : A →₀ ℤ}
    {z w : B →₀ ℤ} (hf : Continuous f) (hD : Faces U V D)
    (sq : ∀ a, d (D a) = 0) (hz : d z = 0)
    (bd : D c = w - z) (low : Inside V z {x | f x ≤ t})
    (high : Inside V w {x | t ≤ f x}) (hl : Splits U f t c l) :
    let y := D l + z
    Inside V y {x | f x = t} ∧ d y = 0 ∧ D l = y - z ∧ D (c - l) = w - y := by
  have h1 : D l + z = w - D (c-l) := by rw [map_sub, bd]; abel
  refine ⟨meet (add_in (boundary (isClosed_le hf continuous_const) hD hl.1) low) ?_,
    by simp [map_add, sq, hz], by abel, by rw [map_sub,bd]; abel⟩
  rw [h1]
  exact sub_in high (boundary (isClosed_le continuous_const hf) hD hl.2)

omit [TopologicalSpace X] in
lemma between {s : ℝ} {c l r : A →₀ ℤ} (z : B →₀ ℤ) (hst : s ≤ t)
    (hl : Splits U f s c l) (hr : Splits U f t c r) :
    Inside U (r - l) {x | s ≤ f x ∧ f x ≤ t} ∧
      D (r - l) = (D r + z) - (D l + z) := by
  refine ⟨?_, by rw [map_sub]; abel⟩
  have hlow : Inside U l {x | f x ≤ t} :=
    fun a ha _ hx => le_trans (hl.1 a ha hx) hst
  have hhigh : Inside U (c-r) {x | s ≤ f x} :=
    fun a ha _ hx => le_trans hst (hr.2 a ha hx)
  have up : Inside U (r-l) {x | s ≤ f x} := by
    rw [show r - l = (c-l) - (c-r) by abel]
    exact sub_in hl.2 hhigh
  exact fun a ha _ hx => ⟨up a ha hx, sub_in hr.1 hlow a ha hx⟩

end
end OMA.P_mo_470913

open OMA.P_mo_470913

theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  intro X _ A B C U V D d f T t c z w hf ht hT hu hD sq bd hz low high
  have h0 : Inside V z {x | f x ≤ t} :=
    fun b hb _ hx => le_trans (le_of_eq (low b hb hx)) ht
  have h1 : Inside V w {x | t ≤ f x} :=
    fun b hb _ hx => le_trans hT (le_of_eq (high b hb hx).symm)
  exact ⟨two_sides hf hu c, fun _ hl => identities hf hD sq hz bd h0 h1 hl,
    fun _ _ _ hst hl hr => between z hst hl hr⟩

