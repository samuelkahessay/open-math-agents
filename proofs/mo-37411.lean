import OMAStatements.S_mo_37411

/-!
Proof outline. The upper bound, separation argument, and Baire category
bound were developed with Claude Fable 5.2. The zero criterion and sharpness
construction were added with GPT-6.3 Astra.

Sharpness. Replace one point of the space by the whole interval [-1,1]
in the closed graph of sin(1/distance). The projection has connected fibers
and no proper closed subset projects onto the base. Thus a decomposition
would project to a decomposition, while initial intervals in the special
fiber give continuum many subcontinua.

Cardinality. A complete subset of a metric space is closed, and a separable metric space
is second countable. A closed set is determined by the members of a countable basis that
miss it, so there are at most continuum many closed sets.

Structure. Let `A` be a proper subcontinuum of the indecomposable continuum `C`.
If the open set `Aᶜ` were disconnected, it would split into disjoint nonempty open sets
`M` and `N`. By a lemma of Kuratowski, `A ∪ M` and `A ∪ N` are then closed and connected,
and they would decompose `C`. Hence `Aᶜ` is connected. If `Aᶜ` were not dense, then `A`
and the closure of `Aᶜ` would decompose `C`. Hence `A` is nowhere dense.
-/

open Set TopologicalSpace OMA.S_mo_37411
open scoped Cardinal

namespace OMA.P_mo_37411

universe u

/-- A second countable space has at most continuum many closed sets. -/
lemma card_closed_le (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    #{A : Set X | IsClosed A} ≤ 𝔠 := by
  classical
  have hB : IsTopologicalBasis (countableBasis X) := isBasis_countableBasis X
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  let f : {A : Set X | IsClosed A} → Set (countableBasis X) :=
    fun A => {s | (s : Set X) ⊆ (A : Set X)ᶜ}
  have key : ∀ D : {A : Set X | IsClosed A},
      (D : Set X)ᶜ = ⋃₀ {s | s ∈ countableBasis X ∧ s ⊆ (D : Set X)ᶜ} := by
    intro D
    exact hB.open_eq_sUnion' D.2.isOpen_compl
  have half : ∀ D D' : {A : Set X | IsClosed A}, f D = f D' →
      {s | s ∈ countableBasis X ∧ s ⊆ (D : Set X)ᶜ} ⊆
        {s | s ∈ countableBasis X ∧ s ⊆ (D' : Set X)ᶜ} := by
    rintro D D' h s ⟨hs, hsD⟩
    have hmem : (⟨s, hs⟩ : countableBasis X) ∈ f D := hsD
    rw [h] at hmem
    exact ⟨hs, hmem⟩
  have hf : Function.Injective f := by
    intro D D' h
    apply Subtype.ext
    apply compl_injective
    rw [key D, key D']
    exact congrArg _ (Subset.antisymm (half D D' h) (half D' D h.symm))
  calc #{A : Set X | IsClosed A} ≤ #(Set (countableBasis X)) :=
        Cardinal.mk_le_of_injective hf
    _ = 2 ^ #(countableBasis X) := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- Kuratowski's lemma for a closed connected set: if the complement of the connected
set `A` splits into disjoint open sets `M` and `N`, then `A ∪ M` is connected. -/
lemma union_connected {C : Type u} [TopologicalSpace C] [PreconnectedSpace C]
    {A M N : Set C} (hconn : IsConnected A) (hMo : IsOpen M) (hNo : IsOpen N)
    (hdisj : Disjoint M N) (hun : M ∪ N = Aᶜ) : IsClosed (A ∪ M) ∧ IsConnected (A ∪ M) := by
  have hNc : A ∪ M = Nᶜ := by
    ext x
    have h1 : x ∈ M ∪ N ↔ x ∈ Aᶜ := by rw [hun]
    have h2 : x ∈ M → x ∉ N := fun h => Set.disjoint_left.mp hdisj h
    simp only [mem_union, mem_compl_iff] at h1 ⊢
    tauto
  have hclosed : IsClosed (A ∪ M) := by rw [hNc]; exact hNo.isClosed_compl
  refine ⟨hclosed, hconn.nonempty.mono subset_union_left, ?_⟩
  have claim : ∀ t t' : Set C, IsClosed t → IsClosed t' → A ∪ M ⊆ t ∪ t' →
      (A ∪ M) ∩ (t ∩ t') = ∅ → A ⊆ t → (A ∪ M) ∩ t' = ∅ := by
    intro t t' ht ht' hsub hempty hAt
    have hQ : (A ∪ M) ∩ t' = M ∩ tᶜ := by
      ext x
      have h3 : x ∈ A ∪ M → x ∈ t ∪ t' := fun h => hsub h
      have h4 : x ∉ (A ∪ M) ∩ (t ∩ t') := by rw [hempty]; exact notMem_empty x
      have h5 : x ∈ A → x ∈ t := fun h => hAt h
      simp only [mem_union, mem_inter_iff, mem_compl_iff] at h3 h4 ⊢
      tauto
    have hclopen : IsClopen ((A ∪ M) ∩ t') :=
      ⟨hclosed.inter ht', by rw [hQ]; exact hMo.inter ht.isOpen_compl⟩
    rcases isClopen_iff.mp hclopen with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := hconn.nonempty
      have h6 : a ∈ (A ∪ M) ∩ t' := by rw [h]; exact mem_univ a
      rw [hQ] at h6
      exact h6.2 (hAt ha)
  rw [isPreconnected_closed_iff]
  rintro t t' ht ht' hsub ⟨x, hx, hxt⟩ ⟨y, hy, hyt'⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hApre := hconn.isPreconnected
  rw [isPreconnected_closed_iff] at hApre
  have hAsub : A ⊆ t ∪ t' := subset_union_left.trans hsub
  have hAempty : ¬ (A ∩ (t ∩ t')).Nonempty := by
    rintro ⟨z, hzA, hz⟩
    have : z ∈ (A ∪ M) ∩ (t ∩ t') := ⟨Or.inl hzA, hz⟩
    rw [hne] at this
    exact this
  by_cases hAt : (A ∩ t).Nonempty
  · by_cases hAt' : (A ∩ t').Nonempty
    · exact hAempty (hApre t t' ht ht' hAsub hAt hAt')
    · have hsubt : A ⊆ t := by
        intro z hz
        rcases hAsub hz with h | h
        · exact h
        · exact absurd ⟨z, hz, h⟩ hAt'
      have h7 := claim t t' ht ht' hsub hne hsubt
      have : y ∈ (A ∪ M) ∩ t' := ⟨hy, hyt'⟩
      rw [h7] at this
      exact this
  · have hsubt' : A ⊆ t' := by
      intro z hz
      rcases hAsub hz with h | h
      · exact absurd ⟨z, hz, h⟩ hAt
      · exact h
    have hsub' : A ∪ M ⊆ t' ∪ t := by rw [union_comm t' t]; exact hsub
    have hne' : (A ∪ M) ∩ (t' ∩ t) = ∅ := by rw [inter_comm t' t]; exact hne
    have h7 := claim t' t ht' ht hsub' hne' hsubt'
    have : x ∈ (A ∪ M) ∩ t := ⟨hx, hxt⟩
    rw [h7] at this
    exact this

/-- In a connected `T₁` space which is not the union of two proper infinite closed
connected subsets, every proper infinite closed connected subset has a connected
dense complement. -/
lemma compl_preconnected_dense {C : Type u} [TopologicalSpace C] [T1Space C]
    [PreconnectedSpace C]
    (hind : ¬ ∃ A B : Set C, A ≠ univ ∧ B ≠ univ ∧ A.Infinite ∧ B.Infinite ∧
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧ A ∪ B = univ)
    (A : Set C) (hA : A ≠ univ) (hinf : A.Infinite) (hcl : IsClosed A)
    (hconn : IsConnected A) : IsPreconnected Aᶜ ∧ Dense Aᶜ := by
  have hpre : IsPreconnected Aᶜ := by
    by_contra hnot
    rw [isPreconnected_iff_subset_of_disjoint] at hnot
    push Not at hnot
    obtain ⟨u, v, hu, hv, huv, hdisj, hnu, hnv⟩ := hnot
    have hMo : IsOpen (Aᶜ ∩ u) := hcl.isOpen_compl.inter hu
    have hNo : IsOpen (Aᶜ ∩ v) := hcl.isOpen_compl.inter hv
    have hMN : Disjoint (Aᶜ ∩ u) (Aᶜ ∩ v) := by
      rw [Set.disjoint_left]
      rintro x ⟨hxA, hxu⟩ ⟨_, hxv⟩
      have : x ∈ Aᶜ ∩ (u ∩ v) := ⟨hxA, hxu, hxv⟩
      rw [hdisj] at this
      exact this
    have hun : (Aᶜ ∩ u) ∪ (Aᶜ ∩ v) = Aᶜ := by
      rw [← inter_union_distrib_left]
      exact inter_eq_left.mpr huv
    have hun' : (Aᶜ ∩ v) ∪ (Aᶜ ∩ u) = Aᶜ := by rw [union_comm]; exact hun
    obtain ⟨x, hxA, hxu⟩ := not_subset.mp hnu
    obtain ⟨y, hyA, hyv⟩ := not_subset.mp hnv
    have hxv : x ∈ v := (huv hxA).resolve_left hxu
    have hyu : y ∈ u := (huv hyA).resolve_right hyv
    obtain ⟨hc1, hk1⟩ := union_connected hconn hMo hNo hMN hun
    obtain ⟨hc2, hk2⟩ := union_connected hconn hNo hMo hMN.symm hun'
    refine hind ⟨A ∪ (Aᶜ ∩ u), A ∪ (Aᶜ ∩ v), ?_, ?_, hinf.mono subset_union_left,
      hinf.mono subset_union_left, hc1, hc2, hk1, hk2, ?_⟩
    · intro h
      have : x ∈ A ∪ (Aᶜ ∩ u) := by rw [h]; exact mem_univ x
      rcases this with h | h
      · exact hxA h
      · exact hxu h.2
    · intro h
      have : y ∈ A ∪ (Aᶜ ∩ v) := by rw [h]; exact mem_univ y
      rcases this with h | h
      · exact hyA h
      · exact hyv h.2
    · rw [eq_univ_iff_forall]
      intro z
      by_cases hz : z ∈ A
      · exact Or.inl (Or.inl hz)
      · rcases huv hz with h | h
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr (Or.inr ⟨hz, h⟩)
  refine ⟨hpre, ?_⟩
  by_contra hdense
  have hne : closure Aᶜ ≠ univ := fun h => hdense (dense_iff_closure_eq.mpr h)
  have hcompl_ne : (Aᶜ).Nonempty := nonempty_compl.mpr hA
  have hBconn : IsConnected (closure Aᶜ) := IsConnected.closure ⟨hcompl_ne, hpre⟩
  have hBinf : (closure Aᶜ).Infinite := by
    intro hfin
    have hfin' : (Aᶜ).Finite := hfin.subset subset_closure
    have hopen : IsOpen A := by
      have := hfin'.isClosed.isOpen_compl
      rwa [compl_compl] at this
    rcases isClopen_iff.mp (⟨hcl, hopen⟩ : IsClopen A) with h | h
    · exact hinf.nonempty.ne_empty h
    · exact hA h
  refine hind ⟨A, closure Aᶜ, hA, hne, hinf, hBinf, hcl, isClosed_closure, hconn, hBconn, ?_⟩
  rw [eq_univ_iff_forall]
  intro x
  by_cases hx : x ∈ A
  · exact Or.inl hx
  · exact Or.inr (subset_closure hx)


lemma basic_facts (C : Type u) [MetricSpace C] [CompleteSpace C] [SeparableSpace C]
    [ConnectedSpace C] (hind : Indecomposable C) :
    #(properSubcontinua C) ≤ 𝔠 ∧
    ∀ A ∈ properSubcontinua C, IsClosed A ∧ IsNowhereDense A ∧ IsConnected Aᶜ := by
  have : SecondCountableTopology C := UniformSpace.secondCountable_of_separable C
  have hclosed : ∀ A : Set C, IsSubcontinuum A → IsClosed A := fun A h => h.2.1.isClosed
  have hind' : ¬ ∃ A B : Set C, A ≠ univ ∧ B ≠ univ ∧ A.Infinite ∧ B.Infinite ∧
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧ A ∪ B = univ := by
    rintro ⟨A, B, hA, hB, hAi, hBi, hAc, hBc, hAk, hBk, hAB⟩
    exact hind ⟨A, B, hA, hB, ⟨hAi, hAc.isComplete, IsSeparable.of_separableSpace A, hAk⟩,
      ⟨hBi, hBc.isComplete, IsSeparable.of_separableSpace B, hBk⟩, hAB⟩
  refine ⟨?_, ?_⟩
  · have hsub : properSubcontinua C ⊆ {A : Set C | IsClosed A} := fun A hA => hclosed A hA.2
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (card_closed_le C)
  · rintro A ⟨hA, hsc⟩
    have hcl := hclosed A hsc
    obtain ⟨hpre, hdense⟩ :=
      compl_preconnected_dense hind' A hA hsc.1 hcl hsc.2.2.2
    refine ⟨hcl, ?_, nonempty_compl.mpr hA, hpre⟩
    rw [IsNowhereDense, hcl.closure_eq]
    exact interior_eq_empty_iff_dense_compl.mpr hdense

/-- Baire category bound: in a nonempty complete metric space, if the proper subcontinua
are closed and nowhere dense and together cover the space, then there are uncountably
many of them. -/
lemma baire_bound (C : Type u) [MetricSpace C] [CompleteSpace C] [Nonempty C]
    (h : ∀ A ∈ properSubcontinua C, IsClosed A ∧ IsNowhereDense A ∧ IsConnected Aᶜ)
    (hc : ⋃₀ properSubcontinua C = univ) : ℵ₀ < #(properSubcontinua C) := by
  by_contra hlt
  have hcount : (properSubcontinua C).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (not_lt.mp hlt)
  have hd : Dense (⋂₀ (compl '' properSubcontinua C)) := by
    refine dense_sInter_of_isOpen ?_ (hcount.image _) ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact (h A hA).1.isOpen_compl
    · rintro _ ⟨A, hA, rfl⟩
      have h1 := (h A hA).2.1
      rw [IsNowhereDense, (h A hA).1.closure_eq] at h1
      exact interior_eq_empty_iff_dense_compl.mp h1
  rw [← compl_sUnion, hc, compl_univ] at hd
  obtain ⟨x, hx⟩ := hd.nonempty
  exact hx

open Topology Metric Filter Real

variable {C : Type u} [MetricSpace C]

abbrev J := Set.Icc (-1 : ℝ) 1

/-- The oscillating graph with the whole range inserted over the center. -/
def blow (a : C) : Set (C × J) :=
  {z | z.1 = a ∨ (z.2 : ℝ) = sin (dist z.1 a)⁻¹}

def pr (a : C) (y : blow a) : C := y.val.1

lemma closed_blow (a : C) : IsClosed (blow a) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x,t⟩ h
  have hxa : x ≠ a := fun e => h (Or.inl e)
  have hne : (t : ℝ) ≠ sin (dist x a)⁻¹ := fun e => h (Or.inr e)
  have hc : ContinuousAt (fun z : C × J => sin (dist z.1 a)⁻¹) (x,t) := by
    have hd : dist x a ≠ 0 := dist_ne_zero.mpr hxa
    fun_prop (disch := exact hd)
  have ht : ContinuousAt (fun z : C × J => (z.2 : ℝ)) (x,t) := by fun_prop
  filter_upwards [(continuous_fst.continuousAt (x := (x,t))).eventually_ne hxa,
    (ht.sub hc).eventually_ne (sub_ne_zero.mpr hne)] with y hy hy'
  exact fun b => b.elim hy (fun he => hy' (sub_eq_zero.mpr he))

lemma cont_pr (a : C) : Continuous (pr a) := continuous_subtype_val.fst

lemma closed_pr (a : C) : IsClosedMap (pr a) :=
  isClosedMap_fst_of_compactSpace.comp (closed_blow a).isClosedMap_subtype_val

def vertical (a : C) (t : J) : blow a := ⟨(a,t), Or.inl rfl⟩

lemma vert_cont (a : C) : Continuous (vertical a) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

lemma vert_inj (a : C) : Function.Injective (vertical a) :=
  fun _ _ h => congrArg (fun z : blow a => z.val.2) h

lemma singleton_fiber (a : C) (y z : blow a) (h : pr a y = pr a z)
    (hne : pr a y ≠ a) : y = z := by
  have hy := y.property.resolve_left hne
  have hz := z.property.resolve_left (h ▸ hne : pr a z ≠ a)
  refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
  change y.val.1 = z.val.1 at h
  rw [hy, hz, h]

lemma onto (a : C) : Function.Surjective (pr a) := by
  intro x
  exact ⟨⟨(x, ⟨sin (dist x a)⁻¹, neg_one_le_sin _, sin_le_one _⟩), Or.inr rfl⟩, rfl⟩

lemma connected_blow (a : C) [ConnectedSpace C] : ConnectedSpace (blow a) := by
  have hf : ∀ x, IsConnected (pr a ⁻¹' {x}) := by
    intro x
    by_cases h : x = a
    · subst x
      have hJ : ConnectedSpace J := isConnected_iff_connectedSpace.mp
        (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
      have hh : pr a ⁻¹' {a} = range (vertical a) := by
        ext y
        constructor
        · intro hy
          exact ⟨y.val.2, Subtype.ext (Prod.ext (Eq.symm hy) rfl)⟩
        · rintro ⟨t, rfl⟩
          rfl
      rw [hh]
      exact isConnected_range (vert_cont a)
    · obtain ⟨z,hz⟩ := onto a x
      have hh : pr a ⁻¹' {x} = {z} := by
        ext y
        constructor
        · intro hy
          exact singleton_fiber a y z (Eq.trans hy hz.symm) (fun e => h (Eq.trans (Eq.symm hy) e))
        · rintro rfl
          exact hz
      rw [hh]
      exact isConnected_singleton
  have hq := ((closed_pr a).isQuotientMap (cont_pr a) (onto a)).isCoinducing
  apply connectedSpace_iff_univ.mpr
  exact hq.isConnected_preimage_of_isClosed hf isClosed_univ isConnected_univ

/-- Every ordinate repeats at arbitrarily small positive radii. -/
lemma small_radius (t : J) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ sin r⁻¹ = (t : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b⁻¹ - arcsin t) / (2 * π))
  have hπ : 0 < 2 * π := by positivity
  let u := arcsin t + n * (2 * π)
  have hu : b⁻¹ < u := by
    have hh := (div_lt_iff₀ hπ).mp hn
    unfold u
    linarith
  have hu0 : 0 < u := (inv_pos.mpr hb).trans hu
  refine ⟨u⁻¹, inv_pos.mpr hu0, (inv_lt_comm₀ hu0 hb).mpr hu, ?_⟩
  rw [inv_inv]
  exact (sin_add_nat_mul_two_pi _ n).trans (sin_arcsin t.property.1 t.property.2)

/-- A closed subset which projects onto C has to contain the whole
oscillating graph and, by the intermediate value theorem, every point
on the vertical interval. -/
lemma irreducible_pr [ConnectedSpace C] [Infinite C] (a : C) {A : Set (blow a)}
    (hA : IsClosed A) (hfull : pr a '' A = univ) : A = univ := by
  have hnd : ∀ y : blow a, pr a y ≠ a → y ∈ A := by
    intro y hy
    obtain ⟨z, hz, he⟩ := (show pr a y ∈ pr a '' A by rw [hfull]; trivial)
    exact singleton_fiber a y z he.symm hy ▸ hz
  apply eq_univ_of_forall
  rintro ⟨⟨x,t⟩, hy⟩
  by_cases h : x = a
  · subst x
    rw [← hA.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b, hb⟩ := exists_ne a
    obtain ⟨r, hr, hr', ht⟩ := small_radius t (lt_min hε (dist_pos.mpr hb))
    obtain ⟨c,hc⟩ := intermediate_value_univ a b (continuous_id.dist (continuous_const (y := a)))
      (show r ∈ Set.Icc (dist a a) (dist b a) by
        rw [dist_self]; exact ⟨hr.le, (lt_min_iff.mp hr').2.le⟩)
    change dist c a = r at hc
    have hc' : c ≠ a := dist_pos.mp (hc.symm ▸ hr)
    let z : blow a := ⟨(c,t), Or.inr (by change (t : ℝ) = sin (dist c a)⁻¹; rw [hc, ht])⟩
    refine ⟨z, hnd z hc', ?_⟩
    change dist (a,t) (c,t) < ε
    rw [Prod.dist_eq]
    exact max_lt (by simpa [dist_comm a c, hc] using (lt_min_iff.mp hr').1)
      (by simpa using hε)
  · exact hnd _ h

/-- A closed connected proper set together with a finite set cannot
cover an infinite connected space. -/
lemma cover_infinite [ConnectedSpace C] {A B : Set C} (hu : A ∪ B = univ)
    (hb : B ≠ univ) (hB : IsClosed B) (hne : B.Nonempty) : A.Infinite := by
  intro h
  have hh : Bᶜ ⊆ A := by
    intro x hx
    have hm : x ∈ A ∪ B := by rw [hu]; exact mem_univ _
    exact hm.resolve_right hx
  have hopen : IsOpen B := by
    simpa only [compl_compl] using (h.subset hh).isClosed.isOpen_compl
  exact (isClopen_iff.mp (⟨hB,hopen⟩ : IsClopen B)).elim hne.ne_empty hb

lemma indec_blow [ConnectedSpace C] [Infinite C] [SeparableSpace C] [CompleteSpace C]
    (a : C) (hind : Indecomposable C) : Indecomposable (blow a) := by
  rintro ⟨A,B,ha,hb,hA,hB,hab⟩
  have cA := hA.2.1.isClosed
  have cB := hB.2.1.isClosed
  have hA' : pr a '' A ≠ univ := fun h => ha (irreducible_pr a cA h)
  have hB' : pr a '' B ≠ univ := fun h => hb (irreducible_pr a cB h)
  have hu : pr a '' A ∪ pr a '' B = univ := by
    rw [← image_union, hab, image_univ, (onto a).range_eq]
  have kA := hA.2.2.2.image _ (cont_pr a).continuousOn
  have kB := hB.2.2.2.image _ (cont_pr a).continuousOn
  have cA' := closed_pr a _ cA
  have cB' := closed_pr a _ cB
  have iA := cover_infinite hu hB' cB' kB.nonempty
  have iB := cover_infinite ((union_comm _ _).trans hu) hA' cA' kA.nonempty
  exact hind ⟨_, _, hA', hB',
    ⟨iA, cA'.isComplete, IsSeparable.of_separableSpace _, kA⟩,
    ⟨iB, cB'.isComplete, IsSeparable.of_separableSpace _, kB⟩, hu⟩

lemma wide_iff [CompleteSpace C] [SeparableSpace C] :
    #(properSubcontinua C) = 0 ↔ WidelyConnected C := by
  rw [Cardinal.mk_set_eq_zero_iff]
  constructor
  · intro h A ha hn
    apply dense_iff_closure_eq.mpr
    by_contra hc
    have hmem : closure A ∈ properSubcontinua C :=
      ⟨hc, (ha.isPreconnected.infinite_of_nontrivial hn).mono subset_closure,
        isClosed_closure.isComplete, IsSeparable.of_separableSpace _, ha.closure⟩
    rw [h] at hmem
    exact hmem
  · intro hw
    apply eq_empty_of_forall_notMem
    rintro A ⟨h,hinf,hcomp,_,hconn⟩
    have he := dense_iff_closure_eq.mp (hw A hconn hinf.nontrivial)
    exact h (hcomp.isClosed.closure_eq.symm.trans he)

lemma wide_indec [CompleteSpace C] [SeparableSpace C] (hw : WidelyConnected C) :
    Indecomposable C := by
  rintro ⟨A,_,ha,_,hA,_⟩
  have h : A ∈ properSubcontinua C := ⟨ha,hA⟩
  rw [Cardinal.mk_set_eq_zero_iff.mp (wide_iff.mpr hw)] at h
  exact h

/-- Positive-length initial segments of the inserted fiber are
distinguished by their greatest ordinate. -/
lemma many [ConnectedSpace C] [Infinite C] [CompleteSpace C] [SeparableSpace C]
    (a : C) : 𝔠 ≤ #(properSubcontinua (blow a)) := by
  have : IsClosed (blow a) := closed_blow a
  have : CompleteSpace (blow a) := IsClosed.completeSpace_coe
  have : SecondCountableTopology C := UniformSpace.secondCountable_of_separable C
  have : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let l : J := ⟨-1, by constructor <;> norm_num⟩
  let B := Icc (0 : ℝ) 1
  let u : B → J := fun t => ⟨t.val, by
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans t.property.1, t.property.2⟩⟩
  have hlu : ∀ t, l < u t := fun t =>
    show (-1 : ℝ) < t.val from lt_of_lt_of_le (by norm_num) t.property.1
  let F (t : B) := vertical a '' Icc l (u t)
  have hF (t : B) : F t ∈ properSubcontinua (blow a) := by
    have hcomp : IsCompact (F t) := isClosed_Icc.isCompact.image (vert_cont a)
    refine ⟨?_, (Icc_infinite (hlu t)).image (vert_inj a).injOn, hcomp.isClosed.isComplete,
      IsSeparable.of_separableSpace _,
      (isConnected_Icc (hlu t).le).image _ (vert_cont a).continuousOn⟩
    intro h
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨z,hz⟩ := onto a b
    have hz' : z ∈ F t := by rw [h]; exact mem_univ _
    obtain ⟨s,_,rfl⟩ := hz'
    exact hb hz.symm
  let G (t : B) : properSubcontinua (blow a) := ⟨F t,hF t⟩
  have le (s t : B) (h : G s = G t) : s ≤ t := by
    have he : F s = F t := congrArg Subtype.val h
    have hm : vertical a (u s) ∈ F t := by
      rw [← he]
      exact mem_image_of_mem _ (right_mem_Icc.mpr (hlu s).le)
    obtain ⟨x,hx,heq⟩ := hm
    obtain rfl := vert_inj a heq
    exact hx.2
  have hg : Function.Injective G := fun _ _ h => le_antisymm (le _ _ h) (le _ _ h.symm)
  have he := Cardinal.lift_mk_le'.mpr ⟨⟨G,hg⟩⟩
  simpa only [B, Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1),
    Cardinal.lift_continuum, Cardinal.lift_uzero] using he

lemma sharp [ConnectedSpace C] [Infinite C] [SeparableSpace C] [CompleteSpace C]
    (h : ¬ CompactSpace C) (hind : Indecomposable C) :
    ∃ (D : Type u) (_ : MetricSpace D), CompleteSpace D ∧ SeparableSpace D ∧
      ConnectedSpace D ∧ Infinite D ∧ ¬ CompactSpace D ∧
      Indecomposable D ∧ #(properSubcontinua D) = 𝔠 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty C)
  have : IsClosed (blow a) := closed_blow a
  have : CompleteSpace (blow a) := IsClosed.completeSpace_coe
  have : SecondCountableTopology C := UniformSpace.secondCountable_of_separable C
  have : Infinite (blow a) := Infinite.of_surjective _ (onto a)
  refine ⟨blow a, inferInstance, inferInstance, inferInstance, connected_blow a,
    inferInstance, ?_, indec_blow a hind, le_antisymm ?_ (many a)⟩
  · intro hc
    have hK := isCompact_univ.image (cont_pr a)
    rw [image_univ, (onto a).range_eq] at hK
    exact h ⟨hK⟩
  · have hs : properSubcontinua (blow a) ⊆ {A : Set (blow a) | IsClosed A} :=
      fun _ hA => hA.2.2.1.isClosed
    exact (Cardinal.mk_le_mk_of_subset hs).trans (card_closed_le _)

end OMA.P_mo_37411

open OMA.P_mo_37411

theorem OMA.solution : type_of% @OMA.S_mo_37411.main := by
  intro C _ _ _ _ _ hnc
  refine ⟨wide_iff, wide_indec, fun hind => ?_⟩
  obtain ⟨bound, structureFacts⟩ := basic_facts C hind
  exact ⟨bound, structureFacts, baire_bound C structureFacts, sharp hnc hind⟩

