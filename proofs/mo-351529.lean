import OMAStatements.S_mo_351529

/-!
Divide by all nonzero elements of the ideal to construct the normal-form
map. A nonzero difference of two reduced representatives would have a
leading monomial forbidden in both supports. This proves uniqueness and
linearity, and lets us use any Gröbner basis to test the resulting map.

A monomial contributes a zero row exactly when it belongs to the ideal.
All other rows cost at least one entry in every order. This gives the
optimality test. Finally, when adding a monomial to the input, exclude
the finitely many coefficients that could cancel a previous entry in the
input or any of the outputs. This gives simultaneous attainment.
-/

namespace SparseForms
open OMA.S_mo_351529 Finset MvPolynomial
noncomputable section

variable {σ K : Type} [Field K] [DecidableEq σ]
  (I : Ideal (MvPolynomial σ K)) (m : TermOrder σ)

omit [DecidableEq σ] in
private lemma exists_rem (p : MvPolynomial σ K) : ∃ r, remainder I m p r := by
  let B := {g : MvPolynomial σ K | g ∈ I ∧ g ≠ 0}
  have hb : ∀ g ∈ B, IsUnit (m.leadingCoeff g) := by
    intro g h
    exact isUnit_iff_ne_zero.mpr (fun he => h.2 (MonomialOrder.leadingCoeff_eq_zero_iff.mp he))
  obtain ⟨q,r,he,_,hs⟩ := MonomialOrder.div_set hb p
  refine ⟨r,?_,fun t ht g hg hn => hs t ht g ⟨hg,hn⟩⟩
  rw [he, add_sub_cancel_right, Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  apply I.sum_mem
  intro b _
  exact I.mul_mem_left _ b.property.1

private lemma unique_rem {p r s : MvPolynomial σ K}
    (hr : remainder I m p r) (hs : remainder I m p s) : r = s := by
  by_contra hn
  have hne := sub_ne_zero.mpr hn
  have hmem : r - s ∈ I := by
    rw [show r - s = (p-s) - (p-r) by ring]
    exact I.sub_mem hs.1 hr.1
  have h := MvPolynomial.support_sub σ r s (MonomialOrder.degree_mem_support (m := m) hne)
  rcases mem_union.mp h with h|h
  · exact hr.2 _ h _ hmem hne le_rfl
  · exact hs.2 _ h _ hmem hne le_rfl

private lemma make_normal : ∃! F : NFMap σ K, normal I m F := by
  choose R hR using exists_rem I m
  let F : NFMap σ K :=
    { toFun := R
      map_add' := by
        intro p q
        refine unique_rem I m (hR (p+q)) ⟨?_,?_⟩
        · rw [show p + q - (R p + R q) = (p - R p) + (q - R q) by ring]
          exact I.add_mem (hR p).1 (hR q).1
        · intro t ht
          exact (mem_union.mp (MvPolynomial.support_add ht)).elim ((hR p).2 t) ((hR q).2 t)
      map_smul' := by
        intro c p
        change R (c • p) = c • R p
        refine unique_rem I m (hR (c • p)) ⟨?_,?_⟩
        · rw [← smul_sub, smul_eq_C_mul]
          exact I.mul_mem_left _ (hR p).1
        · exact fun t ht => (hR p).2 t (MvPolynomial.support_smul ht) }
  refine ⟨F, hR, ?_⟩
  intro G hG
  exact LinearMap.ext fun p => unique_rem I m (hG p) (hR p)


private lemma basis_test (G : Set (MvPolynomial σ K)) (hG : groebner I m G)
    (F : NFMap σ K) (hF : normal I m F) (p r : MvPolynomial σ K) :
    F p = r ↔ p - r ∈ I ∧ ∀ t ∈ r.support, ∀ g ∈ G, ¬ m.degree g ≤ t := by
  constructor
  · rintro rfl
    refine ⟨(hF p).1,?_⟩
    intro t ht g hg
    exact (hF p).2 t ht g (hG.1 g hg).1 (hG.1 g hg).2
  · rintro ⟨hp,hs⟩
    apply unique_rem I m (hF p)
    refine ⟨hp,?_⟩
    intro t ht g hg hn hle
    obtain ⟨b,hb,hdiv⟩ := hG.2 g hg hn
    exact hs t ht b hb (hdiv.trans hle)

omit [DecidableEq σ] in
private lemma expand (F : NFMap σ K) (T : Finset (ExpVec σ))
    (p : MvPolynomial σ K) (hp : p.support ⊆ T) :
    F p = ∑ t ∈ T, coeff t p • row F t := by
  calc
    _ = F (∑ t ∈ p.support, monomial t (coeff t p)) := congrArg F p.as_sum
    _ = ∑ t ∈ p.support, coeff t p • row F t := by
      rw [map_sum]
      exact sum_congr rfl fun t _ => by rw [row, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    _ = _ := sum_subset hp (fun t _ h => by
      have h0 : coeff t p = 0 := by simpa [MvPolynomial.mem_support_iff] using h
      rw [h0,zero_smul])

private lemma position_bound (F : NFMap σ K) (T : Finset (ExpVec σ))
    (p : MvPolynomial σ K) (hp : p.support ⊆ T) :
    (F p).support ⊆ positions F T := by
  rw [expand F T p hp]
  intro u hu
  obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
  exact mem_biUnion.mpr ⟨t,ht,MvPolynomial.support_smul ht'⟩

private lemma zero_row (F : NFMap σ K) (hF : normal I m F) (t : ExpVec σ) :
    row F t = 0 ↔ monomial t (1:K) ∈ I := by
  constructor
  · intro h
    have hmem := (hF (monomial t 1)).1
    change monomial t (1:K) - row F t ∈ I at hmem
    rwa [h, sub_zero] at hmem
  · intro h
    exact unique_rem I m (hF (monomial t 1)) ⟨by simpa using h, by simp⟩

private lemma optimal (T : Finset (ExpVec σ)) (F : NFMap σ K) (hF : normal I m F)
    (hs : ∀ t ∈ T, (row F t).support.card ≤ 1) :
    work F T ≤ T.card ∧ ∀ (m' : TermOrder σ) (F' : NFMap σ K), normal I m' F' →
      work F T ≤ work F' T := by
  constructor
  · calc
      _ ≤ ∑ _t ∈ T, 1 := sum_le_sum hs
      _ = _ := by simp
  · intro m' F' hF'
    apply sum_le_sum
    intro t ht
    by_cases hz : row F' t = 0
    · have h := (zero_row I m F hF t).mpr ((zero_row I m' F' hF' t).mp hz)
      simp [h]
    · exact (hs t ht).trans (card_pos.mpr (MvPolynomial.support_nonempty.mpr hz))


section

variable [DecidableEq K]

private def forbidden (p q : MvPolynomial σ K) : Finset K :=
  insert 0 (p.support.image fun t => -coeff t p / coeff t q)

private lemma no_cancel (p q : MvPolynomial σ K) {c : K} (h : c ∉ forbidden p q) :
    (p + c • q).support = p.support ∪ q.support := by
  have hc : c ≠ 0 := fun he => h (mem_insert.mpr (Or.inl he))
  apply Subset.antisymm
  · exact MvPolynomial.support_add.trans (union_subset_union (Subset.refl _) MvPolynomial.support_smul)
  intro t ht
  rw [MvPolynomial.mem_support_iff, coeff_add, coeff_smul, smul_eq_mul]
  intro he
  have heq : -coeff t p = c * coeff t q := add_eq_zero_iff_neg_eq.mp he
  by_cases hq : coeff t q = 0
  · have hp : coeff t p = 0 := by simpa [hq] using he
    exact (mem_union.mp ht).elim (fun h => MvPolynomial.mem_support_iff.mp h hp)
      (fun h => MvPolynomial.mem_support_iff.mp h hq)
  have hp : coeff t p ≠ 0 := by
    intro hp
    have hn := mul_ne_zero hc hq
    exact hn (by rw [← heq,hp,neg_zero])
  apply h
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr hp,
    (div_eq_iff hq).mpr heq⟩))

end

/-- A single full-support input witnesses the maximum for the entire
shortlist. Only the finiteness of the list matters in the avoidance step. -/
private lemma sharp [Infinite K] (T : Finset (ExpVec σ)) (W : Finset (TermOrder σ))
    (F : TermOrder σ → NFMap σ K) :
    ∃ p : MvPolynomial σ K, p.support = T ∧ ∀ m ∈ W, (F m p).support = positions (F m) T := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp [positions]⟩
  | @insert a T _ ih =>
    obtain ⟨p,hp,hw⟩ := ih
    let q : MvPolynomial σ K := monomial a 1
    have hq : q.support = {a} := by simp [q, MvPolynomial.support_monomial]
    obtain ⟨c,hc⟩ := exists_notMem
      (forbidden p q ∪ W.biUnion (fun m => forbidden (F m p) (F m q)))
    refine ⟨p + c • q, ?_, ?_⟩
    · have h : c ∉ forbidden p q := fun h => hc (mem_union.mpr (Or.inl h))
      rw [no_cancel p q h, hp, hq, union_comm, singleton_union]
    · intro m hm
      have h : c ∉ forbidden (F m p) (F m q) :=
        fun h => hc (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨m,hm,h⟩)))
      rw [map_add, map_smul, no_cancel _ _ h, hw m hm, positions, positions,
        biUnion_insert, union_comm]
      rfl

end
end SparseForms

theorem OMA.solution : type_of% @OMA.S_mo_351529.main := by
  intro σ K _ _ I
  refine ⟨SparseForms.make_normal I, SparseForms.basis_test I, ?_, ?_⟩
  · intro T m F hF
    exact ⟨fun p hp => ⟨SparseForms.expand F T p hp, SparseForms.position_bound F T p hp⟩,
      Finset.card_biUnion_le, SparseForms.optimal I m T F hF⟩
  · intro T W hw F _
    refine ⟨W.exists_min_image _ hw, W.exists_min_image _ hw, ?_⟩
    intro hi
    exact SparseForms.sharp T W F
