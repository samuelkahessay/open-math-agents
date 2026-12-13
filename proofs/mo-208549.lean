import OMAStatements.S_mo_208549

/-!
# A simultaneous rational center by averaging distinct conjugates

Credit: @samuelkahessay
-/

namespace GaloisCenters

open OMA.S_mo_208549
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

private lemma finiteCoord (z : Kbar K) :
    (Set.range (fun σ : AutK K => σ z)).Finite := by
  apply ((minpoly K z).aroots (Kbar K)).toFinset.finite_toSet.subset
  rintro _ ⟨σ, rfl⟩
  apply Multiset.mem_toFinset.mpr
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), ?_⟩
  rw [Polynomial.aeval_algHom_apply σ z, minpoly.aeval, map_zero]

private lemma finiteOrbit (p : TupleK K n) :
    (Set.range (fun σ : AutK K => conjPoint σ p)).Finite := by
  apply (Set.Finite.pi' (fun i => finiteCoord (p i))).subset
  rintro _ ⟨σ, rfl⟩ i
  exact ⟨σ, rfl⟩

private lemma descend [NumberField K] (z : Kbar K) (h : ∀ σ : AutK K, σ z = z) :
    ∃ a : K, algebraMap K (Kbar K) a = z := by
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := K) z).mpr h)

private lemma rationalMean [NumberField K] (p : TupleK K n) (O : Finset (TupleK K n))
    (hO : ∀ x, x ∈ O ↔ ∃ σ : AutK K, conjPoint σ p = x) (i : Fin n) :
    ∃ a : K, algebraMap K (Kbar K) a = (∑ x ∈ O, x i) / (O.card : Kbar K) := by
  apply descend
  intro σ
  rw [map_div₀, map_natCast, map_sum]
  congr 1
  have closed : ∀ (τ : AutK K) (x : TupleK K n), x ∈ O → conjPoint τ x ∈ O := by
    intro τ x hx
    obtain ⟨ρ, rfl⟩ := (hO x).mp hx
    exact (hO _).mpr ⟨ρ.trans τ, rfl⟩
  refine Finset.sum_bij' (fun x _ => conjPoint σ x) (fun x _ => conjPoint σ.symm x)
    (closed σ) (closed σ.symm) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    funext j
    exact σ.symm_apply_apply (x j)
  · intro x _
    funext j
    exact σ.apply_symm_apply (x j)

private lemma viaCenter (v : ExtAbs K) (x y z : Kbar K) (ε : ExtAbs K → ℝ)
    (hx : v (z - x) ≤ ε v) (hy : v (z - y) ≤ ε v) : v (x - y) ≤ widen ε v := by
  rw [v.map_sub] at hx
  unfold widen
  split
  next h =>
    rw [show x - y = (x - z) + (z - y) by ring]
    exact (h _ _).trans (max_le hx hy)
  next =>
    rw [two_mul]
    exact (v.sub_le x z y).trans (add_le_add hx hy)

private lemma sumControl {α : Type} (v : ExtAbs K) (s : Finset α) (g : α → Kbar K)
    (r : ℝ) (hr : 0 ≤ r) (hg : ∀ x ∈ s, v (g x) ≤ r) :
    v (∑ x ∈ s, g x) ≤ if IsNonarchimedean v then r else (s.card : ℝ) * r := by
  split
  next h =>
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, v.map_zero] using hr
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h _ _).trans (max_le (hg a (Finset.mem_insert_self _ _))
        (ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))))
  next =>
    apply (v.sum_le s g).trans
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hg


private lemma meanControl [NumberField K] (p : TupleK K n) (O : Finset (TupleK K n))
    (hO : ∀ x, x ∈ O ↔ ∃ σ : AutK K, conjPoint σ p = x) (hne : O.Nonempty)
    (q : Fin n → K)
    (hq : ∀ i, algebraMap K (Kbar K) (q i) = (∑ x ∈ O, x i) / (O.card : Kbar K))
    (S : Finset (ExtAbs K)) (ε : ExtAbs K → ℝ) (hε : ∀ v ∈ S, 0 ≤ ε v)
    (hb : diameterBound p S ε) : centeredAt p S q (traceRadius O.card ε) := by
  intro v hv σ i
  have hd : (O.card : Kbar K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have heq : (O.card : Kbar K) * (algebraMap K (Kbar K) (q i) - σ (p i)) =
      ∑ x ∈ O, (x i - σ (p i)) := by
    rw [mul_sub, hq i, mul_div_cancel₀ _ hd, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
  unfold traceRadius
  apply (le_div_iff₀ (v.pos hd)).mpr
  rw [mul_comm, ← v.map_mul, heq]
  apply sumControl v O (fun x => x i - σ (p i)) _ (hε v hv)
  intro x hx
  obtain ⟨τ, rfl⟩ := (hO x).mp hx
  exact hb v hv τ σ i

private lemma diameterOfAlmost (p : TupleK K n) (S : Finset (ExtAbs K))
    (ε : ExtAbs K → ℝ) (h : almost p S ε) : diameterBound p S (widen ε) := by
  intro v hv σ τ i
  exact viaCenter v _ _ (p i) ε (h v hv σ i) (h v hv τ i)


private lemma atZero [NumberField K] (E : Set (MvPolynomial (Fin n) K))
    (p : TupleK K n) (hp : onChart E p) (S : Finset (ExtAbs K)) (hS : S.Nonempty) :
    almost p S (fun _ => 0) ↔
      ∃ u : Fin n → K, (∀ i, algebraMap K (Kbar K) (u i) = p i) ∧
        ∀ f ∈ E, MvPolynomial.eval u f = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hS
    have hfix (i : Fin n) (σ : AutK K) : σ (p i) = p i :=
      (sub_eq_zero.mp (v.eq_zero.mp (le_antisymm (h v hv σ i) (v.nonneg _)))).symm
    choose u hu using fun i => descend (p i) (hfix i)
    refine ⟨u, hu, ?_⟩
    intro f hf
    have hu' : algebraMap K (Kbar K) ∘ u = p := funext hu
    apply (algebraMap K (Kbar K)).injective
    rw [MvPolynomial.eval₂_comp, hu', map_zero]
    exact hp f hf
  · rintro ⟨u, hu, _⟩ v _ σ i
    rw [← hu i, σ.commutes, sub_self, v.map_zero]


end
end GaloisCenters

open GaloisCenters OMA.S_mo_208549 in
theorem OMA.solution : type_of% @OMA.S_mo_208549.main := by
  classical
  intro K _ _ n E p hp
  let O := (finiteOrbit p).toFinset
  have hO (x : TupleK K n) : x ∈ O ↔ ∃ σ : AutK K, conjPoint σ p = x :=
    (finiteOrbit p).mem_toFinset
  have hne : O.Nonempty := ⟨p, (hO p).mpr ⟨AlgEquiv.refl, rfl⟩⟩
  choose q hq using rationalMean p O hO
  refine ⟨O, q, hO, hne, hq, ?_⟩
  intro S ε hε
  refine ⟨?_, diameterOfAlmost p S ε, meanControl p O hO hne q hq S ε hε, ?_, ?_, ?_,
    atZero E p hp S⟩
  · intro h v hv σ i
    exact h v hv AlgEquiv.refl σ i
  · intro h
    apply meanControl p O hO hne q hq S (widen ε) _ (diameterOfAlmost p S ε h)
    intro v hv
    unfold widen
    split
    · exact hε v hv
    · exact mul_nonneg (by norm_num) (hε v hv)
  · intro u h v hv σ τ i
    exact viaCenter v _ _ (algebraMap K (Kbar K) (u i)) ε (h v hv σ i) (h v hv τ i)
  · intro h v hv ρ σ τ i
    rw [map_sub]
    exact h v hv (σ.trans ρ) (τ.trans ρ) i
