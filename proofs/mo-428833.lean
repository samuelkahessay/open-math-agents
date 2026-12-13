import OMAStatements.S_mo_428833

/-!
The support stabilizer acts by cyclic permutations on at most three
points. One nontrivial motion therefore gives the whole set stabilizer.
For the negative result compare the graphs of one-parameter circle
characters, using uniqueness of real lifts to distinguish the slopes.
-/

open OMA.S_mo_428833 Set Topology
namespace OMA.P_mo_428833
noncomputable section
universe u v w
variable {G : Type u} [Group G] {S : Type v} [MulAction G S]
  {X : Type w} [MulAction G X]

lemma dichotomy (hc : CyclicOrderTest G S) (x : X) (F : Finset S)
    (hn : F.card ≤ 3) (lo : ∀ g : G, Fix F g → g • x = x)
    (hi : ∀ g : G, g • x = x → Preserve F g) :
    (∀ g : G, g • x = x ↔ Fix F g) ∨
    (2 ≤ F.card ∧ ∀ g : G, g • x = x ↔ Preserve F g) := by
  classical
  by_cases h : ∀ g : G, g • x = x → Fix F g
  · exact .inl fun g => ⟨h g, lo g⟩
  unfold OMA.S_mo_428833.Fix at h
  push Not at h
  obtain ⟨g, hg, a, ha, hga⟩ := h
  have pg := hi g hg
  have hgf : g • a ∈ F := (pg a).mpr ha
  have htwo : ({a, g • a} : Finset S) ⊆ F := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> assumption
  right
  refine ⟨by simpa [Ne.symm hga] using Finset.card_le_card htwo, fun f => ⟨hi f, ?_⟩⟩
  intro pf
  by_cases e : f • a = a
  · exact lo f (hc F hn f pf a ha e)
  by_cases d : f • a = g • a
  · have hp : Preserve F (g⁻¹ * f) := by
      intro b
      rw [mul_smul, ← pg (g⁻¹ • (f • b)), smul_inv_smul]
      exact pf b
    have fixed := lo _ (hc F hn _ hp a ha (by rw [mul_smul, d, inv_smul_smul]))
    simpa [mul_smul, hg] using congrArg (fun y => g • y) fixed
  have hfa : f • a ∈ F := (pf a).mpr ha
  have heq : ({a, g • a, f • a} : Finset S) = F := by
    apply Finset.eq_of_subset_of_card_le (by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption)
    simpa [Ne.symm hga, Ne.symm e, Ne.symm d] using hn
  have key : g • (f • a) = a := by
    have mem := (pg _).mpr hfa
    rw [← heq] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h|h
    · exact h
    · exact (e (MulAction.injective g h)).elim
    · exact (hga (hc F hn g pg _ hfa h a ha)).elim
  have hp : Preserve F (g * f) := fun b => by rw [mul_smul, pg (f • b), pf b]
  have fixed := lo _ (hc F hn _ hp a ha (by rw [mul_smul, key]))
  apply MulAction.injective g
  change g • (f • x) = g • x
  rw [← mul_smul, fixed, hg]

lemma conjugate (t : G) (F E : Finset S) (ht : ∀ a : S, t • a ∈ E ↔ a ∈ F) (g : G) :
    (Fix F g ↔ Fix E (t*g*t⁻¹)) ∧ (Preserve F g ↔ Preserve E (t*g*t⁻¹)) := by
  have aux (x : S) : (t*g*t⁻¹) • (t • x) = t • (g • x) := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  have sur : Function.Surjective (fun x : S => t • x) :=
    fun y => ⟨t⁻¹ • y, smul_inv_smul _ _⟩
  constructor
  · constructor
    · intro h y
      obtain ⟨x,rfl⟩ := sur y
      change t • x ∈ E → (t*g*t⁻¹) • (t • x) = t • x
      exact fun hx => (aux x).trans (congrArg (fun z => t • z) (h x ((ht _).mp hx)))
    · intro h x hx
      exact MulAction.injective t ((aux x).symm.trans (h _ ((ht _).mpr hx)))
  · constructor
    · intro h y
      obtain ⟨x,rfl⟩ := sur y
      change (t*g*t⁻¹) • (t • x) ∈ E ↔ t • x ∈ E
      rw [aux,ht,ht,h x]
    · intro h x
      have e := h (t • x)
      rwa [aux,ht,ht] at e

lemma five (hc : CyclicOrderTest G S) (ht : SmallTransitive G S)
    (hs : Supported G S X) :
    ∃ A : Fin 5 → Set G, ∀ x : X, ∃ (i : Fin 5) (t : G),
      ∀ g : G, g • x = x ↔ t*g*t⁻¹ ∈ A i := by
  obtain ⟨std,hstd⟩ := ht
  let A : Fin 5 → Set G := ![{g | Fix (std 1) g}, {g | Fix (std 2) g},
    {g | Fix (std 3) g}, {g | Preserve (std 2) g}, {g | Preserve (std 3) g}]
  refine ⟨A, fun x => ?_⟩
  obtain ⟨F,hF,hn,lo,hi⟩ := hs x
  obtain ⟨t,ht⟩ := hstd F hF hn
  have pos := Finset.card_pos.mpr hF
  rcases dichotomy hc x F hn lo hi with h | ⟨htwo,h⟩
  · have e (g : G) := (h g).trans (conjugate t F _ ht g).1
    rcases (show F.card = 1 ∨ F.card = 2 ∨ F.card = 3 by omega) with n|n|n
    · simp only [n] at e
      exact ⟨0,t,e⟩
    · simp only [n] at e
      exact ⟨1,t,e⟩
    · simp only [n] at e
      exact ⟨2,t,e⟩
  · have e (g : G) := (h g).trans (conjugate t F _ ht g).2
    rcases (show F.card = 2 ∨ F.card = 3 by omega) with n|n
    · simp only [n] at e
      exact ⟨3,t,e⟩
    · simp only [n] at e
      exact ⟨4,t,e⟩

lemma finite_compact {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : A → B) (h : LocallyFew f) : (range f).Finite := by
  choose U ho hx hf using h
  have hc : (univ : Set A) ⊆ ⋃ a, U a := fun a _ => mem_iUnion.mpr ⟨a,hx a⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  apply (s.finite_toSet.biUnion (t := fun a => f '' U a) (fun a _ => hf a)).subset
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb,hab⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  exact mem_iUnion₂.mpr ⟨b,hb,a,hab,rfl⟩

lemma turn_law (a b : Cylinder) (x : Torus) :
    turn (a.1*b.1, a.2+b.2) x = turn a (turn b x) := by
  simp only [turn, add_mul, Circle.exp_add]
  congr 1
  ac_rfl

lemma effective (a : Cylinder) (h : ∀ x, turn a x = x) : a = (1,0) := by
  have es (z : Circle) : a.1 * Circle.exp (a.2 * (z : ℂ).re) = 1 := by
    simpa [turn] using congrArg Prod.fst (h (1,z,1))
  have hs (z : Circle) : Circle.exp (a.2 * (z : ℂ).re) = a.1⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (es z)
  have eq : (fun z : Circle => a.2 * (z : ℂ).re) = fun _ => a.2 * ((1 : Circle) : ℂ).re := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const ?_ 1 rfl
    funext z
    exact (hs z).trans (hs 1).symm
  have ht := congrFun eq (-1)
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at ht
  have hz : a.2 = 0 := by linarith
  exact Prod.ext (by simpa [hz] using es 1) hz

lemma character (x : Torus) (s : ℝ) :
    ((Circle.exp (s * (x.2.1 : ℂ).re))⁻¹,s) ∈ stabilizer x := by
  simp [stabilizer,turn]

lemma slope (x y : Torus) (e : stabilizer x = stabilizer y) :
    (x.2.1 : ℂ).re = (y.2.1 : ℂ).re := by
  have h (s : ℝ) :
      Circle.exp (s * (x.2.1 : ℂ).re) = Circle.exp (s * (y.2.1 : ℂ).re) := by
    have h1 := character x s
    rw [e] at h1
    have h2 := congrArg Prod.fst (show turn _ y = y from h1)
    simp only [turn, inv_mul_eq_one, mul_eq_right] at h2
    exact h2
  have he : (fun s : ℝ => s * (x.2.1 : ℂ).re) = fun s => s * (y.2.1 : ℂ).re :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext h) 0 (by simp)
  simpa using congrFun he 1

lemma many_types : ¬ LocallyFew stabilizer := by
  intro h
  let f (x : Torus) := (x.2.1 : ℂ).re
  have hf : (range f).Finite := by
    have hs := finite_compact stabilizer h
    have : Finite (range stabilizer) := hs.to_subtype
    let k (z : range stabilizer) : ℝ := f z.property.choose
    apply (finite_range k).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,mem_range_self x⟩,slope _ _ (mem_range_self (f := stabilizer) x).choose_spec⟩
  have hs := hf.countable.isTotallyDisconnected _ (Subset.refl _) (isPreconnected_range
    (show Continuous f by unfold f; fun_prop))
  have bad := hs (mem_range_self (1,1,1)) (mem_range_self (1,-1,1))
  norm_num [f] at bad

lemma fibers (x y : Torus) : y ∈ orbit x ↔ y.2 = x.2 := by
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  · intro h
    refine ⟨(y.1 / x.1, 0), ?_⟩
    apply Prod.ext
    · simp [turn]
    · exact h.symm

lemma moves (x : Torus) : ∃ g, turn g x ≠ x := by
  refine ⟨(-1,0),fun h => ?_⟩
  have h1 := congrArg Prod.fst h
  have hn : (-1 : Circle) = 1 := by
    change (-1 : Circle) * Circle.exp (0 * _) * x.1 = x.1 at h1
    simpa only [zero_mul,Circle.exp_zero,mul_one,mul_eq_right] using h1
  have h2 := congrArg (fun z : Circle => (z : ℂ)) hn
  norm_num at h2

lemma product_orbits (A : Type u) [Nonempty A] (act : A → Circle → Circle) :
    ¬ LocallyFew (fun x : Torus => range fun g => (act g x.1, x.2)) := by
  intro h
  let f (x : Torus) := range fun g => (act g x.1, x.2)
  have hf : (range f).Finite := finite_compact f h
  let v (z : Circle) : range f := ⟨_, mem_range_self (1,z,1)⟩
  have hv : Function.Injective v := by
    intro z w he
    have hzw : f (1,z,1) = f (1,w,1) := congrArg Subtype.val he
    obtain ⟨g⟩ := ‹Nonempty A›
    have he' : (act g 1,z,(1 : Circle)) ∈ f (1,w,1) := hzw ▸ mem_range_self g
    obtain ⟨_,h'⟩ := he'
    exact (congrArg (fun x : Torus => x.2.1) h').symm
  have : Finite (range f) := hf.to_subtype
  have : Finite Circle := Finite.of_injective v hv
  exact many_types fun x => ⟨univ, isOpen_univ, mem_univ x, (Set.toFinite univ).image _⟩

end
end OMA.P_mo_428833

open OMA.P_mo_428833

theorem OMA.solution : type_of% @OMA.S_mo_428833.main := by
  exact ⟨fun _ _ _ _ _ _ => five, fun A _ => product_orbits A,
    by unfold turn; fun_prop, fun x => by simp [turn], turn_law, effective,
    moves, fibers, fun x s => ⟨_,character x s⟩, many_types⟩

