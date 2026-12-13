import OMAStatements.S_mo_492623

/-!
The fiber relation recovers a pairing uniquely, and transports by
conjugation. Centralizer cosets classify the resulting changes modulo
a group of classes. For an explicit source of infinitely many classes,
extend a vertical twist over one product piece, then use the paired
boundary on a different piece to read off its degree.

The winding argument adapts our exponential lift calculation from
mo-414170 (#280519), replacing the obstruction for the identity loop
by a comparison of two arbitrary powers.
-/

open OMA.S_mo_492623 Set Topology Real
open scoped unitInterval
namespace OMA.P_mo_492623
noncomputable section
universe u

variable {B Y M : Type u} [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M]
  {i : B → Y} {p r : B ≃ₜ B} {q : Y → M}

lemma change_marking (hp : Glues i p q) (e : Y ≃ₜ Y) (a : B ≃ₜ B)
    (h : ∀ b, e (i b) = i (a b)) :
    Glues i (a * p * a⁻¹) (q ∘ e.symm) := by
  refine ⟨hp.1.comp e.symm.isQuotientMap, ?_, ?_, ?_⟩
  · intro b
    simp only [Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_apply,
      hp.2.1 _, Homeomorph.apply_symm_apply]
  · intro b hb
    exact hp.2.2.1 (a.symm b) (a.injective (hb.trans (a.apply_symm_apply b).symm))
  · intro x y
    rw [Function.comp_apply, Function.comp_apply, hp.2.2.2]
    constructor
    · rintro (he | ⟨b,hx,hy⟩)
      · exact .inl (e.symm.injective he)
      · right
        refine ⟨a b, (e.symm_apply_eq.mp hx).trans (h b), ?_⟩
        simpa only [Homeomorph.mul_apply, Homeomorph.inv_apply,
          Homeomorph.symm_apply_apply] using (e.symm_apply_eq.mp hy).trans (h (p b))
    · rintro (rfl | ⟨b,rfl,rfl⟩)
      · exact .inl rfl
      · right
        refine ⟨a.symm b, e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_⟩
        · rw [h, a.apply_symm_apply]
        · rw [h]; rfl

lemma unique_pair (hi : Function.Injective i) (hp : Glues i p q)
    (hr : Glues i r q) : r = p := by
  ext b
  have h := (hp.2.2.2 (i b) (i (r b))).mp ((hr.2.2.2 _ _).mpr (.inr ⟨b,rfl,rfl⟩))
  rcases h with he | ⟨c,hc,he⟩
  · exact (hr.2.2.1 b (hi he.symm)).elim
  · rw [← hi hc] at he
    exact hi he

lemma classify (hi : Function.Injective i) (hp : Glues i p q) (r : B ≃ₜ B) :
    r ∈ Markings i q ↔ ∃ a : B ≃ₜ B, Extends i a ∧ r = a * p * a⁻¹ := by
  constructor
  · rintro ⟨e,a,h,hr⟩
    exact ⟨a, ⟨e,h⟩, unique_pair hi (change_marking hp e a h) hr⟩
  · rintro ⟨a,⟨e,h⟩,rfl⟩
    exact ⟨e,a,h,change_marking hp e a h⟩

variable {N : Type u} [TopologicalSpace N]

lemma quot_equiv {s : Y → M} {t : Y → N} (hs : IsQuotientMap s) (ht : IsQuotientMap t)
    (he : ∀ x y, s x = s y ↔ t x = t y) : ∃ f : M ≃ₜ N, ∀ x, f (s x) = t x := by
  obtain ⟨a,ha⟩ := hs.surjective.hasRightInverse
  obtain ⟨b,hb⟩ := ht.surjective.hasRightInverse
  have h1 : (t ∘ a) ∘ s = t := funext fun x => (he _ _).mp (ha (s x))
  have h2 : (s ∘ b) ∘ t = s := funext fun x => (he _ _).mpr (hb (t x))
  refine ⟨{ toFun := t ∘ a, invFun := s ∘ b, left_inv := ?_, right_inv := ?_,
            continuous_toFun := hs.continuous_iff.mpr (h1.symm ▸ ht.continuous),
            continuous_invFun := ht.continuous_iff.mpr (h2.symm ▸ hs.continuous) },
          fun x => congrFun h1 x⟩
  · intro x
    exact (congrFun h2 (a x)).trans (ha x)
  · intro x
    exact (congrFun h1 (b x)).trans (hb x)

lemma comparisons {t : Y → N} (hp : Glues i p q) (hr : Glues i r t) :
    (∃ (f : M ≃ₜ N) (e : Y ≃ₜ Y) (a : B ≃ₜ B),
       (∀ b, e (i b) = i (a b)) ∧ ∀ y, f (q y) = t (e y)) ↔ r ∈ Markings i q := by
  constructor
  · rintro ⟨f,e,a,he,hf⟩
    refine ⟨e,a,he,hp.1.comp e.symm.isQuotientMap,hr.2.1,hr.2.2.1,?_⟩
    intro x y
    rw [Function.comp_apply, Function.comp_apply, ← f.injective.eq_iff, hf, hf,
      e.apply_symm_apply, e.apply_symm_apply, hr.2.2.2]
  · rintro ⟨e,a,he,hs⟩
    obtain ⟨f,hf⟩ := quot_equiv hs.1 hr.1 (fun x y =>
      (hs.2.2.2 x y).trans (hr.2.2.2 x y).symm)
    exact ⟨f,e,a,he,fun y => by simpa only [Function.comp_apply, e.symm_apply_apply] using hf (e y)⟩

lemma same_coset {Γ : Type*} [Group Γ] (φ : (B ≃ₜ B) →* Γ) (a c p : B ≃ₜ B) :
    φ (a * p * a⁻¹) = φ (c * p * c⁻¹) ↔ Commute ((φ c)⁻¹ * φ a) (φ p) := by
  simp only [map_mul, map_inv]
  constructor
  · intro eq
    change (φ c)⁻¹ * φ a * φ p = φ p * ((φ c)⁻¹ * φ a)
    calc
      _ = (φ c)⁻¹ * (φ a * φ p * (φ a)⁻¹) * φ a := by group
      _ = _ := by rw [eq]; group
  · intro h
    calc
      _ = φ c * ((φ c)⁻¹ * φ a * φ p) * (φ a)⁻¹ := by group
      _ = _ := by rw [h.eq]; group

lemma finite_iff (hi : Function.Injective i) (hp : Glues i p q)
    {Γ : Type*} [Group Γ] (φ : (B ≃ₜ B) →* Γ) :
    (φ '' Markings i q).Finite ↔ FiniteCover i p φ := by
  classical
  constructor
  · intro hf
    let T := φ '' Markings i q
    have : Finite T := hf.to_subtype
    have reps (z : T) : ∃ a, Extends i a ∧ φ (a * p * a⁻¹) = z.val := by
      obtain ⟨r,hr,he⟩ := z.property
      obtain ⟨a,ha,rfl⟩ := (classify hi hp r).mp hr
      exact ⟨a,ha,he⟩
    choose c hc he using reps
    refine ⟨range c, finite_range c, ?_, ?_⟩
    · rintro a ⟨z,rfl⟩
      exact hc z
    · intro a ha
      let z : T := ⟨φ (a * p * a⁻¹), _, (classify hi hp _).mpr ⟨a,ha,rfl⟩, rfl⟩
      exact ⟨c z, mem_range_self z, (same_coset φ a (c z) p).mp (he z).symm⟩
  · rintro ⟨s,hs,_,hs'⟩
    apply (hs.image (fun c => φ (c * p * c⁻¹))).subset
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (classify hi hp r).mp hr
    obtain ⟨c,hc,h⟩ := hs' a ha
    exact ⟨c,hc,((same_coset φ a c p).mpr h).symm⟩

lemma power_degree {n m : ℕ} (H : C(I × Circle, Circle))
    (h0 : ∀ z, H (0,z) = z^n) (h1 : ∀ z, H (1,z) = z^m) : n = m := by
  let F : C(I × Circle, Circle) :=
    ⟨fun x => H x / x.2 ^ n, by fun_prop⟩
  let f : C(Circle, ℝ) := ContinuousMap.const _ 0
  have h : ∀ z, F (0,z) = Circle.exp (f z) := by
    intro z
    change H (0,z) / z^n = Circle.exp 0
    simp [h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy F f h
  let a : C(Circle, ℝ) :=
    ⟨fun z => L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have ha (z : Circle) : Circle.exp (a z) = z^m / z^n := by
    have he := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f h) (1,z)
    change Circle.exp (a z) = H (1,z) / z^n at he
    rw [he,h1]
  have he : (fun t : ℝ => a (Circle.exp t)) = (fun t => a 1 + (m • t - n • t)) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (a.continuous.comp Circle.exp.continuous)
      (by fun_prop) ?_ 0 ?_
    · funext t
      simp [Circle.exp_add, Circle.exp_sub, ha]
    · simp
  have hb := congrFun he (2 * π)
  rw [Circle.exp_two_pi] at hb
  simp only [nsmul_eq_mul] at hb
  have heq : (n : ℝ) * (2 * π) = (m : ℝ) * (2 * π) := by linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ) * π ≠ 0) heq

variable {D F W Z : Type u} [TopologicalSpace D] [TopologicalSpace F]
  [TopologicalSpace W] [TopologicalSpace Z]

def shear (u : C(F, Circle)) (n : ℕ) : F × Circle ≃ₜ F × Circle where
  toFun x := (x.1, x.2 * u x.1 ^ n)
  invFun x := (x.1, x.2 / u x.1 ^ n)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def turn (u : C(D, Circle)) (n : ℕ) :
    ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W) :=
  (shear u n).sumCongr (.refl W)

lemma many (j : C(D,F)) (l : W → Z)
    (p : ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W))
    (q : ((F × Circle) ⊕ Z) → M)
    (hp : Glues (pairedInclusion j l) p q) (ht : TwistData j p) :
    ∃ r : ℕ → (((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W)),
      (∀ n, r n ∈ Markings (pairedInclusion j l) q) ∧
      ∀ n m, n ≠ m → Separated (r n) (r m) := by
  obtain ⟨u,v,hu,hout⟩ := ht
  let a (n : ℕ) := turn (W := W) (u.comp j) n
  let e (n : ℕ) := turn (W := Z) u n
  let r (n : ℕ) := a n * p * (a n)⁻¹
  refine ⟨r, ?_, ?_⟩
  · intro n
    have he : ∀ b, e n (pairedInclusion j l b) = pairedInclusion j l (a n b) := by
      rintro (⟨d,z⟩|w) <;> rfl
    exact ⟨e n,a n,he,change_marking hp (e n) (a n) he⟩
  · let loop : C(Circle, (D × Circle) ⊕ W) :=
      ⟨fun z => p (.inl (v z,1)), by fun_prop⟩
    let readout : C((D × Circle) ⊕ W, Circle) :=
      ⟨Sum.elim Prod.snd (fun _ => 1), continuous_snd.sumElim continuous_const⟩
    have read (k : ℕ) (z : Circle) : readout (r k (loop z)) = z^k := by
      have hfix : (a k)⁻¹ (loop z) = loop z := by
        obtain ⟨w,hw⟩ := hout z
        change (a k)⁻¹ (p (.inl (v z,1))) = p (.inl (v z,1))
        rw [hw]
        rfl
      change readout (a k (p ((a k)⁻¹ (loop z)))) = _
      rw [hfix]
      change readout (a k (p (p (.inl (v z,1))))) = _
      rw [hp.2.1 _]
      change 1 * u (j (v z)) ^ k = z^k
      rw [hu, one_mul]
    rintro n m hne ⟨H,h0,h1⟩
    apply hne
    apply power_degree (H := ⟨fun t => readout (H (t.1,loop t.2)), by fun_prop⟩)
    · intro z
      exact (congrArg readout (h0 (loop z))).trans (read n z)
    · intro z
      exact (congrArg readout (h1 (loop z))).trans (read m z)

end
end OMA.P_mo_492623

open OMA.P_mo_492623

theorem OMA.solution : type_of% @OMA.S_mo_492623.main := by
  constructor
  · intro B Y M _ _ _ i p q hi hp
    exact ⟨fun _ _ _ _ hr => comparisons hp hr, classify hi hp,
      fun _ _ φ => finite_iff hi hp φ⟩
  · intro D F W Z M _ _ _ _ _ j l p q
    exact many j l p q

