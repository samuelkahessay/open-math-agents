import OMAStatements.S_mo_269147

/-!
For each S, select from the ordered basis precisely the vectors adding a
new direction modulo S. Their span is disjoint from S by removing the
largest index in each finite relation. It supplements S by well-founded
induction. Hence the projection onto S annihilating those vectors is
unique. Bilinearity extends the product equations from pairs of rows.

A nonconstant transform on a connected space has infinite range and is
therefore transcendental as a function. Its positive powers are independent.
In the L¹ model a constant transform vanishes by Riemann–Lebesgue, so the
scalar line can occur only in the compact distribution model when n > 0.
The L¹ uniqueness argument tests against inverse Schwartz transforms.
-/

namespace ConvolutionRows
open OMA.S_mo_269147 Module Set MeasureTheory FourierTransform Filter Topology
noncomputable section

variable {X ι : Type} [LinearOrder ι] (b : Basis ι ℂ (X → ℂ))
  (S : Submodule ℂ (X → ℂ))

private lemma finite_disjoint (T : Finset ι) (ht : (T : Set ι) ⊆ fresh b S) :
    Disjoint S (Submodule.span ℂ (b '' (T : Set ι))) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert i T hlt ih =>
    rw [Finset.coe_insert] at ht ⊢
    have hi : i ∈ fresh b S := ht (mem_insert i _)
    have hm : (T : Set ι) ⊆ Iio i := fun j hj => hlt j hj
    have hne : b i ∉ S ⊔ Submodule.span ℂ (b '' (T : Set ι)) := by
      intro h
      exact hi ((sup_le_sup_left (Submodule.span_mono (image_mono hm)) S) h)
    have hd := Submodule.disjoint_span_singleton_of_notMem hne
    have hr := ih (fun j hj => ht (mem_insert_of_mem _ hj))
    rw [image_insert_eq, Submodule.span_insert]
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨u,hu,v,hv,h⟩ := Submodule.mem_sup.mp hx'
    have hmem : u ∈ S ⊔ Submodule.span ℂ (b '' (T : Set ι)) := by
      rw [← add_sub_cancel_right u v, h]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hv)
    have hu0 := Submodule.disjoint_def.mp hd u hmem hu
    rw [hu0, zero_add] at h
    exact Submodule.disjoint_def.mp hr x hx (h ▸ hv)


private def complement : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (b '' fresh b S)

private lemma full_disjoint : Disjoint S (complement b S) := by
  classical
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  obtain ⟨T,hT,ht⟩ := Submodule.mem_span_finite_of_mem_span hx'
  have hf := T.finite_toSet.preimage b.injective.injOn
  have he : b '' (hf.toFinset : Set ι) = (T : Set (X → ℂ)) := by
    rw [hf.coe_toFinset]
    exact image_preimage_eq_of_subset (hT.trans (image_subset_range _ _))
  have hs : (hf.toFinset : Set ι) ⊆ fresh b S := by
    rw [hf.coe_toFinset]
    intro i hi
    obtain ⟨j,hj,heq⟩ := hT hi
    exact b.injective heq ▸ hj
  apply Submodule.disjoint_def.mp (finite_disjoint b S hf.toFinset hs) x hx
  rwa [he]

private lemma normalized_compl [WellFoundedLT ι] :
    IsCompl S (complement b S) := by
  refine ⟨full_disjoint b S, codisjoint_iff_le_sup.mpr ?_⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  change b i ∈ S ⊔ complement b S
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i ∈ fresh b S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,hi,rfl⟩)
    · have hm : b i ∈ S ⊔ Submodule.span ℂ (b '' Iio i) := not_not.mp hi
      have hle : Submodule.span ℂ (b '' Iio i) ≤ S ⊔ complement b S := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ih j hj
      exact (sup_le le_sup_left hle) hm

variable {A : Set (X → ℂ)} {P Q : Module.End ℂ (X → ℂ)}

private lemma fixed (hp : P ∈ parameters b A) (x : X → ℂ) (hx : x ∈ LinearMap.range P) :
    P x = x := by
  have he : P.comp P = P := b.ext fun i => hp.2.1 i
  obtain ⟨y, rfl⟩ := hx
  exact LinearMap.congr_fun he y

private lemma killed (hp : P ∈ parameters b A) :
    complement b (LinearMap.range P) ≤ LinearMap.ker P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hp.2.2.1 i hi

private lemma rows_product (hp : P ∈ parameters b A) (x y : X → ℂ) :
    P (P x * P y) = P x * P y := by
  let L := LinearMap.mul ℂ (X → ℂ)
  have oneRow (i : ι) (v : X → ℂ) : P (P (b i) * P v) = P (b i) * P v := by
    have h : P.comp ((L (P (b i))).comp P) = (L (P (b i))).comp P :=
      b.ext fun j => hp.2.2.2 i j
    exact LinearMap.congr_fun h v
  have h : P.comp ((L (P y)).comp P) = (L (P y)).comp P := by
    apply b.ext
    intro i
    change P (P y * P (b i)) = P y * P (b i)
    rw [mul_comm]
    exact oneRow i y
  rw [mul_comm]
  exact LinearMap.congr_fun h x


private lemma parameter_range (hp : P ∈ parameters b A) :
    LinearMap.range P ∈ algebras A := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact hp.1 x
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨P x * P y, rows_product b hp x y⟩

private lemma parameter_unique [WellFoundedLT ι] (hp : P ∈ parameters b A)
    (hq : Q ∈ parameters b A) (he : LinearMap.range P = LinearMap.range Q) : P = Q := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ LinearMap.range P ⊔ complement b (LinearMap.range P) := by
    rw [codisjoint_iff.mp (normalized_compl b (LinearMap.range P)).codisjoint]
    trivial
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : P v = 0 := killed b hp hv
  have h2 : Q v = 0 := killed b hq (he ▸ hv)
  rw [map_add, map_add, h1, h2, fixed b hp u hu, fixed b hq u (he ▸ hu)]

private lemma parameter_exists [WellFoundedLT ι] (hs : S ∈ algebras A) :
    ∃ P ∈ parameters b A, LinearMap.range P = S := by
  have hc := normalized_compl b S
  let P := S.projection (complement b S) hc
  have he : LinearMap.range P = S := Submodule.range_projection hc
  have hmem (x) : P x ∈ S := Submodule.projection_apply_mem hc x
  refine ⟨P,⟨fun v => hs.1 _ (hmem v),?_,?_,?_⟩,he⟩
  · exact fun i => Submodule.projection_apply_of_mem_left hc (hmem (b i))
  · rw [he]
    intro i hi
    exact Submodule.projection_apply_of_mem_right hc (Submodule.subset_span ⟨i,hi,rfl⟩)
  · intro i j
    exact Submodule.projection_apply_of_mem_left hc (hs.2 _ (hmem (b i)) _ (hmem (b j)))

private lemma classify (A : Set (X → ℂ)) : classified A := by
  intro ι _ _ b
  constructor
  · refine ⟨fun _ hp => parameter_range b hp, fun _ hp _ hq he => parameter_unique b hp hq he, ?_⟩
    intro S hS
    exact parameter_exists b S hS
  · intro P _ Q hq
    constructor
    · intro h
      exact LinearMap.ext fun x => fixed b hq (P x) (h ⟨x,rfl⟩)
    · intro h
      rintro _ ⟨x,rfl⟩
      exact ⟨P x, LinearMap.congr_fun h x⟩

/-- In particular the classification can always be used, without a choice
of coordinates supplied by the caller. -/
theorem has_parameters (A : Set (X → ℂ)) :
    ∃ U : Set (Module.End ℂ (X → ℂ)),
      Set.BijOn (fun P : Module.End ℂ (X → ℂ) => LinearMap.range P) U (algebras A) := by
  classical
  let I := Module.Basis.ofVectorSpaceIndex ℂ (X → ℂ)
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let : WellFoundedLT I := ⟨WellOrderingRel.isWellOrder.wf⟩
  let B : Basis I ℂ (X → ℂ) := Module.Basis.ofVectorSpace ℂ (X → ℂ)
  exact ⟨parameters B A, (classify A B).1⟩


private lemma free_of_nonconstant [TopologicalSpace X] [PreconnectedSpace X] (f : X → ℂ)
    (hf : Continuous f) (hn : ∃ x y, f x ≠ f y) : freePowers f := by
  obtain ⟨x,y,hxy⟩ := hn
  have hinf : (Set.range f).Infinite := by
    intro hfin
    have hs := (isPreconnected_range hf).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
    exact hxy (hs (mem_range_self x) (mem_range_self y))
  have htr : Transcendental ℂ f := by
    apply transcendental_iff.mpr
    intro p hp
    apply p.eq_zero_of_infinite_isRoot
    apply hinf.mono
    rintro _ ⟨z,rfl⟩
    have hz := congrFun hp z
    rw [Polynomial.aeval_pi_apply] at hz
    change Polynomial.aeval (f z) p = (0:ℂ) at hz
    rw [Polynomial.aeval_def] at hz
    change Polynomial.eval₂ (RingHom.id ℂ) (f z) p = 0 at hz
    rw [Polynomial.eval₂_id] at hz
    exact hz
  have hi := (Polynomial.basisMonomials ℂ).linearIndependent.map'
    (Polynomial.aeval f).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp htr))
  have hpow : LinearIndependent ℂ (fun i : ℕ => f ^ i) := by
    simpa only [Polynomial.coe_basisMonomials, Function.comp_def,
      Polynomial.monomial_one_right_eq_X_pow, AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X]
      using hi
  exact hpow.comp (fun i : ℕ => i+1) (by intro i j h; exact Nat.succ.inj h)

private lemma no_free (hs : S ∈ algebras A) (hfin : FiniteDimensional ℂ S)
    (f : X → ℂ) (hf : f ∈ S) (hfree : freePowers f) : False := by
  have hm (k : ℕ) : f ^ (k+1) ∈ S := by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ]; exact hs.2 _ ih f hf
  let v : ℕ → S := fun k => ⟨_,hm k⟩
  have hli : LinearIndependent ℂ v := LinearIndependent.of_comp S.subtype hfree
  exact _root_.Infinite.not_finite hli.finite


private lemma zero_case (h : 0 ∈ A) :
    (⊥ : Submodule ℂ (X → ℂ)) ∈ algebras A ∧
      FiniteDimensional ℂ (⊥ : Submodule ℂ (X → ℂ)) := by
  refine ⟨⟨?_,?_⟩, Module.Finite.iff_fg.mpr Submodule.fg_bot⟩
  · intro f hf
    rwa [show f = 0 from hf]
  · intro f hf g _
    simp [show f = 0 from hf]

private lemma lOne_free (n : ℕ) (hn : 0 < n) (f : Rn n → ℂ)
    (hf : f ∈ lOne n) (hnz : f ≠ 0) : freePowers f := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g,hg,rfl⟩ := hf
  have hc : Continuous (𝓕 g) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply free_of_nonconstant _ hc
  by_contra! h
  have h0 : Tendsto (𝓕 g) (cocompact (Rn n)) (𝓝 0) := by
    simp_rw [show 𝓕 g = (fun w => ∫ v, Real.fourierChar (-inner ℝ v w) • g v)
      from funext (Real.fourier_eq g)]
    exact tendsto_integral_exp_inner_smul_cocompact g
  have he : 𝓕 g = fun _ => 𝓕 g 0 := funext fun x => h x 0
  rw [he] at h0
  have hz : 𝓕 g 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  exact hnz (by rw [he, hz]; rfl)

private lemma lOne_class (n : ℕ) (hn : 0 < n) (S : Submodule ℂ (Rn n → ℂ)) :
    (S ∈ algebras (lOne n) ∧ FiniteDimensional ℂ S) ↔ S = ⊥ := by
  constructor
  · rintro ⟨hs,hfin⟩
    apply (Submodule.eq_bot_iff S).mpr
    intro f hf
    by_contra h
    exact no_free S hs hfin f hf (lOne_free n hn f (hs.1 f hf) h)
  · rintro rfl
    apply zero_case
    refine ⟨0,integrable_zero _ _ _,?_⟩
    ext x
    simp [Real.fourier_eq]

private lemma dist_free (n : ℕ) (f : Cn n → ℂ) (hf : f ∈ compactDist n)
    (hne : ∃ x y, f x ≠ f y) : freePowers f :=
  free_of_nonconstant f hf.1.continuous hne

private lemma const_mem (n : ℕ) (c : ℂ) :
    (fun _ : Cn n => c) ∈ compactDist n := by
  refine ⟨differentiable_const c, ‖c‖+1,0,0,by positivity,le_rfl,?_⟩
  intro z
  simp

private lemma const_case (n : ℕ) :
    Submodule.span ℂ {(1 : Cn n → ℂ)} ∈ algebras (compactDist n) ∧
    FiniteDimensional ℂ (Submodule.span ℂ {(1 : Cn n → ℂ)}) := by
  refine ⟨⟨?_,?_⟩,Module.Finite.span_singleton ℂ _⟩
  · intro f hf
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    have he : c • (1 : Cn n → ℂ) = fun _ => c := by ext; simp
    rw [he]
    exact const_mem n c
  · intro f hf g hg
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ c hg


private lemma dist_class (n : ℕ) (S : Submodule ℂ (Cn n → ℂ)) :
    (S ∈ algebras (compactDist n) ∧ FiniteDimensional ℂ S) ↔
      S = ⊥ ∨ S = Submodule.span ℂ {(1 : Cn n → ℂ)} := by
  constructor
  · rintro ⟨hs,hfin⟩
    have hall : S ≤ Submodule.span ℂ {(1 : Cn n → ℂ)} := by
      intro f hf
      have hc (x y) : f x = f y := by
        by_contra h
        exact no_free S hs hfin f hf (dist_free n f (hs.1 _ hf) ⟨x,y,h⟩)
      refine Submodule.mem_span_singleton.mpr ⟨f 0,?_⟩
      ext x
      simpa using hc 0 x
    by_cases hz : S = ⊥
    · exact Or.inl hz
    right
    refine le_antisymm hall ((Submodule.span_singleton_le_iff_mem 1 S).mpr ?_)
    rw [Submodule.eq_bot_iff] at hz
    push Not at hz
    obtain ⟨f,hf,hne⟩ := hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hall hf)
    have hn : c ≠ 0 := fun he => hne (by simp [he])
    simpa [smul_smul,hn] using S.smul_mem c⁻¹ hf
  · rintro (rfl|rfl)
    · exact zero_case (const_mem n 0)
    · exact const_case n


open SchwartzMap Real
open scoped ContDiff

private lemma pairing (n : ℕ) (φ : 𝓢(Rn n, ℂ)) (f : Rn n → ℂ) (hf : Integrable f) :
    (∫ x, φ x • f x) = ∫ x, 𝓕⁻ φ x • 𝓕 f x := by
  have h (ψ : 𝓢(Rn n, ℂ)) : (∫ x, 𝓕 ψ x • f x) = ∫ x, ψ x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Rn n))
      Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf
  simpa only [fourier_fourierInv_eq] using h (𝓕⁻ φ)

private lemma faithful (n : ℕ) (f g : Rn n → ℂ) (hf : Integrable f) (hg : Integrable g) :
    𝓕 f = 𝓕 g ↔ f =ᵐ[volume] g := by
  refine ⟨?_,fun h => funext (Real.fourier_congr_ae h)⟩
  intro he
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro φ hφ hφc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hc.toSchwartzMap hd
  have hp : (∫ x, ψ x • f x) = ∫ x, ψ x • g x := by
    rw [pairing n ψ f hf, pairing n ψ g hg, he]
  simpa [ψ] using hp


private lemma dist_mul (n : ℕ) (f : Cn n → ℂ) (hf : f ∈ compactDist n)
    (g : Cn n → ℂ) (hg : g ∈ compactDist n) : f * g ∈ compactDist n := by
  obtain ⟨hf,C,R,k,hc,hr,hf'⟩ := hf
  obtain ⟨hg,D,U,l,hd,hu,hg'⟩ := hg
  refine ⟨hf.mul hg, C*D, R+U, k+l, by positivity, by positivity, ?_⟩
  intro z
  rw [Pi.mul_apply, norm_mul, pow_add, add_mul R U, Real.exp_add]
  have h := mul_le_mul (hf' z) (hg' z) (norm_nonneg _) (by positivity)
  exact h.trans_eq (by ring)

end
end ConvolutionRows

theorem OMA.solution : type_of% @OMA.S_mo_269147.main := by
  refine ⟨fun _ => ⟨ConvolutionRows.classify _, ConvolutionRows.classify _⟩, ?_,
    ConvolutionRows.dist_mul, ConvolutionRows.lOne_class, ConvolutionRows.dist_class,
    ConvolutionRows.lOne_free, ConvolutionRows.dist_free⟩
  intro n f g hf hg
  exact ⟨ConvolutionRows.faithful n f g hf hg, hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg,
    funext (Real.fourier_mul_convolution_eq hf hg)⟩
