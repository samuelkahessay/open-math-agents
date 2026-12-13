import OMAStatements.S_mo_140153

/-!
Take cycles as the presenting objects. The kernel of the presentation
in degree i+1 is the image of the incoming differential, giving the
required short exact sequence in degree i. In the converse direction,
compute cohomology with the supplied objects as the actual choices of
kernel and cokernel. At the derived level use Mathlib's right fraction
description, and reapply the construction to the common source.
-/

open CategoryTheory Limits DerivedCategory OMA.S_mo_140153

namespace OMA.P_mo_140153

universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  {B U V W Y : C} {H : ℤ → C}

/-- Postcomposition with a monomorphism does not change exactness. -/
lemma exact_post (f : U ⟶ V) (g : V ⟶ W) (m : W ⟶ Y) [Mono m] (d : V ⟶ Y)
    (e : g ≫ m = d) (h : f ≫ g = 0) (k : f ≫ d = 0) :
    (ShortComplex.mk f g h).Exact ↔ (ShortComplex.mk f d k).Exact := by
  let a : ShortComplex.mk f g h ⟶ ShortComplex.mk f d k :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) m (by simp) (by simpa using e.symm)
  have h₁ : Epi a.τ₁ := inferInstanceAs (Epi (𝟙 U))
  have h₂ : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 V))
  have h₃ : Mono a.τ₃ := inferInstanceAs (Mono m)
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

/-- An epimorphic cover of the kernel gives the same cokernel. -/
lemma exact_pre (f : U ⟶ V) (p : V ⟶ W) (a : B ⟶ U) [Epi a] (d : B ⟶ V)
    (e : a ≫ f = d) (h : f ≫ p = 0) (k : d ≫ p = 0) :
    (ShortComplex.mk d p k).Exact ↔ (ShortComplex.mk f p h).Exact := by
  let b : ShortComplex.mk d p k ⟶ ShortComplex.mk f p h :=
    ShortComplex.homMk a (𝟙 _) (𝟙 _) (by simpa using e) (by simp)
  have h₁ : Epi b.τ₁ := inferInstanceAs (Epi a)
  have h₂ : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 V))
  have h₃ : Mono b.τ₃ := inferInstanceAs (Mono (𝟙 W))
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono b

lemma exact_relabel (f : U ⟶ V) (p : V ⟶ W) (e : W ≅ Y) (h : f ≫ p = 0)
    (h' : f ≫ (p ≫ e.hom) = 0) (hc : IsColimit (CokernelCofork.ofπ p h)) :
    Epi (kernel.lift (p ≫ e.hom) f h') := by
  have he := (ShortComplex.mk f p h).exact_of_g_is_cokernel hc
  have hh := (exact_post f p e.hom _ rfl h h').mp he
  exact hh.epi_kernelLift

lemma exact_of_cover (p : V ⟶ W) (a : B ⟶ kernel p) [Epi a] (d : B ⟶ V)
    (e : a ≫ kernel.ι p = d) (h : d ≫ p = 0) :
    (ShortComplex.mk d p h).Exact := by
  apply (exact_pre (kernel.ι p) p a d e (kernel.condition p) h).mpr
  exact (ShortComplex.mk _ _ (kernel.condition p)).exact_of_f_is_kernel (kernelIsKernel p)

lemma prev (i : ℤ) : (ComplexShape.up ℤ).prev (i+1) = i :=
  (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)

lemma next (i : ℤ) : (ComplexShape.up ℤ).next i = i+1 :=
  (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)

/-- Record the epimorphism from cycles to cohomology. The differential
with codomain restricted to cycles then covers the next kernel. -/
lemma recover (K : CochainComplex C ℤ) (hK : ∀ i, Nonempty (K.homology i ≅ H i)) :
    ∃ D : Recipe H, D.splice = K := by
  let e (i : ℤ) := Classical.choice (hK i)
  let p (i : ℤ) := K.homologyπ i ≫ (e i).hom
  have h (i : ℤ) : K.toCycles i (i+1) ≫ p (i+1) = 0 := by simp [p]
  let q (i : ℤ) := kernel.lift (p (i+1)) (K.toCycles i (i+1)) (h i)
  have eq (i : ℤ) : q i ≫ kernel.ι (p (i+1)) ≫ K.iCycles (i+1) = K.d i (i+1) := by simp [q]
  have he (i : ℤ) : Epi (q i) :=
    exact_relabel _ _ (e (i+1)) (K.toCycles_comp_homologyπ i (i+1)) (h i)
      (K.homologyIsCokernel i (i+1) (prev i))
  have hz (i : ℤ) : K.iCycles i ≫ q i = 0 := by
    rw [← cancel_mono (kernel.ι (p (i+1)) ≫ K.iCycles (i+1)),Category.assoc,eq]
    simp
  have hs (i : ℤ) : (ShortComplex.mk (K.iCycles i) (q i) (hz i)).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (K.iCycles i))) (he i)
    apply (exact_post _ _ _ _ (eq i) (hz i) (K.iCycles_d i (i+1))).mpr
    exact (ShortComplex.mk _ _ (K.iCycles_d i (i+1))).exact_of_f_is_kernel
      (K.cyclesIsKernel i (i+1) (next i))
  let D : Recipe H :=
    ⟨(fun i => K.cycles i),p,fun i => by dsimp [p]; infer_instance,K.X,(fun i => K.iCycles i),q,hz,hs⟩
  refine ⟨D,HomologicalComplex.ext rfl ?_⟩
  intro i j hij
  change i+1 = j at hij
  subst j
  change D.splice.d i (i+1) ≫ 𝟙 _ = 𝟙 _ ≫ K.d i (i+1)
  rw [Category.comp_id,Category.id_comp]
  exact (CochainComplex.of_d D.T D.delta i).trans (eq i)

lemma computed (S : ShortComplex C) {Z Y : C} (z : Z ⟶ S.X₂) [Mono z] (p : Z ⟶ Y) [Epi p]
    (q : S.X₁ ⟶ kernel p) [Epi q] (eq : q ≫ kernel.ι p ≫ z = S.f)
    (hz : z ≫ S.g = 0) (he : (ShortComplex.mk z S.g hz).Exact) :
    Nonempty (S.homology ≅ Y) := by
  let hk : IsLimit (KernelFork.ofι z hz) := he.fIsKernel
  let u := hk.lift (KernelFork.ofι _ S.zero)
  have hu : u ≫ z = S.f := Fork.IsLimit.lift_ι hk
  have eu : q ≫ kernel.ι p = u := by
    rw [← cancel_mono z,Category.assoc,eq,hu]
  have hp : u ≫ p = 0 := by rw [← eu]; simp
  have hq := exact_of_cover p q u eu hp
  let hd : S.LeftHomologyData := ⟨Z,Y,z,p,hz,hk,hp,hq.gIsCokernel⟩
  exact ⟨hd.homologyIso⟩

lemma realize_succ (D : Recipe H) (i : ℤ) :
    Nonempty (D.splice.homology (i+1) ≅ H (i+1)) := by
  let S := D.splice.sc' i (i+1) (i+1+1)
  have hm (j : ℤ) : Mono (D.inc j) := (D.short j).mono_f
  have ep (j : ℤ) : Epi (D.pr j) := (D.short j).epi_g
  have hP : Epi (D.p (i+1)) := D.epi (i+1)
  have h₁ : D.pr i ≫ kernel.ι (D.p (i+1)) ≫ D.inc (i+1) = S.f :=
    (CochainComplex.of_d D.T D.delta i).symm
  have h₂ : D.pr (i+1) ≫ kernel.ι (D.p (i+1+1)) ≫ D.inc (i+1+1) = S.g :=
    (CochainComplex.of_d D.T D.delta (i+1)).symm
  have hz : D.inc (i+1) ≫ S.g = 0 := by
    rw [← h₂]
    change D.inc (i+1) ≫ D.pr (i+1) ≫ kernel.ι (D.p (i+1+1)) ≫ D.inc (i+1+1) = 0
    rw [← Category.assoc (D.inc (i+1)),D.zero,zero_comp]
  have he := (exact_post _ _ _ _ h₂ (D.zero (i+1)) hz).mp (D.short (i+1)).exact
  obtain ⟨e⟩ := @computed C _ _ S _ _ (D.inc (i+1)) (hm (i+1)) (D.p (i+1)) hP
    (D.pr i) (ep i) h₁ hz he
  exact ⟨D.splice.homologyIsoSc' i (i+1) (i+1+1) (prev i) (next (i+1)) ≪≫ e⟩

lemma realize (D : Recipe H) (i : ℤ) : Nonempty (D.splice.homology i ≅ H i) := by
  simpa using realize_succ D (i-1)

variable [HasDerivedCategory.{w} C]

noncomputable def transfer (K : CochainComplex C ℤ) (X : DerivedCategory C) (e : Q.obj K ≅ X) (i : ℤ) :
    K.homology i ≅ (homologyFunctor C i).obj X :=
  ((homologyFunctorFactors C i).app K).symm ≪≫ (homologyFunctor C i).mapIso e

lemma exhaust (X : DerivedCategory C) : (∀ i, Nonempty ((homologyFunctor C i).obj X ≅ H i)) ↔
    ∃ D : Recipe H, Nonempty (Q.obj D.splice ≅ X) := by
  constructor
  · intro hX
    let K := Q.objPreimage X
    let e : Q.obj K ≅ X := Q.objObjPreimageIso X
    obtain ⟨D,hD⟩ := recover (H := H) K (fun i =>
      ⟨transfer K X e i ≪≫ Classical.choice (hX i)⟩)
    exact ⟨D,⟨Q.mapIso (eqToIso hD) ≪≫ e⟩⟩
  · rintro ⟨D,⟨e⟩⟩ i
    exact ⟨(transfer D.splice X e i).symm ≪≫ Classical.choice (realize D i)⟩

/-- A roof representing an isomorphism has two invertible legs after
localization. Its domain has the prescribed cohomology too, so can
itself be recorded by a third list of extensions. -/
lemma identify (D E : Recipe H) :
    Nonempty (Q.obj D.splice ≅ Q.obj E.splice) ↔ Common D E := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨K,a,ha,b,hb⟩ := right_fac e.hom
    have eq : Q.map a ≫ e.hom = Q.map b := by rw [hb,IsIso.hom_inv_id_assoc]
    have ib : IsIso (Q.map b) := by rw [← eq]; infer_instance
    have qa := (isIso_Q_map_iff_quasiIso C a).mp ha
    have qb := (isIso_Q_map_iff_quasiIso C b).mp ib
    have hK (i : ℤ) : Nonempty (K.homology i ≅ H i) :=
      ⟨asIso (HomologicalComplex.homologyMap a i) ≪≫ Classical.choice (realize D i)⟩
    obtain ⟨F,hF⟩ := recover K hK
    subst K
    exact ⟨F,a,b,qa,qb⟩
  · rintro ⟨F,a,b,qa,qb⟩
    have ha := (isIso_Q_map_iff_quasiIso C a).mpr qa
    have hb := (isIso_Q_map_iff_quasiIso C b).mpr qb
    exact ⟨(asIso (Q.map a)).symm ≪≫ asIso (Q.map b)⟩

end OMA.P_mo_140153

open OMA.P_mo_140153

theorem OMA.solution : type_of% @OMA.S_mo_140153.main := by
  intro C _ _ _ H
  refine ⟨fun K => ⟨recover K,?_⟩,exhaust,identify⟩
  rintro ⟨D,rfl⟩
  exact realize D
