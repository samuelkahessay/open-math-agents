import OMAStatements.S_mo_440940

/-!
Use Mathlib's colimit of a locally directed diagram of open immersions.
The refinement step simultaneously tracks the two projections, in the
spirit of the one-base relative gluing lemma (Stacks Project, Tag 01LH).
The fiber product criterion is proved directly on test schemes using
the gluing of morphisms into the resulting colimit.
-/

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_440940

namespace OMA.P_mo_440940

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {I : Type u} [Preorder I]
  {A : Charts f g I} {c : Cocone A.D} {p : c.pt ⟶ X} {q : c.pt ⟶ Y}

lemma onPoints {D : I ⥤ Scheme.{u}} (a : D ⟶ (CategoryTheory.Functor.const I).obj X)
    {i j : I} (h : i ⟶ j) (z : D.obj i) : a.app j (D.map h z) = a.app i z := by
  rw [← Scheme.Hom.comp_apply, a.naturality]
  rfl

lemma compatible (A : Charts f g I) (i : I) (z : A.D.obj i) :
    f (A.a.app i z) = g (A.b.app i z) := by
  rw [← Scheme.Hom.comp_apply, A.square]
  rfl

/-- At a common image, refine the two rectangles at the projected pair.
The range condition supplies a point on the refinement. Injectivity in
the receiving chart supplies the second equality. -/
lemma directed (hr : Refines A) (ht : Transition A) :
    (A.D ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} a b x y h := by
    change A.D.map a x = A.D.map b y at h
    have hx : A.a.app i x = A.a.app j y := by
      rw [← onPoints A.a a, ← onPoints A.a b, h]
    have hy : A.b.app i x = A.b.app j y := by
      rw [← onPoints A.b a, ← onPoints A.b b, h]
    obtain ⟨l,li,lj,hl⟩ := hr i j _ _ (compatible A i x) (A.lands i x)
      (by rw [hx,hy]; exact A.lands j y)
    obtain ⟨z,hz⟩ := ((ht (homOfLE li)).2 x).mpr hl
    refine ⟨l,homOfLE li,homOfLE lj,z,hz,?_⟩
    change A.D.map (homOfLE lj) z = y
    have : IsOpenImmersion (A.D.map b) := (ht b).1
    apply (A.D.map b).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← A.D.map_comp,
      show homOfLE lj ≫ b = homOfLE li ≫ a by subsingleton, A.D.map_comp,
      Scheme.Hom.comp_apply, hz, h]

lemma glue (hr : Refines A) (ht : Transition A) :
    ∃ (c : Cocone A.D) (p : c.pt ⟶ X) (q : c.pt ⟶ Y), Glued A c p q ∧ Nonempty (IsColimit c) := by
  have h₀ : ∀ {i j : I} (h : i ⟶ j), IsOpenImmersion (A.D.map h) := fun h => (ht h).1
  have h₁ := directed hr ht
  let p : colimit A.D ⟶ X := colimit.desc A.D { pt := X, ι := A.a }
  let q : colimit A.D ⟶ Y := colimit.desc A.D { pt := Y, ι := A.b }
  have hp (i : I) : colimit.ι A.D i ≫ p = A.a.app i := colimit.ι_desc _ _
  have hq (i : I) : colimit.ι A.D i ≫ q = A.b.app i := colimit.ι_desc _ _
  refine ⟨colimit.cocone A.D,p,q,?_,⟨colimit.isColimit A.D⟩⟩
  refine ⟨?_,fun i => ⟨hp i,hq i⟩,?_,?_⟩
  · apply colimit.hom_ext
    intro i
    rw [← Category.assoc, ← Category.assoc, hp, hq, A.square]
  · intro i
    refine ⟨inferInstanceAs (IsOpenImmersion (colimit.ι A.D i)), ?_⟩
    intro z
    change z ∈ Set.range (colimit.ι A.D i) ↔ Inside A i (p z) (q z)
    constructor
    · rintro ⟨x,rfl⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp, hq]
      exact A.lands i x
    · intro hi
      obtain ⟨j,y,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective A.D z
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp, hq] at hi
      obtain ⟨l,li,lj,hl⟩ := hr i j _ _ (compatible A j y) hi (A.lands j y)
      obtain ⟨x,hx⟩ := ((ht (homOfLE lj)).2 y).mpr hl
      refine ⟨A.D.map (homOfLE li) x, ?_⟩
      rw [← hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, colimit.w, colimit.w]
  · intro z
    exact Scheme.IsLocallyDirected.ι_jointly_surjective A.D z

lemma necessary {c : Cocone A.D} {p : c.pt ⟶ X} {q : c.pt ⟶ Y}
    (hg : Glued A c p q) : Transition A := by
  intro i j h
  have hi : IsOpenImmersion (c.ι.app i) := (hg.2.2.1 i).1
  have hj : IsOpenImmersion (c.ι.app j) := (hg.2.2.1 j).1
  have hc : IsOpenImmersion (A.D.map h ≫ c.ι.app j) := by rw [c.w]; exact hi
  refine ⟨IsOpenImmersion.of_comp _ (c.ι.app j), fun z => ?_⟩
  rw [← (hg.2.1 j).1, ← (hg.2.1 j).2, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, ← (hg.2.2.1 i).2]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, by rw [← Scheme.Hom.comp_apply, c.w]⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, (c.ι.app j).isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply,c.w,hx])⟩

/-- The image requirement on maps from a test scheme is sufficient for
factorization through the relevant chart because it is open. -/
lemma factor (hg : Glued A c p q) {i : I} {T : Scheme.{u}} (l : T ⟶ c.pt)
    {x : T ⟶ X} {y : T ⟶ Y} (h : ∀ t : T, Inside A i (x t) (y t))
    (hx : l ≫ p = x) (hy : l ≫ q = y) : ∃ d, d ≫ c.ι.app i = l := by
  have hi : IsOpenImmersion (c.ι.app i) := (hg.2.2.1 i).1
  have hf : Set.range l ⊆ Set.range (c.ι.app i) := by
    rintro _ ⟨t,rfl⟩
    rw [(hg.2.2.1 i).2, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hx, hy]
    exact h t
  exact ⟨IsOpenImmersion.lift _ _ hf, IsOpenImmersion.lift_fac _ _ hf⟩

lemma fromProduct (hg : Glued A c p q) (H : IsPullback p q f g) : LocalProducts A := by
  intro i T x y h inside
  have hi : IsOpenImmersion (c.ι.app i) := (hg.2.2.1 i).1
  obtain ⟨hp,hq⟩ := hg.2.1 i
  obtain ⟨l,hl⟩ := factor hg (H.lift x y h) inside (H.lift_fst _ _ _) (H.lift_snd _ _ _)
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · rw [← hp, ← Category.assoc, hl, H.lift_fst]
  · rw [← hq, ← Category.assoc, hl, H.lift_snd]
  · rintro d ⟨hd,hd'⟩
    rw [← cancel_mono (c.ι.app i), hl]
    apply H.hom_ext
    · rw [Category.assoc, hp, hd, H.lift_fst]
    · rw [Category.assoc, hq, hd', H.lift_snd]

lemma oneRectangle (hg : Glued A c p q) (H : LocalProducts A)
    (i : I) (T : Scheme.{u}) (x : T ⟶ X) (y : T ⟶ Y) (h : x ≫ f = y ≫ g)
    (inside : ∀ t : T, Inside A i (x t) (y t)) :
    ∃! l : T ⟶ c.pt, l ≫ p = x ∧ l ≫ q = y := by
  obtain ⟨hp,hq⟩ := hg.2.1 i
  obtain ⟨l,⟨hl,hl'⟩,uniq⟩ := H i T x y h inside
  refine ⟨l ≫ c.ι.app i,⟨by rw [Category.assoc, hp, hl],by rw [Category.assoc,hq,hl']⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  obtain ⟨e,he⟩ := factor hg d inside hd hd'
  have eq : e = l := uniq e
    ⟨by rw [← hp, ← Category.assoc, he, hd],by rw [← hq, ← Category.assoc, he, hd']⟩
  rw [← eq,he]

/-- Cover the test scheme, rather than the still-to-be-constructed
fiber product. On each overlap both candidate lifts lie over the same
pair in the first rectangle, so local uniqueness gives compatibility. -/
lemma test (hc : Covers A) (hg : Glued A c p q) (hl : LocalProducts A)
    (T : Scheme.{u}) (x : T ⟶ X) (y : T ⟶ Y) (h : x ≫ f = y ≫ g) :
    ∃! l : T ⟶ c.pt, l ≫ p = x ∧ l ≫ q = y := by
  let O (i : I) : T.Opens := (x ⁻¹ᵁ A.U i) ⊓ (y ⁻¹ᵁ A.V i)
  let C : T.OpenCover := {
    I₀ := I
    X := fun i => (O i).toScheme
    f := fun i => (O i).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_,inferInstance⟩
      intro t
      obtain ⟨i,hi⟩ := hc (x t) (y t) (by rw [← Scheme.Hom.comp_apply,h]; rfl)
      exact ⟨i,⟨t,hi⟩,rfl⟩ }
  have hin (i : C.I₀) (t : C.X i) : Inside A i (x (C.f i t)) (y (C.f i t)) := by
    exact (show ↥(O i) from t).property
  have hu (i : C.I₀) : ∃! l : C.X i ⟶ c.pt, l ≫ p = C.f i ≫ x ∧ l ≫ q = C.f i ≫ y :=
    oneRectangle hg hl i _ _ _ (by rw [Category.assoc,h,Category.assoc]) (hin i)
  choose l hspec using fun i => (hu i).exists
  have hglue (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ l i =
      pullback.snd _ _ ≫ l j := by
    let a := pullback.fst (C.f i) (C.f j)
    let b := pullback.snd (C.f i) (C.f j)
    have eq : b ≫ C.f j = a ≫ C.f i := pullback.condition.symm
    apply (oneRectangle hg hl i _ (a ≫ C.f i ≫ x) (a ≫ C.f i ≫ y)
      (by simp only [Category.assoc,h]) (fun t => hin i (a t))).unique
    · exact ⟨by rw [Category.assoc,(hspec i).1],by rw [Category.assoc,(hspec i).2]⟩
    · change (b ≫ l j) ≫ p = _ ∧ (b ≫ l j) ≫ q = _
      constructor
      · rw [Category.assoc,(hspec j).1, ← Category.assoc,eq,Category.assoc]
      · rw [Category.assoc,(hspec j).2, ← Category.assoc,eq,Category.assoc]
  refine ⟨C.glueMorphisms l hglue,⟨?_,?_⟩,?_⟩
  · apply C.hom_ext
    intro i
    rw [← Category.assoc,C.ι_glueMorphisms,(hspec i).1]
  · apply C.hom_ext
    intro i
    rw [← Category.assoc,C.ι_glueMorphisms,(hspec i).2]
  · rintro d ⟨hd,hd'⟩
    apply C.hom_ext
    intro i
    rw [C.ι_glueMorphisms]
    exact (hu i).unique ⟨by rw [Category.assoc,hd],by rw [Category.assoc,hd']⟩ (hspec i)

lemma toProduct (hc : Covers A) (hg : Glued A c p q) (hl : LocalProducts A) :
    IsPullback p q f g := by
  refine IsPullback.mk' hg.1 ?_ (fun T x y h => (test hc hg hl T x y h).exists)
  intro T l l' h h'
  apply (test hc hg hl T (l' ≫ p) (l' ≫ q)
    (by rw [Category.assoc,hg.1,Category.assoc])).unique ⟨h,h'⟩ ⟨rfl,rfl⟩

end OMA.P_mo_440940

open OMA.P_mo_440940

theorem OMA.solution : type_of% @OMA.S_mo_440940.main := by
  intro X Y Z f g I _ A
  constructor
  · intro hr
    refine ⟨glue hr, ?_⟩
    rintro ⟨c,p,q,h,_⟩
    exact necessary h
  · intro hc c p q hg
    exact ⟨fromProduct hg, toProduct hc hg⟩
