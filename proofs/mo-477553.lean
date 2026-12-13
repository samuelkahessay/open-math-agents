import OMAStatements.S_mo_477553

/-!
Test the proposed hom-equivalences at the terminal category, the
degenerate topos and Set. For inverse images the large-domain
obstruction is size: a generating family detects natural transformations
out of a left adjoint, while even a constant family of two-element sets
on a sufficiently large discrete category has too many endomorphisms.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_477553
namespace OMA.P_mo_477553

universe u
variable {D : Type (u+1)} [Category.{u} D]

lemma right_test (J : Discrete Bool ⥤ D) [J.Full]
    (h : ∀ x, Nonempty (IsTerminal (J.obj x))) : False := by
  obtain ⟨t⟩ := h (.mk true)
  have e : false = true := Discrete.eq_of_hom (J.preimage (t.from (J.obj (.mk false))))
  contradiction

lemma injective {E : D → D} {l r : ∀ X, E X ⟶ X} {F G : D ⥤ Type u}
    (hf : Inequalities E l r F) (hg : Inequalities E l r G) (a : F ⟶ G)
    (X : D) : Function.Injective (a.app X) := by
  intro x y he
  by_contra ne
  obtain ⟨z, rfl, rfl⟩ := (hf X x y).mp ne
  apply (hg X _ _).mpr _ he
  exact ⟨a.app _ z, (a.naturality_apply (l X) z).symm, (a.naturality_apply (r X) z).symm⟩

lemma logical (E : D → D) (l r : ∀ X, E X ⟶ X)
    (J : Type u ⥤ (D ⥤ Type u)) [J.Faithful]
    (h : ∀ X, Inequalities E l r (J.obj X)) : False := by
  let f (b : Bool) : PUnit.{u+1} ⟶ ULift.{u} Bool := TypeCat.ofHom (fun _ => ⟨b⟩)
  let c : ULift.{u} Bool ⟶ PUnit.{u+1} := TypeCat.ofHom (fun _ => .unit)
  have e : J.map (f false) ≫ J.map c = J.map (f true) ≫ J.map c := by
    rw [← J.map_comp, ← J.map_comp]
    rfl
  have same : f false = f true := by
    apply J.map_injective
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    apply injective (h _) (h _) (J.map c) X
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e X) x
  have bad : false = true := congrArg (fun t => (t PUnit.unit).down) same
  contradiction

lemma section_map {F G : D ⥤ Type u} {P Q : Type u ⥤ D}
    (h : P ⊣ F) (k : Q ⊣ G) (t : IsTerminal (P.obj PUnit)) : Nonempty (F ⟶ G) := by
  let a := t.from (Q.obj PUnit)
  let b (X : D) (x : F.obj X) :=
    (h.homEquiv PUnit X).symm (TypeCat.ofHom (fun _ => x))
  let η (X : D) : F.obj X ⟶ G.obj X :=
    TypeCat.ofHom fun x => ((k.homEquiv PUnit X) (a ≫ b X x)) PUnit.unit
  refine ⟨⟨η, ?_⟩⟩
  intro X Y f
  apply ConcreteCategory.hom_ext
  intro x
  have hb : b Y (F.map f x) = b X x ≫ f := by
    apply (h.homEquiv PUnit Y).injective
    rw [h.homEquiv_naturality_right]
    simp only [b, Equiv.apply_symm_apply]
    rfl
  change ((k.homEquiv PUnit Y) (a ≫ b Y (F.map f x))) PUnit.unit =
    G.map f (((k.homEquiv PUnit X) (a ≫ b X x)) PUnit.unit)
  rw [hb, ← Category.assoc, k.homEquiv_naturality_right]
  rfl

lemma direct (J : Type u ⥤ (D ⥤ Type u)) [J.Full]
    (h : ∀ X, ∃ P : Type u ⥤ D, Nonempty (P ⊣ J.obj X) ∧ Nonempty (IsTerminal (P.obj PUnit))) :
    False := by
  obtain ⟨P,⟨p⟩,⟨t⟩⟩ := h PUnit
  obtain ⟨Q,⟨q⟩,_⟩ := h (ULift.{u} Empty)
  obtain ⟨m⟩ := section_map p q t
  exact (J.preimage m PUnit.unit).down.elim

lemma detect {ι : Type u} {A : ι → D} (hA : Generates A)
    (F : D ⥤ Type u) [F.IsLeftAdjoint] :
    Function.Injective (fun t : F ⟶ F => fun i => t.app (A i)) := by
  intro t s e
  let h := Adjunction.ofIsLeftAdjoint F
  apply NatTrans.ext
  funext X
  apply (h.homEquiv X (F.obj X)).injective
  apply hA
  intro i p
  rw [← h.homEquiv_naturality_left, ← h.homEquiv_naturality_left,
    t.naturality, s.naturality]
  rw [show t.app (A i) = s.app (A i) from congrFun e i]

lemma too_large (T : Type u) (e : BigIndex.{u} → T) : ¬ Function.Injective e := by
  intro he
  apply Function.cantor_injective (fun s : Set T => e ⟨Set T, s⟩)
  intro s t h
  exact eq_of_heq (Sigma.mk.inj (he h)).2

lemma inverse (ι : Type u) (A : ι → D) (hA : Generates A)
    (J : (Discrete BigIndex.{u} ⥤ Type u) ⥤ (D ⥤ Type u)) [J.Faithful]
    (h : ∀ X, (J.obj X).IsLeftAdjoint) : False := by
  classical
  let V : Discrete BigIndex.{u} ⥤ Type u := Discrete.functor (fun _ => ULift.{u} Bool)
  let t (i : BigIndex.{u}) : V ⟶ V := Discrete.natTrans fun j =>
    TypeCat.ofHom (fun _ => (⟨decide (j.as = i)⟩ : ULift.{u} Bool))
  have ht : Function.Injective t := by
    intro i j he
    have he' := congrArg (fun g : V ⟶ V => g.app (.mk i) (ULift.up false : ULift.{u} Bool)) he
    change (ULift.up (decide (i = i)) : ULift.{u} Bool) = ULift.up (decide (i = j)) at he'
    simpa using he'
  have hf : (J.obj V).IsLeftAdjoint := h V
  exact too_large (∀ i, (J.obj V).obj (A i) ⟶ (J.obj V).obj (A i)) _
    ((detect hA (J.obj V)).comp (J.map_injective.comp ht))

end OMA.P_mo_477553

open OMA.P_mo_477553

theorem OMA.solution : type_of% @OMA.S_mo_477553.main := by
  intro D _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨J,full,h⟩
    exact right_test J h
  · rintro E l r ⟨J,faith,h⟩
    exact logical E l r J h
  · rintro ⟨J,full,h⟩
    exact direct J h
  · rintro ι A hA ⟨J,faith,h⟩
    exact inverse ι A hA J h

