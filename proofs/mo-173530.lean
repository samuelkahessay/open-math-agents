import OMAStatements.S_mo_173530

/-!
Restricting a section and retaining one output coordinate produces an
additive operator. Families of maps on the coordinates commute with these
operators exactly when they are linear on every open and compatible with
restriction. A second induction on the free ring gives the local scalar
description, with uniqueness tested on the structure sheaf itself.
-/

open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_173530
open scoped Classical

namespace OMA.P_mo_173530

noncomputable section

universe u

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}

@[simp] lemma here (x : Γ(M,U)) : put M U x U = x :=
  Pi.single_eq_same _ _

lemma elsewhere (x : Γ(M,U)) (h : V ≠ U) : put M U x V = 0 :=
  Pi.single_eq_of_ne (M := fun W : X.Opens => ↥Γ(M, W)) h x

lemma putAdd (x y : Γ(M,U)) : put M U (x + y) = put M U x + put M U y :=
  Pi.single_add _ _ _

lemma ofEntry (M : X.Modules) (i : U ⟶ V) (a : Γ(X,U)) (x : Families M) :
    act M (FreeRing.of (⟨U, V, i, a⟩ : Label X)) x =
      put M U (a • M.presheaf.map i.op (x V)) := by
  unfold act
  rw [FreeRing.lift_of]
  rfl

lemma diagonal (M : X.Modules) (U : X.Opens) (a : Γ(X,U)) (x : Families M) :
    act M (FreeRing.of (⟨U, U, 𝟙 U, a⟩ : Label X)) x = put M U (a • x U) := by
  rw [ofEntry]
  simp

lemma oneEntry (M : X.Modules) (U : X.Opens) (x : Families M) :
    act M (FreeRing.of (⟨U, U, 𝟙 U, 1⟩ : Label X)) x = put M U (x U) := by
  rw [diagonal, one_smul]

def applyAll (f : M ⟶ N) (x : Families M) : Families N :=
  fun U => f.app U (x U)

lemma natural (f : M ⟶ N) (i : U ⟶ V) (x : Γ(M,V)) :
    f.app U (M.presheaf.map i.op x) = N.presheaf.map i.op (f.app V x) :=
  PresheafOfModules.naturality_apply f.val i.op x

lemma applyPut (f : M ⟶ N) (U : X.Opens) (x : Γ(M,U)) :
    applyAll f (put M U x) = put N U (f.app U x) := by
  funext V
  by_cases h : V = U
  · subst V
    simp [applyAll]
  · simp only [applyAll, elsewhere _ h, map_zero]

lemma intertwines (f : M ⟶ N) (r : R X) :
    ∀ x, applyAll f (act M r x) = act N r (applyAll f x) := by
  induction r using FreeRing.induction_on with
  | hn1 =>
    intro x
    rw [map_neg, map_neg, map_one, map_one]
    change applyAll f (-x) = -(applyAll f x)
    funext U
    simp [applyAll]
  | hb g =>
    rcases g with ⟨U, V, i, a⟩
    intro x
    rw [ofEntry, ofEntry, applyPut, Scheme.Modules.Hom.app_smul, natural]
    rfl
  | ha x y hx hy =>
    intro z
    rw [map_add, map_add]
    change applyAll f (act M x z + act M y z) = _ + _
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hx z) (hy z))
    funext U
    simp [applyAll]
  | hm x y hx hy =>
    intro z
    rw [map_mul, map_mul]
    change applyAll f (act M x (act M y z)) = act N x (act N y (applyAll f z))
    rw [hx,hy]

def push (f : M ⟶ N) : view M ⟶ view N :=
  ModuleCat.ofHom (R := R X) (X := ↥(view M)) (Y := ↥(view N))
    { toFun := applyAll f
      map_add' := fun _ _ => funext fun U => map_add (f.app U).hom _ _
      map_smul' := fun r x => intertwines f r x }

def embed (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} (R X) where
  obj := view
  map := push
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def transform (t : view M ⟶ view N) (x : Families M) : Families N :=
  t.hom x

lemma commutes (t : view M ⟶ view N) (r : R X) (x : Families M) :
    transform t (act M r x) = act N r (transform t x) :=
  t.hom.map_smul r x

def component (t : view M ⟶ view N) (U : X.Opens) (x : Γ(M,U)) : Γ(N,U) :=
  transform t (put M U x) U

/-- The generator for the identity inclusion labelled by one forces
each coordinate to depend only on its corresponding input. -/
lemma depends (t : view M ⟶ view N) (U : X.Opens) (x : Families M) :
    component t U (x U) = transform t x U := by
  have h := commutes t (FreeRing.of (⟨U,U,𝟙 U,1⟩ : Label X)) x
  rw [oneEntry, oneEntry] at h
  unfold component
  rw [h, here]

lemma component_smul (t : view M ⟶ view N) (U : X.Opens) (a : Γ(X,U)) (x : Γ(M,U)) :
    component t U (a • x) = a • component t U x := by
  have h := commutes t (FreeRing.of (⟨U,U,𝟙 U,a⟩ : Label X)) (put M U x)
  rw [diagonal, diagonal, here] at h
  unfold component
  rw [h, here]

lemma component_res (t : view M ⟶ view N) (i : U ⟶ V) (x : Γ(M,V)) :
    component t U (M.presheaf.map i.op x) = N.presheaf.map i.op (component t V x) := by
  have h := commutes t (FreeRing.of (⟨U,V,i,1⟩ : Label X)) (put M V x)
  rw [ofEntry, ofEntry, one_smul, one_smul, here] at h
  unfold component
  rw [h, here]

def localLinear (t : view M ⟶ view N) (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun := component t U
  map_add' x y := by
    unfold component
    rw [putAdd]
    exact congrArg (fun z : Families N => z U) (t.hom.map_add (put M U x) (put M U y))
  map_smul' a x := component_smul t U a x

def pull (t : view M ⟶ view N) : M ⟶ N := by
  refine ⟨⟨fun U => ModuleCat.ofHom (localLinear t U.unop), ?_⟩⟩
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact component_res t i.unop x

def fully (X : Scheme.{u}) : (embed X).FullyFaithful where
  preimage := fun t => pull t
  map_preimage := by
    intro M N t
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact funext (fun U => depends t U x)
  preimage_map := by
    intro M N f
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    change f.app U (put M U x U) = f.app U x
    rw [here]

lemma additive (X : Scheme.{u}) : (embed X).Additive := by
  constructor
  intro M N f g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

def Above (U : X.Opens) (x : Families M) : Prop :=
  ∀ W : X.Opens, U < W → x W = 0

/-- Each generator sends sections downwards under inclusion. -/
lemma stable (U : X.Opens) (g : Label X) (x : Families M) (hx : Above U x) :
    Above U (act M (FreeRing.of g) x) := by
  rcases g with ⟨V,W,i,a⟩
  intro T ht
  rw [ofEntry]
  by_cases h : T = V
  · subst T
    rw [here, hx W (lt_of_lt_of_le ht (leOfHom i)), map_zero, smul_zero]
  · exact elsewhere _ h

/-- On the quotient of two consecutive coordinate conditions (vanishing
strictly above U, then vanishing also at U), all operators are scalars. -/
lemma triangular (U : X.Opens) (r : R X) :
    ∃ a : Γ(X,U), ∀ (M : X.Modules) (x : Families M), Above U x →
      Above U (act M r x) ∧ act M r x U = a • x U := by
  induction r using FreeRing.induction_on with
  | hn1 =>
    refine ⟨-1, fun M x hx => ?_⟩
    rw [map_neg, map_one]
    change Above U (-x) ∧ -x U = (-1 : Γ(X,U)) • x U
    exact ⟨fun W hw => by rw [Pi.neg_apply, hx W hw, neg_zero], by simp⟩
  | hb g =>
    rcases g with ⟨V,W,i,a⟩
    by_cases hv : U = V
    · subst V
      by_cases hw : W = U
      · subst W
        have hi : i = 𝟙 U := Subsingleton.elim _ _
        subst i
        refine ⟨a, fun M x hx => ⟨stable U _ x hx, ?_⟩⟩
        rw [diagonal, here]
      · refine ⟨0, fun M x hx => ⟨stable U _ x hx, ?_⟩⟩
        rw [ofEntry, here, hx W (lt_of_le_of_ne (leOfHom i) (Ne.symm hw)),
          map_zero, smul_zero, zero_smul]
    · refine ⟨0, fun M x hx => ⟨stable U _ x hx, ?_⟩⟩
      rw [ofEntry, elsewhere _ hv, zero_smul]
  | ha r s hr hs =>
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hs
    refine ⟨a+b, fun M x hx => ?_⟩
    obtain ⟨hr,rU⟩ := ha M x hx
    obtain ⟨hs,sU⟩ := hb M x hx
    rw [map_add]
    change Above U (act M r x + act M s x) ∧
      act M r x U + act M s x U = (a+b) • x U
    exact ⟨fun W hw => by rw [Pi.add_apply, hr W hw, hs W hw, zero_add],
      by rw [rU,sU,add_smul]⟩
  | hm r s hr hs =>
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hs
    refine ⟨a*b, fun M x hx => ?_⟩
    obtain ⟨hs,sU⟩ := hb M x hx
    obtain ⟨hr,rU⟩ := ha M _ hs
    rw [map_mul]
    change Above U (act M r (act M s x)) ∧ act M r (act M s x) U = (a*b) • x U
    exact ⟨hr, by rw [rU,sU,mul_smul]⟩

lemma corners (U : X.Opens) (r : R X) : ∃! a : Γ(X,U), Corner U r a := by
  obtain ⟨a, ha⟩ := triangular U r
  have h : Corner U r a := by
    intro M x
    have hx : Above U (put M U x) := fun _ hw => elsewhere _ (ne_of_gt hw)
    exact (ha M _ hx).2.trans (by rw [here])
  refine ⟨a,h,?_⟩
  intro b hb
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have he := (hb O (1 : Γ(X,U))).symm.trans (h O (1 : Γ(X,U)))
  change b * 1 = a * 1 at he
  simpa using he

lemma allScalars (U : X.Opens) (a : Γ(X,U)) : ∃ r : R X, Corner U r a := by
  refine ⟨FreeRing.of ⟨U,U,𝟙 U,a⟩, fun M x => ?_⟩
  rw [diagonal, here, here]

end

end OMA.P_mo_173530

open OMA.P_mo_173530

theorem OMA.solution : type_of% @OMA.S_mo_173530.main := by
  intro X
  refine ⟨⟨embed X, (fully X).full, (fully X).faithful, additive X,
    fun _ => Iso.refl _, ?_⟩, fun U => ⟨corners U, allScalars U⟩⟩
  intro M N f x U
  rfl
