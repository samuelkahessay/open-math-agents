import Mathlib

/-!
# Biadjoint obstructions for the forgetful pseudofunctors on topoi

Source: https://mathoverflow.net/questions/477553
Credit: @samuelkahessay

Take the ordinary conventions with all natural transformations, the
degenerate topos allowed, and CAT large enough to contain the locally
small categories under discussion. Use the direction of the functors
and transformations being retained (opposite or co-opposite on
geometric morphisms as necessary). None of the three forgetful
pseudofunctors then has a biadjoint on either side on the whole domain.

We prove the incompatible hom-category requirements directly, without
needing a bicategory of all topoi. The four tests correspond as follows.

* Right biadjoints, all three cases. Test the hom-equivalence at the
  one-object one-arrow topos and the discrete two-object category.
  All three kinds of functor preserve terminal objects. Evaluation
  of functors out of the terminal category is fully faithful. We would
  get a full functor from the discrete pair landing in terminal objects.
* Logical left biadjoint at the terminal category. The logical functors
  from the proposed free topos D to Set would form a category equivalent
  to Set. In particular there would be a faithful family indexed by Set
  preserving the common unequal-pair relations. These are the pullbacks
  of false along equality. Logical functors preserve both, even when D
  itself is not Boolean. Every natural transformation between these
  Set-valued functors must therefore be injective at each object.
* Direct-image left biadjoint at the terminal category. Replace logical
  functors by direct images into Set. This time even fullness is
  impossible. Each of these right adjoints is represented by a terminal
  object since its left adjoint preserves the singleton.
* Inverse-image left biadjoint at the large discrete category on BigIndex.
  A Grothendieck topos D has a small generating family. Restriction to
  it detects all transformations out of a left adjoint D → Set. The
  resulting small endomorphism sets prevent a faithful family indexed
  by the functor category from this discrete category to Set.

The existing answer gives an inverse-image construction for **small**
input categories by Diaconescu's theorem. The last obstruction is
specifically to extension to all large inputs. Likewise we do not
replace natural transformations by natural isomorphisms.
-/

namespace OMA.S_mo_477553

open CategoryTheory CategoryTheory.Limits
universe u

variable {D : Type (u+1)} [Category.{u} D]

/-- Common unequal-pair relations. In an elementary topos take E X
to be the inverse image of false under the equality predicate of X.
A logical functor into sets sends it to the complement of the diagonal. -/
def Inequalities (E : D → D) (l r : ∀ X, E X ⟶ X) (F : D ⥤ Type u) : Prop :=
  ∀ (X : D) (x y : F.obj X), x ≠ y ↔
    ∃ z : F.obj (E X), F.map (l X) z = x ∧ F.map (r X) z = y

/-- A small generating family in the usual arrow-separation sense. -/
def Generates {ι : Type u} (A : ι → D) : Prop :=
  ∀ {X Y : D} (f g : X ⟶ Y), (∀ i (p : A i ⟶ X), p ≫ f = p ≫ g) → f = g

/-- A large discrete indexing type containing a copy of every small type. -/
abbrev BigIndex := Σ T : Type u, T

theorem main :
    ∀ (D : Type (u+1)) [Category.{u} D],
    (¬ ∃ J : Discrete Bool ⥤ D, J.Full ∧ ∀ x, Nonempty (IsTerminal (J.obj x))) ∧
    (∀ (E : D → D) (l r : ∀ X, E X ⟶ X),
      ¬ ∃ J : Type u ⥤ (D ⥤ Type u), J.Faithful ∧
        ∀ X, Inequalities E l r (J.obj X)) ∧
    (¬ ∃ J : Type u ⥤ (D ⥤ Type u), J.Full ∧
      ∀ X, ∃ P : Type u ⥤ D, Nonempty (P ⊣ J.obj X) ∧
        Nonempty (IsTerminal (P.obj PUnit))) ∧
    (∀ (ι : Type u) (A : ι → D), Generates A →
      ¬ ∃ J : (Discrete BigIndex.{u} ⥤ Type u) ⥤ (D ⥤ Type u), J.Faithful ∧
        ∀ X, (J.obj X).IsLeftAdjoint) := by
  sorry

end OMA.S_mo_477553

