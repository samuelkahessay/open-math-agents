import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Strategic similarity of proofs

Source: https://mathoverflow.net/questions/509682 (Tamas Nagy).
Credit: @samuelkahessay

The main existence question in the post, in its proposed path model.
Vertices are propositions, primitive arrows are typed inferences, and
terms are composable chains. Identity and association are normalized by
the path representation. We allow any further definitional equality on
terms respecting the unfolded key dependencies. In particular one may
identify different presentations of a derived rule with its expansion.
These are proof-relevant terms, not Lean proofs in the sort Prop.

The post does not prescribe how to tell which lemmas are key. Quantify
over every labelling by finite sets of semantic lemma identifiers,
recorded after unfolding. An inference may use several or no key lemmas.
In the non-syntactic requirement, proofs using the same key lemmas
should have distance zero. For strict comparison, a disjoint pair must
use at least one lemma between them, since two empty supports agree.
Precomposition means attaching the same proof before both chains.
-/

namespace OMA.S_mo_509682

open Quiver

universe u v w

variable {V : Type u} [Quiver.{v} V] {L : Type w} [DecidableEq L]

/-- Key dependencies of the whole proof, ignoring order and multiplicity. -/
def keys (label : ∀ {a b : V}, (a ⟶ b) → Finset L) {a : V} :
    ∀ {b : V}, Quiver.Path a b → Finset L
  | _, .nil => ∅
  | _, .cons p e => keys label p ∪ label e

/-- Distance evaluated on representatives of two terms with the same endpoints. -/
def gap (E : ∀ a b : V, Setoid (Quiver.Path a b))
    (D : ∀ a b : V, PseudoMetricSpace (Quotient (E a b)))
    {a b : V} (p q : Quiver.Path a b) : ℝ :=
  (D a b).dist (Quotient.mk (E a b) p) (Quotient.mk (E a b) q)

theorem main :
    ∀ (V : Type u) [Quiver.{v} V] (L : Type w) [DecidableEq L]
      (label : ∀ {a b : V}, (a ⟶ b) → Finset L)
      (E : ∀ a b : V, Setoid (Quiver.Path a b)),
      (∀ (a b : V) (p q : Quiver.Path a b), (E a b).r p q → keys label p = keys label q) →
      ∃ D : ∀ a b : V, PseudoMetricSpace (Quotient (E a b)),
        (∀ (a b : V) (p q : Quiver.Path a b),
          gap E D p q = 0 ↔ keys label p = keys label q) ∧
        (∀ (a b : V) (p q s t : Quiver.Path a b),
          (keys label p ∩ keys label q).Nonempty →
          Disjoint (keys label s) (keys label t) →
          (keys label s ∪ keys label t).Nonempty →
          gap E D p q < gap E D s t) ∧
        (∀ (a b c : V) (r : Quiver.Path a b) (p q : Quiver.Path b c),
          gap E D (r.comp p) (r.comp q) ≤ gap E D p q) := by
  sorry

end OMA.S_mo_509682
