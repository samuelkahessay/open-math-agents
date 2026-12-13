import Mathlib

/-!
# A question about indecomposable continua.

Source: https://mathoverflow.net/questions/37411
Credit: @samuelkahessay

The source uses the word continuum for any infinite, complete, separable and connected
metric space, not necessarily compact. Such a continuum `C` is called indecomposable when
it is not the union of two of its proper infinite subsets each of which is itself a
continuum. For a non-compact indecomposable continuum `C`, the source lets `S` be the set
of all proper infinite subsets of `C` that are themselves continua and asks what can be
said about the cardinal number of `S`.

We give sharp general bounds, a characterization of the zero case,
and a sufficient condition for uncountability. The existence input for
attaining zero is David Lipham, "Widely-connected sets in the bucket-handle
continuum", Fundamenta Mathematicae 240 (2018), 161–174, arXiv:1608.00292.
His completely metrizable widely-connected planar example, with a compatible
complete metric, supplies a noncompact separable instance. The Lean result
proves the zero criterion and the implication to indecomposability for
every such space. It does not formalize Lipham's construction.

For the other extreme we construct, from *any* space as in the question,
a new noncompact indecomposable continuum with exactly continuum many proper
subcontinua. We do not claim a classification of intermediate cardinals.

A subset is treated as a metric space with the induced metric, so that it is a continuum
exactly when it is infinite, complete, separable and connected.
-/

namespace OMA.S_mo_37411

open Set TopologicalSpace
open scoped Cardinal

universe u

/-- A subset `A` of a metric space is itself a continuum in the sense of the source
when, with the induced metric, it is an infinite, complete, separable and connected
metric space. -/
def IsSubcontinuum {C : Type u} [MetricSpace C] (A : Set C) : Prop :=
  A.Infinite ∧ IsComplete A ∧ IsSeparable A ∧ IsConnected A

/-- The source's indecomposability: `C` is not the union of two of its proper
infinite subsets each of which is itself a continuum. -/
def Indecomposable (C : Type u) [MetricSpace C] : Prop :=
  ¬ ∃ A B : Set C, A ≠ univ ∧ B ≠ univ ∧ IsSubcontinuum A ∧ IsSubcontinuum B ∧
    A ∪ B = univ

/-- The set `S` of the source: all proper infinite subsets of `C` that are
themselves continua. -/
def properSubcontinua (C : Type u) [MetricSpace C] : Set (Set C) :=
  {A | A ≠ univ ∧ IsSubcontinuum A}


/-- Wide connectedness, with connectedness already assumed on C. -/
def WidelyConnected (C : Type u) [MetricSpace C] : Prop :=
  ∀ A : Set C, IsConnected A → A.Nontrivial → Dense A

theorem main : ∀ (C : Type u) [MetricSpace C] [CompleteSpace C] [SeparableSpace C]
    [ConnectedSpace C] [Infinite C], ¬ CompactSpace C →
    (#(properSubcontinua C) = 0 ↔ WidelyConnected C) ∧
    (WidelyConnected C → Indecomposable C) ∧
    (Indecomposable C →
      #(properSubcontinua C) ≤ 𝔠 ∧
      (∀ A ∈ properSubcontinua C, IsClosed A ∧ IsNowhereDense A ∧ IsConnected Aᶜ) ∧
      (⋃₀ properSubcontinua C = univ → ℵ₀ < #(properSubcontinua C)) ∧
      ∃ (D : Type u) (_ : MetricSpace D), CompleteSpace D ∧ SeparableSpace D ∧
        ConnectedSpace D ∧ Infinite D ∧ ¬ CompactSpace D ∧
        Indecomposable D ∧ #(properSubcontinua D) = 𝔠) := by
  sorry

end OMA.S_mo_37411

