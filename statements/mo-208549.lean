import Mathlib

/-!
# Almost rational point

Source: https://mathoverflow.net/questions/208549 (Gazerun)
Credit: @samuelkahessay

Choose an affine K-chart containing p, with coordinates cutting it out by
equations E. The chart is defined over K, so it contains the whole orbit.
Choose absolute values on Kbar extending the places in S, and a tolerance
at each. We allow arbitrary finite sets of such absolute values.
The quantitative notion below depends on the chosen coordinates and scales.

The one-point condition in the question and a condition on the diameter
of the orbit agree at nonarchimedean places and differ by at most a factor
two in general. The diameter bound persists under conjugating the chosen
extensions. One common rational center in the ambient affine space works
simultaneously at every place, with explicit loss depending on the orbit
size d and the local value of d. This center need not belong to the variety.
At zero tolerance, any nonempty S detects precisely the actual K-points.
-/

namespace OMA.S_mo_208549

noncomputable section
open scoped Classical

abbrev Kbar (K : Type) [Field K] := AlgebraicClosure K
abbrev AutK (K : Type) [Field K] := Kbar K ≃ₐ[K] Kbar K
abbrev ExtAbs (K : Type) [Field K] := AbsoluteValue (Kbar K) ℝ
abbrev TupleK (K : Type) [Field K] (n : ℕ) := Fin n → Kbar K

variable {K : Type} [Field K] {n : ℕ}

def onChart (E : Set (MvPolynomial (Fin n) K)) (p : TupleK K n) : Prop :=
  ∀ f ∈ E, MvPolynomial.eval₂ (algebraMap K (Kbar K)) p f = 0

def conjPoint (σ : AutK K) (p : TupleK K n) : TupleK K n := fun i => σ (p i)

def almost (p : TupleK K n) (S : Finset (ExtAbs K)) (ε : ExtAbs K → ℝ) : Prop :=
  ∀ v ∈ S, ∀ σ : AutK K, ∀ i, v (p i - σ (p i)) ≤ ε v

def diameterBound (p : TupleK K n) (S : Finset (ExtAbs K)) (ε : ExtAbs K → ℝ) : Prop :=
  ∀ v ∈ S, ∀ σ τ : AutK K, ∀ i, v (σ (p i) - τ (p i)) ≤ ε v

def centeredAt (p : TupleK K n) (S : Finset (ExtAbs K)) (q : Fin n → K)
    (ε : ExtAbs K → ℝ) : Prop :=
  ∀ v ∈ S, ∀ σ : AutK K, ∀ i, v (algebraMap K (Kbar K) (q i) - σ (p i)) ≤ ε v

def widen (ε : ExtAbs K → ℝ) (v : ExtAbs K) : ℝ :=
  if IsNonarchimedean v then ε v else 2 * ε v

def traceRadius (d : ℕ) (ε : ExtAbs K → ℝ) (v : ExtAbs K) : ℝ :=
  (if IsNonarchimedean v then ε v else (d : ℝ) * ε v) / v (d : Kbar K)

theorem main : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (E : Set (MvPolynomial (Fin n) K)) (p : TupleK K n), onChart E p →
    ∃ (O : Finset (TupleK K n)) (q : Fin n → K),
      (∀ x, x ∈ O ↔ ∃ σ : AutK K, conjPoint σ p = x) ∧ O.Nonempty ∧
      (∀ i, algebraMap K (Kbar K) (q i) = (∑ x ∈ O, x i) / (O.card : Kbar K)) ∧
      ∀ (S : Finset (ExtAbs K)) (ε : ExtAbs K → ℝ), (∀ v ∈ S, 0 ≤ ε v) →
        (diameterBound p S ε → almost p S ε) ∧
        (almost p S ε → diameterBound p S (widen ε)) ∧
        (diameterBound p S ε → centeredAt p S q (traceRadius O.card ε)) ∧
        (almost p S ε → centeredAt p S q (traceRadius O.card (widen ε))) ∧
        (∀ u, centeredAt p S u ε → diameterBound p S (widen ε)) ∧
        (diameterBound p S ε → ∀ v ∈ S, ∀ ρ σ τ : AutK K, ∀ i,
          v (ρ (σ (p i) - τ (p i))) ≤ ε v) ∧
        (S.Nonempty → (almost p S (fun _ => 0) ↔
          ∃ u : Fin n → K, (∀ i, algebraMap K (Kbar K) (u i) = p i) ∧
            ∀ f ∈ E, MvPolynomial.eval u f = 0)) := by
  sorry

end
end OMA.S_mo_208549
