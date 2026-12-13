import OMAStatements.S_mo_479486
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

open Set Filter Topology OMA.S_mo_479486
open scoped unitInterval

namespace OMA.P_mo_479486

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Openness of the units gives a convex neighbourhood of each point
in which every chord passes the purely algebraic test. -/
private theorem chain {S : Set A} (hu : ∀ x : S, IsUnit (x : A)) (a b : S)
    (h : Joined a b) : ByExactSequences S a b := by
  obtain ⟨p⟩ := h
  let W := {t : I | ByExactSequences S a (p t)}
  have near (t : I) : ∀ᶠ u in 𝓝 t, ByExactSequences S (p t) (p u) := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Units.isOpen _ (hu (p t))
    have hc : Continuous (fun u => (p u : A)) := continuous_subtype_val.comp p.continuous
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with u hu'
    apply Relation.EqvGen.rel
    intro s hs hs'
    exact hsub (convex_ball _ _ (Metric.mem_ball_self hr) hu'
      (sub_nonneg.mpr hs') hs (sub_add_cancel _ _))
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [near t] with u hu'
    exact Relation.EqvGen.trans _ _ _ ht hu'
  have hc : IsClosed W := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [near t] with u hu'
    intro hw
    exact ht (Relation.EqvGen.trans _ _ _ hw (Relation.EqvGen.symm _ _ hu'))
  have h0 : (0 : I) ∈ W := by
    change ByExactSequences S a (p 0)
    rw [p.source]
    exact Relation.EqvGen.refl _
  have h1 : (1 : I) ∈ W := (show IsClopen W from ⟨hc,ho⟩).eq_univ ⟨0,h0⟩ ▸ mem_univ _
  change ByExactSequences S a (p 1) at h1
  rwa [p.target] at h1

omit [CompleteSpace A] in
private theorem path_of_chain {S : Set A}
    (step : ∀ a b : S, SplitPencil (a : A) (b : A) → Joined a b)
    {a b : S} (h : ByExactSequences S a b) : Joined a b := by
  induction h with
  | rel a b h => exact step a b h
  | refl a => exact Joined.refl a
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [CompleteSpace A] in
private theorem units_step (a b : {x : A // IsUnit x}) (h : SplitPencil (a : A) (b : A)) :
    Joined a b := by
  let f (t : I) := (1 - (t : ℝ)) • (a : A) + (t : ℝ) • (b : A)
  have hf : Continuous f := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  have hu (t : I) : IsUnit (f t) := h _ t.2.1 t.2.2
  refine ⟨⟨⟨fun t => ⟨f t, hu t⟩, hf.subtype_mk hu⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change f 0 = (a : A)
    simp [f]
  · apply Subtype.ext
    change f 1 = (b : A)
    simp [f]

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
private theorem conjugate {G : Set A} {a u : A} (ha : a ∈ Gradations G) (hu : IsUnit u)
    (hg : ∀ g ∈ G, u * g = -(g * u)) :
    u * a * Ring.inverse u ∈ Gradations G := by
  let c := u * a * Ring.inverse u
  have hc : c * u = u * a := by
    unfold c
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  change c * c = 1 ∧ ∀ g ∈ G, c * g = -(g * c)
  constructor
  · apply hu.mul_right_cancel
    rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc, ha.1, mul_one, one_mul]
  · intro g h
    have h' : g * u = -(u * g) := by rw [hg g h, neg_neg]
    apply hu.mul_right_cancel
    rw [mul_assoc c g u, h', mul_neg, ← mul_assoc c u g, hc, mul_assoc u a g,
      ha.2 g h, mul_neg, neg_neg, neg_mul, mul_assoc g c u, hc, ← mul_assoc g u a,
      h', neg_mul, neg_neg, mul_assoc]

/-- The pencil need not consist of gradations. Conjugation along its
first half gives the required path *through* gradations. -/
private theorem grad_step (G : Set A) (a b : Gradations G)
    (h : SplitPencil (a : A) (b : A)) : Joined a b := by
  let u (t : I) : A := (1 - (t : ℝ)/2) • (a : A) + ((t : ℝ)/2) • (b : A)
  have hu (t : I) : IsUnit (u t) :=
    h _ (div_nonneg t.2.1 (by norm_num)) (by linarith [t.2.2])
  have hc : Continuous u := by
    have hd : Continuous (fun t : I => (t : ℝ)/2) := continuous_subtype_val.div_const _
    exact ((continuous_const.sub hd).smul continuous_const).add (hd.smul continuous_const)
  have hi : Continuous (fun t => Ring.inverse (u t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hAt : ContinuousAt Ring.inverse (u t) := NormedRing.inverse_continuousAt (hu t).unit
    exact hAt.comp hc.continuousAt
  let f (t : I) := u t * (a : A) * Ring.inverse (u t)
  have hf : Continuous f := (hc.mul continuous_const).mul hi
  have hg (t : I) : f t ∈ Gradations G := by
    apply conjugate a.2 (hu t)
    intro g hmem
    unfold u
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, a.2.2 g hmem, b.2.2 g hmem,
      smul_neg, smul_neg, mul_add, mul_smul_comm, mul_smul_comm, neg_add]
  refine ⟨⟨⟨fun t => ⟨f t, hg t⟩, hf.subtype_mk hg⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    change f 0 = (a : A)
    have hs : u 0 = (a : A) := by simp [u]
    unfold f
    rw [show u 0 * (a : A) = (a : A) * u 0 by rw [hs], mul_assoc,
      Ring.mul_inverse_cancel _ (hu 0), mul_one]
  · apply Subtype.ext
    change f 1 = (b : A)
    have hs : u 1 * (a : A) = (b : A) * u 1 := by
      change ((1 - (1:ℝ)/2) • (a : A) + ((1:ℝ)/2) • (b : A)) * (a : A) =
        (b : A) * ((1 - (1:ℝ)/2) • (a : A) + ((1:ℝ)/2) • (b : A))
      rw [show (1:ℝ) - 1/2 = 1/2 by linarith, add_mul, mul_add,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, a.2.1, b.2.1, add_comm]
    unfold f
    rw [hs, mul_assoc, Ring.mul_inverse_cancel _ (hu 1), mul_one]

end OMA.P_mo_479486

open OMA.P_mo_479486

theorem OMA.solution : type_of% @OMA.S_mo_479486.main := by
  intro A _ _ _
  constructor
  · intro a b
    exact ⟨chain (fun x => x.2) a b, path_of_chain units_step⟩
  · intro G a b
    have hu (x : Gradations G) : IsUnit (x : A) :=
      isUnit_iff_exists.mpr ⟨x, x.2.1, x.2.1⟩
    exact ⟨chain hu a b, path_of_chain (grad_step G)⟩
