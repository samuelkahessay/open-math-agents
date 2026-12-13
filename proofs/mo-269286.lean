import OMAStatements.S_mo_269286
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
For the sequence, take a dense set in the space of orthogonal pairs
itself. Choosing two elements independently from a dense set in A would
generally lose exact orthogonality. Uniform Lipschitz bounds extend the
limits to all pairs. In the other direction the finite-dimensional
reconstruction ranges force separability whenever a sequence works.
-/

open TopologicalSpace Filter Set OMA.S_mo_269286
open scoped Topology CStarAlgebra NNReal

namespace OMA.P_mo_269286

variable {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : ℕ} {ι : Type} [Preorder ι]

private abbrev Pairs (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :=
  {x : A × A // test x.1 ∧ test x.2 ∧ x.1 * x.2 = 0}

omit [StarOrderedRing A] in
private theorem test_zero : test (0 : A) := ⟨le_rfl, Or.inl rfl⟩

omit [StarOrderedRing A] in
private theorem test_le {a : A} (ha : test a) : ‖a‖ ≤ 1 := by
  rcases ha.2 with h | h
  · simp [h]
  · exact h.le

private theorem norm_test {a : A} (ha : 0 ≤ a) : test (‖a‖⁻¹ • a) := by
  refine ⟨smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ha, ?_⟩
  by_cases h : a = 0
  · exact .inl (by simp [h])
  · exact .inr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])

omit [PartialOrder A] [StarOrderedRing A] in
private theorem rescale (a : A) : (‖a‖ : ℂ) • (‖a‖⁻¹ • a) = a := by
  rw [Complex.coe_smul]
  by_cases h : a = 0
  · simp [h]
  · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

private theorem rebuild_lip (p : Pieces A n) :
    LipschitzWith (↑(n + 1 : ℕ)) (fun x : Pairs A => rebuild p x.1.1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← map_sub]
  let a := x.1.1 - y.1.1
  have h : ‖a‖ ≤ dist x y := by
    rw [Subtype.dist_eq, Prod.dist_eq]
    exact le_max_of_le_left (by rw [dist_eq_norm])
  unfold rebuild
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (n+1), dist x y :=
      Finset.sum_le_sum (fun j _ => ((p j).up_bound ((p j).down a)).trans
        (((p j).down_bound a).trans h))
    _ = _ := by simp [nsmul_eq_mul]

private theorem prod_lip (c : Colour A) :
    LipschitzWith 2 (fun x : Pairs A => ‖c.down x.1.1 * c.down x.1.2‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ : ‖c.down x.1.1 - c.down y.1.1‖ ≤ dist x y := by
    rw [← map_sub, Subtype.dist_eq, Prod.dist_eq]
    exact (c.down_bound _).trans (le_max_of_le_left (by rw [dist_eq_norm]))
  have h₂ : ‖c.down x.1.2 - c.down y.1.2‖ ≤ dist x y := by
    rw [← map_sub, Subtype.dist_eq, Prod.dist_eq]
    exact (c.down_bound _).trans (le_max_of_le_right (by rw [dist_eq_norm]))
  rw [Real.dist_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← sub_add_sub_cancel _ (c.down y.1.1 * c.down x.1.2) _, ← sub_mul, ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  have h₃ := (c.down_bound _).trans (test_le x.2.2.1)
  have h₄ := (c.down_bound _).trans (test_le y.2.1)
  rw [NNReal.coe_ofNat, two_mul]
  exact add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₃).trans h₁))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₄).trans h₂))

private theorem extend_system (p : ι → Pieces A n)
    (hr : ∀ x : Pairs A, Tendsto (fun i => rebuild (p i) x.1.1) atTop (𝓝 x.1.1))
    (hp : ∀ x : Pairs A, ∀ j,
      Tendsto (fun i => ‖(p i j).down x.1.1 * (p i j).down x.1.2‖) atTop (𝓝 0)) :
    system p := by
  constructor
  · have hpos (a : A) (ha : 0 ≤ a) :
        Tendsto (fun i => rebuild (p i) a) atTop (𝓝 a) := by
      have h := hr ⟨(‖a‖⁻¹ • a, 0), norm_test ha, test_zero, mul_zero _⟩
      simpa only [← map_smul, rescale] using h.const_smul (‖a‖ : ℂ)
    intro a
    obtain ⟨b, hb, _, hab⟩ := CStarAlgebra.exists_sum_four_nonneg a
    rw [hab]
    simp only [map_sum, map_smul]
    exact tendsto_finsetSum _ fun j _ => (hpos (b j) (hb j)).const_smul _
  · intro a b ha hb hab j
    have h := hp ⟨(‖a‖⁻¹ • a, ‖b‖⁻¹ • b), norm_test ha, norm_test hb,
      by simp [smul_mul_smul_comm, hab]⟩ j
    have h' := h.const_mul ‖((‖a‖ : ℂ) * (‖b‖ : ℂ))‖
    simpa only [mul_zero, ← norm_smul, ← smul_mul_smul_comm, ← map_smul, rescale] using h'

/-- A common selection argument for finite subsets and for a dense list. -/
private theorem select_system (h : exactTests A n) (D : Set (Pairs A)) (hd : Dense D)
    (s : ι → Finset A) (k : ι → ℕ) (hk : Tendsto k atTop atTop)
    (hs : ∀ x ∈ D, ∀ᶠ i in atTop, x.1.1 ∈ s i ∧ x.1.2 ∈ s i) :
    ∃ p : ι → Pieces A n, system p := by
  let δ : ι → ℝ := fun i => 1 / ((k i : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  choose p hp hq using fun i => h (s i) (δ i)
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  refine ⟨p, extend_system p ?_ ?_⟩
  · let F := fun i (x : Pairs A) => rebuild (p i) x.1.1
    have hF : Equicontinuous F :=
      (LipschitzWith.uniformEquicontinuous F (↑(n+1 : ℕ)) fun i => rebuild_lip _).equicontinuous
    have hc : Continuous (fun x : Pairs A => x.1.1) := continuous_subtype_val.fst
    intro x
    apply closure_minimal (s := D) _ (hF.isClosed_setOfPred_tendsto (l := atTop) hc) (hd x)
    intro y hy
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs y hy, hδ.eventually (gt_mem_nhds hε)] with i hi hi'
    rw [dist_eq_norm]
    exact (hp i _ hi.1 y.2.1).trans hi'
  · intro x j
    let F := fun i (z : Pairs A) => ‖(p i j).down z.1.1 * (p i j).down z.1.2‖
    have hF : Equicontinuous F :=
      (LipschitzWith.uniformEquicontinuous F 2 fun i => prod_lip _).equicontinuous
    have hc : Continuous (fun _ : Pairs A => (0 : ℝ)) := continuous_const
    apply closure_minimal (s := D) _ (hF.isClosed_setOfPred_tendsto (l := atTop) hc) (hd x)
    intro y hy
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs y hy, hδ.eventually (gt_mem_nhds hε)] with i hi hi'
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    exact (hq i _ hi.1 _ hi.2 y.2.1 y.2.2.1 y.2.2.2 j).trans hi'

private theorem sequence_separable (p : ℕ → Pieces A n) (hp : system p) :
    SeparableSpace A := by
  let out (i : ℕ) (x : ∀ j, (p i j).F) : A := ∑ j, (p i j).up (x j)
  let T := ⋃ i, range (out i)
  have hs : TopologicalSpace.IsSeparable T := by
    apply isSeparable_iUnion.mpr
    intro i
    let : ProperSpace (∀ j, (p i j).F) := FiniteDimensional.proper ℂ _
    apply isSeparable_range
    exact continuous_finsetSum _ fun j _ =>
      ((p i j).up.toLinearMap.continuous_of_finiteDimensional).comp (continuous_apply j)
  have hd : Dense T := by
    intro a
    apply mem_closure_of_tendsto (hp.1 a)
    refine Eventually.of_forall fun i => mem_iUnion.mpr ⟨i, ?_⟩
    refine ⟨fun j => (p i j).down a, ?_⟩
    unfold rebuild
    rw [LinearMap.sum_apply]
    rfl
  exact isSeparable_univ_iff.mp (hd.closure_eq ▸ hs.closure)

end OMA.P_mo_269286

open OMA.P_mo_269286

theorem OMA.solution : type_of% @OMA.S_mo_269286.main := by
  classical
  intro A _ _ _ n h
  refine ⟨?_, ?_, fun ⟨p, hp⟩ => sequence_separable p hp⟩
  · apply select_system h univ dense_univ Prod.fst Prod.snd
    · apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop ((∅ : Finset A), b)] with i hi
      exact hi.2
    · intro x _
      filter_upwards [eventually_ge_atTop (({x.1.1, x.1.2} : Finset A), 0)] with i hi
      exact ⟨hi.1 (by simp), hi.1 (by simp)⟩
  · intro hsep
    let : Nonempty (Pairs A) := ⟨⟨(0, 0), test_zero, test_zero, mul_zero _⟩⟩
    obtain ⟨e, he⟩ := exists_dense_seq (Pairs A)
    let s (k : ℕ) := ((Finset.range k).image fun r => (e r).1.1) ∪
      ((Finset.range k).image fun r => (e r).1.2)
    apply select_system h (range e) he s id tendsto_id
    rintro _ ⟨r, rfl⟩
    filter_upwards [eventually_gt_atTop r] with k hk
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hk, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hk, rfl⟩)⟩
