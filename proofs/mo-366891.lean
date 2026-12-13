import OMAStatements.S_mo_366891

/-!
The topological proof uses shrinking Urysohn cutoffs. They turn pointwise
agreement into equality at the same point after applying a continuous module
map. A second cutoff extends vectors to global sections, continuously in a
local parameter. This recovers the topology as well as the linear operations.

In the reduced example, split the two components into their sum and
difference. Multiplication by exp(πit) changes the sign of the difference
after one turn. This untwists the section module, while connectedness
forbids even a continuous choice of a component in the twisted family.
-/

open OMA.S_mo_366891 Topology Filter Set
namespace OMA.P_mo_366891

universe u
variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {P Q : BundleData X}

private theorem pointwise {T : Sec P → Sec Q} (hc : Continuous T)
    (ht : SectionLinear (P := P) (Q := Q) T) {s t : Sec P} {x : X}
    (h : s.val x = t.val x) : (T s).val x = (T t).val x := by
  classical
  let : T2Space Q.space := Q.haus
  have cut (A : Set X) : ∃ z : C(X,ℝ), (∀ y, z y ∈ Icc (0:ℝ) 1) ∧
      (∀ y, y ∉ A → z y = 0) ∧ (A ∈ 𝓝 x → z x = 1) := by
    by_cases hx : A ∈ 𝓝 x
    · obtain ⟨w,hw,_,hs,hw'⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_singleton (x := x)) isOpen_interior
        (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx))
      exact ⟨w,hw', fun y hy => image_eq_zero_of_notMem_tsupport
        (fun z => hy (interior_subset (hs z))), fun _ => hw (mem_singleton x)⟩
    · exact ⟨0, by simp, by simp, fun h' => (hx h').elim⟩
  choose z bounds outside atx using cut
  let r (A : Set X) : C(X, ℂ) := ⟨fun y => z A y, Complex.continuous_ofReal.comp (z A).continuous⟩
  let σ (A : Set X) := blend P (r A) (1 - r A) s t
  have lim : Tendsto σ (𝓝 x).smallSets (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK O ho hit
    let F (b : ℝ × X) := P.mix b.1 (1 - (b.1:ℂ)) (s.val b.2) (t.val b.2)
    have hf : Continuous F := by
      let w : C(ℝ × X,ℂ) := ⟨fun b => b.1, Complex.continuous_ofReal.comp continuous_fst⟩
      exact P.mix_cont (TopCat.of (ℝ × X)) w (1-w)
        (s.val.comp ⟨Prod.snd, continuous_snd⟩) (t.val.comp ⟨Prod.snd, continuous_snd⟩)
        (fun b => (s.property b.2).trans (t.property b.2).symm)
    have loc : ∃ V ∈ 𝓝 x, ∀ y ∈ K, y ∈ V → ∀ a ∈ Icc (0:ℝ) 1, F (a,y) ∈ O := by
      by_cases hx : x ∈ K
      · have sub : Icc (0:ℝ) 1 ×ˢ ({x} : Set X) ⊆ F ⁻¹' O := by
          rintro ⟨a,y⟩ ⟨_, (rfl : y = x)⟩
          simpa only [mem_preimage, F, h, P.mix_same] using hit hx
        obtain ⟨U,V,_,hv,hu,hs,hsub⟩ := generalized_tube_lemma isCompact_Icc
          isCompact_singleton (ho.preimage hf) sub
        exact ⟨V, hv.mem_nhds (hs (mem_singleton x)),
          fun _ _ hy a ha => hsub ⟨hu ha,hy⟩⟩
      · exact ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hx, fun _ hy hy' => (hy' hy).elim⟩
    obtain ⟨V,hV,hv⟩ := loc
    filter_upwards [eventually_smallSets_subset.mpr hV] with A hA
    intro y hy
    by_cases h' : y ∈ A
    · exact hv y hy (hA h') _ (bounds A y)
    · change P.mix (z A y) (1 - (z A y:ℂ)) (s.val y) (t.val y) ∈ O
      rw [outside A y h', Complex.ofReal_zero, sub_zero,
        P.mix_right _ _ ((s.property y).trans (t.property y).symm)]
      exact hit hy
  have ev : Continuous (fun v : Sec Q => v.val x) :=
    continuous_eval.comp (continuous_subtype_val.prodMk continuous_const)
  symm
  apply (isClosed_singleton (x := (T s).val x)).mem_of_frequently_of_tendsto _
    ((ev.comp hc).continuousAt.tendsto.comp lim)
  apply (frequently_smallSets_mem (𝓝 x)).mono
  intro A hA
  change (T (blend P (r A) (1-r A) s t)).val x = (T s).val x
  rw [ht]
  change Q.mix (z A x) (1 - (z A x:ℂ)) ((T s).val x) ((T t).val x) = _
  rw [atx A hA, Complex.ofReal_one, sub_self,
    Q.mix_left _ _ (((T s).property x).trans ((T t).property x).symm)]

/-- A chart and a scalar cutoff give local continuous choices of a section
through a variable point of the total space. -/
private theorem through (hp : IsBundle P) (p : P.space) :
    ∃ W ∈ 𝓝 p, ∃ σ : P.space → Sec P, ContinuousOn σ W ∧
      ∀ q ∈ W, (σ q).val (P.pr q) = q := by
  obtain ⟨V, top, add, modV, atv, sm, sep, charts⟩ := hp
  obtain ⟨O,e,d,ho,hp,he,hd,h0,hpr,hinv,_⟩ := charts (P.pr p)
  obtain ⟨K,hK,hc,hs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hp)
  obtain ⟨z,hz,_,supp,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc.isCompact ho hs
  let H (x : X × V) := d (x.1, (z x.1 : ℂ) • x.2)
  have ch : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x.1 ∈ O
    · have a : Continuous (fun x : X × V => (x.1, (z x.1 : ℂ) • x.2)) :=
        continuous_fst.prodMk ((Complex.continuous_ofReal.comp
          (z.continuous.comp continuous_fst)).smul continuous_snd)
      exact (hd.continuousAt (x := (x.1, (z x.1 : ℂ) • x.2))
        ((ho.prod isOpen_univ).mem_nhds ⟨h,trivial⟩)).tendsto.comp (a.tendsto x)
    · have hn : x.1 ∉ tsupport (⇑z) := fun m => h (supp m)
      apply (P.zero.continuous.comp continuous_fst).continuousAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport z).isOpen_compl.mem_nhds hn)] with y hy
      change d (y.1, (z y.1 : ℂ) • y.2) = P.zero y.1
      rw [image_eq_zero_of_notMem_tsupport (show y.1 ∉ tsupport (⇑z) from hy),
        Complex.ofReal_zero, zero_smul, h0]
  have base (x : X) (v : V) : P.pr (H (x,v)) = x := by
    by_cases h : x ∈ O
    · exact (hpr x h _).1
    · change P.pr (d (x,(z x:ℂ) • v)) = x
      have hn : x ∉ tsupport (⇑z) := fun m => h (supp m)
      rw [image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero, zero_smul, h0, P.pr_zero]
  let S : C(V, C(X,P.space)) :=
    ContinuousMap.curry ⟨fun t => H (t.2,t.1), ch.comp continuous_swap⟩
  let σ (q : P.space) : Sec P := ⟨S (e q), fun x => base x _⟩
  refine ⟨P.pr ⁻¹' K, P.pr.continuous.continuousAt.preimage_mem_nhds hK, σ, ?_, ?_⟩
  · intro q hq
    apply tendsto_subtype_rng.mpr
    exact (S.continuous.comp_continuousOn (he.mono (preimage_mono hs))) q hq
  · intro q hq
    change d (P.pr q, (z (P.pr q):ℂ) • e q) = q
    have h1 : z (P.pr q) = 1 := hz hq
    rw [h1, Complex.ofReal_one, one_smul, hinv q (hs hq)]

private theorem surj (hp : IsBundle P) (p : P.space) :
    ∃ s : Sec P, s.val (P.pr p) = p := by
  obtain ⟨_,hw,σ,_,e⟩ := through hp p
  exact ⟨σ p, e p (mem_of_mem_nhds hw)⟩

private theorem descend (hp : IsBundle P) {T : Sec P → Sec Q} (hc : Continuous T)
    (ht : SectionLinear (P := P) (Q := Q) T) :
    ∃ f : C(P.space,Q.space), (∀ p, Q.pr (f p) = P.pr p) ∧
      ∀ (s : Sec P) (x : X), f (s.val x) = (T s).val x := by
  choose σ hσ using surj hp
  let f (p : P.space) := (T (σ p)).val (P.pr p)
  have h (s : Sec P) (x : X) : f (s.val x) = (T s).val x := by
    dsimp [f]
    rw [s.property]
    apply pointwise hc ht
    simpa only [s.property] using hσ (s.val x)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨W,hW,A,hA,r⟩ := through hp p
    have c : ContinuousAt (fun q => (T (A q)).val (P.pr q)) p :=
      continuous_eval.continuousAt.comp
        ((continuous_subtype_val.continuousAt.comp
          (hc.continuousAt.comp (hA.continuousAt hW))).prodMk P.pr.continuous.continuousAt)
    apply c.congr_of_eventuallyEq
    filter_upwards [hW] with q hq
    exact pointwise hc ht ((hσ q).trans (r q hq).symm)
  exact ⟨⟨f,hf⟩,fun p => (T (σ p)).property _,h⟩

private theorem reconstruction (hp : IsBundle P) (hq : IsBundle Q) :
    BundleIso P Q ↔ SectionIso P Q := by
  constructor
  · rintro ⟨f,hf,fl⟩
    have hg (q : Q.space) : P.pr (f.symm q) = Q.pr q := by
      simpa using (hf (f.symm q)).symm
    let A (s : Sec P) : Sec Q :=
      ⟨(⟨f,f.continuous⟩ : C(P.space,Q.space)).comp s.val, fun x => (hf _).trans (s.property x)⟩
    let B (t : Sec Q) : Sec P :=
      ⟨(⟨f.symm, f.symm.continuous⟩ : C(Q.space,P.space)).comp t.val, fun x => (hg _).trans (t.property x)⟩
    have ca : Continuous A := ((ContinuousMap.continuous_postcomp (⟨f,f.continuous⟩ : C(P.space,Q.space))).comp
      continuous_subtype_val).subtype_mk _
    have cb : Continuous B := ((ContinuousMap.continuous_postcomp (⟨f.symm, f.symm.continuous⟩ : C(Q.space,P.space))).comp
      continuous_subtype_val).subtype_mk _
    have ba : Function.LeftInverse B A := by
      intro s
      exact Subtype.ext (ContinuousMap.ext fun x => f.symm_apply_apply (s.val x))
    have ab : Function.RightInverse B A := by
      intro t
      exact Subtype.ext (ContinuousMap.ext fun x => f.apply_symm_apply (t.val x))
    refine ⟨⟨⟨A,B,ba,ab⟩,ca,cb⟩,?_⟩
    intro a b s t
    exact Subtype.ext (ContinuousMap.ext (fun x =>
      fl _ _ ((s.property x).trans (t.property x).symm) (a x) (b x)))
  · rintro ⟨T,hT⟩
    have hi : SectionLinear (P := Q) (Q := P) T.symm := by
      intro a b s t
      apply T.injective
      rw [T.apply_symm_apply, hT, T.apply_symm_apply, T.apply_symm_apply]
    obtain ⟨f,bf,ef⟩ := descend hp T.continuous hT
    obtain ⟨g,bg,eg⟩ := descend hq T.symm.continuous hi
    have gf : Function.LeftInverse g f := by
      intro p
      obtain ⟨s,h⟩ := surj hp p
      exact (congrArg (fun q => g (f q)) h.symm).trans (by
        rw [ef, eg, T.symm_apply_apply]; exact h)
    have fg : Function.RightInverse g f := by
      intro q
      obtain ⟨t,h⟩ := surj hq q
      exact (congrArg (fun p => f (g p)) h.symm).trans (by
        rw [eg, ef, T.apply_symm_apply]; exact h)
    refine ⟨⟨⟨f,g,gf,fg⟩,f.continuous,g.continuous⟩,bf,?_⟩
    intro p q e a b
    obtain ⟨s,hs⟩ := surj hp p
    obtain ⟨t,ht⟩ := surj hp q
    rw [← e] at ht
    have H := ef (blend P (ContinuousMap.const X a) (ContinuousMap.const X b) s t) (P.pr p)
    rw [hT] at H
    change f (P.mix a b (s.val (P.pr p)) (t.val (P.pr p))) =
      Q.mix a b ((T s).val (P.pr p)) ((T t).val (P.pr p)) at H
    rw [← ef s, ← ef t, hs, ht] at H
    exact H

open scoped ContDiff

/-- The antisymmetric summand can be untwisted by this phase. -/
private noncomputable def w (t : ℝ) := Complex.exp ((t:ℂ) * (Real.pi * Complex.I))

private theorem w_smooth : ContDiff ℝ ∞ w :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private theorem w_shift (t : ℝ) : w (t+1) = -w t := by
  simp only [w, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]

private theorem w_cancel (t : ℝ) : w (-t) * w t = 1 := by
  rw [w,w, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]

private theorem fiber_rank : InfiniteFiber := by
  let z (t : ℝ) := w t * w t
  have hz : ContDiff ℝ ∞ z := w_smooth.mul w_smooth
  have per : Function.Periodic z 1 := by
    intro t
    simp only [z,w_shift,neg_mul_neg]
  have inf : (range z).Infinite := by
    apply (isPreconnected_range hz.continuous).infinite_of_nontrivial
    refine ⟨_,mem_range_self (f := z) 0,_,mem_range_self (f := z) (1/2),?_⟩
    have b : z (1/2) = -1 := by
      dsimp [z, w]
      rw [← Complex.exp_add]
      convert Complex.exp_pi_mul_I using 2
      push_cast
      ring
    rw [b]
    norm_num [z,w]
  intro n
  let a : ℕ ↪ range z := inf.natEmbedding _
  choose p hp using fun i : Fin n => (a i.val).property
  have hinj : Function.Injective (fun i : Fin n => z (p i)) := by
    intro i j e
    exact Fin.ext (a.injective (Subtype.ext ((hp i).symm.trans (e.trans (hp j)))))
  let b (i : Fin n) (x : ℝ) := ∏ j ∈ Finset.univ.erase i, (z x - z (p j))
  refine ⟨p,b,fun i => ⟨?_,?_⟩,fun i j => ?_⟩
  · exact contDiff_prod (f := fun j x => z x - z (p j)) (fun _ _ => hz.sub contDiff_const)
  · intro t
    simp only [b, per t]
  · constructor
    · rintro h rfl
      exact (Finset.prod_ne_zero_iff.mpr (fun j hj =>
        sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (hinj e).symm))) h
    · intro e
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e.symm,Finset.mem_univ _⟩) (sub_self _)

private noncomputable def rotate (z : ℝ → ℂ) (s : Raw) : Raw := fun i p =>
  ((s i p + s (!i) p) + z p.1 * (s i p - s (!i) p)) / 2

private theorem undo (a b : ℝ → ℂ) (hab : ∀ t, a t * b t = 1) (s : Raw) :
    rotate a (rotate b s) = s := by
  funext i p
  simp only [rotate, Bool.not_not]
  linear_combination (s i p - s (!i) p) / 2 * hab p.1

private theorem change_seam {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z)
    (per : ∀ t, z (t+1) = -z t) {b : Bool} {s : Raw} (hs : SmoothSection b s) :
    SmoothSection (!b) (rotate z s) := by
  obtain ⟨h,u,v⟩ := hs
  refine ⟨fun i => ?_,fun i t x => ?_,fun i t x => ?_⟩
  · exact (((h i).add (h (!i))).add
      ((hz.comp contDiff_fst).mul ((h i).sub (h (!i))))).div_const 2
  · simp only [rotate,u]
  · cases b <;> simp only [rotate, per, v, Bool.not_not, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, if_false, if_true] <;> ring

private theorem same_sections : SameSmoothModule := by
  let v : ℝ → ℂ := fun t => w (-t)
  have vs : ContDiff ℝ ∞ v := w_smooth.comp contDiff_id.neg
  have vp (t : ℝ) : v (t+1) = -v t := by
    have h := w_shift (-(t+1))
    rw [show -(t+1)+1 = -t by ring] at h
    dsimp [v]
    rw [h,neg_neg]
  let L : Raw ≃ Raw := ⟨rotate w, rotate v, undo v w w_cancel,
    undo w v (fun t => by rw [mul_comm]; exact w_cancel t)⟩
  refine ⟨L,fun s => ⟨change_seam w_smooth w_shift,fun h => ?_⟩,?_⟩
  · have e := change_seam vs vp h
    change SmoothSection false (L.symm (L s)) at e
    rwa [L.symm_apply_apply] at e
  · intro a s t
    funext i p
    change rotate w (fun j q => s j q + a q.1 * t j q) i p = rotate w s i p + a p.1 * rotate w t i p
    simp only [rotate]
    ring

private theorem different_families : ¬ FamilyMap := by
  rintro ⟨f,hf⟩
  let z : Bool × Circle := (true,1)
  have c : Continuous (fun t : ℝ => (f (t,z)).1) :=
    (f.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have e : (f (0+1,z)).1 = (f (0,z)).1 :=
    (inferInstance : PreconnectedSpace ℝ).constant c
  rw [hf] at e
  change (!(f (0,z)).1) = (f (0,z)).1 at e
  cases h : (f (0,z)).1 <;> simp [h] at e

end OMA.P_mo_366891

open OMA.P_mo_366891

theorem OMA.solution : type_of% @OMA.S_mo_366891.main := by
  exact ⟨fun _ _ _ _ _ hp hq => reconstruction hp hq, fiber_rank, same_sections, different_families⟩
