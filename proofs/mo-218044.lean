import OMAStatements.S_mo_218044

/-!
The earlier desk discussion, note #1988587 by @SirMacke, identifies
local splitting as the background issue. We use the B-field charts
directly and distinguish the two different local section problems.
-/

open Set Bundle OMA.S_mo_218044

namespace OMA.P_mo_218044

private theorem reads {X Z F : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace F] {projection : Z → X} (e : Trivialization F projection) : ReadsSections e := by
  constructor
  · intro s hs
    have hm : MapsTo s e.baseSet e.source :=
      fun x hx => e.mem_source.mpr ((hs x hx).symm ▸ hx)
    constructor
    · exact fun h => (e.toOpenPartialHomeomorph.continuousOn.comp h hm).snd
    · intro h
      have ht : MapsTo (fun x => (x, (e (s x)).2)) e.baseSet e.target :=
        fun _ hx => e.mem_target.mpr hx
      apply (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_id.prodMk h) ht).congr
      intro x hx
      change s x = e.toOpenPartialHomeomorph.symm (x, (e (s x)).2)
      rw [show (x, (e (s x)).2) = e (s x) from
        Prod.ext ((e.coe_fst (hm hx)).trans (hs x hx)).symm rfl]
      exact (e.toOpenPartialHomeomorph.left_inv (hm hx)).symm
  · intro f
    refine ⟨fun x => e.toOpenPartialHomeomorph.symm (x,f x), ?_, ?_⟩
    · intro x hx
      exact ⟨e.proj_symm_apply (e.mem_target.mpr hx), e.apply_symm_apply (e.mem_target.mpr hx)⟩
    · intro t ht x hx
      have hm : t x ∈ e.source := e.mem_source.mpr (by rw [(ht x hx).1]; exact hx)
      change t x = e.toOpenPartialHomeomorph.symm (x,f x)
      rw [← (ht x hx).2]
      exact (e.toOpenPartialHomeomorph.left_inv hm).symm

/-- Regroup a product chart over the intermediate bundle, retaining the
given (potentially twisted) coordinate in the second factor. -/
private theorem regroup {M X Y V D : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace D]
    {p : X → M} {q : Y → M} {a : X → Y}
    (E : Trivialization (V × D) p) (T : Trivialization V q)
    (hb : E.baseSet = T.baseSet) (ha : ∀ z, q (a z) = p z)
    (hv : ∀ z ∈ E.source, (T (a z)).2 = (E z).2.1) :
    ∃ e : Trivialization D a, e.baseSet = T.source ∧ ∀ z, e z = (a z, (E z).2.2) := by
  have has : E.source = a ⁻¹' T.source := by
    ext z
    rw [E.mem_source, mem_preimage, T.mem_source, ha, hb]
  have hm : MapsTo a E.source T.source := fun _ hz => by rw [has] at hz; exact hz
  have heq (z) (hz : z ∈ E.source) : T (a z) = ((E z).1, (E z).2.1) :=
    Prod.ext ((T.coe_fst (hm hz)).trans ((ha z).trans (E.coe_fst hz).symm)) (hv z hz)
  let A : X → Y × D := fun z => (a z, (E z).2.2)
  let P : Y × D → M × V × D := fun r => ((T r.1).1, (T r.1).2, r.2)
  let I : Y × D → X := fun r => E.toOpenPartialHomeomorph.symm (P r)
  have mp : MapsTo P (T.source ×ˢ (univ : Set D)) E.target := by
    intro r hr
    apply E.mem_target.mpr
    change (T r.1).1 ∈ E.baseSet
    rw [T.coe_fst hr.1, hb]
    exact T.mem_source.mp hr.1
  have mi : MapsTo I (T.source ×ˢ (univ : Set D)) E.source := fun _ hr => E.map_target (mp hr)
  have hi (z) (hz : z ∈ E.source) : I (A z) = z := by
    have eq : P (A z) = E z := by
      change ((T (a z)).1, (T (a z)).2, (E z).2.2) = E z
      rw [heq z hz]
    unfold I
    rw [eq]
    exact E.toOpenPartialHomeomorph.left_inv hz
  have hj (r : Y × D) (hr : r ∈ T.source ×ˢ univ) : A (I r) = r := by
    have hE : E (I r) = P r := E.apply_symm_apply (mp hr)
    apply Prod.ext
    · apply T.toOpenPartialHomeomorph.injOn (hm (mi hr)) hr.1
      change T (a (I r)) = T r.1
      rw [heq _ (mi hr), hE]
    · change (E (I r)).2.2 = r.2
      rw [hE]
  have hc : ContinuousOn a E.source := by
    have ht : MapsTo (fun z => ((E z).1, (E z).2.1)) E.source T.target := by
      intro z hz
      change ((E z).1, (E z).2.1) ∈ T.target
      rw [← heq z hz]
      exact T.toOpenPartialHomeomorph.map_source (hm hz)
    apply (T.toOpenPartialHomeomorph.continuousOn_symm.comp
      (E.toOpenPartialHomeomorph.continuousOn.fst.prodMk
        E.toOpenPartialHomeomorph.continuousOn.snd.fst) ht).congr
    intro z hz
    change a z = T.toOpenPartialHomeomorph.symm ((E z).1, (E z).2.1)
    rw [← heq z hz]
    exact (T.toOpenPartialHomeomorph.left_inv (hm hz)).symm
  have hp : ContinuousOn P (T.source ×ˢ (univ : Set D)) := by
    have h := T.toOpenPartialHomeomorph.continuousOn.comp
      (continuous_fst.continuousOn (s := T.source ×ˢ (univ : Set D))) (fun _ hr => hr.1)
    exact h.fst.prodMk (h.snd.prodMk continuous_snd.continuousOn)
  let e : Trivialization D a := {
    toFun := A
    invFun := I
    source := E.source
    target := T.source ×ˢ univ
    map_source' := fun _ hz => ⟨hm hz, mem_univ _⟩
    map_target' := fun _ hr => mi hr
    left_inv' := fun z hz => hi z hz
    right_inv' := fun r hr => hj r hr
    open_source := E.open_source
    open_target := T.open_source.prod isOpen_univ
    continuousOn_toFun := hc.prodMk E.toOpenPartialHomeomorph.continuousOn.snd.snd
    continuousOn_invFun := E.toOpenPartialHomeomorph.continuousOn_symm.comp hp mp
    baseSet := T.source
    open_baseSet := T.open_source
    source_eq := has
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }
  exact ⟨e, rfl, fun _ => rfl⟩

end OMA.P_mo_218044

open OMA.P_mo_218044

theorem OMA.solution : type_of% @OMA.S_mo_218044.main := by
  intro M V ι _ _ _ T E B hb hi hB hglue
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hv (p : E.TotalSpace) (hp : p ∈ (E.localTriv i).source) :
        (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 := by
      have hx : p.1 ∈ E.baseSet i := hp
      rw [hb] at hx
      change T.coordChange (T.indexAt p.1) i p.1 (p.2 : V × Cov V).1 =
        (E.coordChange (E.indexAt p.1) i p.1 p.2).1
      rw [hi]
      exact (hglue _ _ _ ⟨T.mem_baseSet_at _, hx⟩ p.2).1.symm
    have hh : (E.localTriv i).baseSet = (T.localTriv i).baseSet := congrFun hb i
    obtain ⟨e, he, eq⟩ := regroup (a := anchor T E) (E.localTriv i) (T.localTriv i)
      hh (fun _ => rfl) hv
    refine ⟨reads _, e, he, reads _, ?_⟩
    intro p hp
    have hz : p.1 ∈ E.baseSet i := by rw [hb]; exact hp
    exact ⟨hv p hz, eq p⟩
  · intro i j p hp
    have h : (E.localTriv j p).2 = E.coordChange i j p.1 (E.localTriv i p).2 := by
      have hp' : p.1 ∈ E.baseSet i ∩ E.baseSet j := by rw [hb]; exact hp
      exact (E.coordChange_comp (E.indexAt p.1) i j p.1
        ⟨⟨E.mem_baseSet_at _, hp'.1⟩, hp'.2⟩ p.2).symm
    dsimp only
    rw [h]
    obtain ⟨hv, he⟩ := hglue i j p.1 hp (E.localTriv i p).2
    exact ⟨he, by rw [hv, he, hB i j _ hp, add_zero]⟩
  · intro s _ hs hM
    obtain ⟨x⟩ := hM
    have hv (v : V) : (s x).2.1 = v :=
      congrArg (fun a : T.TotalSpace => (a.2 : V)) (hs (⟨x,v⟩ : T.TotalSpace))
    exact ⟨fun u v => (hv u).symm.trans (hv v)⟩
