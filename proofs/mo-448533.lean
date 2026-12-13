import OMAStatements.S_mo_448533

/-!
First use the colimit presentation of actual simplicial realization to
exclude a homotopy equivalence with the rational line. Next use both
directions of the realization/singular adjunction to identify the paths
between vertices up to existence. The final argument uses just one
space and two of its endomorphisms, with no specified concatenation.
-/

open OMA.S_mo_448533 CategoryTheory Limits Topology Set Simplicial unitInterval Filter TypeCat

namespace OMA.P_mo_448533

universe u

/-- A map from a geometric realization to a totally disconnected space is
locally constant. Test its fibers on the actual colimit of simplices. -/
lemma open_fibers (S : SSet.{u}) {Y : Type*} [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] (f : C(↥(SSet.toTop.obj S), Y)) (A : Set Y) :
    IsOpen (f ⁻¹' A) := by
  have hc := isColimitOfPreserves SSet.toTop (Presheaf.isColimitTautologicalCocone'.{u} S)
  apply (TopCat.isOpen_iff_of_isColimit _ hc _).mpr
  intro j
  let g := (SSet.toTop.mapCocone (Presheaf.tautologicalCocone'.{u} S)).ι.app j
  let e := SimplexCategory.toTopHomeo.{u} j.left
  have hcst : ∀ a b, f (g a) = f (g b) := by
    intro a b
    have he := TotallyDisconnectedSpace.eq_of_continuous (fun t => f (g (e.symm t)))
      (f.continuous.comp (g.hom.continuous.comp e.symm.continuous)) (e a) (e b)
    exact (congrArg (fun t => f (g t)) (e.symm_apply_apply a)).symm.trans
      (he.trans (congrArg (fun t => f (g t)) (e.symm_apply_apply b)))
  change IsOpen (g ⁻¹' (f ⁻¹' A))
  by_cases h : ∃ a, f (g a) ∈ A
  · obtain ⟨a, ha⟩ := h
    rw [show g ⁻¹' (f ⁻¹' A) = univ from eq_univ_of_forall (fun b => by
      change f (g b) ∈ A
      rwa [hcst b a])]
    exact isOpen_univ
  · rw [show g ⁻¹' (f ⁻¹' A) = ∅ from eq_empty_of_forall_notMem (fun b hb => h ⟨b, hb⟩)]
    exact isOpen_empty

lemma rat_counter (S : SSet.{u}) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv ℚ (SSet.toTop.obj S)) := by
  rintro ⟨e⟩
  have hinv : ∀ q : ℚ, e.invFun (e.toFun q) = q := by
    intro q
    obtain ⟨H⟩ := e.left_inv
    have h := TotallyDisconnectedSpace.eq_of_continuous (fun t : I => H (t, q))
      (by fun_prop) 0 1
    simpa using h
  have ho := (open_fibers S e.invFun {0}).preimage e.toFun.continuous
  have ho' : IsOpen ({0} : Set ℚ) := by
    convert ho using 1
    ext x
    change x = 0 ↔ e.invFun (e.toFun x) = 0
    rw [hinv]
  have hnb : NeBot (𝓝[≠] (0 : ℚ)) := inferInstance
  obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ho'.mem_nhds (mem_singleton 0)))
    (self_mem_nhdsWithin : ({0}ᶜ : Set ℚ) ∈ 𝓝[≠] 0))
  exact hx' hx

lemma edge_path {X : TopCat.{u}} {a b : (TopCat.toSSet.obj X) _⦋0⦌}
    (e : (TopCat.toSSet.obj X).Edge a b) :
    Joined (TopCat.toSSetObj₀Equiv a) (TopCat.toSSetObj₀Equiv b) := by
  let singEdge := X.toSSetObjEquiv _ e.edge
  have h : Joined (singEdge (stdSimplex.vertex 0)) (singEdge (stdSimplex.vertex 1)) :=
    (PathConnectedSpace.joined _ _).map singEdge.continuous
  conv_lhs => rw [← e.src_eq]
  conv_rhs => rw [← e.tgt_eq]
  change Joined ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ 1 e.edge)) default)
    ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ 0 e.edge)) default)
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply,
    Subsingleton.elim (default : stdSimplex ℝ (Fin 1)) (stdSimplex.vertex 0),
    stdSimplex.map_vertex, stdSimplex.map_vertex]
  exact h

lemma arrow_join {D : Type u} [SmallCategory D] {x y : D} (f : x ⟶ y) :
    Joined (vertex x) (vertex y) :=
  edge_path ((nerve.edgeMk f).map (sSetTopAdj.unit.app (nerve D)))

lemma zig_path {D : Type u} [SmallCategory D] {x y : D} (h : Zigzag x y) :
    Joined (vertex x) (vertex y) := by
  induction h with
  | refl => exact Joined.refl _
  | tail _ hz ih =>
    rcases hz with hf | hf <;> obtain ⟨f⟩ := hf
    · exact ih.trans (arrow_join f)
    · exact ih.trans (arrow_join f).symm

lemma path_zig {D : Type u} [SmallCategory D] {x y : D} (h : Joined (vertex x) (vertex y)) :
    Zigzag x y := by
  let : TopologicalSpace (CategoryTheory.ConnectedComponents D) := ⊥
  have : DiscreteTopology (CategoryTheory.ConnectedComponents D) := ⟨rfl⟩
  let T := TopCat.of (CategoryTheory.ConnectedComponents D)
  let p : nerve D ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (CategoryTheory.ConnectedComponents D) :=
    { app := fun _ => ↾fun s => CategoryTheory.ConnectedComponents.mk (s.obj 0)
      naturality := by
        intro i j g
        ext s
        exact Quotient.sound (s := Zigzag.setoid D) (Zigzag.of_inv (s.map (homOfLE (Fin.zero_le (g.unop 0))))) }
  let q : nerve D ⟶ TopCat.toSSet.obj T := p ≫ (TopCat.toSSetIsoConst T).inv
  let F := (sSetTopAdj.homEquiv (nerve D) T).symm q
  have hF : ∀ z : D, F (vertex z) = CategoryTheory.ConnectedComponents.mk z := by
    intro z
    have hx := (sSetTopAdj.homEquiv (nerve D) T).apply_symm_apply q
    rw [Adjunction.homEquiv_unit] at hx
    exact congrArg (fun α => TopCat.toSSetObj₀Equiv (α.app _ (nerveEquiv.symm z))) hx
  obtain ⟨γ⟩ := h.map F.hom.continuous
  have he := TotallyDisconnectedSpace.eq_of_continuous _ γ.continuous 0 1
  rw [γ.source, γ.target, hF, hF] at he
  exact Quotient.exact he

lemma same_inj {X : Type*} [TopologicalSpace X] {p q : C(I, X)}
    (h : SamePath p q) (hq : Function.Injective q) : Function.Injective p := by
  obtain ⟨e, _, _, _, _, _, _, _, _, _, he⟩ := h
  intro a b hab
  rw [he, he] at hab
  exact e.injective (hq hab)

/-- Collapse one interval. The unit law forces an injective path, whereas
the composite before collapse has to pass through both 0 and 1. -/
lemma no_functor : ¬ PathFunctorExists := by
  rintro ⟨one, mul, _, endpoints, left, _, _, _, push_one, push_mul⟩
  let X := TopCat.of ℝ
  let p : C(I, ℝ) := ⟨fun t => t, by fun_prop⟩
  let q : C(I, ℝ) := ⟨fun t => (t : ℝ) + 1, by fun_prop⟩
  let f : C(ℝ, ℝ) := ⟨fun x => max (x - 1) 0, by fun_prop⟩
  have hpq : p 1 = q 0 := by simp [p, q]
  have hfp : f.comp p = ContinuousMap.const I 0 := by
    ext t
    exact max_eq_right (sub_nonpos.mpr t.property.2)
  have hfq : f.comp q = p := by
    ext t
    change max ((t : ℝ) + 1 - 1) 0 = (t : ℝ)
    rw [add_sub_cancel_right, max_eq_left t.property.1]
  have hone : one X (p 0) = ContinuousMap.const I 0 := by
    let c := ContinuousMap.const ℝ (p 0)
    obtain ⟨e, _, _, _, _, _, _, _, _, _, he⟩ := push_one X X c 0
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    exact (he s).symm
  have him := push_mul X X f p q hpq
  rw [hfp, hfq, ← hone] at him
  have hinj : Function.Injective (f.comp (mul X p q)) :=
    same_inj him (same_inj (left X p) (fun _ _ h => Subtype.ext h))
  let r : C(I, ℝ) := mul X p q
  have h0 : r 0 = 0 := (endpoints X p q hpq).1
  have h1 : r 1 = 1 + 1 := (endpoints X p q hpq).2
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 r.continuous
    (show (1 : ℝ) ∈ Icc (r 0) (r 1) by rw [h0, h1]; norm_num)
  have hte : t = 0 := by
    apply hinj
    change max (r t - 1) 0 = max (r 0 - 1) 0
    rw [ht, h0]
    norm_num
  rw [hte, h0] at ht
  exact zero_ne_one ht

end OMA.P_mo_448533

open OMA.P_mo_448533

theorem OMA.solution : type_of% @OMA.S_mo_448533.main := by
  refine ⟨?_, fun _ _ _ _ => ⟨path_zig, zig_path⟩, ?_, no_functor⟩
  · intro h
    obtain ⟨D, inst, e⟩ := h (TopCat.of ℚ)
    exact rat_counter (nerve D) e
  · rintro X ⟨f, hf⟩
    obtain ⟨γ⟩ := (hf 0 1).mp (by decide)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) ((hf 1 0).mpr ⟨γ.symm⟩)

