import OMAStatements.S_mo_128461

/-!
The two differentials are both zero in the object carrying the array.
The inclusions and retractions are constructed before passage to the
homotopy category. In the target, a map from a stalk is represented by a
chain map determined by just one component. This bounds how many of the
orthogonal retracts can be detected after applying the functor.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_128461

namespace OMA.P_mo_128461

noncomputable section

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

abbrev q (C : Type u) [Category.{v} C] [Preadditive C] :=
  HomotopyCategory.quotient C (.down ℤ)

abbrev point (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] (i : ℤ) :=
  HomologicalComplex.single C (.down ℤ) i

abbrev place (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] (i : ℤ) :=
  point C i ⋙ q C

abbrev line (X : ℤ → C) : ChainComplex C ℤ where
  X := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def into (X : ℤ → C) (i : ℤ) : (point C i).obj (X i) ⟶ line X :=
  HomologicalComplex.mkHomFromSingle (K := line X) (j := i) (𝟙 (X i))
    (by intro x h; exact Limits.comp_zero)

def outOf (X : ℤ → C) (i : ℤ) : line X ⟶ (point C i).obj (X i) :=
  HomologicalComplex.mkHomToSingle (K := line X) (j := i) (𝟙 (X i))
    (by intro x h; exact Limits.zero_comp)

lemma split (X : ℤ → C) (i : ℤ) :
    (q C).map (into X i) ≫ (q C).map (outOf X i) = 𝟙 _ := by
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  apply congrArg (q C).map
  apply HomologicalComplex.from_single_hom_ext
  simp [into, outOf]

lemma orthogonal (X : ℤ → C) {i j : ℤ} (h : i ≠ j) :
    (q C).map (into X i) ≫ (q C).map (outOf X j) = 0 := by
  rw [← Functor.map_comp]
  have hz : into X i ≫ outOf X j = 0 := by
    apply HomologicalComplex.from_single_hom_ext
    exact (HomologicalComplex.isZero_single_obj_X (.down ℤ) j (X j) i h).eq_of_tgt _ _
  rw [hz, Functor.map_zero]

/-- Insert each row as a zero-differential complex, then place all rows
in a zero-differential outer complex. No choices of infinite sums enter. -/
lemma pack (X : ℤ × ℤ → C) : Fits X := by
  let R (i j : ℤ) := X (i,j)
  let Y (i : ℤ) := (q C).obj (line (R i))
  let a (i j : ℤ) := (q C).map (into (R i) j)
  let b (i j : ℤ) := (q C).map (outOf (R i) j)
  let c (i : ℤ) := (q (K C)).map (into Y i)
  let d (i : ℤ) := (q (K C)).map (outOf Y i)
  refine ⟨(q (K C)).obj (line Y),
    fun p => (place (K C) p.1).map (a p.1 p.2) ≫ c p.1,
    fun p => d p.1 ≫ (place (K C) p.1).map (b p.1 p.2), ?_, ?_⟩
  · rintro ⟨i,j⟩
    dsimp only [a, b, c, d]
    rw [Category.assoc, ← Category.assoc ((q (K C)).map _), split, Category.id_comp,
      ← Functor.map_comp, split, CategoryTheory.Functor.map_id]
    rfl
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    dsimp only [a, b, c, d]
    by_cases e : i = k
    · subst k
      have hj : j ≠ l := fun f => h (by rw [f])
      rw [Category.assoc, ← Category.assoc ((q (K C)).map _), split, Category.id_comp,
        ← Functor.map_comp, orthogonal _ hj, Functor.map_zero]
    · rw [Category.assoc, ← Category.assoc ((q (K C)).map _), orthogonal _ e, zero_comp, comp_zero]

lemma homFinite (B : C) (h : ∀ Z : C, Finite (B ⟶ Z)) (n : ℤ) (L : K C) :
    Finite (stalk n B ⟶ L) := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  let S := (HomologicalComplex.single C (.down ℤ) n).obj B
  let e : S.X n ≅ B := HomologicalComplex.singleObjXSelf (.down ℤ) n B
  let h₀ := h (M.X n)
  have : Finite (S ⟶ M) := by
    apply Finite.of_injective (fun f : S ⟶ M => e.inv ≫ f.f n)
    intro a b hab
    exact HomologicalComplex.from_single_hom_ext ((cancel_epi e.inv).mp hab)
  let Q := HomotopyCategory.quotient C (.down ℤ)
  exact Finite.of_surjective (fun f : S ⟶ M => Q.map f) Q.map_surjective

lemma stalkNonzero (B : C) (h : 𝟙 B ≠ 0) (n : ℤ) : 𝟙 (stalk n B) ≠ 0 := by
  intro hn
  let S := (HomologicalComplex.single C (.down ℤ) n).obj B
  have H : (HomotopyCategory.quotient C (.down ℤ)).map (𝟙 S) = 0 := by
    rw [CategoryTheory.Functor.map_id]
    exact hn
  obtain ⟨ht⟩ := (HomotopyCategory.quotient_map_eq_zero_iff _).mp H
  have ht' : 𝟙 (S.X n) = 0 := by
    have he := ht.comm n
    change 𝟙 (S.X n) = S.d n _ ≫ ht.hom _ n + ht.hom n _ ≫ S.d _ n + 0 at he
    simpa [S] using he
  let e : S.X n ≅ B := HomologicalComplex.singleObjXSelf (.down ℤ) n B
  apply h
  calc
    𝟙 B = e.inv ≫ 𝟙 (S.X n) ≫ e.hom := by simp
    _ = 0 := by rw [ht', zero_comp, comp_zero]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]

/-- Select just one test map at each detected bidegree. Its composite
with the inclusion of that cell recovers the test map upon projection
back to that bidegree and gives zero at every other bidegree. -/
lemma support (T : K (K C) ⥤ K D) [T.PreservesZeroMorphisms] (B : D)
    (hB : ∀ Z : D, Finite (B ⟶ Z)) (n : ℤ) :
    {p : ℤ × ℤ | ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)), f ≠ 0}.Finite := by
  classical
  let s := {p : ℤ × ℤ | ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)), f ≠ 0}
  have hs : ∀ p ∈ s, ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)), f ≠ 0 :=
    fun _ h => h
  have : Nonempty C := ⟨HasZeroObject.zero.choose⟩
  choose! X g hg using hs
  obtain ⟨M, i, r, hr, hz⟩ := pack X
  have := homFinite B hB n (T.obj M)
  let test := fun p => g p ≫ T.map (i p)
  refine Set.Finite.of_injOn (s := s) (f := test) (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  intro p hp p' _ he
  by_contra hne
  have eq := congrArg (fun k => k ≫ T.map (r p)) he
  dsimp only [test] at eq
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    hr, hz _ _ (Ne.symm hne), CategoryTheory.Functor.map_id, Functor.map_zero,
    Category.comp_id, comp_zero] at eq
  exact hg p hp eq

lemma obstruction (T : K (K C) ⥤ K D) [T.PreservesZeroMorphisms] (B : D)
    (hB : ∀ Z : D, Finite (B ⟶ Z)) (n : ℤ) (h : 𝟙 B ≠ 0) (A : C) :
    ¬ ∀ j : ℤ, Nonempty (T.obj (cell (j, n - j) A) ≅ stalk n B) := by
  intro htot
  let f : ℤ → ℤ × ℤ := fun j => (j, n - j)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  apply Set.infinite_range_of_injective hf
  refine (support T B hB n).subset ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨e⟩ := htot j
  refine ⟨A, e.inv, ?_⟩
  intro hz
  exact stalkNonzero B h n (e.inv_hom_id.symm.trans (by rw [hz, zero_comp]))

end

end OMA.P_mo_128461

open OMA.P_mo_128461

theorem OMA.solution : type_of% @OMA.S_mo_128461.main := by
  intro C _ _ _
  refine ⟨pack, ?_⟩
  intro D _ _ _ T _ B hB n
  exact ⟨support T B hB n, obstruction T B hB n⟩
