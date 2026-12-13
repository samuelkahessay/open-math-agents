import OMAStatements.S_mo_481851

/-!
Take the Grassmannian classifying map of the Milnor universal bundle once,
on the Milnor base. Use it after every Milnor classifying map. The only
uses of the restricted theorem are on the two classifying spaces.
-/

open OMA.S_mo_481851 ContinuousMap

namespace OMA.P_mo_481851

universe u

variable {d : ℕ} {X Y Z : TopCat.{u}} {P : Principal d X}
  {Q : Principal d Y} {R : Principal d Z} {f : C(X, Y)} {g : C(Y, Z)}

private theorem identity (P : Principal d X) : Pulls P P (ContinuousMap.id X) := by
  exact ⟨ContinuousMap.id P.total, fun _ => rfl, fun _ _ => rfl, fun _ _ _ h => h,
    fun _ _ b h => ⟨b, h, fun _ => rfl⟩⟩

/-- Paste the two pullback squares and solve a lifting problem from right to left. -/
private theorem paste (h : Pulls P Q f) (k : Pulls Q R g) :
    Pulls P R (g.comp f) := by
  obtain ⟨F, hF, eF, iF, lF⟩ := h
  obtain ⟨G, hG, eG, iG, lG⟩ := k
  refine ⟨G.comp F, fun p => (hG (F p)).trans (congrArg g (hF p)), ?_, ?_, ?_⟩
  · intro p a
    exact (congrArg G (eF p a)).trans (eG (F p) a)
  · intro p q hp he
    apply iF p q hp
    exact iG (F p) (F q) (by rw [hF, hF, hp]) he
  · intro T a b hb
    obtain ⟨m, hm, em⟩ := lG T (f.comp a) b hb
    obtain ⟨n, hn, en⟩ := lF T a m hm
    exact ⟨n, hn, fun t => (congrArg G (en t)).trans (em t)⟩

/-- Recover the left square from the outside and right squares.
In particular the continuous lift is equivariant by fiberwise injectivity. -/
private theorem cancel (k : Pulls Q R g) (h : Pulls P R (g.comp f)) :
    Pulls P Q f := by
  obtain ⟨G, hG, eG, iG, lG⟩ := k
  obtain ⟨H, hH, eH, iH, lH⟩ := h
  obtain ⟨F, hF, e⟩ := lG P.total (f.comp P.proj) H hH
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro p a
    apply iG
    · rw [hF, Q.proj_act, hF, ContinuousMap.comp_apply, P.proj_act]
      rfl
    · rw [e, eG, e, eH]
  · intro p q hp he
    apply iH p q hp
    rw [← e, ← e, he]
  · intro T a b hb
    obtain ⟨c, hc, ec⟩ := lH T a (G.comp b) (fun t => (hG (b t)).trans (congrArg g (hb t)))
    refine ⟨c, hc, fun t => iG _ _ ?_ ?_⟩
    · rw [hF, ContinuousMap.comp_apply, hc, hb]
    · exact (e (c t)).trans (ec t)

private theorem transfer (k : Pulls Q R g) : Pulls P Q f ↔ Pulls P R (g.comp f) :=
  ⟨fun h => paste h k, cancel k⟩

private theorem unique_map (h : ClassifiesAt Q X) {f' : C(X, Y)}
    (hf : Pulls P Q f) (hf' : Pulls P Q f') : f.Homotopic f' :=
  ((h P).2 f f' hf).mp hf'

end OMA.P_mo_481851

open OMA.P_mo_481851

theorem OMA.solution : type_of% @OMA.S_mo_481851.main := by
  intro d B Gr E V pB tB pGr tGr m v
  obtain ⟨i, hi⟩ := (v B pB tB E).1
  obtain ⟨j, hj⟩ := (m Gr V).1
  have left := unique_map (m B) (paste hi hj) (identity E)
  have right := unique_map (v Gr pGr tGr) (paste hj hi) (identity V)
  refine ⟨⟨i, j, left, right⟩, hi, hj, ?_, fun _ _ _ => transfer hi⟩
  intro X P
  constructor
  · obtain ⟨f, hf⟩ := (m X P).1
    exact ⟨i.comp f, paste hf hi⟩
  · intro f g hf
    rw [transfer hj, (m X P).2 _ _ (paste hf hj)]
    refine ⟨fun H => ?_, fun H => (Homotopic.refl j).comp H⟩
    have L : (i.comp (j.comp f)).Homotopic f := right.comp (Homotopic.refl f)
    have R : (i.comp (j.comp g)).Homotopic g := right.comp (Homotopic.refl g)
    exact L.symm.trans (((Homotopic.refl i).comp H).trans R)
