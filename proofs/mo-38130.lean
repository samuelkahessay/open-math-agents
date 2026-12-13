import OMAStatements.S_mo_38130

/-!
Choose a nonzero cyclic submodule, pass to its smaller-length quotient,
and lift a generating map from the quotient. The orbit test also uses
projectivity of a finite free module, this time to lift a specified
isomorphism in both directions. A pair of block shears and a swap
turn these lifts into a single invertible change of coordinates.
-/

open OMA.S_mo_38130

namespace OMA.P_mo_38130

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}

def prepend {n : ℕ} (m : M) (f : Space R n →ₗ[R] M) : Space R (n+1) →ₗ[R] M where
  toFun x := x 0 • m + f (fun i => x i.succ)
  map_add' x y := by
    change (x 0 + y 0) • m + f ((fun i => x i.succ) + fun i => y i.succ) = _
    rw [add_smul, map_add]
    abel
  map_smul' r x := by
    change (r * x 0) • m + f (r • fun i => x i.succ) = r • _
    rw [mul_smul, map_smul, smul_add]

lemma present (n : ℕ) (h : Module.length R M ≤ n) :
    ∃ f : Space R n →ₗ[R] M, Function.Surjective f := by
  induction n generalizing M with
  | zero =>
    have : Subsingleton M := Module.length_eq_zero_iff.mp
      (le_antisymm (by simpa using h) (by simp))
    exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    by_cases hM : Subsingleton M
    · exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    let P := Submodule.span R ({m} : Set M)
    have hp : P ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hm
    have hfin : Module.length R M ≠ ⊤ := (lt_of_le_of_lt h (by simp)).ne
    obtain ⟨hN, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp hfin)
    have hq : Module.length R (M ⧸ P) ≤ n := by
      rw [Nat.cast_succ] at h
      exact (ENat.lt_add_one_iff (by simp)).mp ((P.length_quotient_lt hp).trans_le h)
    obtain ⟨f, hf⟩ := ih hq
    obtain ⟨g, hg⟩ := Module.projective_lifting_property P.mkQ f P.mkQ_surjective
    refine ⟨prepend m g, ?_⟩
    intro y
    obtain ⟨x,hx⟩ := hf (P.mkQ y)
    have hy : y - g x ∈ P := by
      rw [← P.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hx.symm.trans (LinearMap.congr_fun hg x).symm
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨Fin.cons a x, ?_⟩
    change Fin.cons (α := fun _ => R) a x 0 • m +
      g (fun i => Fin.cons (α := fun _ => R) a x i.succ) = y
    simp [ha]

lemma classes (n : ℕ) :
    Module.length R M = n ↔
      ∃ P : Submodule R (Space R n), Module.length R (Space R n ⧸ P) = n ∧
        Nonempty ((Space R n ⧸ P) ≃ₗ[R] M) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := present n h.le
    let e := f.quotKerEquivOfSurjective hf
    exact ⟨f.ker, e.length_eq.trans h, ⟨e⟩⟩
  · rintro ⟨P,h,⟨e⟩⟩
    exact e.length_eq.symm.trans h

/-- Subtract the B shear, swap the two coordinates, add the A shear.
The inverse uses subtraction in the corresponding two positions. -/
def block (A B : Space R n →ₗ[R] Space R n) :
    (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n) where
  toFun p := (A (p.1 - B p.2) + p.2, p.1 - B p.2)
  invFun p := (p.2 + B (p.1 - A p.2), p.1 - A p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub] <;> abel
  map_smul' := by
    intro r x
    apply Prod.ext <;> simp [smul_sub,smul_add]

lemma mkQ_zero (P : Submodule R (Space R n)) (x : Space R n) :
    P.mkQ x = 0 ↔ x ∈ P := Submodule.Quotient.mk_eq_zero P

lemma blockLift (P Q : Submodule R (Space R n)) (e : (Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) :
    ∃ (A B : Space R n →ₗ[R] Space R n)
      (g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n)),
      (stable P).map g.toLinearMap = stable Q ∧
      ∀ x y, g (x,y) = (A (x - B y) + y, x - B y) ∧
        Q.mkQ (g (x,y)).1 = e (P.mkQ x) := by
  obtain ⟨A,hA⟩ := Module.projective_lifting_property Q.mkQ
    (e.toLinearMap ∘ₗ P.mkQ) Q.mkQ_surjective
  obtain ⟨B,hB⟩ := Module.projective_lifting_property P.mkQ
    (e.symm.toLinearMap ∘ₗ Q.mkQ) P.mkQ_surjective
  have h₁ (x) : Q.mkQ (A x) = e (P.mkQ x) := LinearMap.congr_fun hA x
  have h₂ (x) : P.mkQ (B x) = e.symm (Q.mkQ x) := LinearMap.congr_fun hB x
  let g := block A B
  have h (p : Space R n × Space R n) : Q.mkQ (g p).1 = e (P.mkQ p.1) := by
    change Q.mkQ (A (p.1 - B p.2) + p.2) = _
    rw [map_add, h₁, map_sub, h₂, map_sub, LinearEquiv.apply_symm_apply, sub_add_cancel]
  refine ⟨A,B,g,?_,fun x y => ⟨rfl,h _⟩⟩
  ext z
  obtain ⟨p,rfl⟩ := g.surjective z
  rw [Submodule.map_equiv_eq_comap_symm g, Submodule.mem_comap]
  change g.symm (g p) ∈ stable P ↔ g p ∈ stable Q
  rw [LinearEquiv.symm_apply_apply]
  simp only [stable, Submodule.mem_prod, Submodule.mem_top, and_true,
    ← mkQ_zero, h, EmbeddingLike.map_eq_zero_iff]

/-- The free extra summand disappears on passing to the quotient. -/
noncomputable def reduce (P : Submodule R (Space R n)) :
    ((Space R n × Space R n) ⧸ stable P) ≃ₗ[R] (Space R n ⧸ P) := by
  let f := P.mkQ ∘ₗ LinearMap.fst R (Space R n) (Space R n)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    exact ⟨(y,0),rfl⟩
  have hk : stable P = f.ker := by
    ext p
    rw [LinearMap.mem_ker]
    change p ∈ P.prod ⊤ ↔ P.mkQ p.1 = 0
    simp [Submodule.mem_prod]
  rw [hk]
  exact f.quotKerEquivOfSurjective hf

lemma orbit (P Q : Submodule R (Space R n)) :
    Nonempty ((Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) ↔ SameOrbit P Q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨_,_,g,hg,_⟩ := blockLift P Q e
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨(reduce P).symm.trans
      ((Submodule.Quotient.equiv _ _ g hg).trans (reduce Q))⟩

end OMA.P_mo_38130

open OMA.P_mo_38130

theorem OMA.solution : type_of% @OMA.S_mo_38130.main := by
  intro R _ n
  exact ⟨fun _ _ _ => classes n, orbit, blockLift⟩
