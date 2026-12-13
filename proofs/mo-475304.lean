import OMAStatements.S_mo_475304
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set OMA.S_mo_475304
open scoped InnerProductSpace

namespace OMA.P_mo_475304

variable {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Group G] {U : G →* (H ≃ₗᵢ[ℂ] H)} {e : I → ℝ → G}
  {A : H →L[ℂ] H} {x y : H}

private theorem stable (hx : x ∈ core U e) (g : G) : U g x ∈ core U e := by
  obtain ⟨s,hs,hu,hd⟩ := hx
  exact ⟨s,hu x hs g,hu,hd⟩

private theorem step (hx : x ∈ core U e) (i : I) :
    HasDerivAt (orbit U e i x) (gen U e i x) 0 ∧ gen U e i x ∈ core U e := by
  obtain ⟨s,hs,hu,hd⟩ := hx
  exact ⟨(hd x hs i).1.hasDerivAt,s,(hd x hs i).2,hu,hd⟩

private theorem mapped (ha : A ∈ groupComm U) (i : I)
    (h : DifferentiableAt ℝ (orbit U e i x) 0) :
    DifferentiableAt ℝ (orbit U e i (A x)) 0 ∧ gen U e i (A x) = A (gen U e i x) := by
  have d : HasDerivAt (orbit U e i (A x)) (A (gen U e i x)) 0 := by
    rw [show orbit U e i (A x) = (A.restrictScalars ℝ) ∘ orbit U e i x from
      funext fun t => (ha (e i t) x).symm]
    exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
  exact ⟨d.differentiableAt,d.deriv⟩

private theorem mapsCore (ha : A ∈ groupComm U) (hx : x ∈ core U e) : A x ∈ core U e := by
  obtain ⟨s,hs,hu,hd⟩ := hx
  refine ⟨A '' s,⟨x,hs,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ g
    exact ⟨U g v,hu v hv g,ha g v⟩
  · rintro _ ⟨v,hv,rfl⟩ i
    have h := mapped (e := e) ha i (hd v hv i).1
    exact ⟨h.1,gen U e i v,(hd v hv i).2,h.2.symm⟩

private theorem mapsWord (ha : A ∈ groupComm U) (l : List I) (hx : x ∈ core U e) :
    word U e l (A x) = A (word U e l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h := step hx i
    rw [word,word,(mapped ha i h.1.differentiableAt).2,ih h.2]

private theorem mapsGraph (ha : A ∈ groupComm U) (p : Expr I) : preserves A (graph U e p) := by
  rintro ⟨x,y⟩ ⟨hx,hxy⟩
  change x ∈ core U e at hx
  change eval U e p x = y at hxy
  subst y
  refine ⟨mapsCore ha hx,?_⟩
  change eval U e p (A x) = A (eval U e p x)
  induction p with
  | nil => simp [eval]
  | cons h p ih =>
    obtain ⟨c,l⟩ := h
    simp only [eval,mapsWord ha l hx,ih,map_add,map_smul]

section
variable [CompleteSpace H]

private theorem adjComm (ha : A ∈ groupComm U) : A.adjoint ∈ groupComm U := by
  intro g x
  apply ext_inner_right ℂ
  intro y
  obtain ⟨v,rfl⟩ := (U g).surjective y
  rw [ContinuousLinearMap.adjoint_inner_left,ha,(U g).inner_map_map,
    (U g).inner_map_map,ContinuousLinearMap.adjoint_inner_left]

private theorem mapsBoth (ha : A ∈ groupComm U) (p : Expr I) {S : Set (H × H)}
    (hs : S = graph U e p ∨ S = closure (graph U e p)) :
    preserves A S ∧ preserves A (adjGraph S) := by
  have h (B : H →L[ℂ] H) (hb : B ∈ groupComm U) : preserves B S := by
    rcases hs with rfl|rfl
    · exact mapsGraph hb p
    · exact (mapsGraph hb p).closure
        ((B.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd))
  refine ⟨h A ha,?_⟩
  intro z hz u v huv
  change ⟪u,A z.2⟫_ℂ = ⟪v,A z.1⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left]
  exact hz _ _ (h _ (adjComm ha) huv)

end

private theorem skew (h0 : ∀ i, e i 0 = 1) (i : I) (hx : x ∈ core U e)
    (hy : y ∈ core U e) :
    ⟪x,gen U e i y⟫_ℂ + ⟪gen U e i x,y⟫_ℂ = 0 := by
  have d := HasDerivAt.inner ℂ (step hx i).1 (step hy i).1
  have dc : HasDerivAt (fun t => ⟪orbit U e i x t,orbit U e i y t⟫_ℂ) 0 0 :=
    (hasDerivAt_const 0 ⟪x,y⟫_ℂ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (U (e i t)).inner_map_map x y)
  have eq := d.unique dc
  rw [orbit,orbit,h0,map_one] at eq
  exact eq

private theorem weak (h0 : ∀ i, e i 0 = 1)
    {T : Expr I → Set (H × H)} (hT : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p))
    (ha : A ∈ derivedComm T) (i : I) (hx : x ∈ core U e) (hy : y ∈ core U e) :
    ⟪A x,gen U e i y⟫_ℂ + ⟪A (gen U e i x),y⟫_ℂ = 0 := by
  let p : Expr I := [(1,[i])]
  let S := {z : H × H | ⟪z.1,gen U e i y⟫_ℂ + ⟪z.2,y⟫_ℂ = 0}
  have hs : IsClosed S :=
    isClosed_eq ((continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const))
      continuous_const
  have he (z : H) : eval U e p z = gen U e i z := by simp [eval,p,word]
  have sub : graph U e p ⊆ S := by
    rintro ⟨v,w⟩ ⟨hv,eq⟩
    change eval U e p v = w at eq
    rw [he] at eq
    subst w
    exact skew h0 i hv hy
  have hp : (x,gen U e i x) ∈ graph U e p := ⟨hx,he x⟩
  have hmap := (ha p).1
  rcases hT p with h|h
  · rw [h] at hmap
    exact sub (hmap hp)
  · rw [h] at hmap
    exact closure_minimal sub hs (hmap (subset_closure hp))

private theorem trajectory (hadd : ∀ i s t, e i (s+t) = e i s * e i t)
    (i : I) (hx : x ∈ core U e) (t : ℝ) :
    HasDerivAt (orbit U e i x) (gen U e i (U (e i t) x)) t := by
  have h := (step (stable hx (e i t)) i).1
  have eq : orbit U e i (U (e i t) x) = fun s => orbit U e i x (s+t) := by
    funext s
    rw [orbit,orbit,hadd,map_mul]
    rfl
  rw [eq] at h
  have d := HasDerivAt.comp_add_const t (-t)
    (f := fun s => orbit U e i x (s+t)) (by simpa using h)
  simpa using d

private theorem flow (h0 : ∀ i, e i 0 = 1)
    (hadd : ∀ i s t, e i (s+t) = e i s * e i t) (hd : Dense (core U e))
    {T : Expr I → Set (H × H)} (hT : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p))
    (ha : A ∈ derivedComm T) (i : I) (t : ℝ) (v : H) : A (U (e i t) v) = U (e i t) (A v) := by
  let g := U (e i t)
  have eq (x : H) (hx : x ∈ core U e) (y : H) (hy : y ∈ core U e) :
      ⟪A (g x),g y⟫_ℂ = ⟪A x,y⟫_ℂ := by
    let f (s : ℝ) := ⟪A (orbit U e i x s),orbit U e i y s⟫_ℂ
    have hf (s) : HasDerivAt f 0 s := by
      have d := HasDerivAt.inner ℂ ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
        (trajectory hadd i hx s)) (trajectory hadd i hy s)
      rw [← weak h0 hT ha i (stable hx (e i s)) (stable hy (e i s))]
      exact d
    have q := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t 0
    simp only [f,orbit,h0,map_one] at q
    exact q
  have onCore (x : H) (hx : x ∈ core U e) : A (g x) = g (A x) := by
    have h : (fun y => ⟪A (g x),g y⟫_ℂ) = (fun y => ⟪A x,y⟫_ℂ) :=
      Continuous.ext_on hd (continuous_const.inner g.continuous)
        (continuous_const.inner continuous_id) (fun y => eq x hx y)
    apply ext_inner_right ℂ
    intro z
    obtain ⟨y,rfl⟩ := g.surjective z
    rw [g.inner_map_map]
    exact congrFun h y
  have h : (fun x => A (g x)) = (fun x => g (A x)) :=
    Continuous.ext_on hd (A.continuous.comp g.continuous) (g.continuous.comp A.continuous) onCore
  exact congrFun h v

end OMA.P_mo_475304

open OMA.P_mo_475304

theorem OMA.solution : type_of% @OMA.S_mo_475304.main := by
  intro H G I _ _ _ _ U e h0 hadd span hd T hT
  suffices h : derivedComm T = groupComm U from ⟨h,congrArg comm h⟩
  ext A
  constructor
  · intro ha g
    obtain ⟨l,rfl⟩ := span g
    induction l with
    | nil =>
      intro x
      simp only [List.map_nil,List.prod_nil,map_one]
      rfl
    | cons z l ih =>
      intro x
      rw [List.map_cons,List.prod_cons,map_mul]
      exact (flow h0 hadd hd hT ha z.1 z.2 _).trans (congrArg (U (e z.1 z.2)) (ih x))
  · exact fun ha p => mapsBoth ha p (hT p)
