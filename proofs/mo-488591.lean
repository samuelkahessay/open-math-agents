import OMAStatements.S_mo_488591

/-!
# A finite sieve for prime values of integral quaternary quadratic forms

Credit: @samuelkahessay

Write D for the absolute determinant of the polar form. Positive definiteness
puts all vectors of value at most x inside a box of radius R√x, for a fixed R.

For p > D, the reduction has a nonzero isotropic vector by Chevalley–Warning.
Along this direction, all lines outside the orthogonal hyperplane have one
zero each. Thus there are at least p³ − p² zeros. We use the slightly weaker
bound p⁴/(p+2), so dropping the zeros saves a factor 1 + 1/(p+1).

Take n = ⌊log₁₆ x⌋. The product of the primes D < p ≤ n is at most 4ⁿ ≤ √x.
In the box, encode the quotient block of each coordinate and the permitted
residues modulo every such p. Coprime divisibility makes the encoding injective.
Every vector of prime value above n passes these tests. The smaller values
fit in a box of radius R√n, counted separately.

The product of savings is at least a constant times log(n+1). Indeed, the
Euler product over primes up to n includes the first n terms of the harmonic
series. Dividing each Euler factor by the saving gives p(p+1)/((p-1)(p+2)).
The product of those ratios even over all integers from 2 to n is less than 3.
Together the bounds give O_Q(x² / log log x), uniformly in the lower endpoint.

For the lower estimate, every prime covered by the given representation
premise contributes at least the distinct vectors v and -v.
-/

namespace QuaternarySieve
open OMA.S_mo_488591 Matrix Finset
noncomputable section

local instance primeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

open MvPolynomial in
private theorem isotropic (p : Nat.Primes) (B : Coeff (ZMod p.val)) :
    ∃ v, v ≠ 0 ∧ form B v = 0 := by
  let f : MvPolynomial (Fin 4) (ZMod p.val) :=
    ∑ i : Fin 4, ∑ j : Fin 4, X i * (C (B i j) * X j)
  have hdeg : f.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    apply le_trans (totalDegree_mul ..)
    rw [totalDegree_X]
    have h := totalDegree_mul (C (B i j)) (X j)
    rw [totalDegree_C, totalDegree_X] at h
    omega
  have heval (v : Four (ZMod p.val)) : eval v f = form B v := by
    simp [f, form, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hd := char_dvd_card_solutions p.val (f := f) (by simpa using Nat.lt_of_le_of_lt hdeg (by decide : 2 < 4))
  by_contra! he
  have hu : ∀ x : {x : Four (ZMod p.val) // eval x f = 0}, x.val = 0 := by
    intro x
    by_contra h
    exact he x h ((heval x.val).symm.trans x.2)
  have hh : Fintype.card {x : Four (ZMod p.val) // eval x f = 0} = 1 := by
    let x : {x : Four (ZMod p.val) // eval x f = 0} :=
      ⟨0, by rw [heval]; simp [form]⟩
    exact Fintype.card_eq_one_iff.mpr ⟨x, fun y => Subtype.ext (hu y)⟩
  rw [hh] at hd
  exact p.2.ne_one (Nat.eq_one_of_dvd_one hd)

private lemma transpose_pair {K : Type} [CommRing K] (B : Coeff K) (v w : Four K) :
    v ⬝ᵥ (B + Bᵀ) *ᵥ w = v ⬝ᵥ B *ᵥ w + w ⬝ᵥ B *ᵥ v := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose]
  rw [dotProduct_comm v (w ᵥ* B), Matrix.dotProduct_mulVec w]

private lemma line {K : Type} [CommRing K] (B : Coeff K) (v e : Four K) (t : K)
    (he : form B e = 0) :
    form B (v + t • e) = form B v + t * (v ⬝ᵥ (B + Bᵀ) *ᵥ e) := by
  rw [transpose_pair]
  unfold form at *
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
  ring

private lemma polar {K : Type} [CommRing K] [IsDomain K] (B : Coeff K)
    (hd : (B+Bᵀ).det ≠ 0) (e : Four K) (he : e ≠ 0) :
    ∃ w : Four K, w ⬝ᵥ (B+Bᵀ) *ᵥ e ≠ 0 := by
  have hn : (B+Bᵀ) *ᵥ e ≠ 0 := fun h => hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, h⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact ⟨Pi.single i 1, by rw [single_dotProduct, one_mul]; exact hi⟩

/-- Solve along a null direction. For each line with nonzero pairing, one
zero plus one field parameter recovers every point. The exceptional hyperplane
times the field is a copy of the ambient space by projection along w. -/
private theorem manyZeros (p : Nat.Primes) (B : Coeff (ZMod p.val))
    (hd : (B+Bᵀ).det ≠ 0) :
    p.val ^ 4 * p.val ≤
    Fintype.card {v : Four (ZMod p.val) // form B v = 0} * p.val * p.val + p.val ^ 4 := by
  obtain ⟨e, he, hq⟩ := isotropic p B
  obtain ⟨w, hw⟩ := polar B hd e he
  let K := ZMod p.val
  let Z := {v : Four (ZMod p.val) // form B v = 0}
  let b (v : Four (ZMod p.val)) := v ⬝ᵥ (B+Bᵀ) *ᵥ e
  let f : ((Z × K) × K) ⊕ Four K → Four K × K := Sum.elim
    (fun z => (z.1.1.val + z.1.2 • e, z.2))
    (fun y => (y - (b y/b w) • w, b y/b w))
  have hs : Function.Surjective f := by
    rintro ⟨v, t⟩
    by_cases hv : b v = 0
    · have h : b (v + t • w) / b w = t := by
        have h₀ : b (v+t • w) = b v + t * b w := by
          simp only [b, add_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [h₀, hv, zero_add, mul_div_cancel_right₀ _ hw]
      exact ⟨Sum.inr (v+t • w), by simp [f, h]⟩
    · let a := -(form B v) / b v
      have hz : form B (v+a • e) = 0 := by
        rw [line B v e a hq, div_mul_cancel₀ _ hv, add_neg_cancel]
      exact ⟨Sum.inl ((⟨v+a • e, hz⟩,-a),t), by simp [f, neg_smul]⟩
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Four, Z, K] using Fintype.card_le_of_surjective f hs

private def gramDet (A : Coeff ℤ) : ℤ := (A + Aᵀ).det
private def liftMat (R : Type) [CommRing R] (A : Coeff ℤ) : Coeff R :=
  A.map (Int.cast : ℤ → R)

private theorem map_det (R : Type) [CommRing R] (A : Coeff ℤ) :
    (gramDet A : R) = (liftMat R A + (liftMat R A)ᵀ).det := by
  have h : (Int.castRingHom R).mapMatrix (A+Aᵀ) = liftMat R A + (liftMat R A)ᵀ := by
    ext i j
    simp [liftMat, RingHom.mapMatrix_apply]
  rw [← h]
  exact (Int.castRingHom R).map_det (A+Aᵀ)

private theorem nondegenerate {A : Coeff ℤ} (hA : positive A) : gramDet A ≠ 0 := by
  intro h
  have hz : (liftMat ℝ A + (liftMat ℝ A)ᵀ).det = 0 := by rw [← map_det, h]; simp
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he := transpose_pair (liftMat ℝ A) v v
  rw [hv', dotProduct_zero] at he
  have hpos : 0 < v ⬝ᵥ (liftMat ℝ A) *ᵥ v := hA v hv
  linarith

private theorem map_form (R : Type) [CommRing R] (A : Coeff ℤ) (v : Four ℤ) :
    form (liftMat R A) (fun i => (v i : R)) = ((form A v : ℤ) : R) := by
  simp [form, liftMat, dotProduct, Matrix.mulVec, Int.cast_sum]

private abbrev Good (A : Coeff ℤ) (p : Nat.Primes) :=
  {v : Four (ZMod p.val) // form (liftMat (ZMod p.val) A) v ≠ 0}

private def wt (p : Nat.Primes) : ℝ := 1/((p.val : ℝ)+1)

private theorem local_bound {A : Coeff ℤ} (hA : positive A) (p : Nat.Primes)
    (hp : (gramDet A).natAbs < p.val) :
    (Fintype.card (Good A p) : ℝ) * (1 + wt p) ≤ (p.val : ℝ)^4 := by
  let B := liftMat (ZMod p.val) A
  have hd : (B+Bᵀ).det ≠ 0 := by
    change (liftMat (ZMod p.val) A + (liftMat (ZMod p.val) A)ᵀ).det ≠ 0
    rw [← map_det, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h' : p.val ∣ (gramDet A).natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr h)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (nondegenerate hA)) h')
  let n := Fintype.card {v : Four (ZMod p.val) // form B v = 0}
  have htotal : Fintype.card (Four (ZMod p.val)) = p.val ^ 4 := by
    simp [Four, ZMod.card]
  have hcount : Fintype.card (Good A p) + n = p.val ^ 4 := by
    change Fintype.card {v : Four (ZMod p.val) // ¬ form B v = 0} + n = _
    rw [Fintype.card_subtype_compl, Nat.sub_add_cancel (Fintype.card_subtype_le _), htotal]
  have h₁ : (Fintype.card (Good A p) : ℝ) + n = (p.val : ℝ)^4 := by exact_mod_cast hcount
  have h₂ : (p.val : ℝ)^4 * p.val ≤ (n : ℝ) * p.val * p.val + (p.val : ℝ)^4 := by
    exact_mod_cast manyZeros p B hd
  have hp2 : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.2.two_le
  have h₀ : (p.val : ℝ)^4 ≤ (n : ℝ) * (p.val + 2) := by
    apply le_of_mul_le_mul_right _ (show 0 < (p.val : ℝ) - 1 by linarith)
    nlinarith only [h₂, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hp2)]
  have h₃ : (Fintype.card (Good A p) : ℝ) / (p.val + 1) ≤ n := by
    apply (div_le_iff₀ (by positivity : 0 < (p.val : ℝ) + 1)).mpr
    linarith
  rw [wt, mul_add, mul_one, ← mul_div_assoc, mul_one]
  linarith

private def modulus (S : Finset Nat.Primes) : ℕ := ∏ p ∈ S, p.val

private theorem product_bound {A : Coeff ℤ} (hA : positive A) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, (gramDet A).natAbs < p.val) :
    (Fintype.card ((p : S) → Good A p.val) : ℝ) * (∏ p ∈ S, (1 + wt p)) ≤
      (modulus S : ℝ)^4 := by
  classical
  rw [Fintype.card_pi, Finset.prod_coe_sort S (fun p => Fintype.card (Good A p)),
    Nat.cast_prod, ← Finset.prod_mul_distrib, modulus, Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro p _
    unfold wt
    positivity
  · intro p hp; exact local_bound hA p (hS p hp)

private theorem coord_unique (S : Finset Nat.Primes) (a b : ℕ)
    (hq : a / modulus S = b / modulus S)
    (hr : ∀ p ∈ S, (a : ZMod p.val) = (b : ZMod p.val)) : a = b := by
  have hmod : Nat.ModEq (modulus S) a b := by
    rw [Nat.modEq_iff_dvd, modulus, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p _ q _ h
      exact ((Nat.coprime_primes p.2 q.2).mpr (fun e => h (Subtype.ext e))).isCoprime
    · intro p hp
      exact Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff ..).mp (hr p hp))
  have hz : a % modulus S = b % modulus S := hmod
  calc
    a = a % modulus S + modulus S * (a / modulus S) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [hz, hq, Nat.mod_add_div]


private def factor (S : Finset Nat.Primes) : ℝ := ∏ p ∈ S, (1 + wt p)

private theorem factor_pos (S : Finset Nat.Primes) : 0 < factor S := by
  refine prod_pos (fun p _ => ?_)
  unfold wt
  positivity

/-- Encode each coordinate by the quotient of its shifted value and all its residues. -/
private theorem box_bound {A : Coeff ℤ} (hA : positive A) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, (gramDet A).natAbs < p.val) (B : ℕ) (T : Finset (Four ℤ))
    (hb : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ B)
    (ha : ∀ v ∈ T, ∀ p ∈ S, ((form A v : ℤ) : ZMod p.val) ≠ 0) :
    (T.card : ℝ) * factor S ≤ (2 * (B : ℝ) + modulus S)^4 := by
  classical
  let M := modulus S
  let L := 2*B/M+1
  let coord (v : T) (i : Fin 4) := (v.val i + (B : ℤ)).toNat
  have hcoord (v : T) (i : Fin 4) : (coord v i : ℤ) = v.val i + (B : ℤ) := by
    have hi := hb _ v.2 i
    simp only [coord]
    omega
  have hle (v : T) (i : Fin 4) : coord v i ≤ 2*B := by
    have hi := hb _ v.2 i
    have := hcoord v i
    omega
  let block (v : T) (i : Fin 4) : Fin L :=
    ⟨coord v i / M, Nat.lt_succ_of_le (Nat.div_le_div_right (hle v i))⟩
  let residues (v : T) (p : S) : Good A p.val :=
    ⟨fun i => (v.val i : ZMod p.val.val), by
      rw [map_form]; exact ha v.val v.2 p.val p.2⟩
  let enc : T → (Fin 4 → Fin L) × ((p : S) → Good A p.val) :=
    fun v => (block v, residues v)
  have hinj : Function.Injective enc := by
    intro u v huv
    apply Subtype.ext
    funext i
    have hq : coord u i / M = coord v i / M :=
      congrArg Fin.val (congrFun (congrArg Prod.fst huv) i)
    have he : coord u i = coord v i := by
      apply coord_unique S _ _ hq
      intro p hp
      have hres : (u.val i : ZMod p.val) = (v.val i : ZMod p.val) :=
        congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd huv) ⟨p,hp⟩)) i
      have hv (w : T) : (coord w i : ZMod p.val) = (w.val i : ZMod p.val) + (B : ZMod p.val) := by
        simpa using congrArg (Int.cast : ℤ → ZMod p.val) (hcoord w i)
      rw [hv u, hv v, hres]
    have := hcoord u i
    have := hcoord v i
    omega
  have hc : T.card ≤ L ^ 4 * Fintype.card ((p : S) → Good A p.val) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      using Fintype.card_le_of_injective enc hinj
  have hc' : (T.card : ℝ) ≤ (L : ℝ)^4 * (Fintype.card ((p : S) → Good A p.val) : ℝ) := by
    exact_mod_cast hc
  have hl : L * M ≤ 2*B + M := by
    simpa only [L, add_mul, one_mul] using Nat.add_le_add_right (Nat.div_mul_le_self (2*B) M) M
  calc
    _ ≤ (L : ℝ)^4 * (Fintype.card ((p : S) → Good A p.val) : ℝ) * factor S :=
      mul_le_mul_of_nonneg_right hc' (factor_pos S).le
    _ ≤ (L : ℝ)^4 * (M : ℝ)^4 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (product_bound hA S hS) (by positivity)
    _ = ((L : ℝ) * M)^4 := by ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hl


/-- Minimize on the real unit sphere, then rescale. -/
private lemma coercive {A : Coeff ℤ} (hA : positive A) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Four ℝ, c * ‖v‖^2 ≤ form (liftMat ℝ A) v := by
  let B := liftMat ℝ A
  have hc : Continuous (form B) := by
    unfold form Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : Four ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc.continuousOn
  have hw' : w ≠ 0 := by intro e; simp [e] at hw
  refine ⟨form B w, hA w hw', ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv, form]
  have hh : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Four ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hh' : form B w ≤ form B (‖v‖⁻¹ • v) := hmin hh
  have he : form B (‖v‖⁻¹ • v) = form B v / ‖v‖^2 := by
    simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [he] at hh'
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mp hh'

private def radius (R : ℝ) (x : ℕ) : ℕ := ⌊R * Real.sqrt x⌋₊

private theorem bound_exists {A : Coeff ℤ} (hA : positive A) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℕ) (v : Four ℤ), form A v ≤ (x : ℤ) →
      ∀ i, (v i).natAbs ≤ radius R x := by
  obtain ⟨c,hc,he⟩ := coercive hA
  refine ⟨(Real.sqrt c)⁻¹, by positivity, ?_⟩
  intro x v hx i
  let w : Four ℝ := fun i => (v i : ℝ)
  have h : c * ‖w‖ ^ 2 ≤ (x : ℝ) := by
    apply (he w).trans
    rw [show w = (fun i => (v i : ℝ)) from rfl, map_form]
    exact_mod_cast hx
  have hnorm : ‖w‖ ≤ (Real.sqrt c)⁻¹ * Real.sqrt x := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc)]
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt hc.le]
    exact h
  apply Nat.le_floor
  have hi : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
  simpa [w, Nat.cast_natAbs] using hi.trans hnorm

private def box (B : ℕ) : Finset (Four ℤ) :=
  Finset.Icc (fun _ => -(B : ℤ)) (fun _ => (B : ℤ))

private lemma mem_box {v : Four ℤ} {B : ℕ} :
    v ∈ box B ↔ ∀ i, (v i).natAbs ≤ B := by
  rw [box, Finset.mem_Icc]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    have h : -(B : ℤ) ≤ v i := h₁ i
    have h' : v i ≤ (B : ℤ) := h₂ i
    omega
  · intro h
    constructor
    · intro i
      change -(B : ℤ) ≤ v i
      specialize h i
      omega
    · intro i
      change v i ≤ (B : ℤ)
      specialize h i
      omega


private lemma finite_reps {A : Coeff ℤ} (hA : positive A) (q : ℕ) :
    (representations A q).Finite := by
  obtain ⟨R, _, hr⟩ := bound_exists hA
  refine (box (radius R q)).finite_toSet.subset ?_
  intro v hv
  exact mem_box.mpr (hr q v (le_of_eq hv))

/-- Count the interval sum as a disjoint union of representation sets. -/
private lemma sum_box {A : Coeff ℤ} (hA : positive A) (y x : ℕ) :
    ∃ U : Finset (Four ℤ), U.card = primeSum A y x ∧
      ∀ v ∈ U, ∃ q ∈ primes y x, form A v = (q : ℤ) := by
  classical
  let V (q : ℕ) := (finite_reps hA q).toFinset
  have hV (q : ℕ) (v : Four ℤ) : v ∈ V q ↔ form A v = (q : ℤ) := by
    change v ∈ (finite_reps hA q).toFinset ↔ v ∈ representations A q
    exact (finite_reps hA q).mem_toFinset
  refine ⟨(primes y x).biUnion V, ?_, ?_⟩
  · have hd : (↑(primes y x) : Set ℕ).PairwiseDisjoint V := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro v ha hb
      have h₁ : form A v = (a : ℤ) := (hV _ _).mp ha
      have h₂ : form A v = (b : ℤ) := (hV _ _).mp hb
      exact hab (Int.ofNat_injective (h₁.symm.trans h₂))
    rw [Finset.card_biUnion hd, primeSum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    exact (Set.ncard_eq_toFinset_card _ (finite_reps hA q)).symm
  · intro v hv
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact ⟨q, hq, (hV _ _).mp hv⟩

private lemma opposite_pair {A : Coeff ℤ} (hA : positive A) {q : ℕ} (hq : q.Prime)
    (h : (representations A q).Nonempty) : 2 ≤ r A q := by
  obtain ⟨v, hv⟩ := h
  change form A v = (q : ℤ) at hv
  have hne : v ≠ -v := by
    intro e
    have hz : v = 0 := by
      ext i
      have h' : v i = -v i := congrFun e i
      change v i = 0
      omega
    rw [hz] at hv
    have : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    exact this (by simpa [form] using hv.symm)
  have hneg : form A (-v) = (q : ℤ) := by simpa [form, Matrix.mulVec_neg] using hv
  have hs : ({v, -v} : Set (Four ℤ)) ⊆ representations A q := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h'
    · exact hv
    · rw [Set.mem_singleton_iff.mp h']; exact hneg
  exact (Set.ncard_pair hne).symm.le.trans (Set.ncard_le_ncard hs (finite_reps hA q))

private lemma lower {A : Coeff ℤ} (hA : positive A) (p : ℕ) (hp : p.Prime) (N : ℕ)
    (hN : ∀ n : ℕ, N ≤ n → n.Coprime p → (representations A n).Nonempty)
    (y x : ℕ) (hy : N ≤ y) : 2 * ((primes y x).erase p).card ≤ primeSum A y x := by
  calc
    _ = ∑ _ ∈ (primes y x).erase p, 2 := by simp [mul_comm]
    _ ≤ ∑ q ∈ (primes y x).erase p, r A q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      obtain ⟨hr, hprime⟩ := mem_filter.mp hq
      exact opposite_pair hA hprime (hN q (hy.trans (mem_Icc.mp hr).1)
        ((Nat.coprime_primes hprime hp).mpr hne))
    _ ≤ _ := Finset.sum_le_sum_of_subset (erase_subset p _)


private def avoids (A : Coeff ℤ) (S : Finset Nat.Primes) (v : Four ℤ) : Prop :=
  ∀ p ∈ S, ((form A v : ℤ) : ZMod p.val) ≠ 0

/- Compare the density factors with the finite Euler product. -/

private def P (n : ℕ) : Finset Nat.Primes := n.primesLE.subtype Nat.Prime

@[simp] private theorem mem_P (n : ℕ) (p : Nat.Primes) : p ∈ P n ↔ p.val ≤ n := by
  exact (Finset.mem_subtype (s := n.primesLE) (p := Nat.Prime) (a := p)).trans
    (Nat.mem_primesLE.trans (and_iff_left p.2))

private theorem prod_P {α : Type} [CommMonoid α] (n : ℕ) (g : ℕ → α) :
    (∏ p ∈ P n, g p.val) = ∏ p ∈ n.primesLE, g p := by
  apply prod_bij (fun p _ => p.val)
  · intro p hp; exact Nat.mem_primesLE.mpr ⟨(mem_P n p).mp hp, p.2⟩
  · intro p _ q _ h; exact Subtype.ext h
  · intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨p,hp⟩, (mem_P ..).mpr h, rfl⟩
  · intro p _; rfl

private theorem euler_log (n : ℕ) :
    Real.log ((n+1 : ℕ) : ℝ) ≤ ∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let g : ℕ →* ℝ := ⟨⟨fun k => (k : ℝ)⁻¹, by simp⟩, fun a b => by simp [mul_comm]⟩
  have hg : ∀ {p : ℕ}, p.Prime → ‖g p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hg (n+1)).2
  let m (i : ↥(Icc 1 n)) : ↥((n+1).smoothNumbers) :=
    ⟨i.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.2).1 (Nat.lt_succ_of_le (mem_Icc.mp i.2).2)⟩
  have hm : Function.Injective m := fun _ _ e =>
    Subtype.ext (congrArg (fun j : ↥((n+1).smoothNumbers) => j.val) e)
  let U := (Icc 1 n).attach.image m
  have he : (harmonic n : ℝ) = ∑ i ∈ U, g i.val := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, show U = _ from rfl, sum_image hm.injOn]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    exact (Finset.sum_attach (Icc 1 n) (fun i => (i : ℝ)⁻¹)).symm
  apply (log_add_one_le_harmonic n).trans
  rw [he]
  apply le_trans (hsum.summable.sum_le_tsum U (fun i _ => show 0 ≤ (i.val : ℝ)⁻¹ by positivity))
  exact hsum.tsum_eq.le

/-- The excess over each local density factor telescopes over all integers. -/
private def loss (k : ℕ) : ℝ := (k : ℝ) * (k+1) / ((k-1 : ℝ) * (k+2))

private theorem loss_ge {k : ℕ} (h : 2 ≤ k) : 1 ≤ loss k := by
  have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
  have hp : (0 : ℝ) < (k-1 : ℝ) := by linarith
  rw [loss, le_div_iff₀ (by positivity)]
  nlinarith

private theorem telescope (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 2 n, loss i) = 3*(n : ℝ) / ((n : ℝ)+2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega) loss, ih, loss]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

private theorem local_euler {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ = (1 + 1 / ((p : ℝ)+1)) * loss p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p from hp)
  have h₀ := sub_pos.mpr h
  have h₁ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have h₂ : 0 < (p : ℝ) := by linarith
  unfold loss
  field_simp
  ring

private theorem factor_log (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n+1 : ℕ) : ℝ) ≤ factor (P n) * 3 := by
  apply (euler_log n).trans
  have hsub : n.primesLE ⊆ Icc 2 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
  have h₁ : (∏ p ∈ n.primesLE, loss p) ≤ 3 := by
    calc
      _ ≤ ∏ i ∈ Icc 2 n, loss i :=
        prod_le_prod_of_subset_of_one_le hsub
          (fun _ h => zero_le_one.trans (loss_ge (mem_Icc.mp (hsub h)).1))
          (fun _ h _ => loss_ge (mem_Icc.mp h).1)
      _ = _ := telescope n hn
      _ ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  calc
    _ = ∏ p ∈ n.primesLE, ((1 + 1 / ((p : ℝ)+1)) * loss p) :=
      prod_congr rfl fun p hp => local_euler (Nat.mem_primesLE.mp hp).2.two_le
    _ = factor (P n) * ∏ p ∈ n.primesLE, loss p := by
      rw [prod_mul_distrib, ← prod_P n (fun p => 1 + 1 / ((p : ℝ)+1))]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (factor_pos _).le


private def cutters (n D : ℕ) := P n \ P D

private lemma cutter_modulus (n D : ℕ) : modulus (cutters n D) ≤ 4^n := by
  calc
    _ ≤ modulus (P n) := by
      apply prod_le_prod_of_subset_of_one_le (sdiff_subset : cutters n D ⊆ P n)
      · intro p _; exact Nat.zero_le _
      · intro p _ _; exact p.2.pos
    _ = primorial n := prod_P n (fun p => p)
    _ ≤ _ := primorial_le_four_pow n

private lemma cutter_factor (n D : ℕ) (hn : 1 ≤ n) :
    Real.log ((n+1 : ℕ) : ℝ) ≤ factor (cutters n D) * (factor (P D) * 3) := by
  have he : factor (cutters n D) * factor (P D) = factor (P n ∪ P D) := by
    have hs : cutters n D = (P n ∪ P D) \ P D := by
      ext p
      simp only [cutters, mem_sdiff, mem_union]
      tauto
    rw [hs]
    exact Finset.prod_sdiff Finset.subset_union_right
  have hle : factor (P n) ≤ factor (P n ∪ P D) := by
    refine prod_le_prod_of_subset_of_one_le Finset.subset_union_left ?_ ?_
    · intro p _; unfold wt; positivity
    · intro p _ _; exact le_add_of_nonneg_right (by unfold wt; positivity)
  rw [← mul_assoc, he]
  exact (factor_log n hn).trans (mul_le_mul_of_nonneg_right hle (by norm_num))

private lemma cutoff {p : Nat.Primes} {n D : ℕ} (hp : p ∈ cutters n D) :
    D < p.val ∧ p.val ≤ n := by
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
  exact ⟨lt_of_not_ge (fun e => h₂ ((mem_P ..).mpr e)), (mem_P ..).mp h₁⟩

private lemma scaled_box {A : Coeff ℤ} (hA : positive A) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, (gramDet A).natAbs < p.val) (R : ℝ) (hR : 0 < R)
    (x : ℕ) (hx : (modulus S)^2 ≤ x) (V : Finset (Four ℤ))
    (hb : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ radius R x)
    (ha : ∀ v ∈ V, avoids A S v) :
    (V.card : ℝ) * factor S ≤ (2*R+1)^4 * (x : ℝ)^2 := by
  have hsize : (modulus S : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hx
  have hr : (radius R x : ℝ) ≤ R * Real.sqrt x := Nat.floor_le (by positivity)
  calc
    _ ≤ (2 * (radius R x : ℝ) + modulus S)^4 := box_bound hA S hS _ V hb ha
    _ ≤ ((2*R+1) * Real.sqrt x)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    _ = (2*R+1)^4 * (x : ℝ)^2 := by
      rw [mul_pow, show Real.sqrt x ^ 4 = (x : ℝ)^2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]]

private lemma counter_small (n x : ℕ) (hx : 16^n ≤ x) :
    (n : ℝ)^2 * Real.log ((n+1 : ℕ) : ℝ) ≤ (x : ℝ)^2 := by
  have hn : n < 4^n := Nat.lt_pow_self (by decide)
  have hx' : (4^n)^2 ≤ x := by
    rw [← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
    exact hx
  have hsq : (n : ℝ)^2 ≤ x := by exact_mod_cast le_trans (Nat.pow_le_pow_left hn.le 2) hx'
  have hx'' : (n : ℝ) ≤ x := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 16)).le.trans hx
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n+1 : ℕ) : ℝ) by positivity)
  push_cast at hlog ⊢
  rw [pow_two (x : ℝ)]
  exact mul_le_mul hsq (by linarith) (Real.log_nonneg (by simp)) (by positivity)

/-- Apply the sieve to values above n and an unsieved box bound to the rest. -/
private lemma effective {A : Coeff ℤ} (hA : positive A) (R : ℝ) (hR : 0 < R)
    (hB : ∀ (x : ℕ) (v : Four ℤ), form A v ≤ (x : ℤ) → ∀ i, (v i).natAbs ≤ radius R x)
    (n : ℕ) (hn : 1 ≤ n) (x y : ℕ) (hx : 16^n ≤ x) :
    (primeSum A y x : ℝ) * Real.log ((n+1 : ℕ) : ℝ) ≤
      (2*R+1)^4 * (1 + factor (P (gramDet A).natAbs) * 3) * (x : ℝ)^2 := by
  classical
  let D := (gramDet A).natAbs
  let S := cutters n D
  obtain ⟨U, hU, hmem⟩ := sum_box hA y x
  let V := U.filter fun v => form A v ≤ (n : ℤ)
  let W := U.filter fun v => ¬ form A v ≤ (n : ℤ)
  have hsplit : (primeSum A y x : ℝ) = (V.card : ℝ) + W.card := by
    rw [← hU]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := U) (fun v => form A v ≤ (n : ℤ))).symm
  have hV : (V.card : ℝ) ≤ (2*R+1)^4 * (n : ℝ)^2 := by
    have h := scaled_box hA ∅ (by simp) R hR n (by simpa [modulus] using hn) V
      (fun v hv => hB _ v (mem_filter.mp hv).2) (by simp [avoids])
    simpa [factor] using h
  have h₁ : (modulus S)^2 ≤ x := by
    apply (Nat.pow_le_pow_left (cutter_modulus n D) 2).trans
    rw [← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
    exact hx
  have hW : (W.card : ℝ) * factor S ≤ (2*R+1)^4 * (x : ℝ)^2 := by
    apply scaled_box hA S (fun _ h => (cutoff h).1) R hR x h₁
    · intro v hv
      obtain ⟨q, hq, he⟩ := hmem v (mem_filter.mp hv).1
      apply hB
      rw [he]
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2
    · intro v hv p hp hz
      obtain ⟨hu, hgt⟩ := mem_filter.mp hv
      obtain ⟨q, hq, he⟩ := hmem v hu
      rw [he, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hz
      have hqp := (Nat.prime_dvd_prime_iff_eq p.2 (mem_filter.mp hq).2).mp hz
      exact hgt (by rw [he, ← hqp]; exact_mod_cast (cutoff hp).2)
  have hf : 0 < factor (P D) := factor_pos _
  rw [hsplit, add_mul]
  have hvsmall : (V.card : ℝ) * Real.log ((n+1 : ℕ) : ℝ) ≤ (2*R+1)^4 * (x : ℝ)^2 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hV (Real.log_natCast_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (counter_small n x hx) (by positivity)
  have hwlarge : (W.card : ℝ) * Real.log ((n+1 : ℕ) : ℝ) ≤
      (2*R+1)^4 * (x : ℝ)^2 * (factor (P D)*3) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (cutter_factor n D hn) (show (0 : ℝ) ≤ W.card by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hW (by positivity)
  change _ ≤ (2*R+1)^4 * (1 + factor (P D) * 3) * (x : ℝ)^2
  linarith only [hvsmall, hwlarge]


private lemma double_log (x : ℝ) (hx : 1 < x) (hn : 1 ≤ Nat.log 16 ⌊x⌋₊) :
    Real.log (Real.log x) ≤ 5 * Real.log (((Nat.log 16 ⌊x⌋₊ + 1 : ℕ) : ℝ)) := by
  let n := Nat.log 16 ⌊x⌋₊
  have h₁ : x ≤ (16 : ℝ)^(n+1) := by
    apply (Nat.lt_floor_add_one x).le.trans
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 16) ⌊x⌋₊)
  have h₂ := Real.log_le_log (by linarith : 0 < x) h₁
  rw [Real.log_pow] at h₂
  have h₃ := Real.log_le_log (Real.log_pos hx) h₂
  have h₄ : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  rw [Real.log_mul (by positivity) h₄.ne'] at h₃
  have h₅ : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 from by norm_num, Real.log_pow]
    norm_num
  have h₆ : Real.log 2 ≤ Real.log ((n+1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hn)
  change _ ≤ 5 * Real.log ((n+1 : ℕ) : ℝ)
  linarith only [h₃, h₅, h₆, Real.log_le_sub_one_of_pos h₄]

private theorem quantitative {A : Coeff ℤ} (hA : positive A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → ∀ y : ℝ,
      (intervalSum A y x : ℝ) * Real.log (Real.log x) ≤ C * x^2 := by
  obtain ⟨R, hR, hB⟩ := bound_exists hA
  let D := (gramDet A).natAbs
  have hp := factor_pos (P D)
  refine ⟨5 * ((2*R+1)^4 * (1 + factor (P D) * 3)), by positivity, ?_⟩
  intro x hx y
  have h₁ : 16 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hn : 1 ≤ Nat.log 16 ⌊x⌋₊ :=
    Nat.le_log_of_pow_le (by decide) (by simpa using h₁)
  have h := effective hA R hR hB (Nat.log 16 ⌊x⌋₊) hn ⌊x⌋₊ ⌈y⌉₊
    (Nat.pow_log_le_self 16 (by omega))
  have hh := mul_le_mul_of_nonneg_left (double_log x (by linarith) hn)
    (show 0 ≤ (intervalSum A y x : ℝ) by positivity)
  have hsq : (⌊x⌋₊ : ℝ)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _
  have hs := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ (2*R+1)^4 * (1 + factor (P D) * 3) by positivity)
  dsimp [D, intervalSum] at *
  linarith only [h, hh, hs]

end
end QuaternarySieve

theorem OMA.solution : type_of% @OMA.S_mo_488591.main := by
  intro A hA
  refine ⟨QuaternarySieve.finite_reps hA, QuaternarySieve.quantitative hA, ?_⟩
  intro p hp N hN y x hy
  have h : N ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans (Nat.le_ceil y)
  exact QuaternarySieve.lower hA p hp N hN ⌈y⌉₊ ⌊x⌋₊ h
