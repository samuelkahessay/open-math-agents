import OMAStatements.S_mo_472573

/-!
The kth equation specifies coefficient k+m by division by a rising
factorial. All convolutions on the right depend only on earlier rows.
The Cauchy map is bijective, and division with remainder interlaces
the rows into a single series. A high initial order obstructs even
closure under squares for m ≥ 2. For m = 1 we compute the Leibniz
defect and show that a single solution with initial value one detects
the term of order zero. In positive characteristic multiplication by
a high p-th power always defeats a bijective Cauchy map.
-/

open PowerSeries OMA.S_mo_472573
namespace OMA.P_mo_472573

noncomputable section
universe u
variable {K : Type u} [Field K] {m : ℕ}


lemma lower_dep (a : Coeffs K m) (k : ℕ) (f g : Series K)
    (h : ∀ n < k+m, coeff n f = coeff n g) :
    coeff k (lower a f) = coeff k (lower a g) := by
  unfold lower
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hh : p.1 + p.2 = k := by simpa using hp
  simp only [dx, coeff_mk, coeff_iterate_derivative, h (p.2+j.val) (by omega)]

variable [CharZero K]

lemma unit_step (k m : ℕ) : IsUnit (((k+1).ascFactorial m : ℕ) : PowerSeries K) := by
  rw [isUnit_iff_constantCoeff, map_natCast, isUnit_iff_ne_zero]
  exact Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos k m).ne'

/-- Solve a coefficient step by dividing by the rising factorial. -/
noncomputable def nextCoeff (a : Coeffs K m) (b : Series K) (k : ℕ) (f : Series K) :
    PowerSeries K :=
  ↑(unit_step (K := K) k m).unit⁻¹ * (coeff k b + coeff k (lower a f))

lemma next_eq (a : Coeffs K m) (b : Series K) (k : ℕ) (f : Series K) :
    coeff k (op a f) = coeff k b ↔ coeff (k+m) f = nextCoeff a b k f := by
  unfold op nextCoeff
  rw [map_sub, coeff_iterate_derivative, sub_eq_iff_eq_add]
  generalize_proofs h
  constructor
  · intro he
    rw [← he]
    exact (Units.inv_mul_cancel_left h.unit _).symm
  · intro he
    rw [he]
    exact Units.mul_inv_cancel_left h.unit _

noncomputable def builder (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K)
    (n : ℕ) (prev : ∀ i, i < n → PowerSeries K) : PowerSeries K :=
  if h : n < m then d ⟨n,h⟩ else
    nextCoeff a b (n-m) (PowerSeries.mk fun i => if hi : i < n then prev i hi else 0)

noncomputable def solve (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K) :
    Series K :=
  PowerSeries.mk fun n => Nat.strongRecOn (motive := fun _ => PowerSeries K) n (builder a b d)

lemma same_next (a : Coeffs K m) (b : Series K) (k : ℕ) (f g : Series K)
    (h : ∀ n < k+m, coeff n f = coeff n g) :
    nextCoeff a b k f = nextCoeff a b k g := by
  unfold nextCoeff
  rw [lower_dep a k f g h]

lemma solve_spec (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K) :
    op a (solve a b d) = b ∧ traces m (solve a b d) = d := by
  constructor
  · apply PowerSeries.ext
    intro k
    apply (next_eq a b k _).mpr
    unfold solve
    rw [coeff_mk, Nat.strongRecOn_eq]
    conv_lhs => unfold builder
    rw [dif_neg (by omega : ¬ k + m < m), Nat.add_sub_cancel]
    apply same_next
    intro i hi
    rw [coeff_mk, dif_pos hi, coeff_mk]
    rfl
  · funext j
    unfold traces solve
    rw [coeff_mk, Nat.strongRecOn_eq]
    unfold builder
    rw [dif_pos j.isLt]

lemma determ (a : Coeffs K m) (b : Series K) {f g : Series K}
    (hf : op a f = b) (hg : op a g = b) (ht : traces m f = traces m g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnm : n < m
    · exact congrFun ht ⟨n, hnm⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hnm)
      rw [Nat.add_comm] at hk
      subst n
      calc
        _ = nextCoeff a b k f := (next_eq a b k f).mp (by rw [hf])
        _ = nextCoeff a b k g := same_next a b k _ _ ih
        _ = _ := ((next_eq a b k g).mp (by rw [hg])).symm

lemma cauchy (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K) :
    ∃! f : Series K, op a f = b ∧ traces m f = d :=
  ⟨solve a b d, solve_spec a b d, fun _ hf =>
    determ a b hf.1 (solve_spec a b d).1 (hf.2.trans (solve_spec a b d).2.symm)⟩

omit [CharZero K] in
lemma dx_add (i : ℕ) (f g : Series K) : dx i (f+g) = dx i f + dx i g := by
  apply PowerSeries.ext
  intro n
  simp only [dx, coeff_mk, map_add]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

omit [CharZero K] in
lemma dx_scale (i : ℕ) (r : K) (f : Series K) : dx i (r • f) = r • dx i f := by
  apply PowerSeries.ext
  intro n
  simp only [dx, coeff_mk, coeff_smul]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Function.iterate_succ_apply']

omit [CharZero K] in
lemma dy_add (i : ℕ) (f g : Series K) :
    (derivative (PowerSeries K))^[i] (f+g) =
      (derivative (PowerSeries K))^[i] f + (derivative (PowerSeries K))^[i] g := by
  apply PowerSeries.ext
  intro n
  simp only [map_add, coeff_iterate_derivative, mul_add]

omit [CharZero K] in
lemma dy_scale (i : ℕ) (r : K) (f : Series K) :
    (derivative (PowerSeries K))^[i] (r • f) = r • (derivative (PowerSeries K))^[i] f := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_smul, coeff_iterate_derivative, mul_smul_comm]

def opLinear (a : Coeffs K m) : Series K →ₗ[K] Series K where
  toFun := op a
  map_add' f g := by
    simp only [op, dy_add, lower, dx_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    simp only [RingHom.id_apply, op, dy_scale, lower, dx_scale, mul_smul_comm,
      smul_sub, Finset.smul_sum]

def traceLinear (m : ℕ) : Series K →ₗ[K] (Fin m → PowerSeries K) where
  toFun := traces m
  map_add' f g := by ext j : 1; exact map_add (coeff j.val) f g
  map_smul' r f := by ext j : 1; exact coeff_smul j.val f r

def onKernel (a : Coeffs K m) :
    LinearMap.ker (opLinear a) →ₗ[K] (Fin m → PowerSeries K) :=
  (traceLinear m).comp (LinearMap.ker (opLinear a)).subtype

lemma trace_bij (a : Coeffs K m) : Function.Bijective (onKernel a) := by
  constructor
  · intro f g h
    exact Subtype.ext (determ a 0 f.property g.property h)
  · intro d
    obtain ⟨f,hf,_⟩ := cauchy a 0 d
    exact ⟨⟨f,hf.1⟩,hf.2⟩

/-- Interlace the coefficients of m initial series into one series. -/
def pack (K : Type u) [Field K] (m : ℕ) [NeZero m] :
    (Fin m → PowerSeries K) ≃ₗ[K] PowerSeries K where
  toFun d := PowerSeries.mk fun n => coeff ((Nat.divModEquiv m) n).1
    (d ((Nat.divModEquiv m) n).2)
  invFun f j := PowerSeries.mk fun i => coeff ((Nat.divModEquiv m).symm (i,j)) f
  left_inv d := by
    funext j
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, Equiv.apply_symm_apply]
  right_inv f := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, Prod.mk.eta, Equiv.symm_apply_apply]
  map_add' d e := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, Pi.add_apply, map_add]
  map_smul' r d := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_mk, Pi.smul_apply, coeff_smul, RingHom.id_apply]

lemma linear_coords [NeZero m] (a : Coeffs K m) :
    ∃ S : Submodule K (Series K), (∀ f, f ∈ S ↔ op a f = 0) ∧
      Nonempty (S ≃ₗ[K] PowerSeries K) :=
  ⟨LinearMap.ker (opLinear a), fun _ => Iff.rfl,
    ⟨(LinearEquiv.ofBijective (onKernel a) (trace_bij a)).trans (pack K m)⟩⟩

/-- A solution starting in degree m-1 cannot be squared within the
kernel when m is at least two. -/
lemma no_mul (a : Coeffs K m) (hm : 2 ≤ m) :
    ∃ f : Series K, op a f = 0 ∧ op a (f*f) ≠ 0 := by
  let d : Fin m → PowerSeries K := fun j => if j.val = m-1 then 1 else 0
  obtain ⟨f,⟨hf,ht⟩,_⟩ := cauchy a 0 d
  refine ⟨f, hf, ?_⟩
  have below : ∀ i < m-1, coeff i f = 0 := by
    intro i hi
    have e := congrFun ht ⟨i,by omega⟩
    exact e.trans (if_neg hi.ne)
  have hn : f ≠ 0 := by
    intro h
    have he : coeff (m-1) f = 1 :=
      (congrFun ht ⟨m-1,by omega⟩).trans (if_pos rfl)
    rw [h, map_zero] at he
    exact zero_ne_one he
  have hz : traces m (f*f) = traces m (0 : Series K) := by
    funext j
    unfold traces
    rw [coeff_mul, map_zero]
    apply Finset.sum_eq_zero
    intro p hp
    have he : p.1 + p.2 = j.val := by simpa using hp
    rcases show p.1 < m-1 ∨ p.2 < m-1 by omega with h | h
    · rw [below _ h, zero_mul]
    · rw [below _ h, mul_zero]
  intro h
  exact mul_ne_zero hn hn (determ a 0 h (map_zero (opLinear a)) hz)

omit [CharZero K] in
lemma dx_one_mul (f g : Series K) : dx 1 (f*g) = f * dx 1 g + g * dx 1 f := by
  apply PowerSeries.ext
  intro n
  simp only [dx, coeff_mk, Function.iterate_one, coeff_mul, map_add, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa [add_comm] using hp
  · intro p hp
    simpa [add_comm] using hp
  · intros; rfl
  · intros; rfl
  · intros; rfl

omit [CharZero K] in
lemma first_order (a : Coeffs K 1) (f : Series K) :
    op a f = derivative (PowerSeries K) f - (a 0 0 * f + a 0 1 * dx 1 f) := by
  have hz : dx 0 f = f := PowerSeries.ext fun n => by
    rw [dx, coeff_mk, Function.iterate_zero_apply]
  simp only [op, lower, Fintype.sum_unique, Fin.default_eq_zero, Fin.val_zero,
    Function.iterate_zero_apply, Function.iterate_one]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, hz, Fintype.sum_unique, Fin.default_eq_zero]
  rfl

lemma dy_product {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    derivative R (f*g) = f * derivative R g + g * derivative R f :=
  (derivative R).leibniz f g

omit [CharZero K] in
lemma first_leibniz (a : Coeffs K 1) (hu : op a 1 = 0) (f g : Series K) :
    op a (f*g) = f * op a g + g * op a f := by
  have dx1 : dx 1 (1 : Series K) = 0 := by
    apply PowerSeries.ext
    intro n
    rw [dx, coeff_mk, Function.iterate_one, coeff_one]
    split <;> simp
  rw [first_order, dx1, derivative_one, mul_one, mul_zero, add_zero, zero_sub, neg_eq_zero] at hu
  rw [first_order, first_order, first_order, dy_product, dx_one_mul, hu]
  ring

lemma positive (a : Coeffs K 1) (hu : op a 1 = 0) : literal a := by
  let V := LinearMap.ker (opLinear a)
  let S : Subalgebra K (Series K) :=
    { carrier := V
      add_mem' := fun hx hy => V.add_mem hx hy
      zero_mem' := V.zero_mem
      one_mem' := hu
      mul_mem' := by
        intro f g hf hg
        change op a f = 0 at hf
        change op a g = 0 at hg
        change op a (f*g) = 0
        rw [first_leibniz a hu, hf, hg, mul_zero, mul_zero, add_zero]
      algebraMap_mem' := by
        intro r
        rw [Algebra.algebraMap_eq_smul_one]
        exact V.smul_mem r (show (1 : Series K) ∈ V from hu) }
  let E : S →ₐ[K] PowerSeries K :=
    { toFun := fun f => constantCoeff f.val
      map_zero' := constantCoeff_zero
      map_one' := constantCoeff_one
      map_add' := fun f g => map_add constantCoeff f.val g.val
      map_mul' := fun f g => map_mul constantCoeff f.val g.val
      commutes' := by
        intro r
        change constantCoeff (algebraMap K (Series K) r) = algebraMap K (PowerSeries K) r
        rw [Algebra.algebraMap_eq_smul_one, constantCoeff_smul, constantCoeff_one,
          Algebra.algebraMap_eq_smul_one] }
  have hE : Function.Bijective E := by
    constructor
    · intro f g h
      apply Subtype.ext
      apply determ a 0 f.property g.property
      funext i
      obtain rfl := Subsingleton.elim i 0
      change coeff 0 f.val = coeff 0 g.val
      rw [coeff_zero_eq_constantCoeff]
      exact h
    · intro f
      obtain ⟨g,hg,_⟩ := cauchy a 0 (fun _ => f)
      refine ⟨⟨g,hg.1⟩, ?_⟩
      change constantCoeff g = f
      rw [← coeff_zero_eq_constantCoeff]
      exact congrFun hg.2 0
  exact ⟨S, fun _ => Iff.rfl, AlgEquiv.ofBijective E hE, fun _ => rfl⟩

lemma classify [NeZero m] (a : Coeffs K m) :
    literal a ↔ m = 1 ∧ op a 1 = 0 := by
  constructor
  · rintro ⟨S,hS,_⟩
    refine ⟨?_, (hS 1).mp S.one_mem⟩
    by_contra he
    have hm := NeZero.ne m
    obtain ⟨f,hf,hn⟩ := no_mul a (by omega)
    exact hn ((hS _).mp (S.mul_mem ((hS f).mpr hf) ((hS f).mpr hf)))
  · rintro ⟨rfl,h⟩
    exact positive a h

/- In positive characteristic multiplication by a sufficiently high p-th
power of y preserves the kernel but annihilates all the initial data. -/
omit [CharZero K] in
lemma dx_shift (i n : ℕ) (f : Series K) :
    dx i (f * X^n) = dx i f * X^n := by
  apply PowerSeries.ext
  intro k
  by_cases hk : k < n
  · have hv (g : Series K) : coeff k (g * X^n) = 0 :=
      X_pow_dvd_iff.mp (dvd_mul_left _ _) k hk
    rw [hv, dx, coeff_mk, hv]
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    rw [hl, Nat.add_comm, coeff_mul_X_pow, dx, coeff_mk, dx, coeff_mk, coeff_mul_X_pow]

omit [CharZero K] in
lemma dy_shift (i n : ℕ) (hn : (n : K) = 0) (f : Series K) :
    (derivative (PowerSeries K))^[i] (f * X^n) =
      (derivative (PowerSeries K))^[i] f * X^n := by
  have hz : (n : Series K) = 0 := by
    simpa using congrArg (algebraMap K (Series K)) hn
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, dy_product, derivative_pow, hz, zero_mul,
      zero_mul, mul_zero, zero_add, Function.iterate_succ_apply', mul_comm]

omit [CharZero K] in
lemma char_obstruction [NeZero m] (a : Coeffs K m) (p : ℕ) (hp : 0 < p) (hp0 : (p : K) = 0) :
    ¬ ∀ d, ∃! f : Series K, op a f = 0 ∧ traces m f = d := by
  intro hc
  obtain ⟨f,⟨hf,hf'⟩,_⟩ := hc (fun _ => 1)
  have hn : f ≠ 0 := by
    intro hz
    have he : coeff 0 f = 1 := congrFun hf' 0
    rw [hz, map_zero] at he
    exact zero_ne_one he
  let n := p*m
  have hnm : m ≤ n := by
    exact Nat.le_mul_of_pos_left m hp
  have hnc : (n : K) = 0 := by simp [n,hp0]
  have he : op a (f * X^n) = 0 := by
    rw [show op a (f * X^n) = op a f * X^n from ?_, hf, zero_mul]
    simp only [op, lower, dy_shift _ n hnc, dx_shift, sub_mul, Finset.sum_mul, mul_assoc]
  have hzero : traces m (f * X^n) = 0 := by
    funext j
    exact X_pow_dvd_iff.mp (dvd_mul_left _ _) j.val (j.isLt.trans_le hnm)
  have hh := (hc 0).unique (show op a (f * X^n) = 0 ∧ traces m (f * X^n) = 0 from ⟨he,hzero⟩)
    (show op a 0 = 0 ∧ traces m (0 : Series K) = 0 from
      ⟨map_zero (opLinear a), map_zero (traceLinear m (K := K))⟩)
  exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero) hh

omit [CharZero K] in
lemma exact_char [NeZero m] (a : Coeffs K m) :
    (∀ d, ∃! f : Series K, op a f = 0 ∧ traces m f = d) ↔ CharZero K := by
  constructor
  · intro h
    apply charZero_of_inj_zero
    intro p hp
    exact by_contra fun hh => char_obstruction a p (Nat.pos_of_ne_zero hh) hp h
  · intro h
    exact cauchy a 0

lemma square_test [NeZero m] (a : Coeffs K m) :
    (∀ f, op a f = 0 → op a (f*f) = 0) ↔ m = 1 ∧ op a 1 = 0 := by
  constructor
  · intro hs
    have hm : m = 1 := by
      by_contra h
      have hx := NeZero.ne m
      obtain ⟨f,hf,hn⟩ := no_mul a (by omega)
      exact hn (hs f hf)
    subst m
    refine ⟨rfl, ?_⟩
    obtain ⟨f,⟨hf,ht⟩,_⟩ := cauchy a 0 (fun _ => 1)
    have hn : f ≠ 0 := by
      intro hz
      have he : coeff 0 f = 1 := congrFun ht 0
      rw [hz, map_zero] at he
      exact zero_ne_one he
    have hsq := hs f hf
    have dx1 : dx 1 (1 : Series K) = 0 := by
      apply PowerSeries.ext
      intro n
      rw [dx, coeff_mk, Function.iterate_one, coeff_one]
      split <;> simp
    have hrel : op a (f*f) = 2 * f * op a f - op a 1 * (f*f) := by
      rw [first_order, first_order, first_order, dy_product, dx_one_mul, dx1, derivative_one]
      ring
    rw [hsq, hf, mul_zero, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right (mul_ne_zero hn hn)
  · rintro ⟨rfl,hu⟩ f hf
    rw [first_leibniz a hu, hf, mul_zero, add_zero]

end
end OMA.P_mo_472573

open OMA.P_mo_472573

theorem OMA.solution : type_of% @OMA.S_mo_472573.main := by
  intro K _ m _ a
  refine ⟨exact_char a, ?_⟩
  intro h
  exact ⟨cauchy a, linear_coords a, square_test a, classify a⟩

