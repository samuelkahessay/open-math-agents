import OMAReductions.R_oeis_a030204_R1

-- Proof of oeis-a030204.R1.H2.
-- Elementary Mertens/character bounds (Part 1) adapted from proofs/mo-216198.lean (Apache-2.0).

namespace A030204H2Helpers

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev

/-- Discrete summation by parts on `Icc a b` for `a ≤ b`. -/
lemma sum_smul_eq_sub_sum_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, w n • u n =
      w b • (∑ k ∈ Icc a b, u k) -
      ∑ n ∈ Ico a b, (w (n + 1) - w n) • (∑ k ∈ Icc a n, u k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc a m := by simp
    have hIco : Ico a (m + 1) = insert m (Ico a m) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnot_ico : m ∉ Ico a m := by simp
    rw [hIcc, sum_insert hnot, ih, hIco, sum_insert hnot_ico, sum_insert hnot]
    simp only [smul_add, sub_smul]
    abel

/-- Elementary bounds `X log X - X ≤ ∑_{n=1}^X log n ≤ X log X`. -/
lemma sum_log_Icc_bounds (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log X - (X : ℝ) ≤ ∑ n ∈ Icc 1 X, Real.log n ∧
    ∑ n ∈ Icc 1 X, Real.log n ≤ (X : ℝ) * Real.log X := by
  constructor
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - (k : ℝ) * Real.log k - 1 ≤ Real.log (k + 1 : ℕ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
        (Real.log_div hk1_pos.ne' hk_pos.ne').symm
      have hle : Real.log (((k + 1 : ℕ) : ℝ) / k) ≤ ((k + 1 : ℕ) : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hdiv : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
      rw [hdiv] at hle
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
        rw [hlog]
        calc (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / k)
            ≤ (k : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hle hk_pos.le
          _ = 1 := by field_simp
      push_cast at hmul ⊢; linarith
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp; omega
      rw [hIcc, sum_insert (by simp)]
      have hs := hstep m hm
      push_cast at hs ⊢
      linarith
  · calc ∑ n ∈ Icc 1 X, Real.log n
        ≤ ∑ _n ∈ Icc 1 X, Real.log X := by
          refine sum_le_sum fun n hn => Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) ?_
          exact_mod_cast (mem_Icc.mp hn).2
      _ = (X : ℝ) * Real.log X := by simp

/-- Exact divisor-swap identity `∑_{n=1}^X f(n) g(n)` for `g(n) = ∑_{d | n} h(d)` with `f` completely multiplicative. -/
lemma sum_mul_divisor_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → E → E) (h : ℕ → ℕ → E) (X : ℕ)
    (hcompat : ∀ d m, f (d * m) (h d m) = h d m) :
    ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m := by
  let S := (Icc 1 X).sigma fun n => n.divisors
  let T := (Icc 1 X).sigma fun d => Icc 1 (X / d)
  have hLHS : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ p ∈ S, f p.1 (h p.2 (p.1 / p.2)) :=
    Finset.sum_sigma' (Icc 1 X) (fun n => n.divisors) (fun n d => f n (h d (n / d)))
  have hRHS : ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m = ∑ p ∈ T, h p.1 p.2 :=
    Finset.sum_sigma' (Icc 1 X) (fun d => Icc 1 (X / d)) (fun d m => h d m)
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnX⟩, ⟨hdn, _⟩⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdX : d ≤ X := le_trans (Nat.le_of_dvd (by omega) hdn) hnX
    exact ⟨⟨hd1, hdX⟩, Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnX⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have h1 := Nat.mul_div_cancel' hp₁.2.1
    have h2 := Nat.mul_div_cancel' hp₂.2.1
    ext
    · dsimp only; rw [← h1, ← h2, hdiv]
    · rfl
  · rintro ⟨d, m⟩ hq
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hd1, hdX⟩, ⟨hm1, hmd⟩⟩ := hq
    refine ⟨⟨d * m, d⟩, ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩, ?_⟩
    · have := (Nat.le_div_iff_mul_le hd1).mp hmd; linarith [mul_comm d m]
    · simp [Nat.mul_div_cancel_left m hd1]
  · rintro ⟨n, d⟩ hp
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hp.2.1
    dsimp only
    conv_lhs => rw [← hmul]
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hp.2.1 (by omega))]
    exact hcompat d (n / d)

/-- Exact identity `∑_{n=1}^X log n = ∑_{d=1}^X Λ(d) * ⌊X / d⌋`. -/
lemma sum_log_eq_sum_vonMangoldt_mul_floor (X : ℕ) :
    ∑ n ∈ Icc 1 X, Real.log n = ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Icc 1 X, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [sum_congr rfl h1]
  have h2 := sum_mul_divisor_sum (f := fun _ x => x) (h := fun d _ => Λ d) X (fun _ _ => rfl)
  rw [h2]
  refine sum_congr rfl fun d _ => by simp [mul_comm]

/-- Chebyshev upper bound on `Icc 1 X`: `∑_{d=1}^X Λ(d) ≤ (log 4 + 4) * X`. -/
lemma sum_vonMangoldt_Icc_le (X : ℕ) :
    ∑ d ∈ Icc 1 X, Λ d ≤ (Real.log 4 + 4) * X := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
  have h0 : ∑ n ∈ Icc 0 X, Λ n = ∑ n ∈ Icc 1 X, Λ n := by
    have : Icc 0 X = insert 0 (Icc 1 X) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rwa [h0] at h1

/-- Mertens' first theorem for von Mangoldt: `|∑_{d=1}^X Λ(d)/d - log X| ≤ log 4 + 5`. -/
lemma abs_sum_vonMangoldt_div_sub_log_le (X : ℕ) (hX : 1 ≤ X) :
    |(∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - Real.log X| ≤ Real.log 4 + 5 := by
  have hXpos : (0 : ℝ) < X := by positivity
  have hlog := sum_log_Icc_bounds X hX
  have hid := sum_log_eq_sum_vonMangoldt_mul_floor X
  have hpsi := sum_vonMangoldt_Icc_le X
  have hdiff_nonneg : 0 ≤ (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_nonneg fun d hd => ?_
    have hfl : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
    have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc 0 ≤ Λ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ)) := mul_nonneg hL (sub_nonneg.mpr hfl)
      _ = (X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ) := by ring
  have hdiff_le : (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) ≤
      (Real.log 4 + 4) * X := by
    rw [mul_sum, ← sum_sub_distrib]
    calc ∑ d ∈ Icc 1 X, ((X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ))
        ≤ ∑ d ∈ Icc 1 X, Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
          have hfl : (X : ℝ) / d - 1 < ((X / d : ℕ) : ℝ) := by
            have hlt : X < (X / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := X) (b := d) (by exact_mod_cast (mem_Icc.mp hd).1)
              linarith
            have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hlt
            have hdiv : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hltR
            linarith
          have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          nlinarith [show (X : ℝ) * (Λ d / d) = Λ d * ((X : ℝ) / d) by ring]
      _ ≤ (Real.log 4 + 4) * X := hpsi
  rw [← hid] at hdiff_nonneg hdiff_le
  rw [abs_le]
  constructor
  · have : -((X : ℝ) * 1) ≤ (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) := by linarith [hlog.1]
    have hmul : -1 ≤ (∑ d ∈ Icc 1 X, Λ d / d) - Real.log X := by nlinarith
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have : (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) ≤ (Real.log 4 + 4) * X := by linarith [hlog.2]
    nlinarith

/-- Non-prime prime-power sum `∑_{n} (if n.Prime then 0 else Λ n) / n` is summable. -/
lemma summable_vonMangoldt_nonprime_div :
    Summable fun n : ℕ => (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (a := 0)
  refine h.congr fun n => ?_
  have hrc : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  rw [hrc]

/-- Uniform bound on non-prime von Mangoldt reciprocal sums. -/
lemma exists_bound_vonMangoldt_nonprime_div :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) ≤ C := by
  refine ⟨∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ),
    tsum_nonneg fun n => by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)],
    fun X => ?_⟩
  have heq : ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ Icc 1 X, (if d.Prime then (0 : ℝ) else Λ d) / (d : ℝ) := by
    rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [heq]
  exact summable_vonMangoldt_nonprime_div.sum_le_tsum (Icc 1 X) fun n _ => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- Mertens' first theorem for all primes: `|∑_{p ≤ X} (log p) / p - log X| ≤ C`. -/
lemma mertens_first_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X| ≤ C := by
  obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
  refine ⟨Real.log 4 + 5 + C₀, by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)], fun X hX => ?_⟩
  have hsplit : ∑ d ∈ Icc 1 X, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := abs_sum_vonMangoldt_div_sub_log_le X hX
  have h2 := hnp X
  have h2nn : 0 ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-! ### Part 1.3: Nontrivial Dirichlet Characters and Mertens' Theorem in APs -/

/-- Partial sums of a nontrivial Dirichlet character mod `q` are bounded by `q`. -/
lemma norm_sum_char_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have hfull : ∀ m : ℕ, ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = 0 := by
    intro m
    have hbij : ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = ∑ x : ZMod q, χ x := by
      refine Finset.sum_bij (fun j _ => ((m * q + 1 + j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [mem_range] at hj₁ hj₂
        have heq' : ((m * q + 1 + j₁ : ℕ) : ZMod q) = ((m * q + 1 + j₂ : ℕ) : ZMod q) := heq
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at heq'
        have h12 : (j₁ : ZMod q) = (j₂ : ZMod q) := add_left_cancel heq'
        have hv := congr_arg ZMod.val h12
        rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
        exact hv
      · intro x _
        let r : ℕ := (x - 1).val
        refine ⟨r, mem_range.mpr (ZMod.val_lt _), ?_⟩
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          Nat.cast_one, r, ZMod.natCast_zmod_val, add_sub_cancel]
      · intro _ _; rfl
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hper : ∀ k : ℕ, ∑ n ∈ Icc 1 (k * q), χ n = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hmul : (m + 1) * q = m * q + q := by ring
      have hsplit : Icc 1 ((m + 1) * q) = Icc 1 (m * q) ∪ Icc (m * q + 1) ((m + 1) * q) := by
        ext n; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (m * q)) (Icc (m * q + 1) ((m + 1) * q)) := by
        rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, ih, zero_add]
      have hshift : ∑ n ∈ Icc (m * q + 1) ((m + 1) * q), χ n = ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) := by
        refine Finset.sum_bij (fun n _ => n - (m * q + 1)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
        · intro j hj; simp only [mem_range] at hj
          refine ⟨m * q + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [mem_Icc] at hn
          have hsub : m * q + 1 + (n - (m * q + 1)) = n := by omega
          rw [hsub]
      rw [hshift, hfull m]
  set k := N / q
  set r := N % q
  have hN : N = k * q + r := by rw [mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr : r < q := Nat.mod_lt N hq
  have hsplit : Icc 1 N = Icc 1 (k * q) ∪ Icc (k * q + 1) N := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (k * q)) (Icc (k * q + 1) N) := by
    rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, hper k, zero_add]
  calc ‖∑ n ∈ Icc (k * q + 1) N, χ n‖
      ≤ ∑ n ∈ Icc (k * q + 1) N, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k * q + 1) N, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one n
    _ = ((Icc (k * q + 1) N).card : ℝ) := by simp
    _ ≤ q := by
      have hcard : (Icc (k * q + 1) N).card = r := by rw [Nat.card_Icc]; omega
      rw [hcard]; exact_mod_cast hr.le

/-- Quantitative convergence `∑_{n=1}^N χ(n)/n → LFunction χ 1` with error `≤ 2q/N`. -/
lemma norm_sum_char_div_sub_LFunction_one_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, χ n / (n : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤ 2 * (q : ℝ) / N := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, χ k
  have hS : ∀ n, ‖S n‖ ≤ q := fun n => norm_sum_char_Icc_le χ hχ n
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- For every real σ ≥ 1, the series ∑' n, S(n) * (n^(-σ) - (n+1)^(-σ)) converges uniformly on [1, 2]
  let term : ℝ → ℕ → ℂ := fun σ n =>
    if n = 0 then 0 else S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hdiff_bound : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 2 / ((n : ℝ) ^ 2) := by
    intro σ hσ n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hmono : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
        (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith [hσ.1]))
    refine ⟨sub_nonneg.mpr hmono, ?_⟩
    have hf : ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
        HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Set.Icc (n : ℝ) (n + 1)) := fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) (by linarith : (n : ℝ) < n + 1) hcont
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have hsub : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * ξ ^ (-σ - 1) := by
      have hmvt' : ((n + 1 : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / 1 = (-σ) * ξ ^ (-σ - 1) := by
        simpa [add_sub_cancel_left] using hmvt.symm
      push_cast; linarith
    rw [hsub]
    have hξ_pos : 0 < ξ := lt_trans hn_pos hξ.1
    have hpow_le : ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      calc ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-σ - 1) := by
            rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hξ_pos.le, Real.rpow_neg hn_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
              (Real.rpow_le_rpow hn_pos.le hξ.1.le (by linarith [hσ.1]))
        _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hσ.1])
    have hn_sq : (n : ℝ) ^ (-2 : ℝ) = 1 / ((n : ℝ) ^ 2) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, one_div]
    rw [hn_sq] at hpow_le
    calc σ * ξ ^ (-σ - 1) ≤ σ * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith [hσ.1])
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hσ.2 (by positivity)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  let bound : ℕ → ℝ := fun n => if n = 0 then 0 else (q : ℝ) * (2 / (n : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have hsq : Summable (fun n : ℕ => (2 * (q : ℝ)) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (q : ℝ))
    refine Summable.of_nonneg_of_le (fun n => by dsimp [bound]; split_ifs <;> positivity) (fun n => ?_) hsq
    dsimp [bound]
    split_ifs with h0
    · positivity
    · ring_nf; exact le_rfl
  have hterm_norm : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, ‖term σ n‖ ≤ bound n := by
    intro σ hσ n
    dsimp [term, bound]
    split_ifs with h0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hb := hdiff_bound σ hσ n hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
      exact mul_le_mul (hS n) hb.2 hb.1 hq0
  have hterm_summable : ∀ σ ∈ Set.Icc (1 : ℝ) 2, Summable (term σ) := fun σ hσ =>
    Summable.of_norm_bounded hbound_sum (hterm_norm σ hσ)
  -- Step 1: For σ ∈ (1, 2], LFunction χ σ = ∑' n, term σ n
  have hL_eq : ∀ σ ∈ Set.Ioc (1 : ℝ) 2, DirichletCharacter.LFunction χ (σ : ℂ) = ∑' n, term σ n := by
    intro σ hσ
    have hσ1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ.1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hσ1]
    have hLsumm : LSeriesSummable (fun k => χ k) (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_real (m := 1) (fun n _ => χ.norm_le_one n) hσ.1
    have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (LSeries (fun k => χ k) (σ : ℂ))) := by
      exact (hLsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (∑' n, term σ n)) := by
      have heq_sum : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n =
            ((M : ℝ) ^ (-σ) : ℝ) • S M + ∑ n ∈ range M, term σ n := by
        intro M hM
        have hrange : range (M + 1) = insert 0 (Icc 1 M) := by ext k; simp; omega
        rw [hrange, sum_insert (by simp), LSeries.term_zero, zero_add]
        have hcongr : ∑ n ∈ Icc 1 M, LSeries.term (fun k => χ k) (σ : ℂ) n =
            ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (-σ)) • χ n := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          rw [LSeries.term_of_ne_zero hn0, Complex.real_smul]
          have hcpow : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_inv, Real.rpow_neg (Nat.cast_nonneg n)]
          rw [div_eq_mul_inv, hcpow, mul_comm]
        rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-σ)) 1 M hM]
        have hIco_eq : -∑ n ∈ Ico 1 M, (((n + 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) • S n =
            ∑ n ∈ range M, term σ n := by
          rw [← sum_neg_distrib]
          have hrM : range M = insert 0 (Ico 1 M) := by ext k; simp; omega
          rw [hrM, sum_insert (by simp)]
          simp only [term, ↓reduceIte, zero_add]
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
          simp only [hn0, ↓reduceIte, Complex.real_smul]
          push_cast; ring
        rw [sub_eq_add_neg, hIco_eq]
      have htail : Tendsto (fun M : ℕ => ((M : ℝ) ^ (-σ) : ℝ) • S M) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun M : ℕ => (M : ℝ) ^ (-σ) * (q : ℝ)) (fun _ => norm_nonneg _) (fun M => ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
          exact mul_le_mul_of_nonneg_left (hS M) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        · have hrp : Tendsto (fun M : ℕ => (M : ℝ) ^ (-σ)) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith [hσ.1])).comp tendsto_natCast_atTop_atTop
          simpa using hrp.mul_const (q : ℝ)
      have hts : Tendsto (fun M : ℕ => ∑ n ∈ range M, term σ n) atTop (𝓝 (∑' n, term σ n)) :=
        (hterm_summable σ ⟨hσ.1.le, hσ.2⟩).hasSum.tendsto_sum_nat
      have hsum := htail.add hts
      rw [zero_add] at hsum
      exact hsum.congr' ((eventually_ge_atTop 1).mono fun M hM => (heq_sum M hM).symm)
    exact tendsto_nhds_unique h1 h2
  -- Step 2: Take σ → 1+ using continuity of LFunction χ and dominated convergence
  have hL_one : DirichletCharacter.LFunction χ 1 = ∑' n, term 1 n := by
    have hLHS : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hcont : Continuous (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) :=
        (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
      have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      rwa [Complex.ofReal_one] at h1
    have hRHS : Tendsto (fun σ : ℝ => ∑' n, term σ n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' n, term 1 n)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n => ?_) ?_
      · dsimp [term]
        split_ifs with h0
        · exact tendsto_const_nhds
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hc1 : Continuous (fun σ : ℝ => (n : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn_pos.ne')
          have hc2 : Continuous (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn1_pos.ne')
          have hc : Continuous (fun σ : ℝ =>
              S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
            continuous_const.mul (Complex.continuous_ofReal.comp (hc1.sub hc2))
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have hmem : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioc_mem_nhdsGT one_lt_two
        exact Filter.mem_of_superset hmem fun σ hσ n => hterm_norm σ ⟨hσ.1.le, hσ.2⟩ n
    have hev : (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun σ : ℝ => ∑' n, term σ n) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT one_lt_two) hL_eq
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  -- Step 3: Compare partial sum ∑_{n=1}^N χ(n)/n with ∑' n, term 1 n
  have hpartial : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n := by
    have hcongr : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) = ∑ n ∈ Icc 1 N, ((n : ℝ) ^ (-1 : ℝ)) • χ n := by
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.real_smul, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-1 : ℝ)) 1 N hN]
    have hIco_eq : -∑ n ∈ Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) - (n : ℝ) ^ (-1 : ℝ)) • S n =
        ∑ n ∈ range N, term 1 n := by
      rw [← sum_neg_distrib]
      have hrN : range N = insert 0 (Ico 1 N) := by ext k; simp; omega
      rw [hrN, sum_insert (by simp)]
      simp only [term, ↓reduceIte, zero_add]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
      simp only [hn0, ↓reduceIte, Complex.real_smul]
      push_cast; ring
    rw [sub_eq_add_neg, hIco_eq]
  have hsplit_tsum : ∑' n, term 1 n = (∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N) :=
    ((hterm_summable 1 ⟨le_rfl, by norm_num⟩).sum_add_tsum_nat_add N).symm
  rw [hpartial, hL_one, hsplit_tsum]
  have hsub_eq : (((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n) -
      ((∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N)) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N) := by abel
  rw [hsub_eq]
  have htele : HasSum (fun k : ℕ => (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)))
      ((q : ℝ) / (N : ℝ)) := by
    have hbase : HasSum (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ))
        (1 / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_eq : ∀ M : ℕ,
            ∑ k ∈ range M, (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
              1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ih]
            push_cast; ring
        simp_rw [hsum_eq]
        have h0 : Tendsto (fun M : ℕ => 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
          have : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
          exact tendsto_const_nhds.div_atTop this
        simpa using tendsto_const_nhds.sub h0
      · intro k
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        have h2 : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + N)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have hqbase := hbase.mul_left (q : ℝ)
    rwa [mul_one_div] at hqbase
  have htail_le : ‖∑' k, term 1 (k + N)‖ ≤ (q : ℝ) / (N : ℝ) := by
    have hs1 : Summable (fun k => term 1 (k + N)) :=
      (hterm_summable 1 ⟨le_rfl, by norm_num⟩).comp_injective (add_left_injective N)
    have hterm_le : ∀ k : ℕ, ‖term 1 (k + N)‖ ≤
        (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) := by
      intro k
      have hk0 : k + N ≠ 0 := by omega
      dsimp [term]
      simp only [hk0, ↓reduceIte, Real.rpow_neg_one, ← one_div]
      have hnn : 0 ≤ 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by exact_mod_cast Nat.le_succ (k + N)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hS (k + N)) hnn
    calc ‖∑' k, term 1 (k + N)‖
        ≤ ∑' k, ‖term 1 (k + N)‖ := norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' k, (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
          Summable.tsum_le_tsum hterm_le hs1.norm htele.summable
      _ = (q : ℝ) / (N : ℝ) := htele.tsum_eq
  have hhead_le : ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ ≤ (q : ℝ) / (N : ℝ) := by
    rw [norm_smul, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hS N) (Nat.cast_nonneg N)
  calc ‖((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N)‖
      ≤ ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ + ‖∑' k, term 1 (k + N)‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) := add_le_add hhead_le htail_le
    _ = 2 * (q : ℝ) / (N : ℝ) := by ring

/-- `log n / n` is nonincreasing for `n ≥ 3`. -/
lemma log_div_anti (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    calc Real.log (((n + 1 : ℕ) : ℝ) / n)
        ≤ ((n + 1 : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hn_pos.le
      _ = 1 := by field_simp
  push_cast at hmul ⊢
  nlinarith

/-- Uniform bound `‖∑_{n=1}^X χ(n) (log n / n)‖ ≤ log 2 / 2 + 2q (log 3 / 3)` for nontrivial `χ`. -/
lemma norm_sum_char_log_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
      Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 / 3 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  by_cases hX3 : X < 3
  · interval_cases X
    · simp; positivity
    · simp; positivity
    · have hIcc : Icc 1 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * q) hlog3]
  · push Not at hX3
    have hsplit : Icc 1 X = Icc 1 2 ∪ Icc 3 X := by ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 2) (Icc 3 X) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h12 : ‖∑ n ∈ Icc (1 : ℕ) 2, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤ Real.log 2 / 2 := by
      have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith
    have h3X : ‖∑ n ∈ Icc (3 : ℕ) X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
        2 * (q : ℝ) * (Real.log 3 / 3) := by
      let w : ℕ → ℝ := fun n => Real.log n / (n : ℝ)
      have hcongr : ∑ n ∈ Icc (3 : ℕ) X, χ n * ((w n : ℝ) : ℂ) = ∑ n ∈ Icc 3 X, w n • χ n :=
        sum_congr rfl fun n _ => by rw [Complex.real_smul, mul_comm]
      rw [hcongr, sum_smul_eq_sub_sum_diff (fun k : ℕ => χ k) w 3 X hX3]
      have hS3 : ∀ m : ℕ, 3 ≤ m → ‖∑ k ∈ Icc (3 : ℕ) m, χ k‖ ≤ 2 * (q : ℝ) := by
        intro m hm
        have hsp : Icc (1 : ℕ) m = Icc 1 2 ∪ Icc 3 m := by ext k; simp only [mem_Icc, mem_union]; omega
        have hd : Disjoint (Icc (1 : ℕ) 2) (Icc 3 m) := by
          rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
        have heq : ∑ k ∈ Icc (3 : ℕ) m, χ k =
            (∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k) := by
          rw [hsp, sum_union hd, add_sub_cancel_left]
        rw [heq]
        calc ‖(∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k)‖
            ≤ ‖∑ k ∈ Icc (1 : ℕ) m, χ k‖ + ‖∑ k ∈ Icc (1 : ℕ) 2, χ k‖ := norm_sub_le _ _
          _ ≤ q + q := add_le_add (norm_sum_char_Icc_le χ hχ m) (norm_sum_char_Icc_le χ hχ 2)
          _ = 2 * (q : ℝ) := by ring
      have hwX : 0 ≤ w X := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) (by positivity)
      have htele_all : ∀ M : ℕ, 3 ≤ M → ∑ n ∈ Ico 3 M, (w n - w (n + 1)) = w 3 - w M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Ico 3 (m + 1) = insert m (Ico 3 m) := by ext k; simp; omega
          rw [hIco, sum_insert (by simp), ih]; ring
      have htele : ∑ n ∈ Ico 3 X, (w n - w (n + 1)) = w 3 - w X := htele_all X hX3
      calc ‖w X • (∑ k ∈ Icc 3 X, χ k) - ∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
          ≤ ‖w X • (∑ k ∈ Icc 3 X, χ k)‖ + ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ :=
            norm_sub_le _ _
        _ ≤ w X * (2 * q) + ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
            refine add_le_add ?_ ?_
            · rw [norm_smul, Real.norm_of_nonneg hwX]
              exact mul_le_mul_of_nonneg_left (hS3 X hX3) hwX
            · calc ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
                  ≤ ∑ n ∈ Ico 3 X, ‖(w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ := norm_sum_le _ _
                _ ≤ ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
                    refine sum_le_sum fun n hn => ?_
                    have hn3 : 3 ≤ n := (mem_Ico.mp hn).1
                    have hanti : w (n + 1) ≤ w n := log_div_anti n hn3
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
                    exact mul_le_mul_of_nonneg_left (hS3 n hn3) (sub_nonneg.mpr hanti)
        _ = 2 * (q : ℝ) * (w X + ∑ n ∈ Ico 3 X, (w n - w (n + 1))) := by
            rw [← sum_mul]; ring
        _ = 2 * (q : ℝ) * w 3 := by rw [htele]; ring
        _ = 2 * (q : ℝ) * (Real.log 3 / 3) := by simp [w]
    exact le_trans (norm_add_le _ _) (add_le_add h12 h3X)

/-- For any nontrivial Dirichlet character `χ` mod `q`, `∑_{d=1}^X χ(d) Λ(d) / d` is uniformly bounded. -/
lemma norm_sum_char_vonMangoldt_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ‖∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
  have hLne : DirichletCharacter.LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hLpos : 0 < ‖DirichletCharacter.LFunction χ 1‖ := norm_pos_iff.mpr hLne
  let Cnum : ℝ := Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) + 4 * (q : ℝ) * (Real.log 4 + 4)
  have hCnum : 0 ≤ Cnum := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Cnum / ‖DirichletCharacter.LFunction χ 1‖, div_nonneg hCnum hLpos.le, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by positivity
  -- Divisor swap: ∑_{n=1}^X χ(n) (log n / n) = ∑_{d=1}^X (χ(d) Λ(d) / d) * ∑_{m=1}^{X/d} χ(m) / m
  have hswap : ∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) := by
    have h1 : ∀ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
        ∑ d ∈ n.divisors, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ (n / d) / ((n / d : ℕ) : ℂ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
      push_cast
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hχmul : χ n = χ d * χ (n / d) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      have hcast : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by exact_mod_cast hmul.symm
      rw [hχmul, hcast]
      ring
    rw [sum_congr rfl h1]
    have h2 := sum_mul_divisor_sum (f := fun _ x => x)
      (h := fun d m => (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ m / (m : ℂ))) X (fun _ _ => rfl)
    rw [h2]
    exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
  -- Subtract L(1, χ) * ∑_{d=1}^X χ(d) Λ(d) / d
  let T : ℂ := ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)
  have hdiff : (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1 =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
        ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1) := by
    rw [hswap, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hdiff_bound : ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1‖ ≤ 4 * (q : ℝ) * (Real.log 4 + 4) := by
    rw [hdiff]
    calc ‖∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖
        ≤ ∑ d ∈ Icc 1 X, ‖(χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Icc 1 X, (4 * (q : ℝ) / (X : ℝ)) * Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hdX : d ≤ X := (mem_Icc.mp hd).2
          have hdpos : (0 : ℝ) < d := by positivity
          have hm1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hmpos : (0 : ℝ) < (X / d : ℕ) := by positivity
          have hLnn : 0 ≤ Λ d / (d : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdpos.le
          have h2dm : (X : ℝ) ≤ 2 * (d : ℝ) * ((X / d : ℕ) : ℝ) := by
            have hnat : X ≤ 2 * d * (X / d) := by
              have hlt : X < d * (X / d) + d := by
                have := Nat.div_add_mod X d
                have hmod : X % d < d := Nat.mod_lt X hd1
                omega
              nlinarith
            exact_mod_cast hnat
          have hinv_m : 1 / ((X / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (X : ℝ) := by
            rw [div_le_div_iff₀ hmpos hXpos]; linarith
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLnn]
          have h1 : ‖χ d‖ * (Λ d / (d : ℝ)) ≤ Λ d / (d : ℝ) := by
            have := mul_le_mul_of_nonneg_right (χ.norm_le_one d) hLnn
            simpa using this
          have h2 : ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤
              2 * (q : ℝ) / ((X / d : ℕ) : ℝ) :=
            norm_sum_char_div_sub_LFunction_one_le χ hχ (X / d) hm1
          calc (‖χ d‖ * (Λ d / (d : ℝ))) *
                ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖
              ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ) / ((X / d : ℕ) : ℝ)) :=
                mul_le_mul h1 h2 (norm_nonneg _) hLnn
            _ = (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (1 / ((X / d : ℕ) : ℝ)) := by ring
            _ ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (2 * (d : ℝ) / (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv_m (by positivity)
            _ = (4 * (q : ℝ) / (X : ℝ)) * Λ d := by field_simp; ring
      _ = (4 * (q : ℝ) / (X : ℝ)) * ∑ d ∈ Icc 1 X, Λ d := by rw [← mul_sum]
      _ ≤ (4 * (q : ℝ) / (X : ℝ)) * ((Real.log 4 + 4) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_Icc_le X) (by positivity)
      _ = 4 * (q : ℝ) * (Real.log 4 + 4) := by field_simp
  have hT_mul : ‖T‖ * ‖DirichletCharacter.LFunction χ 1‖ ≤ Cnum := by
    have htri : ‖T * DirichletCharacter.LFunction χ 1‖ ≤
        ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          T * DirichletCharacter.LFunction χ 1‖ := by
      have : T * DirichletCharacter.LFunction χ 1 =
          (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          ((∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
            T * DirichletCharacter.LFunction χ 1) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_mul] at htri
    dsimp [Cnum]
    linarith [norm_sum_char_log_div_le χ hχ X, hdiff_bound]
  exact (le_div_iff₀ hLpos).mpr hT_mul


end A030204H2Helpers

namespace OMA.P_oeis_a030204_R1_H2

open A030204H2Helpers Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Real

private lemma abs_sum_char_prime_log_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hreal : ∀ n : ℕ, (χ n).im = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ,
      |∑ p ∈ (Icc 1 X).filter Nat.Prime, (χ p).re * (Real.log p / (p : ℝ))| ≤ B := by
  obtain ⟨C₁, hC₁, hΛ⟩ := norm_sum_char_vonMangoldt_div_le χ hχ
  obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
  refine ⟨C₁ + C₀, add_nonneg hC₁ hC₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0; simp [add_nonneg hC₁ hC₀]
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  have hcast : (((∑ p ∈ (Icc 1 X).filter Nat.Prime, (χ p).re * (Real.log p / (p : ℝ))) : ℝ) : ℂ) =
      ∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl (hreal p).symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  have hsplit : ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) =
      (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) +
      (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
      (fun d => χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
      (∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) -
      (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
    rw [hsplit, add_sub_cancel_right]
  rw [heq]
  have hnp_norm : ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime),
      χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C₀ := by
    calc ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖
        ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), ‖χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := by
          refine sum_le_sum fun d _ => ?_
          have hnn : 0 ≤ Λ d / (d : ℝ) :=
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one d) hnn
      _ ≤ C₀ := hnp X
  exact le_trans (norm_sub_le _ _) (add_le_add (hΛ X hX) hnp_norm)

private lemma sbp_Ioc (u w : ℕ → ℝ) (M N : ℕ) (hMN : M + 1 ≤ N) :
    let U := fun n => ∑ k ∈ Icc 1 n, u k
    (∑ n ∈ Ioc M N, u n * w n) =
      U N * w N - U M * w (M + 1) + ∑ n ∈ Ico (M + 1) N, U n * (w n - w (n + 1)) := by
  intro U
  have hu (k : ℕ) (hk : 1 ≤ k) : u k = U k - U (k - 1) := by
    dsimp [U]
    have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot]; ring
  induction N, hMN using Nat.le_induction with
  | base =>
    have hIoc : Ioc M (M + 1) = {M + 1} := by
      ext j; simp only [mem_Ioc, mem_singleton]; omega
    rw [hIoc, sum_singleton, Ico_self, sum_empty, add_zero, hu (M + 1) (by omega), Nat.add_sub_cancel]
    ring
  | succ m hm ih =>
    have hIoc : Ioc M (m + 1) = insert (m + 1) (Ioc M m) := by
      ext j; simp only [mem_Ioc, mem_insert]; omega
    have hIco : Ico (M + 1) (m + 1) = insert m (Ico (M + 1) m) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hIoc, sum_insert (by simp), ih, hIco, sum_insert (by simp), hu (m + 1) (by omega),
      Nat.add_sub_cancel]
    ring

private lemma telescope_Ico (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ d ∈ Ico a b, (f d - f (d + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Ico a (m + 1) = insert m (Ico a m) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, sum_insert (by simp), ih]; ring

private lemma tendsto_primesBelow_tsum {f : ℕ → ℝ} (hf : Summable (fun p : Nat.Primes => f p.val)) :
    Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, f p) atTop (𝓝 (∑' p : Nat.Primes, f p.val)) := by
  let mkP : ∀ n : ℕ, {p // p ∈ n.primesBelow} → Nat.Primes :=
    fun _ p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩
  let S : ℕ → Finset Nat.Primes := fun n => n.primesBelow.attach.image (mkP n)
  have hS_top : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro T
    refine ⟨(T.image Subtype.val).sup id + 1, fun n hn => ?_⟩
    intro p hp
    have hle : p.1 ≤ (T.image Subtype.val).sup id :=
      Finset.le_sup (f := id) (mem_image_of_mem Subtype.val hp)
    have hmem : p.1 ∈ n.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, p.2⟩
    exact Finset.mem_image.mpr ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hsum_eq (n : ℕ) : (∑ p ∈ S n, f p.val) = ∑ p ∈ n.primesBelow, f p := by
    refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
      exact q.2
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, Nat.prime_of_mem_primesBelow hp⟩,
        Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    · intro _ _; rfl
  exact (hf.hasSum.comp hS_top).congr hsum_eq

private lemma neg_log_one_sub_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have h1mx : 1 / 2 ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  have h1mx_pos : 0 < 1 - x := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h1mx_pos]
  · have hinv : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv (1 - x)).symm
    have hle : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
    have hsub : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
      field_simp [h1mx_pos.ne']; ring
    have hdiv : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h1mx_pos]; nlinarith [sq_nonneg x]
    linarith

set_option maxHeartbeats 800000 in
private lemma eulerProduct_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ n).im = 0) :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 - (χ p).re * (p : ℝ)⁻¹)⁻¹)
      atTop (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
  let c : ℕ → ℝ := fun n => (χ n).re
  have hc_le (n : ℕ) : |c n| ≤ 1 := by
    dsimp [c]
    exact (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)
  have hc_cast (n : ℕ) : (c n : ℂ) = χ n := Complex.ext rfl (hreal n).symm
  obtain ⟨B, hB, hU_bound⟩ := abs_sum_char_prime_log_div_le χ hχ hreal
  let u : ℕ → ℝ := fun n => if n.Prime then c n * (Real.log n / (n : ℝ)) else 0
  let U : ℕ → ℝ := fun n => ∑ k ∈ Icc 1 n, u k
  have hU_le (n : ℕ) : |U n| ≤ B := by
    have heq : U n = ∑ p ∈ (Icc 1 n).filter Nat.Prime, c p * (Real.log p / (p : ℝ)) := by
      dsimp [U, u]; rw [← Finset.sum_filter]
    rw [heq]; exact hU_bound n
  let w : ℝ → ℕ → ℝ := fun σ n => (n : ℝ) ^ (1 - σ) / Real.log n
  have hw_pos {σ : ℝ} {n : ℕ} (hn : 2 ≤ n) : 0 < w σ n := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hn1)
  have hw_le {σ : ℝ} (hσ : 1 ≤ σ) {n : ℕ} (hn : 2 ≤ n) : w σ n ≤ 1 / Real.log n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    refine div_le_div_of_nonneg_right ?_ hlog.le
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hw_anti {σ : ℝ} (hσ : 1 ≤ σ) {n : ℕ} (hn : 2 ≤ n) : w σ (n + 1) ≤ w σ n := by
    have hn0 : (0 : ℝ) < n := by positivity
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn1 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n)
    have hrpow : ((n + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (n : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast Nat.le_succ n) (by linarith)
    exact div_le_div₀ (Real.rpow_nonneg hn0.le _) hrpow hlogn hlogn1
  have hterm_eq (σ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
      u n * w σ n = if n.Prime then c n * (n : ℝ) ^ (-σ) else 0 := by
    dsimp [u, w]
    split_ifs with hp
    · have hn0 : (0 : ℝ) < n := by positivity
      have hlog0 : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hrp : (n : ℝ) ^ (1 - σ) / (n : ℝ) = (n : ℝ) ^ (-σ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; ring
      calc c n * (Real.log n / (n : ℝ)) * ((n : ℝ) ^ (1 - σ) / Real.log n)
          = c n * ((n : ℝ) ^ (1 - σ) / (n : ℝ)) := by field_simp [hlog0, hn0.ne']
        _ = c n * (n : ℝ) ^ (-σ) := by rw [hrp]
    · simp
  let Psum : ℝ → ℕ → ℝ := fun σ N => ∑ p ∈ (Icc 1 N).filter Nat.Prime, c p * (p : ℝ) ^ (-σ)
  have hPsum_diff {σ : ℝ} (hσ : 1 ≤ σ) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
      |Psum σ N - Psum σ M| ≤ 2 * B / Real.log M := by
    have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    by_cases heq : M = N
    · subst heq; rw [sub_self, abs_zero]; positivity
    have hlt : M + 1 ≤ N := by omega
    have hsplit : Psum σ N - Psum σ M = ∑ n ∈ Ioc M N, u n * w σ n := by
      have hIcc : Icc 1 N = Icc 1 M ∪ Ioc M N := by
        ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
      have hdisj : Disjoint (Icc 1 M) (Ioc M N) := by
        rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
      dsimp [Psum]
      rw [Finset.sum_filter, Finset.sum_filter, hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
      refine sum_congr rfl fun n hn => (hterm_eq σ n (by have := (mem_Ioc.mp hn).1; omega)).symm
    rw [hsplit, sbp_Ioc u (w σ) M N hlt]
    have hsum_le : |∑ n ∈ Ico (M + 1) N, U n * (w σ n - w σ (n + 1))| ≤
        B * (w σ (M + 1) - w σ N) := by
      calc |∑ n ∈ Ico (M + 1) N, U n * (w σ n - w σ (n + 1))|
          ≤ ∑ n ∈ Ico (M + 1) N, |U n * (w σ n - w σ (n + 1))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico (M + 1) N, B * (w σ n - w σ (n + 1)) := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := by have := (mem_Ico.mp hn).1; omega
            have hdiff_nn : 0 ≤ w σ n - w σ (n + 1) := sub_nonneg.mpr (hw_anti hσ hn2)
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_right (hU_le n) hdiff_nn
        _ = B * ∑ n ∈ Ico (M + 1) N, (w σ n - w σ (n + 1)) := (mul_sum _ _ _).symm
        _ = B * (w σ (M + 1) - w σ N) := by rw [telescope_Ico (w σ) (M + 1) N hlt]
    have h1 : |U N * w σ N| ≤ B * w σ N := by
      rw [abs_mul, abs_of_pos (hw_pos (by omega))]
      exact mul_le_mul_of_nonneg_right (hU_le N) (hw_pos (by omega)).le
    have h2 : |U M * w σ (M + 1)| ≤ B * w σ (M + 1) := by
      rw [abs_mul, abs_of_pos (hw_pos (by omega))]
      exact mul_le_mul_of_nonneg_right (hU_le M) (hw_pos (by omega)).le
    have htri : |U N * w σ N - U M * w σ (M + 1) + ∑ n ∈ Ico (M + 1) N, U n * (w σ n - w σ (n + 1))| ≤
        2 * B * w σ (M + 1) := by
      have ht1 := abs_add_le (U N * w σ N - U M * w σ (M + 1))
        (∑ n ∈ Ico (M + 1) N, U n * (w σ n - w σ (n + 1)))
      have ht2 := abs_sub (U N * w σ N) (U M * w σ (M + 1))
      linarith
    have hwM1 : w σ (M + 1) ≤ 1 / Real.log M :=
      (hw_anti hσ hM).trans (hw_le hσ hM)
    calc |U N * w σ N - U M * w σ (M + 1) + ∑ n ∈ Ico (M + 1) N, U n * (w σ n - w σ (n + 1))|
        ≤ 2 * B * w σ (M + 1) := htri
      _ ≤ 2 * B * (1 / Real.log M) := mul_le_mul_of_nonneg_left hwM1 (by positivity)
      _ = 2 * B / Real.log M := by ring
  -- Convergence of Psum 1 N as N → ∞
  have hP1_cauchy : CauchySeq (Psum 1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun M : ℕ => 2 * B / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨M, hM2, hMε⟩ := ((eventually_ge_atTop 2).and
      (Metric.tendsto_nhds.mp hlim (ε / 2) (by linarith))).exists
    refine ⟨M, fun n hn m hm => ?_⟩
    rw [Real.dist_eq, sub_zero] at hMε
    have hBε : 2 * B / Real.log (M : ℝ) < ε / 2 := (abs_lt.mp hMε).2
    have h1 := hPsum_diff le_rfl hM2 hn
    have h2 := hPsum_diff le_rfl hM2 hm
    rw [Real.dist_eq]
    have htri : |Psum 1 n - Psum 1 m| ≤ |Psum 1 n - Psum 1 M| + |Psum 1 m - Psum 1 M| := by
      have : Psum 1 n - Psum 1 m = (Psum 1 n - Psum 1 M) - (Psum 1 m - Psum 1 M) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  obtain ⟨L_P, hL_P⟩ := cauchySeq_tendsto_of_complete hP1_cauchy
  have hP1_tail {M : ℕ} (hM : 2 ≤ M) : |L_P - Psum 1 M| ≤ 2 * B / Real.log M := by
    have hlim : Tendsto (fun N => |Psum 1 N - Psum 1 M|) atTop (𝓝 |L_P - Psum 1 M|) :=
      (hL_P.sub tendsto_const_nhds).abs
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨M, fun N hMN => hPsum_diff le_rfl hM hMN⟩)
  -- For σ > 1, Psum σ N → P_val σ := ∑' p : Nat.Primes, c p * p^(-σ)
  let P_val : ℝ → ℝ := fun σ => ∑' p : Nat.Primes, c p.1 * (p.1 : ℝ) ^ (-σ)
  have hP_summable {σ : ℝ} (hσ : 1 < σ) : Summable (fun p : Nat.Primes => c p.1 * (p.1 : ℝ) ^ (-σ)) := by
    have hdom : Summable (fun p : Nat.Primes => (p.1 : ℝ) ^ (-σ)) :=
      Nat.Primes.summable_rpow.mpr (by linarith)
    refine hdom.of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _)]
    simpa using mul_le_mul_of_nonneg_right (hc_le p.1) (Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _).le
  have hP_tail {σ : ℝ} (hσ : 1 < σ) {M : ℕ} (hM : 2 ≤ M) :
      |P_val σ - Psum σ M| ≤ 2 * B / Real.log M := by
    have htend : Tendsto (Psum σ) atTop (𝓝 (P_val σ)) := by
      have h1 := tendsto_primesBelow_tsum (f := fun p : ℕ => c p * (p : ℝ) ^ (-σ)) (hP_summable hσ)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun N => ?_
      dsimp [Psum]
      have hset : (N + 1).primesBelow = (Icc 1 N).filter Nat.Prime := by
        ext p; simp only [Nat.mem_primesBelow, mem_filter, mem_Icc]
        exact ⟨fun ⟨hlt, hp⟩ => ⟨⟨hp.one_lt.le, by omega⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨by omega, hp⟩⟩
      rw [hset]
    have hlim : Tendsto (fun N => |Psum σ N - Psum σ M|) atTop (𝓝 |P_val σ - Psum σ M|) :=
      (htend.sub tendsto_const_nhds).abs
    exact le_of_tendsto hlim (eventually_atTop.mpr ⟨M, fun N hMN => hPsum_diff hσ.le hM hMN⟩)
  have hP_cont : Tendsto P_val (𝓝[>] (1 : ℝ)) (𝓝 L_P) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim : Tendsto (fun M : ℕ => 2 * B / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨M, hM2, hMε⟩ := ((eventually_ge_atTop 2).and
      (Metric.tendsto_nhds.mp hlim (ε / 3) (by linarith))).exists
    rw [Real.dist_eq, sub_zero] at hMε
    have hBε : 2 * B / Real.log (M : ℝ) < ε / 3 := (abs_lt.mp hMε).2
    have hfin_cont : Continuous (fun σ : ℝ => Psum σ M) := by
      dsimp [Psum]
      refine continuous_finsetSum _ fun p hp => ?_
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
      exact continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl hp0))
    have hfin_ev : ∀ᶠ σ in 𝓝[>] (1 : ℝ), dist (Psum σ M) (Psum 1 M) < ε / 3 :=
      Metric.tendsto_nhds.mp
        ((hfin_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (ε / 3) (by linarith)
    filter_upwards [hfin_ev, self_mem_nhdsWithin] with σ hσ_fin hσ1
    have hσ1' : 1 < σ := hσ1
    have h1 := hP_tail hσ1' hM2
    have h2 := hP1_tail hM2
    rw [Real.dist_eq] at hσ_fin ⊢
    have htri : |P_val σ - L_P| ≤ |P_val σ - Psum σ M| + |Psum σ M - Psum 1 M| + |L_P - Psum 1 M| := by
      have heq : P_val σ - L_P = (P_val σ - Psum σ M) + (Psum σ M - Psum 1 M) - (L_P - Psum 1 M) := by ring
      rw [heq]
      linarith [abs_sub (P_val σ - Psum σ M + (Psum σ M - Psum 1 M)) (L_P - Psum 1 M),
        abs_add_le (P_val σ - Psum σ M) (Psum σ M - Psum 1 M)]
    linarith
  -- Remainder R σ p := -log(1 - c p * p^(-σ)) - c p * p^(-σ)
  let R : ℝ → Nat.Primes → ℝ := fun σ p =>
    -Real.log (1 - c p.1 * (p.1 : ℝ) ^ (-σ)) - c p.1 * (p.1 : ℝ) ^ (-σ)
  have hR_bound {σ : ℝ} (hσ : 1 ≤ σ) (p : Nat.Primes) :
      0 ≤ R σ p ∧ R σ p ≤ 2 / (p.1 : ℝ) ^ 2 := by
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < p.1 := by linarith
    have hrpow : (p.1 : ℝ) ^ (-σ) ≤ (p.1 : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hx : |c p.1 * (p.1 : ℝ) ^ (-σ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
      calc |c p.1| * (p.1 : ℝ) ^ (-σ) ≤ 1 * (p.1 : ℝ)⁻¹ :=
            mul_le_mul (hc_le p.1) hrpow (Real.rpow_pos_of_pos hp0 _).le zero_le_one
        _ = (p.1 : ℝ)⁻¹ := one_mul _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    have hb := neg_log_one_sub_bounds hx
    refine ⟨hb.1, hb.2.trans ?_⟩
    have hsq : (c p.1 * (p.1 : ℝ) ^ (-σ)) ^ 2 ≤ ((p.1 : ℝ)⁻¹) ^ 2 := by
      have habs : |c p.1 * (p.1 : ℝ) ^ (-σ)| ≤ (p.1 : ℝ)⁻¹ := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
        simpa using mul_le_mul (hc_le p.1) hrpow (Real.rpow_pos_of_pos hp0 _).le zero_le_one
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc 2 * (c p.1 * (p.1 : ℝ) ^ (-σ)) ^ 2 ≤ 2 * ((p.1 : ℝ)⁻¹) ^ 2 := by linarith
      _ = 2 / (p.1 : ℝ) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hdom_summable : Summable (fun p : Nat.Primes => (2 : ℝ) / (p.1 : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun p : Nat.Primes => (1 : ℝ) / (p.1 : ℝ) ^ 2) :=
      h1.comp_injective Subtype.val_injective
    exact (h2.mul_left 2).congr fun p => by ring
  have hR_summable {σ : ℝ} (hσ : 1 ≤ σ) : Summable (R σ) :=
    hdom_summable.of_nonneg_of_le (fun p => (hR_bound hσ p).1) (fun p => (hR_bound hσ p).2)
  have hR_cont : Tendsto (fun σ : ℝ => ∑' p : Nat.Primes, R σ p) (𝓝[>] (1 : ℝ))
      (𝓝 (∑' p : Nat.Primes, R 1 p)) := by
    refine tendsto_tsum_of_dominated_convergence hdom_summable ?_ ?_
    · intro p
      have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast p.2.pos
      have h1mx : 1 - c p.1 * (p.1 : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
        have hle : |c p.1 * (p.1 : ℝ) ^ (-(1 : ℝ))| ≤ 1 / 2 := by
          rw [abs_mul, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hp0)]
          calc |c p.1| * (p.1 : ℝ)⁻¹ ≤ 1 * (p.1 : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (hc_le p.1) (inv_pos.mpr hp0).le
            _ = (p.1 : ℝ)⁻¹ := one_mul _
            _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
        linarith [(abs_le.mp hle).2]
      have hterm : ContinuousAt (fun σ : ℝ => c p.1 * (p.1 : ℝ) ^ (-σ)) 1 :=
        continuousAt_const.mul (continuousAt_const.rpow continuous_neg.continuousAt (Or.inl hp0.ne'))
      have hlog : ContinuousAt (fun σ : ℝ => Real.log (1 - c p.1 * (p.1 : ℝ) ^ (-σ))) 1 :=
        (continuousAt_const.sub hterm).log h1mx
      exact (hlog.neg.sub hterm).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ p
      have hσ1 : 1 ≤ σ := le_of_lt hσ
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bound hσ1 p).1]
      exact (hR_bound hσ1 p).2
  -- Identify exp(L_P + ∑' R 1) = (LFunction χ 1).re via σ → 1⁺
  have hexp_eq : Real.exp (L_P + ∑' p : Nat.Primes, R 1 p) = (DirichletCharacter.LFunction χ 1).re := by
    have hLHS : Tendsto (fun σ : ℝ => Real.exp (P_val σ + ∑' p : Nat.Primes, R σ p))
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.exp (L_P + ∑' p : Nat.Primes, R 1 p))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hP_cont.add hR_cont)
    have hRHS : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
      have hc : Continuous (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) :=
        Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          Complex.continuous_ofReal)
      have h1 : (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re = (DirichletCharacter.LFunction χ 1).re := by
        rw [Complex.ofReal_one]
      rw [← h1]
      exact (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun σ : ℝ => Real.exp (P_val σ + ∑' p : Nat.Primes, R σ p)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).re) := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : 1 < σ := hσ
      have hσC : 1 < (σ : ℂ).re := by simpa using hσ1
      have heul := DirichletCharacter.LSeries_eulerProduct_exp_log χ hσC
      rw [← DirichletCharacter.LFunction_eq_LSeries χ hσC] at heul
      have hsum_real : P_val σ + ∑' p : Nat.Primes, R σ p =
          ∑' p : Nat.Primes, -Real.log (1 - c p.1 * (p.1 : ℝ) ^ (-σ)) := by
        dsimp [P_val, R]
        rw [← (hP_summable hσ1).tsum_add (hR_summable hσ1.le)]
        refine tsum_congr fun p => by ring
      have hsum_cast : (((∑' p : Nat.Primes, -Real.log (1 - c p.1 * (p.1 : ℝ) ^ (-σ))) : ℝ) : ℂ) =
          ∑' p : Nat.Primes, -Complex.log (1 - χ p.1 * (p.1 : ℂ) ^ (-(σ : ℂ))) := by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun p => ?_
        have hp0 : (0 : ℝ) < p.1 := by exact_mod_cast p.2.pos
        have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
        have hpos : 0 < 1 - c p.1 * (p.1 : ℝ) ^ (-σ) := by
          have hrpow : (p.1 : ℝ) ^ (-σ) ≤ (p.1 : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hle : c p.1 * (p.1 : ℝ) ^ (-σ) ≤ 1 / 2 := by
            calc c p.1 * (p.1 : ℝ) ^ (-σ) ≤ |c p.1| * (p.1 : ℝ) ^ (-σ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos hp0 _).le
              _ ≤ 1 * (p.1 : ℝ)⁻¹ := mul_le_mul (hc_le p.1) hrpow (Real.rpow_pos_of_pos hp0 _).le zero_le_one
              _ = (p.1 : ℝ)⁻¹ := one_mul _
              _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
          linarith
        rw [Complex.ofReal_neg, Complex.ofReal_log hpos.le]
        congr 2
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, hc_cast p.1,
          Complex.ofReal_cpow hp0.le, Complex.ofReal_natCast, Complex.ofReal_neg]
      rw [hsum_real]
      have hcexp : ((Real.exp (∑' p : Nat.Primes, -Real.log (1 - c p.1 * (p.1 : ℝ) ^ (-σ))) : ℝ) : ℂ) =
          DirichletCharacter.LFunction χ (σ : ℂ) := by
        rw [Complex.ofReal_exp, hsum_cast, heul]
      have hre := congr_arg Complex.re hcexp
      rw [Complex.ofReal_re] at hre
      exact hre
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  -- Finally, log of finite Euler product tends to L_P + ∑' R 1
  have hP_below : Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, c p * (p : ℝ)⁻¹) atTop (𝓝 L_P) := by
    have hshift : Tendsto (fun n : ℕ => Psum 1 (n - 1)) atTop (𝓝 L_P) :=
      hL_P.comp (tendsto_sub_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [Psum]
    have hset : n.primesBelow = (Icc 1 (n - 1)).filter Nat.Prime := by
      ext p; simp only [Nat.mem_primesBelow, mem_filter, mem_Icc]
      exact ⟨fun ⟨hlt, hp⟩ => ⟨⟨hp.one_lt.le, by omega⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ => ⟨by omega, hp⟩⟩
    rw [hset]
    refine sum_congr rfl fun p _ => by rw [Real.rpow_neg_one]
  have hR_below : Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow,
      (-Real.log (1 - c p * (p : ℝ)⁻¹) - c p * (p : ℝ)⁻¹)) atTop (𝓝 (∑' p : Nat.Primes, R 1 p)) := by
    have h1 := tendsto_primesBelow_tsum (f := fun p => -Real.log (1 - c p * (p : ℝ)⁻¹) - c p * (p : ℝ)⁻¹)
      (by simpa [R, Real.rpow_neg_one] using hR_summable le_rfl)
    simpa [R, Real.rpow_neg_one] using h1
  have hlog_prod : Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, -Real.log (1 - c p * (p : ℝ)⁻¹))
      atTop (𝓝 (L_P + ∑' p : Nat.Primes, R 1 p)) := by
    refine (hP_below.add hR_below).congr fun n => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => by ring
  rw [← hexp_eq]
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_prod).congr fun n => ?_
  rw [Function.comp_apply, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hpos : 0 < 1 - c p * (p : ℝ)⁻¹ := by
    have hle : c p * (p : ℝ)⁻¹ ≤ 1 / 2 := by
      calc c p * (p : ℝ)⁻¹ ≤ |c p| * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ 1 * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hc_le p) (by positivity)
        _ = (p : ℝ)⁻¹ := one_mul _
        _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    linarith
  rw [Real.exp_neg, Real.exp_log hpos]

private def sign8Int (j : Fin 3) (x : ZMod 8) : ℤ :=
  if j.val = 0 then
    match x.val with | 1 => 1 | 5 => 1 | 3 => -1 | 7 => -1 | _ => 0
  else if j.val = 1 then
    match x.val with | 1 => 1 | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
  else
    match x.val with | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0

private def chi8Z (j : Fin 3) : MulChar (ZMod 8) ℤ where
  toFun := sign8Int j
  map_one' := by fin_cases j <;> decide
  map_mul' := by fin_cases j <;> decide
  map_nonunit' := by fin_cases j <;> decide

private def chi8 (j : Fin 3) : DirichletCharacter ℂ 8 :=
  (chi8Z j).ringHomComp (Int.castRingHom ℂ)

private lemma chi8_im (j : Fin 3) (n : ℕ) : (chi8 j n).im = 0 := by
  change ((sign8Int j (n : ZMod 8) : ℤ) : ℂ).im = 0
  exact Complex.intCast_im _

private lemma chi8_re (j : Fin 3) (n : ℕ) : (chi8 j n).re = (sign8Int j (n : ZMod 8) : ℝ) := by
  change ((sign8Int j (n : ZMod 8) : ℤ) : ℂ).re = _
  exact Complex.intCast_re _

private lemma chi8_ne_one (j : Fin 3) : chi8 j ≠ 1 := by
  fin_cases j
  · intro h
    have h3 : chi8 0 (3 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (3 : ZMod 8) :=
      congr_arg (fun f => f (3 : ZMod 8)) h
    rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 8))] at h3
    have hv : chi8 0 (3 : ZMod 8) = -1 := by
      change ((sign8Int 0 (3 : ZMod 8) : ℤ) : ℂ) = -1
      rw [show sign8Int 0 (3 : ZMod 8) = -1 by decide]; simp
    rw [hv] at h3; norm_num at h3
  · intro h
    have h3 : chi8 1 (3 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (3 : ZMod 8) :=
      congr_arg (fun f => f (3 : ZMod 8)) h
    rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 8))] at h3
    have hv : chi8 1 (3 : ZMod 8) = -1 := by
      change ((sign8Int 1 (3 : ZMod 8) : ℤ) : ℂ) = -1
      rw [show sign8Int 1 (3 : ZMod 8) = -1 by decide]; simp
    rw [hv] at h3; norm_num at h3
  · intro h
    have h5 : chi8 2 (5 : ZMod 8) = (1 : DirichletCharacter ℂ 8) (5 : ZMod 8) :=
      congr_arg (fun f => f (5 : ZMod 8)) h
    rw [MulChar.one_apply (by decide : IsUnit (5 : ZMod 8))] at h5
    have hv : chi8 2 (5 : ZMod 8) = -1 := by
      change ((sign8Int 2 (5 : ZMod 8) : ℤ) : ℂ) = -1
      rw [show sign8Int 2 (5 : ZMod 8) = -1 by decide]; simp
    rw [hv] at h5; norm_num at h5

private lemma chi8_re_eq_sign8 (j : Fin 3) {p : ℕ} (hp : p.Prime) :
    (chi8 j p).re =
      if p = 2 then 0 else if p % 8 = 1 then 1
      else if j.val = 0 then (if p % 8 = 5 then 1 else -1)
      else if j.val = 1 then (if p % 8 = 7 then 1 else -1)
      else (if p % 8 = 3 then 1 else -1) := by
  rw [chi8_re]
  have hv : ((p : ZMod 8)).val = p % 8 := by simp [ZMod.val_natCast]
  by_cases hp2 : p = 2
  · subst hp2
    fin_cases j
    · simp [show sign8Int 0 (2 : ZMod 8) = 0 by decide]
    · simp [show sign8Int 1 (2 : ZMod 8) = 0 by decide]
    · simp [show sign8Int 2 (2 : ZMod 8) = 0 by decide]
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hres : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  fin_cases j <;> rcases hres with h | h | h | h <;> simp [sign8Int, hv, hp2, h]

private lemma LFunction_chi8_re_eq_integral (j : Fin 3) :
    (DirichletCharacter.LFunction (chi8 j) 1).re =
      if j.val = 0 then (∫ x : ℝ in 0..1, (1 + x ^ 2)⁻¹)
      else if j.val = 1 then (∫ x : ℝ in 0..1, (1 - x ^ 2) / (1 + x ^ 4))
      else (∫ x : ℝ in 0..1, (1 + x ^ 2) / (1 + x ^ 4)) := by
  have hL_tend : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 (8 * M), (chi8 j n).re / (n : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction (chi8 j) 1).re) := by
    have hC : Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, chi8 j n / (n : ℂ))
        atTop (𝓝 (DirichletCharacter.LFunction (chi8 j) 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ => 2 * (8 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact norm_sum_char_div_sub_LFunction_one_le (chi8 j) (chi8_ne_one j) N hN
    have hre := (Complex.continuous_re.tendsto _).comp
      (hC.comp (tendsto_atTop_mono (fun M => by omega : ∀ M, M ≤ 8 * M) tendsto_id))
    refine hre.congr fun M => ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
  have hint_pow (k : ℕ) : (∫ x : ℝ in (0 : ℝ)..1, x ^ k) = 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [integral_pow]; simp [one_div]
  have hrem_zero (g : ℝ → ℝ) (hg : Continuous g) (hgB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 2) :
      Tendsto (fun M : ℕ => ∫ x : ℝ in (0 : ℝ)..1, x ^ (8 * M) * g x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun M : ℕ => (2 : ℝ) / ((8 * M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun M => by omega : ∀ M, M ≤ 8 * M + 1) tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun M => ?_) h0
    rw [Real.norm_eq_abs]
    have hle := intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := 1) (μ := volume)
      (f := fun x => x ^ (8 * M) * g x) (by norm_num)
    refine hle.trans ?_
    have hint1 : IntervalIntegrable (fun x : ℝ => |x ^ (8 * M) * g x|) volume 0 1 :=
      ((continuous_pow (8 * M)).mul hg).abs.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ => 2 * x ^ (8 * M)) volume 0 1 :=
      (continuous_const.mul (continuous_pow (8 * M))).intervalIntegrable _ _
    calc (∫ x : ℝ in (0 : ℝ)..1, |x ^ (8 * M) * g x|)
        ≤ ∫ x : ℝ in (0 : ℝ)..1, 2 * x ^ (8 * M) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun x hx => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _), mul_comm 2]
          exact mul_le_mul_of_nonneg_left (hgB x hx) (pow_nonneg hx.1 _)
      _ = 2 * ∫ x : ℝ in (0 : ℝ)..1, x ^ (8 * M) := intervalIntegral.integral_const_mul _ _
      _ = 2 / ((8 * M + 1 : ℕ) : ℝ) := by rw [hint_pow]; ring
  have hblock (M : ℕ) (f : ℕ → ℝ) :
      (∑ n ∈ Icc 1 (8 * (M + 1)), f n) =
        (∑ n ∈ Icc 1 (8 * M), f n) +
        f (8 * M + 1) + f (8 * M + 2) + f (8 * M + 3) + f (8 * M + 4) +
        f (8 * M + 5) + f (8 * M + 6) + f (8 * M + 7) + f (8 * M + 8) := by
    have hstep (k : ℕ) : (∑ n ∈ Icc 1 (k + 1), f n) = (∑ n ∈ Icc 1 k, f n) + f (k + 1) := by
      have hI : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hI, sum_insert (by simp), add_comm]
    rw [show 8 * (M + 1) = 8 * M + 7 + 1 by omega, hstep,
      show 8 * M + 7 = 8 * M + 6 + 1 by omega, hstep,
      show 8 * M + 6 = 8 * M + 5 + 1 by omega, hstep,
      show 8 * M + 5 = 8 * M + 4 + 1 by omega, hstep,
      show 8 * M + 4 = 8 * M + 3 + 1 by omega, hstep,
      show 8 * M + 3 = 8 * M + 2 + 1 by omega, hstep,
      show 8 * M + 2 = 8 * M + 1 + 1 by omega, hstep,
      hstep]
  have hval_mod (j : Fin 3) (M r : ℕ) :
      (chi8 j ((8 * M + r : ℕ) : ZMod 8)).re = (sign8Int j (r : ZMod 8) : ℝ) := by
    rw [chi8_re]
    have hm : ((8 * M + r : ℕ) : ZMod 8) = (r : ZMod 8) := by
      rw [Nat.cast_add, Nat.cast_mul, show ((8 : ℕ) : ZMod 8) = 0 by decide, zero_mul, zero_add]
    rw [hm]
  have hv (j : Fin 3) (r : ℕ) (v : ℤ) (h : sign8Int j (r : ZMod 8) = v) (M : ℕ) :
      (chi8 j ((8 * M + r : ℕ) : ZMod 8)).re = (v : ℝ) := by
    rw [hval_mod, h]
  fin_cases j
  · simp only [↓reduceIte]
    have hsum_int (M : ℕ) :
        (∑ n ∈ Icc 1 (8 * M), (chi8 0 n).re / (n : ℝ)) =
          ∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ (8 * M)) / (1 + x ^ 2) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [hblock m, ih]
        have hstep_int :
            (∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ (8 * (m + 1))) / (1 + x ^ 2)) -
              (∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ (8 * m)) / (1 + x ^ 2)) =
            ∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) - x ^ (8 * m + 2) + x ^ (8 * m + 4) - x ^ (8 * m + 6)) := by
          have hc1 : IntervalIntegrable (fun x : ℝ => (1 - x ^ (8 * (m + 1))) / (1 + x ^ 2)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          have hc2 : IntervalIntegrable (fun x : ℝ => (1 - x ^ (8 * m)) / (1 + x ^ 2)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          rw [← intervalIntegral.integral_sub hc1 hc2]
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        have hpoly :
            (∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) - x ^ (8 * m + 2) + x ^ (8 * m + 4) - x ^ (8 * m + 6))) =
              1 / ((8 * m + 1 : ℕ) : ℝ) - 1 / ((8 * m + 3 : ℕ) : ℝ) +
              1 / ((8 * m + 5 : ℕ) : ℝ) - 1 / ((8 * m + 7 : ℕ) : ℝ) := by
          have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 1 :=
            (continuous_pow k).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub (((hi _).sub (hi _)).add (hi _)) (hi _),
            intervalIntegral.integral_add ((hi _).sub (hi _)) (hi _),
            intervalIntegral.integral_sub (hi _) (hi _),
            hint_pow, hint_pow, hint_pow, hint_pow,
            show 8 * m + 2 + 1 = 8 * m + 3 by omega,
            show 8 * m + 4 + 1 = 8 * m + 5 by omega,
            show 8 * m + 6 + 1 = 8 * m + 7 by omega]
        rw [hv 0 1 1 (by decide) m, hv 0 2 0 (by decide) m, hv 0 3 (-1) (by decide) m,
          hv 0 4 0 (by decide) m, hv 0 5 1 (by decide) m, hv 0 6 0 (by decide) m,
          hv 0 7 (-1) (by decide) m, hv 0 8 0 (by decide) m]
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, add_zero, neg_div]
        linarith
    have hdiff : Tendsto (fun M : ℕ =>
        (∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2)⁻¹) - (∑ n ∈ Icc 1 (8 * M), (chi8 0 n).re / (n : ℝ)))
        atTop (𝓝 0) := by
      have hr := hrem_zero (fun x => (1 + x ^ 2)⁻¹) (by fun_prop (disch := (intros; positivity)))
        (fun x _ => by
          rw [abs_of_pos (by positivity)]
          calc (1 + x ^ 2)⁻¹ ≤ (1 : ℝ)⁻¹ := inv_anti₀ zero_lt_one (by nlinarith)
            _ ≤ 2 := by norm_num)
      refine hr.congr fun M => ?_
      rw [hsum_int M]
      have hc1 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      have hc2 : IntervalIntegrable (fun x : ℝ => (1 - x ^ (8 * M)) / (1 + x ^ 2)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      rw [← intervalIntegral.integral_sub hc1 hc2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    have ht : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 (8 * M), (chi8 0 n).re / (n : ℝ))
        atTop (𝓝 (∫ x : ℝ in 0..1, (1 + x ^ 2)⁻¹)) := by
      have h := tendsto_const_nhds (x := ∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2)⁻¹).sub hdiff
      simpa using h
    exact tendsto_nhds_unique hL_tend ht
  · simp only [one_ne_zero, ↓reduceIte]
    have hsum_int (M : ℕ) :
        (∑ n ∈ Icc 1 (8 * M), (chi8 1 n).re / (n : ℝ)) =
          ∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ 2) * (1 - x ^ (8 * M)) / (1 + x ^ 4) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [hblock m, ih]
        have hstep_int :
            (∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ 2) * (1 - x ^ (8 * (m + 1))) / (1 + x ^ 4)) -
              (∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ 2) * (1 - x ^ (8 * m)) / (1 + x ^ 4)) =
            ∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) - x ^ (8 * m + 2) - x ^ (8 * m + 4) + x ^ (8 * m + 6)) := by
          have hc1 : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ (8 * (m + 1))) / (1 + x ^ 4)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          have hc2 : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ (8 * m)) / (1 + x ^ 4)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          rw [← intervalIntegral.integral_sub hc1 hc2]
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hne : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
          field_simp [hne]; ring
        have hpoly :
            (∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) - x ^ (8 * m + 2) - x ^ (8 * m + 4) + x ^ (8 * m + 6))) =
              1 / ((8 * m + 1 : ℕ) : ℝ) - 1 / ((8 * m + 3 : ℕ) : ℝ) -
              1 / ((8 * m + 5 : ℕ) : ℝ) + 1 / ((8 * m + 7 : ℕ) : ℝ) := by
          have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 1 :=
            (continuous_pow k).intervalIntegrable _ _
          rw [intervalIntegral.integral_add (((hi _).sub (hi _)).sub (hi _)) (hi _),
            intervalIntegral.integral_sub ((hi _).sub (hi _)) (hi _),
            intervalIntegral.integral_sub (hi _) (hi _),
            hint_pow, hint_pow, hint_pow, hint_pow,
            show 8 * m + 2 + 1 = 8 * m + 3 by omega,
            show 8 * m + 4 + 1 = 8 * m + 5 by omega,
            show 8 * m + 6 + 1 = 8 * m + 7 by omega]
        rw [hv 1 1 1 (by decide) m, hv 1 2 0 (by decide) m, hv 1 3 (-1) (by decide) m,
          hv 1 4 0 (by decide) m, hv 1 5 (-1) (by decide) m, hv 1 6 0 (by decide) m,
          hv 1 7 1 (by decide) m, hv 1 8 0 (by decide) m]
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, add_zero, neg_div]
        linarith
    have hdiff : Tendsto (fun M : ℕ =>
        (∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ 2) / (1 + x ^ 4)) - (∑ n ∈ Icc 1 (8 * M), (chi8 1 n).re / (n : ℝ)))
        atTop (𝓝 0) := by
      have hr := hrem_zero (fun x => (1 - x ^ 2) / (1 + x ^ 4)) (by fun_prop (disch := (intros; positivity)))
        (fun x hx => by
          have hnum : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          rw [abs_of_nonneg (div_nonneg hnum (by positivity)), div_le_iff₀ (by positivity)]
          nlinarith [hx.1, hx.2, sq_nonneg (x ^ 2)])
      refine hr.congr fun M => ?_
      rw [hsum_int M]
      have hc1 : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) / (1 + x ^ 4)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      have hc2 : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) * (1 - x ^ (8 * M)) / (1 + x ^ 4)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      rw [← intervalIntegral.integral_sub hc1 hc2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hne : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
      field_simp [hne]; ring
    have ht : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 (8 * M), (chi8 1 n).re / (n : ℝ))
        atTop (𝓝 (∫ x : ℝ in 0..1, (1 - x ^ 2) / (1 + x ^ 4))) := by
      have h := tendsto_const_nhds (x := ∫ x : ℝ in (0 : ℝ)..1, (1 - x ^ 2) / (1 + x ^ 4)).sub hdiff
      simpa using h
    exact tendsto_nhds_unique hL_tend ht
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
    have hsum_int (M : ℕ) :
        (∑ n ∈ Icc 1 (8 * M), (chi8 2 n).re / (n : ℝ)) =
          ∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2) * (1 - x ^ (8 * M)) / (1 + x ^ 4) := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [hblock m, ih]
        have hstep_int :
            (∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2) * (1 - x ^ (8 * (m + 1))) / (1 + x ^ 4)) -
              (∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2) * (1 - x ^ (8 * m)) / (1 + x ^ 4)) =
            ∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) + x ^ (8 * m + 2) - x ^ (8 * m + 4) - x ^ (8 * m + 6)) := by
          have hc1 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2) * (1 - x ^ (8 * (m + 1))) / (1 + x ^ 4)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          have hc2 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2) * (1 - x ^ (8 * m)) / (1 + x ^ 4)) volume 0 1 :=
            (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
          rw [← intervalIntegral.integral_sub hc1 hc2]
          refine intervalIntegral.integral_congr fun x _ => ?_
          have hne : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
          field_simp [hne]; ring
        have hpoly :
            (∫ x : ℝ in (0 : ℝ)..1, (x ^ (8 * m) + x ^ (8 * m + 2) - x ^ (8 * m + 4) - x ^ (8 * m + 6))) =
              1 / ((8 * m + 1 : ℕ) : ℝ) + 1 / ((8 * m + 3 : ℕ) : ℝ) -
              1 / ((8 * m + 5 : ℕ) : ℝ) - 1 / ((8 * m + 7 : ℕ) : ℝ) := by
          have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 1 :=
            (continuous_pow k).intervalIntegrable _ _
          rw [intervalIntegral.integral_sub (((hi _).add (hi _)).sub (hi _)) (hi _),
            intervalIntegral.integral_sub ((hi _).add (hi _)) (hi _),
            intervalIntegral.integral_add (hi _) (hi _),
            hint_pow, hint_pow, hint_pow, hint_pow,
            show 8 * m + 2 + 1 = 8 * m + 3 by omega,
            show 8 * m + 4 + 1 = 8 * m + 5 by omega,
            show 8 * m + 6 + 1 = 8 * m + 7 by omega]
        rw [hv 2 1 1 (by decide) m, hv 2 2 0 (by decide) m, hv 2 3 1 (by decide) m,
          hv 2 4 0 (by decide) m, hv 2 5 (-1) (by decide) m, hv 2 6 0 (by decide) m,
          hv 2 7 (-1) (by decide) m, hv 2 8 0 (by decide) m]
        simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, add_zero, neg_div]
        linarith
    have hdiff : Tendsto (fun M : ℕ =>
        (∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2) / (1 + x ^ 4)) - (∑ n ∈ Icc 1 (8 * M), (chi8 2 n).re / (n : ℝ)))
        atTop (𝓝 0) := by
      have hr := hrem_zero (fun x => (1 + x ^ 2) / (1 + x ^ 4)) (by fun_prop (disch := (intros; positivity)))
        (fun x hx => by
          rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
          nlinarith [hx.1, hx.2, sq_nonneg (x ^ 2)])
      refine hr.congr fun M => ?_
      rw [hsum_int M]
      have hc1 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2) / (1 + x ^ 4)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      have hc2 : IntervalIntegrable (fun x : ℝ => (1 + x ^ 2) * (1 - x ^ (8 * M)) / (1 + x ^ 4)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
      rw [← intervalIntegral.integral_sub hc1 hc2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hne : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
      field_simp [hne]; ring
    have ht : Tendsto (fun M : ℕ => ∑ n ∈ Icc 1 (8 * M), (chi8 2 n).re / (n : ℝ))
        atTop (𝓝 (∫ x : ℝ in 0..1, (1 + x ^ 2) / (1 + x ^ 4))) := by
      have h := tendsto_const_nhds (x := ∫ x : ℝ in (0 : ℝ)..1, (1 + x ^ 2) / (1 + x ^ 4)).sub hdiff
      simpa using h
    exact tendsto_nhds_unique hL_tend ht

theorem h2_proved : OMA.R_oeis_a030204_R1.H2 := by
  intro j
  have he := eulerProduct_at_one (chi8 j) (chi8_ne_one j) (chi8_im j)
  rw [LFunction_chi8_re_eq_integral j] at he
  refine he.congr fun n => ?_
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [chi8_re_eq_sign8 j (Nat.prime_of_mem_primesBelow hp)]

end OMA.P_oeis_a030204_R1_H2


-- Adapted from the Apache-2.0 merged proof proofs/oeis-a030204.lean (credit lines kept below).

/-!
# A030204: the mean square of the coefficients of eta(8z) eta(16z) is 2 log(1 + sqrt 2)

Credit: @yyymess (tool: claude-code, model claude-opus-5-5)

`eta(8z) eta(16z) = sum a(n) q^(8n+1)` is the weight one newform of level 128 attached to a
dihedral Galois representation. The proof is self-contained:

1. Euler's pentagonal number theorem (Mathlib) and division by `1 + sqrt(-2)` give
   `2 a(n) = S(8n+1)`, where `S(m)` is the sum of `i^(u v)` over `u^2 + 2 v^2 = m`.
2. `u + v sqrt(-2) |-> i^(u v)` is multiplicative on elements of odd norm. Dividing by a prime of
   `Z[sqrt(-2)]` gives the Hecke recursion, so `c(m) = S(m)/2` satisfies
   `c(p^k)^2 = (k+1)^2` for `p = 1 mod 8`, and `1` or `0` (`k` even or odd) for other odd `p`.
3. Hence `c^2` on odd `m` is the Dirichlet convolution of `1_odd`, the three nontrivial characters
   mod 8, and the Moebius function on odd squares.
4. Three applications of the hyperbola method and Tannery's theorem give the mean
   `(1/2) L(1,chi_8) L(1,chi_-4) L(1,chi_-8) * 8/pi^2 = log(1 + sqrt 2)/4` of `c^2`.

Acknowledgement: the board note of @minimumnz pointed out the source (Finch, Powers of Euler's
q-Series, section 2.1), the evaluation of the Euler product, and the antiderivatives used for the
two L-values mod 8.
-/

open Finset Filter
open scoped Topology


namespace A030204

/-- Dirichlet convolution of real sequences. -/
noncomputable def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2

lemma sum_conv (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, conv f g n = ∑ d ∈ Icc 1 N, g d * ∑ m ∈ Icc 1 (N / d), f m := by
  have h : ∀ d ∈ Icc 1 N, g d * ∑ m ∈ Icc 1 (N / d), f m =
      ∑ n ∈ Icc 1 N, if d ∣ n then f (n / d) * g d else 0 := by
    intro d hd
    have hd1 : 0 < d := (mem_Icc.1 hd).1
    rw [← sum_filter, mul_sum]
    refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [mem_Icc] at hm
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨Nat.mul_pos hd1 hm.1, ?_⟩, dvd_mul_right _ _⟩
      calc d * m ≤ d * (N / d) := Nat.mul_le_mul_left _ hm.2
        _ ≤ N := Nat.mul_div_le _ _
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hd1 hab
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_Icc]
      refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩
      rw [Nat.le_div_iff_mul_le hd1]; linarith [mul_comm d m]
    · intro m _
      rw [Nat.mul_div_cancel_left _ hd1]; ring
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 0 < n := (mem_Icc.1 hn).1
  have hnN : n ≤ N := (mem_Icc.1 hn).2
  rw [← sum_filter]
  have : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hn1.ne'⟩
    · rintro ⟨h, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h hn1, (Nat.le_of_dvd hn1 h).trans hnN⟩, h⟩
  rw [this, conv, Nat.sum_divisorsAntidiagonal' (f := fun a b => f a * g b)]

/-- `α` has mean `A` with a power saving, and its absolute sums are `O(N^(3/2))`. -/
structure Good (α : ℕ → ℝ) (A θ : ℝ) : Prop where
  mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∑ n ∈ Icc 1 N, α n - A * N| ≤ C * (N : ℝ) ^ θ
  abs : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∑ n ∈ Icc 1 N, |α n| ≤ C * (N : ℝ) ^ (3 / 2 : ℝ)

lemma sum_rpow_neg_le {θ : ℝ} (h1 : θ < 1) (h0 : 0 ≤ θ) (y : ℕ) :
    ∑ n ∈ Icc 1 y, (n : ℝ) ^ (-θ) ≤ (y : ℝ) ^ (1 - θ) / (1 - θ) := by
  have hs : 0 < 1 - θ := by linarith
  rw [le_div_iff₀ hs]
  induction y with
  | zero => simp [Real.zero_rpow hs.ne']
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have key : (k : ℝ) ^ (1 - θ) ≤ ((k : ℝ) + 1) ^ (1 - θ) - (1 - θ) * ((k : ℝ) + 1) ^ (-θ) := by
      have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((k : ℝ) + 1)) (p := 1 - θ)
        (by rw [neg_div, neg_le_neg_iff, div_le_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k])
        hs.le (by linarith)
      have e1 : (1 + -1 / ((k : ℝ) + 1)) = k / (k + 1) := by field_simp; ring
      rw [e1, Real.div_rpow (by positivity) hk.le] at hb
      have hp : 0 < ((k : ℝ) + 1) ^ (1 - θ) := Real.rpow_pos_of_pos hk _
      rw [div_le_iff₀ hp] at hb
      have e2 : ((k : ℝ) + 1) ^ (1 - θ) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-θ) := by
        rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_one]
      calc (k : ℝ) ^ (1 - θ) ≤ _ := hb
        _ = _ := by rw [e2]; field_simp; ring
    push_cast
    rw [add_mul]
    linarith

lemma summable_aux : Summable fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
  Real.summable_nat_rpow_inv.2 (by norm_num)

lemma abs_conv {α β : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |α n| ≤ C * (N : ℝ) ^ (3 / 2 : ℝ)) (hβ : ∀ n, |β n| ≤ 1) (N : ℕ) :
    ∑ n ∈ Icc 1 N, |conv α β n| ≤
      (C * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 N, |conv α β n| ≤
      ∑ n ∈ Icc 1 N, conv (fun n => |α n|) (fun n => |β n|) n := by
    refine sum_le_sum fun n _ => ?_
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [conv, abs_mul]
  refine h1.trans ?_
  rw [sum_conv]
  calc ∑ d ∈ Icc 1 N, |β d| * ∑ m ∈ Icc 1 (N / d), |α m|
      ≤ ∑ d ∈ Icc 1 N, C * (N : ℝ) ^ (3 / 2 : ℝ) * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        refine sum_le_sum fun d hd => ?_
        have hs : 0 ≤ ∑ m ∈ Icc 1 (N / d), |α m| := sum_nonneg fun _ _ => abs_nonneg _
        calc |β d| * ∑ m ∈ Icc 1 (N / d), |α m| ≤ 1 * ∑ m ∈ Icc 1 (N / d), |α m| :=
              mul_le_mul_of_nonneg_right (hβ d) hs
          _ ≤ C * ((N / d : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by rw [one_mul]; exact h _
          _ ≤ C * ((N : ℝ) / d) ^ (3 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ hC
              exact Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by norm_num)
          _ = _ := by rw [Real.div_rpow (by positivity) (by positivity)]; ring
    _ = C * (N : ℝ) ^ (3 / 2 : ℝ) * ∑ d ∈ Icc 1 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_sum]
    _ ≤ C * (N : ℝ) ^ (3 / 2 : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact summable_aux.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by ring

lemma Icc_split {y N : ℕ} (h : y ≤ N) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ Icc 1 y, f n + ∑ n ∈ Ioc y N, f n := by
  have hu : Icc 1 N = Icc 1 y ∪ Ioc y N := by
    ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 y) (Ioc y N) := by
    rw [disjoint_left]; intro n; simp only [mem_Icc, mem_Ioc]; omega
  rw [hu, sum_union hd]

/-- Hyperbola method, one bounded factor. -/
lemma Good.conv {α β : ℕ → ℝ} {A θ L B D : ℝ} (hα : Good α A θ) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (hβ : ∀ n, |β n| ≤ 1) (hB : ∀ N : ℕ, |∑ n ∈ Icc 1 N, β n| ≤ B)
    (hL : ∀ N : ℕ, 1 ≤ N → |∑ n ∈ Icc 1 N, β n / n - L| ≤ D / N) :
    Good (A030204.conv α β) (A * L) (max ((1 + θ) / 2) (3 / 4)) := by
  obtain ⟨C, hC, hm⟩ := hα.mean
  obtain ⟨C', hC', ha⟩ := hα.abs
  refine ⟨?_, ⟨_, mul_nonneg hC' (tsum_nonneg fun _ => by positivity), abs_conv hC' ha hβ⟩⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hL 1 le_rfl); simpa using this
  have hs : 0 < 1 - θ := by linarith
  set θ' := max ((1 + θ) / 2) (3 / 4) with hθ'
  refine ⟨|A| + C / (1 - θ) + |A| * (2 * D) + 2 * B * C', by positivity, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [zero_lt_one, Icc_eq_empty_of_lt, sum_empty, Nat.cast_zero, mul_zero, sub_self,
      abs_zero]
    positivity
  set y := Nat.sqrt N with hy
  have hy1 : 1 ≤ y := Nat.sqrt_pos.2 hN
  have hyN : y ≤ N := Nat.sqrt_le_self N
  have hyy : y * y ≤ N := Nat.sqrt_le N
  have hNy : N < (y + 1) * (y + 1) := Nat.lt_succ_sqrt N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hsq : (y : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast hyy)
  have hyN2 : (N : ℝ) / y ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, div_le_iff₀ (by linarith)]
    have h2 : Real.sqrt N ≤ 2 * y := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (N : ℝ) < (y + 1) * (y + 1) := by exact_mod_cast hNy
      nlinarith
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ)]
  have pw : ∀ {e : ℝ}, e ≤ θ' → (N : ℝ) ^ e ≤ (N : ℝ) ^ θ' := fun he =>
    Real.rpow_le_rpow_of_exponent_le hNr he
  have e34 : (3 / 4 : ℝ) ≤ θ' := le_max_right _ _
  have e12 : (1 / 2 : ℝ) ≤ θ' := by linarith
  -- split at y
  have hsplit : ∑ n ∈ Icc 1 N, A030204.conv α β n =
      ∑ d ∈ Icc 1 y, β d * ∑ m ∈ Icc 1 (N / d), α m +
      ∑ m ∈ Icc 1 (N / (y + 1)), α m * ∑ d ∈ Ioc y (N / m), β d := by
    rw [sum_conv, Icc_split hyN]
    congr 1
    simp_rw [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, m⟩ hp
      simp only [mem_sigma, mem_Icc, mem_Ioc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have h5 : m * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 h4
      refine ⟨⟨h3, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩, h1,
        (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm m d])⟩
      calc m * (y + 1) ≤ m * d := Nat.mul_le_mul_left _ (by omega)
        _ ≤ N := h5
    · rintro ⟨m, d⟩ hp
      simp only [mem_sigma, mem_Icc, mem_Ioc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have h5 : d * m ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 h4
      refine ⟨⟨h3, ?_⟩, h1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm m d])⟩
      calc d ≤ d * m := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ N := h5
    · rintro ⟨d, m⟩ _; rfl
    · rintro ⟨d, m⟩ _; rfl
    · rintro ⟨d, m⟩ _; ring
  -- first piece
  have hfirst : |∑ d ∈ Icc 1 y, β d * ∑ m ∈ Icc 1 (N / d), α m -
      A * N * ∑ d ∈ Icc 1 y, β d / d| ≤
      |A| * y + C * (N : ℝ) ^ θ * ((y : ℝ) ^ (1 - θ) / (1 - θ)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 y, |β d * ∑ m ∈ Icc 1 (N / d), α m - A * N * (β d / d)|
        ≤ ∑ d ∈ Icc 1 y, (|A| + C * (N : ℝ) ^ θ * (d : ℝ) ^ (-θ)) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 0 < d := (mem_Icc.1 hd).1
          have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
          have e : β d * ∑ m ∈ Icc 1 (N / d), α m - A * N * (β d / d) =
              β d * ((∑ m ∈ Icc 1 (N / d), α m - A * ((N / d : ℕ) : ℝ)) +
                A * (((N / d : ℕ) : ℝ) - N / d)) := by ring
          rw [e, abs_mul]
          have b1 := hm (N / d)
          have b2 : |A * (((N / d : ℕ) : ℝ) - N / d)| ≤ |A| := by
            rw [abs_mul]
            refine mul_le_of_le_one_right (abs_nonneg _) ?_
            have u1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
            have u2 : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hdr]
              exact_mod_cast (Nat.div_lt_iff_lt_mul hd1).1 (Nat.lt_succ_self (N / d))
            rw [abs_le]; constructor <;> linarith
          have b3 : ((N / d : ℕ) : ℝ) ^ θ ≤ (N : ℝ) ^ θ * (d : ℝ) ^ (-θ) := by
            refine (Real.rpow_le_rpow (by positivity) Nat.cast_div_le h0).trans (le_of_eq ?_)
            rw [Real.div_rpow (by positivity) hdr.le, Real.rpow_neg hdr.le, div_eq_mul_inv]
          calc |β d| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hβ d) (abs_nonneg _)
            _ ≤ C * ((N / d : ℕ) : ℝ) ^ θ + |A| := by
                rw [one_mul]; exact (abs_add_le _ _).trans (add_le_add b1 b2)
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left b3 hC]
      _ = |A| * y + C * (N : ℝ) ^ θ * ∑ d ∈ Icc 1 y, (d : ℝ) ^ (-θ) := by
          rw [sum_add_distrib, ← mul_sum]; simp; ring
      _ ≤ _ := by
          have := sum_rpow_neg_le h1 h0 y
          have h' : 0 ≤ C * (N : ℝ) ^ θ := by positivity
          linarith [mul_le_mul_of_nonneg_left this h']
  -- second piece
  have hsecond : |∑ m ∈ Icc 1 (N / (y + 1)), α m * ∑ d ∈ Ioc y (N / m), β d| ≤
      2 * B * (C' * (y : ℝ) ^ (3 / 2 : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : N / (y + 1) ≤ y :=
      Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 hNy)
    calc ∑ m ∈ Icc 1 (N / (y + 1)), |α m * ∑ d ∈ Ioc y (N / m), β d|
        ≤ ∑ m ∈ Icc 1 (N / (y + 1)), 2 * B * |α m| := by
          refine sum_le_sum fun m hm' => ?_
          rw [abs_mul]
          have hm1 := mem_Icc.1 hm'
          have hym : y ≤ N / m := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have := (Nat.le_div_iff_mul_le (by omega)).1 hm1.2
            nlinarith
          have : ∑ d ∈ Ioc y (N / m), β d = ∑ d ∈ Icc 1 (N / m), β d - ∑ d ∈ Icc 1 y, β d := by
            rw [Icc_split hym]; ring
          have b : |∑ d ∈ Ioc y (N / m), β d| ≤ 2 * B := by
            rw [this]
            have u1 := abs_le.1 (hB (N / m))
            have u2 := abs_le.1 (hB y)
            rw [abs_le]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]
          calc |α m| * _ ≤ |α m| * (2 * B) := mul_le_mul_of_nonneg_left b (abs_nonneg _)
            _ = _ := by ring
      _ = 2 * B * ∑ m ∈ Icc 1 (N / (y + 1)), |α m| := by rw [mul_sum]
      _ ≤ 2 * B * ∑ m ∈ Icc 1 y, |α m| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hle)
            fun _ _ _ => abs_nonneg _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ha y) (by positivity)
  -- assemble
  have t1 : |A| * y ≤ |A| * (N : ℝ) ^ θ' :=
    mul_le_mul_of_nonneg_left (hsq.trans (pw e12)) (abs_nonneg _)
  have t2 : C * (N : ℝ) ^ θ * ((y : ℝ) ^ (1 - θ) / (1 - θ)) ≤ C / (1 - θ) * (N : ℝ) ^ θ' := by
    have q : (y : ℝ) ^ (1 - θ) ≤ (N : ℝ) ^ ((1 - θ) / 2) := by
      refine (Real.rpow_le_rpow (by positivity) hsq hs.le).trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have q2 : (N : ℝ) ^ θ * (y : ℝ) ^ (1 - θ) ≤ (N : ℝ) ^ θ' := by
      calc _ ≤ (N : ℝ) ^ θ * (N : ℝ) ^ ((1 - θ) / 2) :=
            mul_le_mul_of_nonneg_left q (by positivity)
        _ = (N : ℝ) ^ ((1 + θ) / 2) := by
            rw [← Real.rpow_add (by linarith)]; congr 1; ring
        _ ≤ _ := pw (le_max_left _ _)
    calc _ = C / (1 - θ) * ((N : ℝ) ^ θ * (y : ℝ) ^ (1 - θ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q2 (by positivity)
  have t3 : |A * N * (∑ d ∈ Icc 1 y, β d / d - L)| ≤ |A| * (2 * D) * (N : ℝ) ^ θ' := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
    calc |A| * N * _ ≤ |A| * N * (D / y) := mul_le_mul_of_nonneg_left (hL y hy1) (by positivity)
      _ = |A| * D * (N / y) := by ring
      _ ≤ |A| * D * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hyN2 (by positivity)
      _ ≤ |A| * D * (2 * (N : ℝ) ^ θ') := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [pw e12]
      _ = _ := by ring
  have t4 : 2 * B * (C' * (y : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 * B * C' * (N : ℝ) ^ θ' := by
    have q : (y : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) hsq (by norm_num)).trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by positivity)]; norm_num
    calc _ = 2 * B * C' * (y : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (q.trans (pw e34)) (by positivity)
  have e : ∑ n ∈ Icc 1 N, A030204.conv α β n - A * L * N =
      (∑ d ∈ Icc 1 y, β d * ∑ m ∈ Icc 1 (N / d), α m - A * N * ∑ d ∈ Icc 1 y, β d / d) +
      A * N * (∑ d ∈ Icc 1 y, β d / d - L) +
      ∑ m ∈ Icc 1 (N / (y + 1)), α m * ∑ d ∈ Ioc y (N / m), β d := by
    rw [hsplit]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le
    (∑ d ∈ Icc 1 y, β d * ∑ m ∈ Icc 1 (N / d), α m - A * N * ∑ d ∈ Icc 1 y, β d / d)
    (A * N * (∑ d ∈ Icc 1 y, β d / d - L))
  linarith

end A030204

namespace A030204

/-- A function on residues mod 8. -/
noncomputable def chi (a b c d : ℝ) (n : ℕ) : ℝ :=
  if n % 8 = 1 then a else if n % 8 = 3 then b else if n % 8 = 5 then c else if n % 8 = 7 then d
  else 0

lemma block (f : ℕ → ℝ) (q : ℕ) : ∑ n ∈ range (8 * q), f n =
    ∑ j ∈ range q, (f (8 * j) + f (8 * j + 1) + f (8 * j + 2) + f (8 * j + 3) + f (8 * j + 4) +
      f (8 * j + 5) + f (8 * j + 6) + f (8 * j + 7)) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih, show 8 * (k + 1) = 8 * k + 7 + 1 by ring,
      sum_range_succ _ (8 * k + 7), sum_range_succ _ (8 * k + 6), sum_range_succ _ (8 * k + 5),
      sum_range_succ _ (8 * k + 4), sum_range_succ _ (8 * k + 3), sum_range_succ _ (8 * k + 2),
      sum_range_succ _ (8 * k + 1), sum_range_succ _ (8 * k)]
    ring

lemma chi_vals (a b c d : ℝ) (j : ℕ) :
    chi a b c d (8 * j) = 0 ∧ chi a b c d (8 * j + 1) = a ∧ chi a b c d (8 * j + 2) = 0 ∧
    chi a b c d (8 * j + 3) = b ∧ chi a b c d (8 * j + 4) = 0 ∧ chi a b c d (8 * j + 5) = c ∧
    chi a b c d (8 * j + 6) = 0 ∧ chi a b c d (8 * j + 7) = d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [chi, Nat.add_mod, Nat.mul_mod_right]

lemma sum_Icc_eq (f : ℕ → ℝ) (h : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range (N + 1), f n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), h, zero_add]
  rfl

lemma chi_le {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (n : ℕ) :
    |chi a b c d n| ≤ 1 := by
  unfold chi; split_ifs <;> simp_all

lemma tail_le (f : ℕ → ℝ) (K : ℝ) (q N : ℕ) (hq : 8 * q ≤ N + 1) (hN : N + 1 ≤ 8 * q + 8)
    (hf : ∀ n, 8 * q ≤ n → |f n| ≤ K) (hK : 0 ≤ K) :
    |∑ n ∈ range (N + 1), f n - ∑ n ∈ range (8 * q), f n| ≤ 8 * K := by
  rw [← sum_Ico_eq_sub _ hq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => K) fun n hn => hf n (mem_Ico.1 hn).1).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hK
  have : N + 1 - 8 * q ≤ 8 := by omega
  exact_mod_cast this

lemma chi_sum {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h : a + b + c + d = 0) (N : ℕ) : |∑ n ∈ Icc 1 N, chi a b c d n| ≤ 8 := by
  rw [sum_Icc_eq _ (by simp [chi])]
  have := tail_le (chi a b c d) 1 ((N + 1) / 8) N (by omega) (by omega)
    (fun n _ => chi_le ha hb hc hd n) zero_le_one
  have h0 : ∑ n ∈ range (8 * ((N + 1) / 8)), chi a b c d n = 0 := by
    rw [block]
    refine sum_eq_zero fun j _ => ?_
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chi_vals a b c d j
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; linarith
  rw [h0, sub_zero, mul_one] at this
  exact this

lemma chi_L {a b c d L : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Set.Icc 0 1)) (hR2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |R x| ≤ 2)
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, a + b * x ^ 2 + c * x ^ 4 + d * x ^ 6 = R x * (1 - x ^ 8))
    (hL : ∫ x in (0 : ℝ)..1, R x = L) (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, chi a b c d n / n - L| ≤ 80 / N := by
  set f : ℕ → ℝ := fun n => chi a b c d n / n with hf
  have hff : ∑ n ∈ Icc 1 N, chi a b c d n / n = ∑ n ∈ range (N + 1), f n :=
    sum_Icc_eq f (by simp [hf]) N
  rw [hff]
  set q := (N + 1) / 8 with hq
  have hmain : ∑ n ∈ range (8 * q), f n = L - ∫ x in (0 : ℝ)..1, R x * x ^ (8 * q) := by
    have hi : IntervalIntegrable R MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one])
    have hi2 : ∀ k : ℕ, IntervalIntegrable (fun x => R x * x ^ k) MeasureTheory.volume 0 1 :=
      fun k => hi.mul_continuousOn (by fun_prop)
    have key : ∀ k : ℕ, ∑ n ∈ range (8 * k), f n = L - ∫ x in (0 : ℝ)..1, R x * x ^ (8 * k) := by
      intro k
      induction k with
      | zero => simp [hL]
      | succ k ih =>
        rw [block, sum_range_succ, ← block, ih]
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := chi_vals a b c d k
        simp only [hf, h0, h1, h2, h3, h4, h5, h6, h7]
        have e : ∫ x in (0 : ℝ)..1, (a * x ^ (8 * k) + b * x ^ (8 * k + 2) + c * x ^ (8 * k + 4) +
            d * x ^ (8 * k + 6)) =
            ∫ x in (0 : ℝ)..1, (R x * x ^ (8 * k) - R x * x ^ (8 * (k + 1))) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le zero_le_one] at hx
          have := hP x hx
          calc _ = (a + b * x ^ 2 + c * x ^ 4 + d * x ^ 6) * x ^ (8 * k) := by ring
            _ = _ := by rw [this]; ring
        rw [intervalIntegral.integral_sub (hi2 _) (hi2 _)] at e
        have e2 : ∫ x in (0 : ℝ)..1, (a * x ^ (8 * k) + b * x ^ (8 * k + 2) + c * x ^ (8 * k + 4) +
            d * x ^ (8 * k + 6)) = a / (8 * k + 1) + b / (8 * k + 3) + c / (8 * k + 5) +
              d / (8 * k + 7) := by
          have ii : ∀ (t : ℝ) (m : ℕ),
              IntervalIntegrable (fun x : ℝ => t * x ^ m) MeasureTheory.volume 0 1 :=
            fun t m => (by fun_prop : Continuous fun x : ℝ => t * x ^ m).intervalIntegrable _ _
          rw [intervalIntegral.integral_add (((ii _ _).add (ii _ _)).add (ii _ _)) (ii _ _),
            intervalIntegral.integral_add ((ii _ _).add (ii _ _)) (ii _ _),
            intervalIntegral.integral_add (ii _ _) (ii _ _)]
          simp only [intervalIntegral.integral_const_mul, integral_pow]
          push_cast
          simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            not_false_eq_true, zero_pow, sub_zero]
          ring
        rw [e2] at e
        push_cast
        simp only [zero_div, add_zero, zero_add]
        linarith
    exact key q
  have hrem : |∫ x in (0 : ℝ)..1, R x * x ^ (8 * q)| ≤ 2 / (8 * q + 1) := by
    have h1 : ‖∫ x in (0 : ℝ)..1, R x * x ^ (8 * q)‖ ≤ ∫ x in (0 : ℝ)..1, 2 * x ^ (8 * q) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((by fun_prop : Continuous fun x : ℝ => 2 * x ^ (8 * q)).intervalIntegrable _ _)
      refine MeasureTheory.ae_of_all _ fun x hx => ?_
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx'.1 (8 * q))]
      exact mul_le_mul_of_nonneg_right (hR2 x hx') (pow_nonneg hx'.1 _)
    rw [intervalIntegral.integral_const_mul, integral_pow] at h1
    simp at h1
    rw [div_eq_mul_inv]
    exact h1
  have hNq : (N : ℝ) ≤ 8 * (8 * q + 1) := by
    have : N ≤ 8 * (8 * q + 1) := by omega
    exact_mod_cast this
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) < 8 * q + 1 := by positivity
  have htail : |∑ n ∈ range (N + 1), f n - ∑ n ∈ range (8 * q), f n| ≤ 8 * (1 / (8 * q + 1)) := by
    refine tail_le f _ q N (by omega) (by omega) (fun n hn => ?_) (by positivity)
    rcases Nat.eq_or_lt_of_le hn with h | h
    · have : f n = 0 := by
        simp only [hf, ← h, (chi_vals a b c d q).1, zero_div]
      rw [this, abs_zero]; positivity
    · have hn' : ((8 * q + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
      push_cast at hn'
      simp only [hf]
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact div_le_div₀ zero_le_one (chi_le ha hb hc hd n) hq0 hn'
  have e : ∑ n ∈ range (N + 1), f n - L = (∑ n ∈ range (N + 1), f n - ∑ n ∈ range (8 * q), f n) +
      -(∫ x in (0 : ℝ)..1, R x * x ^ (8 * q)) := by rw [hmain]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc _ ≤ 8 * (1 / (8 * (q : ℝ) + 1)) + 2 / (8 * q + 1) := add_le_add htail hrem
    _ = 10 / (8 * (q : ℝ) + 1) := by ring
    _ ≤ 80 / N := by
        rw [div_le_div_iff₀ hq0 (by linarith)]; linarith

lemma L4 (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, chi 1 (-1) 1 (-1) n / n - Real.pi / 4| ≤ 80 / N := by
  refine chi_L (R := fun x => (1 + x ^ 2)⁻¹) (by simp) (by simp) (by simp) (by simp)
    ?_ ?_ ?_ ?_ N hN
  · exact ContinuousOn.inv₀ (by fun_prop) (fun x _ => by positivity)
  · intro x _
    have : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    rw [abs_of_nonneg (by positivity)]
    linarith [inv_le_one_of_one_le₀ this]
  · intro x _
    have : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · simp [integral_inv_one_add_sq, Real.arctan_one]

lemma sqrt2 : ∃ r : ℝ, r = Real.sqrt 2 ∧ r ^ 2 = 2 ∧ 1 < r ∧ r < 2 := by
  refine ⟨_, rfl, Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma L8 (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, chi 1 (-1) (-1) 1 n / n - Real.log (1 + Real.sqrt 2) / Real.sqrt 2| ≤
      80 / N := by
  refine chi_L (R := fun x => (1 - x ^ 2) / (1 + x ^ 4)) (by simp) (by simp) (by simp) (by simp)
    ?_ ?_ ?_ ?_ N hN
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x _ => by positivity)
  · intro x hx
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx.2
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  · intro x _
    have : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
    field_simp; ring
  · obtain ⟨r, hr, h2, hr1, hr2⟩ := sqrt2
    rw [← hr]
    have hp (x : ℝ) : 0 < x ^ 2 + r * x + 1 := by nlinarith [sq_nonneg (x + r / 2)]
    have hn (x : ℝ) : 0 < x ^ 2 - r * x + 1 := by nlinarith [sq_nonneg (x - r / 2)]
    have hd (x : ℝ) : HasDerivAt
        (fun x => (Real.log (x ^ 2 + r * x + 1) - Real.log (x ^ 2 - r * x + 1)) / (2 * r))
        ((1 - x ^ 2) / (1 + x ^ 4)) x := by
      have d1 : HasDerivAt (fun x : ℝ => x ^ 2 + r * x + 1) (2 * x + r) x := by
        have := (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul r)).add_const 1
        simpa using this
      have d2 : HasDerivAt (fun x : ℝ => x ^ 2 - r * x + 1) (2 * x - r) x := by
        have := (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul r)).add_const 1
        simpa using this
      have := ((d1.log (hp x).ne').sub (d2.log (hn x).ne')).div_const (2 * r)
      refine HasDerivAt.congr_deriv this ?_
      have e1 : (1 : ℝ) + x ^ 4 = (x ^ 2 + r * x + 1) * (x ^ 2 - r * x + 1) := by
        linear_combination x ^ 2 * h2
      have h3 := (hp x).ne'
      have h4 := (hn x).ne'
      have h5 : r ≠ 0 := by linarith
      rw [e1, div_sub_div _ _ h3 h4, div_div, div_eq_div_iff (by simp [h3, h4, h5]) (mul_ne_zero h3 h4)]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)).intervalIntegrable _ _)]
    have e : Real.log (2 + r) - Real.log (2 - r) = 2 * Real.log (1 + r) := by
      have h3 : 2 + r = (1 + r) ^ 2 * (2 - r) := by linear_combination (r) * h2
      rw [h3, Real.log_mul (by positivity) (by linarith), Real.log_pow]
      push_cast; ring
    norm_num
    rw [show 1 + r + 1 = 2 + r by ring, show 1 - r + 1 = 2 - r by ring, e]
    field_simp

lemma Lm8 (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, chi 1 1 (-1) (-1) n / n - Real.pi / (2 * Real.sqrt 2)| ≤ 80 / N := by
  refine chi_L (R := fun x => (1 + x ^ 2) / (1 + x ^ 4)) (by simp) (by simp) (by simp) (by simp)
    ?_ ?_ ?_ ?_ N hN
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x _ => by positivity)
  · intro x hx
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2)]
  · intro x _
    have : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
    field_simp; ring
  · obtain ⟨r, hr, h2, hr1, hr2⟩ := sqrt2
    rw [← hr]
    have hd (x : ℝ) : HasDerivAt
        (fun x => (Real.arctan (r * x + 1) + Real.arctan (r * x - 1)) / r)
        ((1 + x ^ 2) / (1 + x ^ 4)) x := by
      have d1 : HasDerivAt (fun x : ℝ => r * x + 1) r x := by
        simpa using ((hasDerivAt_id x).const_mul r).add_const 1
      have d2 : HasDerivAt (fun x : ℝ => r * x - 1) r x := by
        simpa using ((hasDerivAt_id x).const_mul r).sub_const 1
      have := (d1.arctan.add d2.arctan).div_const r
      refine HasDerivAt.congr_deriv this ?_
      have e1 : (1 + (r * x + 1) ^ 2) * (1 + (r * x - 1) ^ 2) = 4 * (1 + x ^ 4) := by
        linear_combination (r ^ 2 * x ^ 4 + 2 * x ^ 4) * h2
      have h3 : (1 + (r * x + 1) ^ 2) ≠ 0 := by positivity
      have h4 : (1 + (r * x - 1) ^ 2) ≠ 0 := by positivity
      have h5 : r ≠ 0 := by linarith
      have h6 : (1 : ℝ) + x ^ 4 ≠ 0 := by positivity
      symm
      rw [← mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), ← e1]
      field_simp
      linear_combination (-2 * x ^ 2) * h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)).intervalIntegrable _ _)]
    have hinv : r * 1 - 1 = (r * 1 + 1)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_; linear_combination h2
    rw [hinv, Real.arctan_inv_of_pos (by linarith)]
    norm_num
    field_simp

end A030204

namespace A030204

lemma I_zpow_congr {a b : ℤ} (h : (4 : ℤ) ∣ a - b) : Complex.I ^ a = Complex.I ^ b := by
  obtain ⟨c, hc⟩ := h
  have : a = b + 4 * c := by linarith
  rw [this, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have : Complex.I ^ (4 : ℤ) = 1 := by
    have := Complex.I_pow_four
    exact_mod_cast this
  rw [this, one_zpow, mul_one]

/-- The Hecke character `u + v √-2 ↦ i ^ (u v)`. -/
noncomputable def psi (z : ℤ × ℤ) : ℂ := Complex.I ^ (z.1 * z.2)

lemma odd_sq8 {u : ℤ} (h : Odd u) : ∃ c, u ^ 2 = 1 + 8 * c := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self k
  exact ⟨c, by linear_combination 4 * hc⟩

lemma psi_mul {u v u' v' : ℤ} (h : Odd u) (h' : Odd u') :
    psi (u * u' - 2 * v * v', u * v' + u' * v) = psi (u, v) * psi (u', v') := by
  unfold psi
  rw [← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_congr
  obtain ⟨c, hc⟩ := odd_sq8 h
  obtain ⟨c', hc'⟩ := odd_sq8 h'
  have hev : Even (v * v' * (u * v' + u' * v)) := by
    rcases Int.even_or_odd v with hv | hv
    · exact (hv.mul_right _).mul_right _
    · rcases Int.even_or_odd v' with hv' | hv'
      · exact (hv'.mul_left _).mul_right _
      · exact ((h.mul hv').add_odd (h'.mul hv)).mul_left _
  obtain ⟨e, he⟩ := hev
  refine ⟨2 * c * u' * v' + 2 * c' * u * v - e, ?_⟩
  simp only
  linear_combination u' * v' * hc + u * v * hc' - 2 * he

/-- Representations of `m` by `u² + 2v²`. -/
noncomputable def R (m : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(m : ℤ)) m) ×ˢ (Icc (-(m : ℤ)) m)).filter fun z => z.1 ^ 2 + 2 * z.2 ^ 2 = m

lemma abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  rw [← sq_abs]
  rcases (abs_nonneg x).eq_or_lt with h | h
  · rw [← h]; norm_num
  · nlinarith [Int.add_one_le_of_lt h]

lemma mem_R {m : ℕ} {z : ℤ × ℤ} : z ∈ R m ↔ z.1 ^ 2 + 2 * z.2 ^ 2 = m := by
  simp only [R, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 := abs_le_sq z.1
  have h2 := abs_le_sq z.2
  have h3 := abs_le.1 (show |z.1| ≤ (m : ℤ) by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
  have h4 := abs_le.1 (show |z.2| ≤ (m : ℤ) by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
  exact ⟨h3, h4⟩

/-- Twisted representation numbers: twice the coefficients of the weight one form. -/
noncomputable def S (m : ℕ) : ℂ := ∑ z ∈ R m, psi z

lemma R_odd {m : ℕ} (hm : Odd m) {z : ℤ × ℤ} (hz : z ∈ R m) : Odd z.1 := by
  have h := mem_R.1 hz
  have : Odd ((m : ℤ)) := by exact_mod_cast hm
  rw [← h] at this
  by_contra hne
  rw [Int.not_odd_iff_even] at hne
  have : Even (z.1 ^ 2 + 2 * z.2 ^ 2) :=
    (hne.pow_of_ne_zero (by norm_num)).add (even_two_mul _)
  exact (Int.not_odd_iff_even.2 this) ‹_›

lemma psi_smul {p : ℤ} (hp : Odd p) (u v : ℤ) : psi (p * u, p * v) = psi (u, v) := by
  unfold psi
  apply I_zpow_congr
  obtain ⟨c, hc⟩ := odd_sq8 hp
  exact ⟨2 * c * u * v, by simp only; linear_combination u * v * hc⟩

/-- The part of the sum over multiples of `p`. -/
lemma mult_part {p : ℕ} (hp : p.Prime) (hodd : Odd p) (m : ℕ) :
    ∑ z ∈ (R (p * (p * m))).filter (fun z => (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2), psi z = S m := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpo : Odd (p : ℤ) := by exact_mod_cast hodd
  symm
  unfold S
  refine sum_bij (fun z _ => ((p : ℤ) * z.1, (p : ℤ) * z.2)) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_filter, mem_R]
    have := mem_R.1 hz
    refine ⟨?_, dvd_mul_right _ _, dvd_mul_right _ _⟩
    push_cast
    linear_combination (p : ℤ) ^ 2 * this
  · intro z _ w _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hp0 h.1) (mul_left_cancel₀ hp0 h.2)
  · rintro ⟨u, v⟩ hz
    rw [mem_filter, mem_R] at hz
    obtain ⟨h, ⟨u', rfl⟩, ⟨v', rfl⟩⟩ := hz
    refine ⟨(u', v'), mem_R.2 ?_, rfl⟩
    simp only at h ⊢
    push_cast at h
    have : (p : ℤ) ^ 2 * (u' ^ 2 + 2 * v' ^ 2) = (p : ℤ) ^ 2 * m := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this
  · intro z _
    exact (psi_smul hpo z.1 z.2).symm

lemma mult_part_zero {p : ℕ} (hp : p.Prime) {M : ℕ} (hM : ¬ p ∣ M) :
    ∑ z ∈ (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2), psi z = 0 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [filter_eq_empty_iff.2, sum_empty]
  rintro ⟨u, v⟩ hz ⟨⟨u', hu⟩, ⟨v', hv⟩⟩
  have h := mem_R.1 hz
  simp only at h hu hv
  subst hu hv
  apply hM
  have h2 : (p : ℤ) * M = (p : ℤ) * (p * (u' ^ 2 + 2 * v' ^ 2)) := by
    push_cast at h; linear_combination -h
  have h3 := mul_left_cancel₀ hp0 h2
  exact_mod_cast (Dvd.intro _ h3.symm : (p : ℤ) ∣ M)

lemma inert {p : ℕ} (hin : ∀ u v : ℤ, (p : ℤ) ∣ u ^ 2 + 2 * v ^ 2 → (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v)
    (M : ℕ) :
    S (p * M) = ∑ z ∈ (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2), psi z := by
  rw [filter_true_of_mem]
  · rfl
  · intro z hz
    apply hin
    rw [mem_R.1 hz]
    push_cast
    exact dvd_mul_right _ _

/-- One of the two prime divisors. -/
lemma split_half {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + 2 * b ^ 2 = p) (ha : Odd a)
    {M : ℕ} (hM : Odd M) :
    ∑ z ∈ (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * b - z.2 * a), psi z =
      psi (a, b) * S M := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  unfold S
  rw [mul_sum]
  symm
  refine sum_bij (fun w _ => (a * w.1 - 2 * b * w.2, a * w.2 + w.1 * b)) ?_ ?_ ?_ ?_
  · intro w hw
    have hw' := mem_R.1 hw
    rw [mem_filter, mem_R]
    refine ⟨?_, ⟨-w.2, ?_⟩⟩
    · simp only; push_cast
      linear_combination (w.1 ^ 2 + 2 * w.2 ^ 2) * hab + (p : ℤ) * hw'
    · simp only
      linear_combination -w.2 * hab
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext (mul_left_cancel₀ hp0 ?_) (mul_left_cancel₀ hp0 ?_)
    · linear_combination a * h1 + 2 * b * h2 - (w.1 - w'.1) * hab
    · linear_combination a * h2 - b * h1 - (w.2 - w'.2) * hab
  · rintro ⟨u, v⟩ hz
    rw [mem_filter, mem_R] at hz
    obtain ⟨h, ⟨c, hc⟩⟩ := hz
    simp only at h hc
    push_cast at h
    have hd : (p : ℤ) ∣ u * a + 2 * v * b := by
      apply hpz.dvd_of_dvd_pow (n := 2)
      refine ⟨p * M - 2 * p * c ^ 2, ?_⟩
      linear_combination (u ^ 2 + 2 * v ^ 2) * hab + (p : ℤ) * h -
        2 * (u * b - v * a + p * c) * hc
    obtain ⟨d, hd⟩ := hd
    have hu : u = a * d - 2 * b * (-c) := by
      refine mul_left_cancel₀ hp0 ?_
      linear_combination a * hd + 2 * b * hc - u * hab
    have hv : v = a * (-c) + d * b := by
      refine mul_left_cancel₀ hp0 ?_
      linear_combination b * hd - a * hc - v * hab
    refine ⟨(d, -c), mem_R.2 ?_, Prod.ext hu.symm hv.symm⟩
    simp only
    refine mul_left_cancel₀ hp0 ?_
    rw [hu, hv] at h
    linear_combination h - (d ^ 2 + 2 * c ^ 2) * hab
  · intro w hw
    have := psi_mul (u := a) (v := b) (u' := w.1) (v' := w.2) ha (R_odd hM hw)
    exact this.symm

lemma split {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : a ^ 2 + 2 * b ^ 2 = p) (ha : Odd a)
    (hodd : Odd p) {M : ℕ} (hM : Odd M) :
    S (p * M) = (psi (a, b) + psi (a, -b)) * S M -
      ∑ z ∈ (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2), psi z := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h1 := split_half hp hab ha hM
  have h2 := split_half hp (b := -b) (by rw [neg_sq]; exact hab) ha hM
  have hu : R (p * M) = (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * b - z.2 * a) ∪
      (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * -b - z.2 * a) := by
    ext z
    simp only [mem_union, mem_filter]
    constructor
    · intro hz
      have h := mem_R.1 hz
      push_cast at h
      have : (p : ℤ) ∣ (z.1 * b - z.2 * a) * (z.1 * -b - z.2 * a) := by
        refine ⟨z.2 ^ 2 - M * b ^ 2, ?_⟩
        linear_combination z.2 ^ 2 * hab - b ^ 2 * h
      rcases hpz.dvd_or_dvd this with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (h | h) <;> exact h.1
  have hi : (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * b - z.2 * a) ∩
      (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * -b - z.2 * a) =
      (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2) := by
    ext z
    simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hz, h3⟩, _, h4⟩
      refine ⟨hz, ?_⟩
      have hp2 : ¬ (p : ℤ) ∣ 2 := by
        intro hd
        have : p ∣ 2 := by exact_mod_cast hd
        rw [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two] at this
        subst this
        exact absurd hodd (by decide)
      have hlt : ∀ x : ℤ, x ≠ 0 → x ^ 2 < p * p → x ^ 2 < (p : ℤ) ^ 2 := fun x _ h => by
        rw [sq (p : ℤ)]; exact h
      have hb : ¬ (p : ℤ) ∣ b := by
        rintro ⟨c, rfl⟩
        have hpp : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        rcases eq_or_ne c 0 with rfl | hc
        · have : (p : ℤ) = a * a := by linear_combination -hab
          have h5 : IsSquare (p : ℤ) := ⟨a, this⟩
          exact hpz.irreducible.not_isSquare h5
        · have : 1 ≤ c ^ 2 := by
            have := sq_nonneg c
            have h6 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
            omega
          have h7 := mul_le_mul_of_nonneg_left this (sq_nonneg (p : ℤ))
          nlinarith [sq_nonneg a]
      have ha' : ¬ (p : ℤ) ∣ a := by
        intro hd
        apply hb
        have h6 : (p : ℤ) ∣ 2 * b ^ 2 := by
          have : 2 * b ^ 2 = p - a * a := by linear_combination hab
          rw [this]
          exact dvd_sub dvd_rfl (hd.mul_right _)
        rcases hpz.dvd_or_dvd h6 with h | h
        · exact absurd h hp2
        · exact hpz.dvd_of_dvd_pow h
      constructor
      · have h5 : (p : ℤ) ∣ 2 * (z.1 * b) := by
          have := dvd_sub h3 h4
          rwa [show z.1 * b - z.2 * a - (z.1 * -b - z.2 * a) = 2 * (z.1 * b) by ring] at this
        rcases hpz.dvd_or_dvd h5 with h | h
        · exact absurd h hp2
        · exact (hpz.dvd_or_dvd h).resolve_right hb
      · have h5 : (p : ℤ) ∣ 2 * (z.2 * a) := by
          have := dvd_add h3 h4
          rw [show z.1 * b - z.2 * a + (z.1 * -b - z.2 * a) = -(2 * (z.2 * a)) by ring] at this
          exact (dvd_neg).1 this
        rcases hpz.dvd_or_dvd h5 with h | h
        · exact absurd h hp2
        · exact (hpz.dvd_or_dvd h).resolve_right ha'
    · rintro ⟨hz, h3, h4⟩
      exact ⟨⟨hz, dvd_sub (h3.mul_right _) (h4.mul_right _)⟩, hz,
        dvd_sub (h3.mul_right _) (h4.mul_right _)⟩
  have key := sum_union_inter (f := psi)
    (s₁ := (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * b - z.2 * a))
    (s₂ := (R (p * M)).filter (fun z => (p : ℤ) ∣ z.1 * -b - z.2 * a))
  rw [← hu, hi, h1, h2] at key
  have : S (p * M) = ∑ z ∈ R (p * M), psi z := rfl
  rw [this]
  linear_combination key

/-- Thue's lemma: primes `1, 3 mod 8` are of the form `a² + 2b²`. -/
lemma thue {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, a ^ 2 + 2 * b ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨k, hk⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 h8
  set r := Nat.sqrt p with hr
  have h1 : r * r ≤ p := Nat.sqrt_le p
  have h2 : p < (r + 1) * (r + 1) := Nat.lt_succ_sqrt p
  have h3 : r * r < p := lt_of_le_of_ne h1 fun h =>
    (Nat.prime_iff.1 hp).irreducible.not_isSquare ⟨r, h.symm⟩
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (r + 1) ×ˢ range (r + 1)) (t := (univ : Finset (ZMod p)))
    (f := fun z => (z.1 : ZMod p) - k * (z.2 : ZMod p))
    (by rw [card_univ, ZMod.card, card_product, card_range]; exact h2) (fun _ _ => by simp)
  simp only [mem_product, mem_range] at hx hy
  set a : ℤ := (x.1 : ℤ) - y.1 with haa
  set b : ℤ := (x.2 : ℤ) - y.2 with hbb
  have hz : ((a ^ 2 + 2 * b ^ 2 : ℤ) : ZMod p) = 0 := by
    have e : (a : ZMod p) = k * (b : ZMod p) := by
      simp only [haa, hbb]; push_cast; linear_combination hxy
    push_cast
    rw [e]
    linear_combination -(b : ZMod p) ^ 2 * hk
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨c, hc⟩ := hz
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h3z : (r : ℤ) * r < p := by exact_mod_cast h3
  have ba : a ^ 2 < p := by
    have : |a| ≤ r := by rw [abs_le]; constructor <;> omega
    nlinarith [sq_abs a, abs_nonneg a]
  have bb : b ^ 2 < p := by
    have : |b| ≤ r := by rw [abs_le]; constructor <;> omega
    nlinarith [sq_abs b, abs_nonneg b]
  have hc3 : c < 3 := by
    by_contra h; push Not at h; nlinarith
  have hc0 : 0 < c := by
    by_contra h
    push Not at h
    have h4 : a ^ 2 + 2 * b ^ 2 ≤ 0 := by rw [hc]; nlinarith
    have h5 : a = 0 := by
      have : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have h6 : b = 0 := by
      have : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    apply hne
    exact Prod.ext (by omega) (by omega)
  have : c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl
  · exact ⟨a, b, by rw [hc]; ring⟩
  · have hev : Even a := by
      have : Even (a ^ 2) := ⟨p - b ^ 2, by linear_combination hc⟩
      exact (Int.even_pow' two_ne_zero).1 this
    obtain ⟨a', ha'⟩ := hev
    refine ⟨b, a', ?_⟩
    rw [ha'] at hc
    have : (2 : ℤ) * (b ^ 2 + 2 * a' ^ 2) = 2 * p := by linear_combination hc
    exact mul_left_cancel₀ two_ne_zero this

lemma inert_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : ¬ (p % 8 = 1 ∨ p % 8 = 3)) (u v : ℤ)
    (h : (p : ℤ) ∣ u ^ 2 + 2 * v ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (u : ZMod p) ^ 2 + 2 * (v : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + 2 * v ^ 2) p).2 h
    push_cast at this; exact this
  have hv : (v : ZMod p) = 0 := by
    by_contra hv
    apply h8
    apply (ZMod.exists_sq_eq_neg_two_iff hp2).1
    refine ⟨u / v, ?_⟩
    field_simp
    linear_combination -hz
  rw [hv] at hz
  have hu : (u : ZMod p) = 0 := by
    have : (u : ZMod p) ^ 2 = 0 := by linear_combination hz
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 hu, (ZMod.intCast_zmod_eq_zero_iff_dvd v p).1 hv⟩

/-- Local factors of `c(m)²`. -/
noncomputable def g (p k : ℕ) : ℝ := if p % 8 = 1 then ((k : ℝ) + 1) ^ 2 else if Even k then 1 else 0

lemma rec_sol (t δ : ℂ) (x : ℕ → ℂ) (h1 : x 1 = t * x 0)
    (h2 : ∀ k, x (k + 2) = t * x (k + 1) - δ * x k) :
    (∀ ε : ℂ, t = 2 * ε → δ = ε ^ 2 → ∀ k : ℕ, x k = (k + 1) * ε ^ k * x 0) ∧
    (t = 0 → ∀ j : ℕ, x (2 * j) = (-δ) ^ j * x 0 ∧ x (2 * j + 1) = 0) := by
  constructor
  · intro ε ht hδ k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => rw [h1, ht]; push_cast; ring
    | more k ih1 ih2 =>
      rw [h2, ih1, ih2, ht, hδ]; push_cast; ring
  · intro ht j
    induction j with
    | zero => simp [h1, ht]
    | succ j ih =>
      have e1 : 2 * (j + 1) = 2 * j + 2 := by ring
      have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      rw [e2, e1, h2, h2, ih.1, ih.2, ht]
      constructor <;> ring

lemma hecke_norm {p : ℕ} (hp : p.Prime) (hodd : Odd p) {m : ℕ} (hm : Odd m) (hpm : ¬ p ∣ m)
    (k : ℕ) : Complex.normSq (S (p ^ k * m)) = g p k * Complex.normSq (S m) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  have hMo : ∀ k, Odd (p ^ k * m) := fun k => (hodd.pow).mul hm
  have e1 : ∀ k, p ^ (k + 1) * m = p * (p ^ k * m) := fun k => by ring
  have e2 : ∀ k, p ^ (k + 2) * m = p * (p * (p ^ k * m)) := fun k => by ring
  -- conclusion from `t = 0`
  have zero_case : ∀ δ : ℂ, Complex.normSq δ = 1 → p % 8 ≠ 1 → (S (p ^ 1 * m) = 0 * S (p ^ 0 * m)) →
      (∀ k, S (p ^ (k + 2) * m) = 0 * S (p ^ (k + 1) * m) - δ * S (p ^ k * m)) →
      Complex.normSq (S (p ^ k * m)) = g p k * Complex.normSq (S m) := by
    intro δ hδ h8 hx1 hx2
    have := (rec_sol 0 δ (fun k => S (p ^ k * m)) hx1 hx2).2 rfl
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h := (this j).1
      simp only [pow_zero, one_mul] at h
      rw [h, map_mul, map_pow, Complex.normSq_neg, hδ, g, if_neg h8, if_pos (even_two_mul j)]
      simp
    · have h := (this j).2
      rw [h, map_zero, g, if_neg h8, if_neg (by simp [parity_simps])]
      simp
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 3
  · obtain ⟨a, b, hab⟩ := thue hp h8
    have ha : Odd a := by
      have : Odd (p : ℤ) := by exact_mod_cast hodd
      rw [← hab] at this
      by_contra hne
      rw [Int.not_odd_iff_even] at hne
      exact (Int.not_odd_iff_even.2
        ((hne.pow_of_ne_zero two_ne_zero).add (even_two_mul (b ^ 2)))) this
    set t := psi (a, b) + psi (a, -b) with ht
    have hx1 : S (p ^ 1 * m) = t * S (p ^ 0 * m) := by
      have := split hp hab ha hodd hm
      rw [mult_part_zero hp hpm, sub_zero] at this
      simpa using this
    have hx2 : ∀ k, S (p ^ (k + 2) * m) = t * S (p ^ (k + 1) * m) - 1 * S (p ^ k * m) := by
      intro k
      have := split hp hab ha hodd (M := p * (p ^ k * m)) (by rw [← e1]; exact hMo _)
      rw [mult_part hp hodd] at this
      rw [e2, e1, this, one_mul]
    have hs : psi (a, -b) = psi (a, b) * Complex.I ^ (-(2 * (a * b))) := by
      unfold psi
      rw [← zpow_add₀ Complex.I_ne_zero]
      congr 1; simp only; ring
    obtain ⟨ca, hca⟩ := odd_sq8 ha
    rcases h8 with h81 | h83
    · have hb : Even b := by
        by_contra hb
        rw [Int.not_even_iff_odd] at hb
        obtain ⟨cb, hcb⟩ := odd_sq8 hb
        omega
      obtain ⟨c, hc⟩ := hb
      have e : psi (a, -b) = psi (a, b) := by
        unfold psi
        apply I_zpow_congr
        exact ⟨-(a * c), by simp only; rw [hc]; ring⟩
      have hε : psi (a, b) ^ 2 = 1 := by
        unfold psi
        rw [← zpow_natCast, ← zpow_mul, ← zpow_zero Complex.I]
        apply I_zpow_congr
        exact ⟨a * c, by simp only; rw [hc]; push_cast; ring⟩
      have := (rec_sol t 1 (fun k => S (p ^ k * m)) hx1 hx2).1 (psi (a, b))
        (by rw [ht, e]; ring) hε.symm k
      simp only [pow_zero, one_mul] at this
      have hn : Complex.normSq (psi (a, b)) = 1 := by
        have h1 : Complex.normSq (psi (a, b)) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
        have h0 := Complex.normSq_nonneg (psi (a, b))
        nlinarith
      rw [this, map_mul, map_mul, map_pow, hn, one_pow, mul_one, g, if_pos h81]
      congr 1
      have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.normSq_ofReal]; ring
    · have hb : Odd b := by
        by_contra hb
        rw [Int.not_odd_iff_even] at hb
        obtain ⟨cb, hcb⟩ := hb
        have : b ^ 2 = 4 * cb ^ 2 := by rw [hcb]; ring
        omega
      have e : psi (a, -b) = -psi (a, b) := by
        rw [hs]
        obtain ⟨c, hc⟩ := ha.mul hb
        have : Complex.I ^ (-(2 * (a * b))) = Complex.I ^ (2 : ℤ) := by
          apply I_zpow_congr
          exact ⟨-c - 1, by rw [hc]; ring⟩
        rw [this]
        have : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
        rw [this]; ring
      have ht0 : t = 0 := by rw [ht, e]; ring
      rw [ht0] at hx1 hx2
      exact zero_case 1 (by simp) (by omega) hx1 hx2
  · have hin := inert_dvd hp hp2 h8
    refine zero_case (-1) (by simp) (by omega) ?_ ?_
    · rw [pow_one, inert hin, mult_part_zero hp hpm]; simp
    · intro k
      rw [e2, inert hin, mult_part hp hodd]; ring

lemma S_one : S 1 = 2 := by
  have : R 1 = {(1, 0), (-1, 0)} := by
    ext ⟨u, v⟩
    rw [mem_R]
    simp only [Nat.cast_one, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have hv : v = 0 := by
        by_contra hv
        have : 1 ≤ v ^ 2 := by
          have h6 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
          have := sq_nonneg v
          omega
        nlinarith [sq_nonneg u]
      subst hv
      have : u ^ 2 = 1 := by linarith
      have h8 : (u - 1) * (u + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h8 with h | h
      · exact Or.inl ⟨by linarith, rfl⟩
      · exact Or.inr ⟨by linarith, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  rw [S, this, sum_pair (by decide)]
  simp [psi]; norm_num

lemma S_three {m : ℕ} (hm : m % 8 = 3) : S m = 0 := by
  have hmo : Odd m := by rw [Nat.odd_iff]; omega
  have h : S m = -S m := by
    conv_lhs => rw [S]
    rw [S, ← sum_neg_distrib]
    refine sum_bij (fun z _ => (z.1, -z.2)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_R] at hz ⊢
      simpa using hz
    · rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
      simpa using h
    · rintro ⟨u, v⟩ hz
      refine ⟨(u, -v), ?_, by simp⟩
      rw [mem_R] at hz ⊢
      simpa using hz
    · rintro ⟨u, v⟩ hz
      have hu : Odd u := R_odd hmo hz
      have hz' := mem_R.1 hz
      simp only at hz'
      obtain ⟨cu, hcu⟩ := odd_sq8 hu
      have hv : Odd v := by
        by_contra hb
        rw [Int.not_odd_iff_even] at hb
        obtain ⟨cb, hcb⟩ := hb
        have : v ^ 2 = 4 * cb ^ 2 := by rw [hcb]; ring
        omega
      obtain ⟨c, hc⟩ := hu.mul hv
      have : psi (u, -v) = psi (u, v) * Complex.I ^ (-(2 * (u * v))) := by
        unfold psi
        rw [← zpow_add₀ Complex.I_ne_zero]
        congr 1; simp only; ring
      rw [this]
      have : Complex.I ^ (-(2 * (u * v))) = Complex.I ^ (2 : ℤ) := by
        apply I_zpow_congr
        exact ⟨-c - 1, by rw [hc]; ring⟩
      rw [this]
      have : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
      rw [this]; ring
  have : (2 : ℂ) * S m = 0 := by linear_combination h
  simpa using this

lemma S_five_seven {m : ℕ} (hm : m % 8 = 5 ∨ m % 8 = 7) : S m = 0 := by
  have hmo : Odd m := by rw [Nat.odd_iff]; omega
  have : R m = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hz
    have hu : Odd u := R_odd hmo hz
    have hz' := mem_R.1 hz
    simp only at hz'
    obtain ⟨cu, hcu⟩ := odd_sq8 hu
    rcases Int.even_or_odd v with hv | hv
    · obtain ⟨cb, hcb⟩ := hv
      have : v ^ 2 = 4 * cb ^ 2 := by rw [hcb]; ring
      omega
    · obtain ⟨cv, hcv⟩ := odd_sq8 hv
      omega
  rw [S, this, sum_empty]

end A030204
namespace A030204

/-- Truncated Euler product, as a polynomial. -/
noncomputable def Q (N : ℕ) : Polynomial ℤ := ∏ k ∈ Icc 1 N, (1 - Polynomial.X ^ k)

lemma Q_succ (N : ℕ) : Q (N + 1) = Q N * (1 - Polynomial.X ^ (N + 1)) := by
  unfold Q; rw [prod_Icc_succ_top (by omega)]

lemma Q_coeff_stable (n N : ℕ) (h : n ≤ N) : ∀ j, (Q (N + j)).coeff n = (Q N).coeff n := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Q_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

lemma Q_coe (N : ℕ) : ((Q N : Polynomial ℤ) : PowerSeries ℤ) =
    ∏ n ∈ range N, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ) := by
  induction N with
  | zero => simp [Q]
  | succ N ih =>
    rw [Q_succ, Polynomial.coe_mul, ih, prod_range_succ]
    congr 1
    push_cast
    rfl

lemma Q_coeff (n N : ℕ) (h : n ≤ N) :
    (Q N).coeff n = (PowerSeries.pentagonalSeries ℤ).coeff n := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ n)
  have hM : s ⊆ range (N + (s.sup id + 1)) := by
    intro x hx
    have : x ≤ s.sup id := le_sup (f := id) hx
    rw [mem_range]; omega
  have := hs _ hM
  rw [← this, ← Q_coe, Polynomial.coeff_coe, Q_coeff_stable n N h]

lemma penta (k : ℤ) : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k

lemma abs_le_penta (k : ℤ) : |k| ≤ (pentagonal k : ℤ) := by
  have h := penta k
  rcases le_or_gt k 0 with hk | hk
  · rw [abs_of_nonpos hk]; nlinarith
  · rw [abs_of_pos hk]; nlinarith [Int.add_one_le_of_lt hk]

lemma p_coeff (i K : ℕ) (h : i ≤ K) : (PowerSeries.pentagonalSeries ℤ).coeff i =
    ∑ k ∈ Icc (-(K : ℤ)) K, if pentagonal k = i then ((Int.negOnePow k : ℤˣ) : ℤ) else 0 := by
  by_cases hr : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hr
    rw [sum_eq_single k]
    · rw [if_pos rfl, PowerSeries.coeff_pentagonalSeries_pentagonal]
      rfl
    · intro b _ hb
      rw [if_neg (by simpa using hb)]
    · intro hk
      exfalso
      apply hk
      have := abs_le.1 (abs_le_penta k)
      rw [mem_Icc]
      constructor <;> omega
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hr, sum_eq_zero]
    intro k _
    rw [if_neg]
    intro hk
    exact hr ⟨k, hk⟩

lemma a_eq_Q (n : ℕ) :
    OMA.S_oeis_a030204.a n = (Q n * Polynomial.expand ℤ 2 (Q n)).coeff n := by
  unfold OMA.S_oeis_a030204.a
  rw [← Polynomial.coeff_coe, Polynomial.coe_mul, prod_mul_distrib]
  congr 2
  · rw [Q_coe, range_eq_Ico, prod_Ico_add' (fun k => (1 - PowerSeries.X ^ k : PowerSeries ℤ)) 0 n 1]
    rfl
  · have : Polynomial.expand ℤ 2 (Q n) = ∏ k ∈ Icc 1 n, (1 - Polynomial.X ^ (2 * k)) := by
      unfold Q
      rw [map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one, map_pow, Polynomial.expand_X, ← pow_mul]
    rw [this]
    have h : ∀ s : Finset ℕ, ((∏ k ∈ s, (1 - Polynomial.X ^ (2 * k)) : Polynomial ℤ) : PowerSeries ℤ) =
        ∏ k ∈ s, (1 - PowerSeries.X ^ (2 * k)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [prod_insert hx, prod_insert hx, Polynomial.coe_mul, ih]
        congr 1
        push_cast
        rfl
    exact (h _).symm

lemma a_eq (n : ℕ) : OMA.S_oeis_a030204.a n =
    ∑ z ∈ (Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n),
      if pentagonal z.1 + 2 * pentagonal z.2 = n then
        ((Int.negOnePow (z.1 + z.2) : ℤˣ) : ℤ) else 0 := by
  rw [a_eq_Q, Polynomial.coeff_mul]
  have h1 : ∀ x ∈ antidiagonal n, (Q n).coeff x.1 * (Polynomial.expand ℤ 2 (Q n)).coeff x.2 =
      ∑ z ∈ (Icc (-(n : ℤ)) n) ×ˢ (Icc (-(n : ℤ)) n),
        if x.1 = pentagonal z.1 ∧ x.2 = 2 * pentagonal z.2 then
          ((Int.negOnePow (z.1 + z.2) : ℤˣ) : ℤ) else 0 := by
    intro x hx
    have hx' := mem_antidiagonal.1 hx
    rw [Q_coeff _ _ (by omega), p_coeff x.1 n (by omega), Polynomial.coeff_expand (by norm_num)]
    have h2 : (if 2 ∣ x.2 then (Q n).coeff (x.2 / 2) else 0) =
        ∑ k ∈ Icc (-(n : ℤ)) n, if x.2 = 2 * pentagonal k then ((Int.negOnePow k : ℤˣ) : ℤ)
          else 0 := by
      split_ifs with hd
      · rw [Q_coeff _ _ (by omega), p_coeff (x.2 / 2) n (by omega)]
        refine sum_congr rfl fun k _ => ?_
        congr 1
        rw [eq_iff_iff]; omega
      · symm
        refine sum_eq_zero fun k _ => ?_
        rw [if_neg]
        intro h; exact hd ⟨_, h⟩
    rw [h2, sum_mul_sum, sum_product]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    by_cases c1 : pentagonal k = x.1
    · by_cases c2 : x.2 = 2 * pentagonal l
      · rw [if_pos c1, if_pos c2, if_pos ⟨c1.symm, c2⟩, Int.negOnePow_add]
        push_cast; rfl
      · rw [if_neg c2, mul_zero]; symm; exact if_neg fun h => c2 h.2
    · rw [if_neg c1, zero_mul]; symm; exact if_neg fun h => c1 h.1.symm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [sum_eq_single (pentagonal z.1, 2 * pentagonal z.2)]
    · simp
    · rintro ⟨i, j⟩ _ hne
      rw [if_neg]
      rintro ⟨h3, h4⟩
      exact hne (Prod.ext h3 h4)
    · intro hne
      exact absurd (mem_antidiagonal.2 h) hne
  · refine sum_eq_zero fun x hx => ?_
    rw [if_neg]
    rintro ⟨h3, h4⟩
    apply h
    rw [← h3, ← h4]
    exact mem_antidiagonal.1 hx

lemma neg_psi (z : ℤ × ℤ) : psi (-z.1, -z.2) = psi z := by
  unfold psi; simp

lemma R_even {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ R (8 * n + 1)) : Odd z.1 ∧ Even z.2 := by
  have ho : Odd z.1 := R_odd (by rw [Nat.odd_iff]; omega) hz
  refine ⟨ho, ?_⟩
  have h := mem_R.1 hz
  push_cast at h
  obtain ⟨c, hc⟩ := odd_sq8 ho
  by_contra hv
  rw [Int.not_even_iff_odd] at hv
  obtain ⟨d, hd⟩ := odd_sq8 hv
  omega

lemma a_eq_R (n : ℕ) : (OMA.S_oeis_a030204.a n : ℂ) =
    ∑ z ∈ (R (8 * n + 1)).filter (fun z => (z.1 + z.2) % 3 = 2), psi z := by
  rw [a_eq]
  push_cast
  rw [← sum_filter]
  refine sum_bij (fun z _ => (2 * z.1 + 4 * z.2 - 1, 2 * z.2 - 2 * z.1)) ?_ ?_ ?_ ?_
  · rintro ⟨k, l⟩ hz
    have h := (mem_filter.1 hz).2
    simp only at h
    rw [mem_filter, mem_R]
    refine ⟨?_, ?_⟩
    · have h' : ((pentagonal k : ℤ)) + 2 * pentagonal l = n := by exact_mod_cast h
      push_cast
      linear_combination 8 * h' - 4 * penta k - 8 * penta l
    · simp only; omega
  · rintro ⟨k, l⟩ _ ⟨k', l'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨u, v⟩ hz
    rw [mem_filter] at hz
    obtain ⟨hzR, h3⟩ := hz
    obtain ⟨hu, hv⟩ := R_even hzR
    have h := mem_R.1 hzR
    simp only at h3 hu hv h
    obtain ⟨c, hc⟩ := hu
    obtain ⟨d, hd⟩ := hv
    have h6 : ∃ l, u + v = 6 * l - 1 := ⟨(u + v + 1) / 6, by omega⟩
    obtain ⟨l, hl⟩ := h6
    have hu' : u = 2 * (l - d) + 4 * l - 1 := by omega
    have hv' : v = 2 * l - 2 * (l - d) := by omega
    have hp : ((pentagonal (l - d) : ℤ)) + 2 * pentagonal l = n := by
      rw [hu', hv'] at h
      push_cast at h
      linarith [penta (l - d), penta l, h, show (2 * (l - d) + 4 * l - 1) ^ 2 +
        2 * (2 * l - 2 * (l - d)) ^ 2 = 4 * ((l - d) * (3 * (l - d) - 1)) +
          8 * (l * (3 * l - 1)) + 1 by ring]
    refine ⟨(l - d, l), ?_, Prod.ext hu'.symm hv'.symm⟩
    have b1 := abs_le.1 (abs_le_penta (l - d))
    have b2 := abs_le.1 (abs_le_penta l)
    simp only [mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · exact_mod_cast hp
  · rintro ⟨k, l⟩ _
    unfold psi
    simp only
    have e : Complex.I ^ ((2 * k + 4 * l - 1) * (2 * l - 2 * k)) = Complex.I ^ (2 * (k + l)) := by
      apply I_zpow_congr
      exact ⟨k * (l - k) + 2 * l * (l - k) - l, by ring⟩
    rw [e, zpow_mul]
    have : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
    rw [this]
    rcases Int.even_or_odd (k + l) with h | h
    · rw [Int.negOnePow_even _ h, h.neg_one_zpow]; simp
    · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]; simp

lemma S_eq (n : ℕ) : S (8 * n + 1) = 2 * (OMA.S_oeis_a030204.a n : ℂ) := by
  set F := R (8 * n + 1) with hF
  have h1 : ∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 1), psi z =
      ∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 2), psi z := by
    refine sum_bij (fun z _ => (-z.1, -z.2)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_filter, hF, mem_R] at hz ⊢
      refine ⟨by simpa using hz.1, ?_⟩
      have := hz.2
      simp only; omega
    · rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ h
      simpa using h
    · rintro ⟨u, v⟩ hz
      refine ⟨(-u, -v), ?_, by simp⟩
      rw [mem_filter, hF, mem_R] at hz ⊢
      refine ⟨by simpa using hz.1, ?_⟩
      have := hz.2
      simp only at this ⊢; omega
    · intro z _
      exact (neg_psi z).symm
  have h0 : ∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 0), psi z = 0 := by
    by_cases h3 : 3 ∣ 8 * n + 1
    · obtain ⟨M, hM⟩ := h3
      have hMo : Odd M := by rw [Nat.odd_iff]; omega
      have := split_half (p := 3) Nat.prime_three (a := 1) (b := -1) (by norm_num) (by decide) hMo
      rw [← hM, ← hF, S_three (by omega), mul_zero] at this
      rw [← this]
      refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
      push_cast
      constructor <;> intro h <;> omega
    · rw [filter_eq_empty_iff.2, sum_empty]
      intro z hz h
      apply h3
      have hz' := mem_R.1 hz
      obtain ⟨c, hc⟩ : ∃ c, z.1 = 3 * c - z.2 := ⟨(z.1 + z.2) / 3, by omega⟩
      rw [hc] at hz'
      have : (3 : ℤ) ∣ ((8 * n + 1 : ℕ) : ℤ) := ⟨3 * c ^ 2 - 2 * c * z.2 + z.2 ^ 2, by
        rw [← hz']; ring⟩
      exact_mod_cast this
  have hS : S (8 * n + 1) = ∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 0), psi z +
      (∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 1), psi z +
      ∑ z ∈ F.filter (fun z => (z.1 + z.2) % 3 = 2), psi z) := by
    rw [S, ← hF, ← sum_filter_add_sum_filter_not F (fun z => (z.1 + z.2) % 3 = 0)]
    congr 1
    rw [← sum_filter_add_sum_filter_not (F.filter (fun z => ¬ (z.1 + z.2) % 3 = 0))
      (fun z => (z.1 + z.2) % 3 = 1), filter_filter, filter_filter]
    congr 1
    · refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
      omega
    · refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
      omega
  rw [hS, h0, h1, ← a_eq_R]
  ring

end A030204
namespace A030204
open ArithmeticFunction in
/-- Characters mod 8 as arithmetic functions. -/
noncomputable def X (a b c d : ℝ) : ArithmeticFunction ℝ := ⟨chi a b c d, by simp [chi]⟩

lemma X_apply (a b c d : ℝ) (n : ℕ) : X a b c d n = chi a b c d n := rfl

lemma chi_mul {b c d : ℝ} (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1) (hbc : b * c = d)
    (hbd : b * d = c) (hcd : c * d = b) (m n : ℕ) :
    chi 1 b c d (m * n) = chi 1 b c d m * chi 1 b c d n := by
  have hm : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hn : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold chi
  rw [Nat.mul_mod]
  generalize m % 8 = x at hm ⊢
  generalize n % 8 = y at hn ⊢
  interval_cases x <;> interval_cases y <;>
    norm_num <;> linarith [mul_comm b c, mul_comm b d, mul_comm c d]

lemma X_mult {b c d : ℝ} (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1) (hbc : b * c = d)
    (hbd : b * d = c) (hcd : c * d = b) : (X 1 b c d).IsMultiplicative :=
  ⟨by simp [X_apply, chi], fun {m n} _ => chi_mul hb hc hd hbc hbd hcd m n⟩

lemma chi_pow {b c d : ℝ} (hb : b * b = 1) (hc : c * c = 1) (hd : d * d = 1) (hbc : b * c = d)
    (hbd : b * d = c) (hcd : c * d = b) (p i : ℕ) : X 1 b c d (p ^ i) = (chi 1 b c d p) ^ i := by
  rw [X_apply]
  induction i with
  | zero => simp [chi]
  | succ i ih => rw [pow_succ, chi_mul hb hc hd hbc hbd hcd, ih, pow_succ]

lemma conv_eq (F H : ArithmeticFunction ℝ) (n : ℕ) : conv F H n = (F * H) n := by
  rw [ArithmeticFunction.mul_apply]; rfl

lemma mul_prime_pow (F H : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * H) (p ^ k) = ∑ j ∈ range (k + 1), F (p ^ (k - j)) * H (p ^ j) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => F a * H b),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.pow_div (by rw [mem_range] at hj; omega) hp.pos]

lemma step0 (F H : ArithmeticFunction ℝ) {p : ℕ} (hH : H 1 = 1) :
    (F * H) (p ^ 0) = F (p ^ 0) := by
  simp [ArithmeticFunction.mul_apply, hH]

lemma step (F H : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) {ε : ℝ}
    (hH : ∀ i, H (p ^ i) = ε ^ i) (k : ℕ) :
    (F * H) (p ^ (k + 1)) = F (p ^ (k + 1)) + ε * (F * H) (p ^ k) := by
  rw [mul_prime_pow F H hp, mul_prime_pow F H hp, sum_range_succ', hH, mul_sum, add_comm]
  simp only [pow_zero, mul_one, Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [hH, hH, Nat.add_sub_add_right, pow_succ]; ring

/-- Moebius function on odd squares. -/
noncomputable def mu (n : ℕ) : ℝ :=
  if IsSquare n ∧ Odd n then (ArithmeticFunction.moebius (Nat.sqrt n) : ℝ) else 0

lemma mu_sq (r : ℕ) : mu (r * r) =
    if Odd r then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  unfold mu
  rw [Nat.sqrt_eq]
  by_cases h : Odd r
  · rw [if_pos h, if_pos ⟨⟨r, rfl⟩, h.mul h⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨_, h2⟩
    exact h (Nat.odd_mul.1 h2).1

lemma mu_nsq {n : ℕ} (h : ¬ IsSquare n) : mu n = 0 := if_neg fun h' => h h'.1

noncomputable def Mu : ArithmeticFunction ℝ := ⟨mu, by simp [mu]⟩

lemma sq_of_cop {m n c : ℕ} (h : m.Coprime n) (e : m * n = c ^ 2) : ∃ d, m = d ^ 2 := by
  refine exists_eq_pow_of_mul_eq_pow (b := n) ?_ e
  rw [show gcd m n = Nat.gcd m n from rfl, h.gcd_eq_one]
  exact isUnit_one

lemma Mu_mult : Mu.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change mu 1 = 1
    have := mu_sq 1
    simpa using this
  · intro m n hmn
    change mu (m * n) = mu m * mu n
    by_cases hm : IsSquare m
    · by_cases hn : IsSquare n
      · obtain ⟨a, rfl⟩ := hm
        obtain ⟨b, rfl⟩ := hn
        have hab : a.Coprime b := by
          have := Nat.Coprime.coprime_mul_left (k := a) (m := a) (n := b * b) hmn
          exact Nat.Coprime.coprime_mul_left_right this
        rw [show a * a * (b * b) = (a * b) * (a * b) by ring, mu_sq, mu_sq, mu_sq,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]
        by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [ha, hb, Nat.odd_mul]
      · rw [mu_nsq hn, mul_zero, mu_nsq]
        rintro ⟨c, hc⟩
        obtain ⟨b, hb⟩ := sq_of_cop hmn.symm (by rw [mul_comm, hc, sq])
        exact hn ⟨b, by rw [hb, sq]⟩
    · rw [mu_nsq hm, zero_mul, mu_nsq]
      rintro ⟨c, hc⟩
      obtain ⟨b, hb⟩ := sq_of_cop hmn (by rw [hc, sq])
      exact hm ⟨b, by rw [hb, sq]⟩

lemma Mu_pow {p : ℕ} (hp : p.Prime) (j : ℕ) : Mu (p ^ j) =
    if j = 0 then 1 else if j = 2 ∧ p ≠ 2 then -1 else 0 := by
  change mu (p ^ j) = _
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [two_mul, pow_add, mu_sq]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hne : ¬ i + i = 0 := by omega
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg hne]
      by_cases h2 : p = 2
      · subst h2
        rw [if_neg, if_neg (by simp)]
        rw [Nat.odd_pow_iff (by omega)]
        decide
      · rw [if_pos ((hp.odd_of_ne_two h2).pow)]
        by_cases hi1 : i = 1
        · subst hi1; simp [h2]
        · have hne2 : ¬ (i + i = 2 ∧ p ≠ 2) := by omega
          rw [if_neg hi1, if_neg hne2]; simp
  · rw [mu_nsq, if_neg (by omega), if_neg (by omega)]
    rintro ⟨r, hr⟩
    obtain ⟨i', _, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro r hr.symm)
    rw [← pow_add] at hr
    have := Nat.pow_right_injective hp.two_le hr
    omega

noncomputable def D1 := X 1 1 1 1 * X 1 (-1) (-1) 1
noncomputable def D2 := D1 * X 1 (-1) 1 (-1)
noncomputable def D3 := D2 * X 1 1 (-1) (-1)
noncomputable def G := D3 * Mu

lemma G_mult : G.IsMultiplicative := by
  unfold G D3 D2 D1
  refine (((X_mult ?_ ?_ ?_ ?_ ?_ ?_).mul (X_mult ?_ ?_ ?_ ?_ ?_ ?_)).mul
    (X_mult ?_ ?_ ?_ ?_ ?_ ?_)).mul (X_mult ?_ ?_ ?_ ?_ ?_ ?_) |>.mul Mu_mult <;> norm_num

lemma G_zero {p : ℕ} : G (p ^ 0) = D3 (p ^ 0) := step0 _ _ Mu_mult.1

lemma G_one {p : ℕ} (hp : p.Prime) : G (p ^ 1) = D3 (p ^ 1) := by
  unfold G
  rw [mul_prime_pow _ _ hp, sum_range_succ, sum_range_one, Mu_pow hp, Mu_pow hp]
  simp

lemma G_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    G (p ^ (k + 2)) = D3 (p ^ (k + 2)) - D3 (p ^ k) := by
  unfold G
  rw [mul_prime_pow _ _ hp, show k + 2 + 1 = k + 3 by ring, sum_range_succ', sum_range_succ',
    sum_range_succ', sum_eq_zero]
  · simp only [Mu_pow hp]
    norm_num [hp2]
    ring_nf
  · intro j _
    rw [Mu_pow hp, if_neg (by omega), if_neg (by omega), mul_zero]

lemma D3_two {k : ℕ} : D3 (2 ^ (k + 1)) = 0 := by
  have hp := Nat.prime_two
  have h1 : D1 (2 ^ (k + 1)) = 0 := by
    unfold D1
    rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2), chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    simp [chi]
  have h2 : D2 (2 ^ (k + 1)) = 0 := by
    unfold D2
    rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2), h1]
    simp [chi]
  unfold D3
  rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 2), h2]
  simp [chi]

lemma G_two_pow {k : ℕ} (hk : 0 < k) : G (2 ^ k) = 0 := by
  unfold G
  rw [mul_prime_pow _ _ Nat.prime_two]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  rcases Nat.lt_or_ge j k with h | h
  · obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
    rw [hi, D3_two, zero_mul]
  · rw [Mu_pow Nat.prime_two, if_neg (by omega), if_neg (by simp), mul_zero]

/-- Values of the fourfold convolution at prime powers. -/
lemma D_rec {p : ℕ} (hp : p.Prime) : D1 (p ^ 0) = 1 ∧ D2 (p ^ 0) = 1 ∧ D3 (p ^ 0) = 1 ∧
    ∀ k, D1 (p ^ (k + 1)) = chi 1 1 1 1 p ^ (k + 1) + chi 1 (-1) (-1) 1 p * D1 (p ^ k) ∧
      D2 (p ^ (k + 1)) = D1 (p ^ (k + 1)) + chi 1 (-1) 1 (-1) p * D2 (p ^ k) ∧
      D3 (p ^ (k + 1)) = D2 (p ^ (k + 1)) + chi 1 1 (-1) (-1) p * D3 (p ^ k) := by
  have h1 : D1 (p ^ 0) = 1 := by
    unfold D1
    rw [step0 _ _ (by simp [X_apply, chi])]
    simp [X_apply, chi]
  have h2 : D2 (p ^ 0) = 1 := by
    unfold D2
    rw [step0 _ _ (by simp [X_apply, chi]), h1]
  have h3 : D3 (p ^ 0) = 1 := by
    unfold D3
    rw [step0 _ _ (by simp [X_apply, chi]), h2]
  refine ⟨h1, h2, h3, fun k => ⟨?_, ?_, ?_⟩⟩
  · unfold D1
    rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) p), chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  · unfold D2
    rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) p)]
  · unfold D3
    rw [step _ _ hp (chi_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) p)]

lemma G_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : G (p ^ k) = g p k := by
  obtain ⟨z1, z2, z3, hr⟩ := D_rec hp
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  -- the non-split cases
  have fin (h8 : p % 8 ≠ 1) (h : ∀ j : ℕ, D3 (p ^ (2 * j)) = j + 1 ∧ D3 (p ^ (2 * j + 1)) = 0) :
      G (p ^ k) = g p k := by
    unfold g
    rw [if_neg h8]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [if_pos (even_two_mul j)]
      rcases j with _ | j
      · rw [mul_zero, G_zero, z3]
      · rw [show 2 * (j + 1) = 2 * j + 2 by ring, G_two hp hp2,
          show 2 * j + 2 = 2 * (j + 1) by ring, (h (j + 1)).1, (h j).1]
        push_cast; ring
    · rw [if_neg (by simp [parity_simps])]
      rcases j with _ | j
      · rw [mul_zero, zero_add, G_one hp]
        have := (h 0).2
        simpa using this
      · rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, G_two hp hp2,
          show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, (h (j + 1)).2, (h j).2]
        ring
  rcases hcases with h8 | h8 | h8 | h8
  · have e1 : chi 1 1 1 1 p = 1 := by simp [chi, h8]
    have e2 : chi 1 (-1) (-1) 1 p = 1 := by simp [chi, h8]
    have e3 : chi 1 (-1) 1 (-1) p = 1 := by simp [chi, h8]
    have e4 : chi 1 1 (-1) (-1) p = 1 := by simp [chi, h8]
    rw [e1, e2, e3, e4] at hr
    have h : ∀ k : ℕ, D1 (p ^ k) = k + 1 ∧ D2 (p ^ k) = (k + 1) * (k + 2) / 2 ∧
        D3 (p ^ k) = (k + 1) * (k + 2) * (k + 3) / 6 := by
      intro k
      induction k with
      | zero => rw [z1, z2, z3]; norm_num
      | succ k ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        obtain ⟨r1, r2, r3⟩ := hr k
        rw [r3, r2, r1, i1, i2, i3]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> ring
    unfold g
    rw [if_pos h8]
    rcases k with _ | _ | k
    · rw [G_zero, z3]; norm_num
    · rw [zero_add, G_one hp, (h 1).2.2]; norm_num
    · rw [show k + 1 + 1 = k + 2 by ring, G_two hp hp2, (h _).2.2, (h _).2.2]
      push_cast; ring
  · have e1 : chi 1 1 1 1 p = 1 := by simp [chi, h8]
    have e2 : chi 1 (-1) (-1) 1 p = -1 := by simp [chi, h8]
    have e3 : chi 1 (-1) 1 (-1) p = -1 := by simp [chi, h8]
    have e4 : chi 1 1 (-1) (-1) p = 1 := by simp [chi, h8]
    rw [e1, e2, e3, e4] at hr
    have h : ∀ j : ℕ, (D1 (p ^ (2 * j)) = 1 ∧ D1 (p ^ (2 * j + 1)) = 0) ∧
        (D2 (p ^ (2 * j)) = j + 1 ∧ D2 (p ^ (2 * j + 1)) = -(j + 1)) ∧
        (D3 (p ^ (2 * j)) = j + 1 ∧ D3 (p ^ (2 * j + 1)) = 0) := by
      intro j
      induction j with
      | zero =>
        obtain ⟨r1, r2, r3⟩ := hr 0
        simp only [mul_zero, z1, z2, z3, r1, r2, r3]
        norm_num
      | succ j ih =>
        obtain ⟨⟨i1, i1'⟩, ⟨i2, i2'⟩, i3, i3'⟩ := ih
        obtain ⟨r1, r2, r3⟩ := hr (2 * j + 1)
        obtain ⟨s1, s2, s3⟩ := hr (2 * j + 2)
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
        rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring] at s1 s2 s3
        rw [s3, s2, s1, r3, r2, r1, i1', i2', i3']
        push_cast
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    exact fin (by omega) fun j => (h j).2.2
  · have e1 : chi 1 1 1 1 p = 1 := by simp [chi, h8]
    have e2 : chi 1 (-1) (-1) 1 p = -1 := by simp [chi, h8]
    have e3 : chi 1 (-1) 1 (-1) p = 1 := by simp [chi, h8]
    have e4 : chi 1 1 (-1) (-1) p = -1 := by simp [chi, h8]
    rw [e1, e2, e3, e4] at hr
    have h : ∀ j : ℕ, (D1 (p ^ (2 * j)) = 1 ∧ D1 (p ^ (2 * j + 1)) = 0) ∧
        (D2 (p ^ (2 * j)) = j + 1 ∧ D2 (p ^ (2 * j + 1)) = (j + 1)) ∧
        (D3 (p ^ (2 * j)) = j + 1 ∧ D3 (p ^ (2 * j + 1)) = 0) := by
      intro j
      induction j with
      | zero =>
        obtain ⟨r1, r2, r3⟩ := hr 0
        simp only [mul_zero, z1, z2, z3, r1, r2, r3]
        norm_num
      | succ j ih =>
        obtain ⟨⟨i1, i1'⟩, ⟨i2, i2'⟩, i3, i3'⟩ := ih
        obtain ⟨r1, r2, r3⟩ := hr (2 * j + 1)
        obtain ⟨s1, s2, s3⟩ := hr (2 * j + 2)
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
        rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring] at s1 s2 s3
        rw [s3, s2, s1, r3, r2, r1, i1', i2', i3']
        push_cast
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    exact fin (by omega) fun j => (h j).2.2
  · have e1 : chi 1 1 1 1 p = 1 := by simp [chi, h8]
    have e2 : chi 1 (-1) (-1) 1 p = 1 := by simp [chi, h8]
    have e3 : chi 1 (-1) 1 (-1) p = -1 := by simp [chi, h8]
    have e4 : chi 1 1 (-1) (-1) p = -1 := by simp [chi, h8]
    rw [e1, e2, e3, e4] at hr
    have h : ∀ j : ℕ, (D1 (p ^ (2 * j)) = 2 * j + 1 ∧ D1 (p ^ (2 * j + 1)) = 2 * j + 2) ∧
        (D2 (p ^ (2 * j)) = j + 1 ∧ D2 (p ^ (2 * j + 1)) = (j + 1)) ∧
        (D3 (p ^ (2 * j)) = j + 1 ∧ D3 (p ^ (2 * j + 1)) = 0) := by
      intro j
      induction j with
      | zero =>
        obtain ⟨r1, r2, r3⟩ := hr 0
        simp only [mul_zero, z1, z2, z3, r1, r2, r3]
        norm_num
      | succ j ih =>
        obtain ⟨⟨i1, i1'⟩, ⟨i2, i2'⟩, i3, i3'⟩ := ih
        obtain ⟨r1, r2, r3⟩ := hr (2 * j + 1)
        obtain ⟨s1, s2, s3⟩ := hr (2 * j + 2)
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
        rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring] at s1 s2 s3
        rw [s3, s2, s1, r3, r2, r1, i1', i2', i3']
        push_cast
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    exact fin (by omega) fun j => (h j).2.2

/-- The squares of the form's coefficients. -/
noncomputable def f (m : ℕ) : ℝ := if Odd m then Complex.normSq (S m) / 4 else 0

lemma f_eq_G (m : ℕ) : f m = G m := by
  induction m using Nat.recOnPrimePow with
  | zero => simp [f]
  | one =>
    rw [G_mult.1, f, if_pos odd_one, S_one]
    have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.normSq_ofReal]; norm_num
  | prime_pow_mul a p n hp hpa hn ih =>
    have hco : (p ^ n).Coprime a := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa).pow_left n
    rw [G_mult.2 hco]
    by_cases hp2 : p = 2
    · subst hp2
      rw [G_two_pow hn, zero_mul, f, if_neg]
      rw [Nat.odd_mul, Nat.odd_pow_iff hn.ne']
      exact fun h => absurd h.1 (by decide)
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      rw [G_pow hp hp2, ← ih]
      by_cases ha : Odd a
      · rw [f, if_pos ((hodd.pow).mul ha), f, if_pos ha, hecke_norm hp hodd ha hpa]
        ring
      · rw [f, if_neg (fun h => ha (Nat.odd_mul.1 h).2), f, if_neg ha, mul_zero]

end A030204
namespace A030204

lemma D3_good : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ Good (fun n => D3 n)
    (1 / 2 * (Real.log (1 + Real.sqrt 2) / Real.sqrt 2) * (Real.pi / 4) *
      (Real.pi / (2 * Real.sqrt 2))) θ := by
  have h0 : Good (fun n => X 1 1 1 1 n) (1 / 2) 0 := by
    have hval : ∀ N : ℕ, ∑ n ∈ Icc 1 N, X 1 1 1 1 n = ((N + 1) / 2 : ℕ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_Icc_succ_top (by omega), ih, X_apply]
        rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
        · have e : chi 1 1 1 1 (2 * k + 1) = 1 := by
            unfold chi
            have : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 ∨ (2 * k + 1) % 8 = 5 ∨
              (2 * k + 1) % 8 = 7 := by omega
            rcases this with h | h | h | h <;> simp [h]
          rw [e, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
          push_cast; ring
        · have e : chi 1 1 1 1 (2 * k + 1 + 1) = 0 := by
            unfold chi
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [e, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
            show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega, add_zero]
    have hle : ∀ N : ℕ, (((N + 1) / 2 : ℕ) : ℝ) ≤ (N + 1) / 2 ∧
        (N : ℝ) / 2 ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
      intro N
      rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
      · rw [show (2 * k + 1) / 2 = k by omega]; push_cast
        constructor <;> linarith
      · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]; push_cast
        constructor <;> linarith
    refine ⟨⟨1, zero_le_one, fun N => ?_⟩, ⟨1, zero_le_one, fun N => ?_⟩⟩
    · rw [hval, Real.rpow_zero, abs_le]
      obtain ⟨h1, h2⟩ := hle N
      constructor <;> linarith
    · have : ∀ n, |X 1 1 1 1 n| = X 1 1 1 1 n := by
        intro n
        rw [X_apply, abs_of_nonneg]
        unfold chi; split_ifs <;> norm_num
      simp only [this]
      rw [hval, one_mul]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
        calc (((N + 1) / 2 : ℕ) : ℝ) ≤ (N + 1) / 2 := (hle N).1
          _ ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
  have u1 : |(1 : ℝ)| ≤ 1 := by simp
  have u2 : |(-1 : ℝ)| ≤ 1 := by simp
  have e1 : A030204.conv (fun n => X 1 1 1 1 n) (chi 1 (-1) (-1) 1) = fun n => D1 n := by
    funext n; exact conv_eq _ (X 1 (-1) (-1) 1) n
  have e2 : A030204.conv (fun n => D1 n) (chi 1 (-1) 1 (-1)) = fun n => D2 n := by
    funext n; exact conv_eq _ (X 1 (-1) 1 (-1)) n
  have e3 : A030204.conv (fun n => D2 n) (chi 1 1 (-1) (-1)) = fun n => D3 n := by
    funext n; exact conv_eq _ (X 1 1 (-1) (-1)) n
  have h1 := h0.conv le_rfl one_pos (chi_le u1 u2 u2 u1) (chi_sum u1 u2 u2 u1 (by norm_num)) L8
  rw [e1] at h1
  have h2 := h1.conv (by norm_num) (by norm_num) (chi_le u1 u2 u1 u2)
    (chi_sum u1 u2 u1 u2 (by norm_num)) L4
  rw [e2] at h2
  have h3 := h2.conv (by norm_num) (by norm_num) (chi_le u1 u1 u2 u2)
    (chi_sum u1 u1 u2 u2 (by norm_num)) Lm8
  rw [e3] at h3
  exact ⟨_, by norm_num, by norm_num, h3⟩

lemma good_tendsto {α : ℕ → ℝ} {A θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (h : Good α A θ) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, α n) / N) atTop (𝓝 A) ∧
      ∃ C, 0 ≤ C ∧ ∀ N : ℕ, |∑ n ∈ Icc 1 N, α n| ≤ C * N := by
  obtain ⟨C, hC, hm⟩ := h.mean
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 - θ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1 - θ) (by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using this.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (∑ n ∈ Icc 1 N, α n) / N - A = (∑ n ∈ Icc 1 N, α n - A * N) / N := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hN', div_le_iff₀ hN', mul_assoc]
    have e2 : (N : ℝ) ^ (-(1 - θ)) * N = (N : ℝ) ^ θ := by
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN']; congr 1; ring
    rw [e2]
    exact hm N
  · refine ⟨C + |A|, by positivity, fun N => ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h2 : (N : ℝ) ^ θ ≤ N := by
        calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN' h1.le
          _ = N := Real.rpow_one _
      calc |∑ n ∈ Icc 1 N, α n| = |(∑ n ∈ Icc 1 N, α n - A * N) + A * N| := by ring_nf
        _ ≤ |∑ n ∈ Icc 1 N, α n - A * N| + |A * N| := abs_add_le _ _
        _ ≤ C * N + |A| * N := by
            rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)]
            have := hm N
            nlinarith [mul_le_mul_of_nonneg_left h2 hC]
        _ = _ := by ring

lemma sq_inj : Function.Injective fun r : ℕ => r * r := fun a b h => Nat.mul_self_inj.1 h

lemma mu_le (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

lemma mu_supp {n : ℕ} (hn : n ∉ Set.range fun r : ℕ => r * r) : mu n = 0 := by
  apply mu_nsq
  rintro ⟨r, hr⟩
  exact hn ⟨r, hr.symm⟩

lemma summable_mu : Summable fun d : ℕ => |mu d| / d := by
  rw [← sq_inj.summable_iff (f := fun d : ℕ => |mu d| / d)]
  · refine Summable.of_nonneg_of_le (fun r => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (fun r => ?_) (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simp only [Function.comp]
    rw [Nat.cast_mul, ← sq (r : ℝ)]
    exact div_le_div_of_nonneg_right (mu_le _) (sq_nonneg _)
  · intro n hn
    rw [mu_supp hn, abs_zero, zero_div]

/-- `∑ μ(r) / r²` over odd `r`. -/
lemma tsum_mu : ∑' d : ℕ, mu d / d = 8 / Real.pi ^ 2 := by
  set m : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 with hm
  have hms : Summable m := by
    refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.2 one_lt_two) fun r => ?_
    rw [hm]
    simp only
    rw [norm_div, norm_pow, Real.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hall : ∑' r, m r = 6 / Real.pi ^ 2 := by
    have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
    have e : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2 = ((∑' r, m r : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rw [LSeries.term_def, hm]
      split_ifs with h0
      · subst h0; simp
      · push_cast
        norm_cast
    rw [e] at h
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have h' : (Real.pi ^ 2 / 6) * (∑' r, m r) = 1 := by exact_mod_cast h
    field_simp at h' ⊢
    linarith
  have he : ∀ k : ℕ, m (2 * k) = if Odd k then -(m k) / 4 else 0 := by
    intro k
    simp only [hm]
    split_ifs with hk
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        ((Nat.coprime_two_left).2 hk), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      push_cast
      have : (k : ℝ) ≠ 0 := by
        have := hk.pos
        positivity
      field_simp
      ring
    · rw [Nat.not_odd_iff_even] at hk
      obtain ⟨j, rfl⟩ := hk
      have : ArithmeticFunction.moebius (2 * (j + j)) = 0 := by
        apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        intro hsq
        have := hsq 2 ⟨j, by ring⟩
        simp at this
      rw [this]; simp
  set o : ℕ → ℝ := fun r => if Odd r then m r else 0 with ho
  have hos : Summable o := by
    refine Summable.of_norm_bounded hms.norm fun r => ?_
    simp only [ho]; split_ifs <;> simp
  have hev : Summable fun k => m (2 * k) := hms.comp_injective (mul_right_injective₀ two_ne_zero)
  have hod : Summable fun k => m (2 * k + 1) :=
    hms.comp_injective fun a b h => by simpa using h
  have hsum : ∑' k, m (2 * k) + ∑' k, m (2 * k + 1) = ∑' r, m r := tsum_even_add_odd hev hod
  have hosum : ∑' r, o r = ∑' k, m (2 * k + 1) := by
    have h1 : Summable fun k => o (2 * k) := hos.comp_injective (mul_right_injective₀ two_ne_zero)
    have h2 : Summable fun k => o (2 * k + 1) := hos.comp_injective fun a b h => by simpa using h
    rw [← tsum_even_add_odd h1 h2]
    have z : ∀ k, o (2 * k) = 0 := fun k => by simp [ho, parity_simps]
    have z2 : ∀ k, o (2 * k + 1) = m (2 * k + 1) := fun k => by simp [ho, parity_simps]
    simp only [z, z2, tsum_zero, zero_add]
  have heo : ∑' k, m (2 * k) = -(1 / 4) * ∑' r, o r := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [he, ho]
    simp only
    split_ifs <;> ring
  have hfin : ∑' r, o r = 8 / Real.pi ^ 2 := by
    rw [heo, ← hosum, hall] at hsum
    have : 8 / Real.pi ^ 2 = 4 / 3 * (6 / Real.pi ^ 2) := by ring
    rw [this]; linarith
  rw [← hfin]
  have hsupp : Function.support (fun d : ℕ => mu d / d) ⊆ Set.range fun r : ℕ => r * r := by
    intro d hd
    by_contra hn
    apply hd
    simp only
    rw [mu_supp hn, zero_div]
  rw [← sq_inj.tsum_eq hsupp]
  refine tsum_congr fun r => ?_
  simp only [ho, hm]
  rw [mu_sq]
  push_cast
  rw [← sq]
  split_ifs <;> simp

lemma f_mean : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, f m) / N) atTop
    (𝓝 (Real.log (1 + Real.sqrt 2) / 4)) := by
  obtain ⟨θ, h0, h1, hg⟩ := D3_good
  set K := 1 / 2 * (Real.log (1 + Real.sqrt 2) / Real.sqrt 2) * (Real.pi / 4) *
      (Real.pi / (2 * Real.sqrt 2)) with hK
  obtain ⟨ht, C, hC, hb⟩ := good_tendsto h0 h1 hg
  have hf : ∀ N : ℕ, (∑ m ∈ Icc 1 N, f m) / N =
      ∑' d : ℕ, mu d * ((∑ m ∈ Icc 1 (N / d), D3 m) / N) := by
    intro N
    have e : ∑ m ∈ Icc 1 N, f m = ∑ m ∈ Icc 1 N, conv (fun n => D3 n) (fun n => Mu n) m := by
      refine sum_congr rfl fun m _ => ?_
      rw [f_eq_G, conv_eq]; rfl
    rw [e, sum_conv, tsum_eq_sum (s := Icc 1 N), sum_div]
    · refine sum_congr rfl fun d _ => ?_
      rw [mul_div_assoc]; rfl
    · intro d hd
      have hd' : N / d = 0 := by
        rw [Nat.div_eq_zero_iff]
        simp only [mem_Icc] at hd
        omega
      rw [hd']; simp
  have hlim : Real.log (1 + Real.sqrt 2) / 4 = ∑' d : ℕ, mu d * (K / d) := by
    have : (fun d : ℕ => mu d * (K / d)) = fun d : ℕ => K * (mu d / d) := by
      funext d; ring
    rw [this, tsum_mul_left, tsum_mu, hK]
    obtain ⟨r, hr, h2, hr1, hr2⟩ := sqrt2
    rw [← hr]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hr0 : r ≠ 0 := by linarith
    field_simp
    rw [h2]
    ring
  rw [hlim]
  simp only [hf]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => C * (|mu d| / d))
    (summable_mu.mul_left C) (fun d => ?_) ?_
  · refine Tendsto.const_mul _ ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hq : Tendsto (fun N : ℕ => N / d) atTop atTop := Nat.tendsto_div_const_atTop hd.ne'
      have h2 := ht.comp hq
      have h3 : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (𝓝 (1 / d)) := by
        have := tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / d) (by positivity)
        have := this.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        refine this.congr fun N => ?_
        simp only [Function.comp]
        rw [one_div, inv_mul_eq_div, Nat.floor_div_eq_div]
      have h4 := h2.mul h3
      rw [mul_one_div] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop d] with N hN
      simp only [Function.comp]
      have : ((N / d : ℕ) : ℝ) ≠ 0 := by
        have := Nat.div_pos hN hd
        positivity
      field_simp
  · refine Eventually.of_forall fun N d => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    have b1 : |∑ m ∈ Icc 1 (N / d), D3 m| / N ≤ C / d := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp; positivity
      · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_le_iff₀ hN']
        calc |∑ m ∈ Icc 1 (N / d), D3 m| ≤ C * ((N / d : ℕ) : ℝ) := hb _
          _ ≤ C * (N / d) := mul_le_mul_of_nonneg_left Nat.cast_div_le hC
          _ = _ := by ring
    calc |mu d| * (|∑ m ∈ Icc 1 (N / d), D3 m| / N) ≤ |mu d| * (C / d) :=
          mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
      _ = _ := by ring

lemma f_a (n : ℕ) : f (8 * n + 1) = ((OMA.S_oeis_a030204.a n : ℤ) : ℝ) ^ 2 := by
  rw [f, if_pos (by rw [Nat.odd_iff]; omega), S_eq]
  have : (2 : ℂ) * ((OMA.S_oeis_a030204.a n : ℤ) : ℂ) =
      ((2 * ((OMA.S_oeis_a030204.a n : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.normSq_ofReal]; ring

lemma f_zero {m : ℕ} (h : m % 8 ≠ 1) : f m = 0 := by
  unfold f
  split_ifs with ho
  · have hz : S m = 0 := by
      have : m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
        rw [Nat.odd_iff] at ho; omega
      rcases this with h | h
      · exact S_three h
      · exact S_five_seven h
    rw [hz]; simp
  · rfl

lemma sum_f (n : ℕ) : ∑ m ∈ Icc 1 (8 * n + 1), f m =
    1 + ∑ k ∈ Icc 1 n, ((OMA.S_oeis_a030204.a k : ℤ) : ℝ) ^ 2 := by
  induction n with
  | zero =>
    have : f 1 = 1 := by
      rw [f, if_pos odd_one, S_one]
      have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.normSq_ofReal]; norm_num
    simp [this]
  | succ n ih =>
    rw [show 8 * (n + 1) + 1 = 8 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih,
      sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← f_a (n + 1)]
    rw [show 8 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * (n + 1) + 1 by ring,
      f_zero (m := 8 * n + 1 + 1) (by omega), f_zero (m := 8 * n + 1 + 1 + 1) (by omega),
      f_zero (m := 8 * n + 1 + 1 + 1 + 1) (by omega),
      f_zero (m := 8 * n + 1 + 1 + 1 + 1 + 1) (by omega),
      f_zero (m := 8 * n + 1 + 1 + 1 + 1 + 1 + 1) (by omega),
      f_zero (m := 8 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega),
      f_zero (m := 8 * n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega)]
    ring

lemma final : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, ((OMA.S_oeis_a030204.a k : ℤ) : ℝ) ^ 2) / n)
    atTop (𝓝 (2 * Real.log (1 + Real.sqrt 2))) := by
  have hi : Tendsto (fun n : ℕ => 8 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 8 * n + 1)) tendsto_id
  have h1 := f_mean.comp hi
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => (8 : ℝ) + 1 / n) atTop (𝓝 8) := by
    simpa using hinv.const_add (8 : ℝ)
  have h3 := (h1.mul h2).sub hinv
  rw [show Real.log (1 + Real.sqrt 2) / 4 * 8 - 0 = 2 * Real.log (1 + Real.sqrt 2) by ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  rw [sum_f]
  push_cast
  have : (8 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp
  ring

end A030204

theorem oma_root_solution : type_of% @OMA.S_oeis_a030204.main := by
  have h := A030204.final
  have hE : 2 * Real.log (1 + Real.sqrt 2) ≠ 0 := by
    have : 0 < Real.log (1 + Real.sqrt 2) :=
      Real.log_pos (by linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)])
    positivity
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h2 := h.div_const (2 * Real.log (1 + Real.sqrt 2))
  rw [div_self hE] at h2
  refine h2.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [div_div, mul_comm (n : ℝ)]

namespace OMA.P_oeis_a030204_R1_H1

open Real Finset Filter OMA.S_oeis_a030204 OMA.R_oeis_a030204_R1
open scoped Topology

theorem h1_proved : OMA.R_oeis_a030204_R1.H1 := by
  let sign8 (j : Fin 3) (p : ℕ) : ℝ :=
    if p = 2 then 0 else if p % 8 = 1 then 1
    else if j.val = 0 then (if p % 8 = 5 then 1 else -1)
    else if j.val = 1 then (if p % 8 = 7 then 1 else -1)
    else (if p % 8 = 3 then 1 else -1)
  let lf (j : Fin 3) (p : ℕ) : ℝ := (1 - sign8 j p * (p : ℝ)⁻¹)⁻¹
  let zf (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹ ^ 2)⁻¹
  let ff (p : ℕ) : ℝ :=
    if p = 2 then 3 / 4 else if p % 8 = 1 then (1 + (p : ℝ)⁻¹) / (1 - (p : ℝ)⁻¹) ^ 2 else (1 + (p : ℝ)⁻¹)⁻¹
  let primeProduct (g : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primesBelow, g p
  have factor {p : ℕ} (hp : p.Prime) : ff p = lf 0 p * lf 1 p * lf 2 p / zf p := by
    by_cases htwo : p = 2
    · subst p; norm_num [ff, lf, zf, sign8]
    have hodd := hp.eq_two_or_odd.resolve_left htwo
    have hres : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hx : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hx' : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hm : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
    have ha : 1 + (p : ℝ)⁻¹ ≠ 0 := by linarith
    rcases hres with h | h | h | h <;>
      norm_num [ff, lf, zf, sign8, htwo, h, sub_neg_eq_add, Fin.val_ofNat,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] <;>
      field_simp [hm, ha] <;> (try simp +decide) <;> ring
  have product_eq (n : ℕ) : primeProduct ff n =
      primeProduct (lf 0) n * primeProduct (lf 1) n * primeProduct (lf 2) n / primeProduct zf n := by
    simp only [primeProduct, ← prod_mul_distrib, ← prod_div_distrib]
    exact prod_congr rfl fun p hp => factor (Nat.prime_of_mem_primesBelow hp)
  have zeta_limit : Tendsto (primeProduct zf) atTop (𝓝 (π ^ 2 / 6)) := by
    apply Filter.tendsto_ofReal_iff.mp
    have h := riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)
    rw [riemannZeta_two] at h
    simpa [primeProduct, zf, Function.comp_def, Complex.cpow_neg, Complex.cpow_ofNat, inv_pow] using h
  have hL : H2 := OMA.P_oeis_a030204_R1_H2.h2_proved
  change ∀ j : Fin 3, Tendsto (primeProduct (lf j)) atTop
    (𝓝 (if j.val = 0 then (∫ x : ℝ in 0..1, (1 + x ^ 2)⁻¹)
      else if j.val = 1 then (∫ x : ℝ in 0..1, (1 - x ^ 2) / (1 + x ^ 4))
      else (∫ x : ℝ in 0..1, (1 + x ^ 2) / (1 + x ^ 4)))) at hL
  have A : Tendsto (primeProduct (lf 0)) atTop (𝓝 (∫ x : ℝ in 0..1, (1 + x ^ 2)⁻¹)) := by simpa using hL 0
  have B : Tendsto (primeProduct (lf 1)) atTop (𝓝 (∫ x : ℝ in 0..1, (1 - x ^ 2) / (1 + x ^ 4))) := by simpa using hL 1
  have D : Tendsto (primeProduct (lf 2)) atTop (𝓝 (∫ x : ℝ in 0..1, (1 + x ^ 2) / (1 + x ^ 4))) := by
    simpa [Fin.val_ofNat] using hL 2
  have hx := ((A.mul B).mul D).div zeta_limit (by positivity)
  have he := Filter.Tendsto.const_mul (16 / 3 : ℝ) hx
  rw [eval4, eval8, evalm8] at he
  have hv : (16 / 3 : ℝ) * (π / 4 * (Real.log (1 + Real.sqrt 2) / Real.sqrt 2) *
      (π / (2 * Real.sqrt 2)) / (π ^ 2 / 6)) = 2 * Real.log (1 + Real.sqrt 2) := by
    field_simp [Real.pi_ne_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hv] at he
  refine ⟨2 * Real.log (1 + Real.sqrt 2), oma_root_solution, ?_⟩
  refine he.congr fun n => ?_
  exact congr_arg ((16 / 3 : ℝ) * ·) (product_eq n).symm

end OMA.P_oeis_a030204_R1_H1

theorem OMA.solution : OMA.R_oeis_a030204_R1.H1 :=
  OMA.P_oeis_a030204_R1_H1.h1_proved
