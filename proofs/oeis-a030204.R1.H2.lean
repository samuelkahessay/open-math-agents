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

theorem OMA.solution : OMA.R_oeis_a030204_R1.H2 :=
  OMA.P_oeis_a030204_R1_H2.h2_proved
