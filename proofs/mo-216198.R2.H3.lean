import OMAReductions.R_mo_216198_R2

-- Adapted from the Apache-2.0 merged proof proofs/mo-216198.lean.

namespace MO216198

open OMA.S_mo_216198

section Helpers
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


end Helpers

section NewmanPNT

open Filter MeasureTheory Finset Complex
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real ComplexOrder


/-! ### Part 3.1: Rectangle Contour Integrals and Cauchy Formula for `F(z) / z` -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, b] × [c, d]`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Elementary real integral `∫ t in u..v, c / (t^2 + c^2) = arctan(v / c) - arctan(u / c)` for `c > 0`. -/
lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ t : ℝ in u..v, c / (t ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.arctan (x / c)) (c / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) t := by
      simpa using (hasDerivAt_id t).div_const c
    have h2 := h1.arctan
    refine h2.congr_deriv ?_
    have hc0 : c ≠ 0 := hc.ne'
    have hpos : (t / c) ^ 2 + 1 ≠ 0 := by positivity
    have hpos2 : t ^ 2 + c ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ => c / (t ^ 2 + c ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable u v)

/-- Odd integral `∫ t in (-R)..R, t / (t^2 + c^2) = 0`. -/
lemma integral_odd_div_sq_add_sq {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ t : ℝ in (-R)..R, t / (t ^ 2 + c ^ 2) = 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
      (t / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * t) t := by
      have hadd := (hasDerivAt_pow 2 t).add (hasDerivAt_const t (c ^ 2))
      refine hadd.congr_deriv ?_; ring
    have h2 := (h1.log (by positivity)).div_const 2
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous (fun t : ℝ => t / (t ^ 2 + c ^ 2)) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable (-R) R)]
  simp

/-- Exact boundary integral of `z⁻¹` around `[a, b] × [-R, R]` containing `0` equals `2πi`. -/
lemma rectIntegral_inv {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  -- Top minus bottom: ∫ x in a..b, (1/(x - iR) - 1/(x + iR)) dx = 2i ∫ x in a..b, R / (x^2 + R^2) dx
  have hcont_bot : Continuous (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hcont_top : Continuous (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_bot.intervalIntegrable a b)
      (hcont_top.intervalIntegrable a b)]
    have hpt : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 * I) * (((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ)) := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      field_simp [h1, h2, h3]
      ring_nf
      rw [show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hR a b]
  -- Right vertical side: I * ∫ y in (-R)..R, 1/(b + i y) dy = 2i * arctan(R / b)
  have hright : I * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) := by
    have hpt : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I)⁻¹ =
        (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : ((y : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + b ^ 2).ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => by positivity))
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const) (fun y => by positivity)))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_div_sq_add_sq hb (-R) R,
      integral_odd_div_sq_add_sq hb R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  -- Left vertical side: -I * ∫ y in (-R)..R, 1/(a + i y) dy = 2i * arctan(R / (-a))
  have hleft : -(I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹)) =
      2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ) := by
    have hna : 0 < -a := neg_pos.mpr ha
    have hpt : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I)⁻¹ =
        -((( (-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by nlinarith : (0 : ℝ) < a ^ 2 + y ^ 2).ne'
      push_cast
      rw [neg_sq, add_comm ((y : ℂ) ^ 2)]
      field_simp [h1, h2]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => -((((-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne'))).neg
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const)
          (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne')))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hna (-R) R, integral_odd_div_sq_add_sq hna R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  have hsum_atan : (Real.arctan (b / R) - Real.arctan (a / R)) + Real.arctan (R / b) +
      Real.arctan (R / (-a)) = Real.pi := by
    have h1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos hb hR)
      rw [inv_div] at hinv; linarith
    have h2 : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
      rw [inv_div] at hinv; linarith
    have h3 : -Real.arctan (a / R) = Real.arctan ((-a) / R) := by
      rw [neg_div, Real.arctan_neg]
    linarith
  rw [hhoriz, sub_eq_add_neg, add_assoc, hright, hleft]
  have hcomb : 2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) +
      (2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) + 2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ)) =
      2 * I * (((Real.arctan (b / R) - Real.arctan (a / R) + Real.arctan (R / b) +
        Real.arctan (R / (-a)) : ℝ) : ℂ)) := by push_cast; ring
  rw [hcomb, hsum_atan]
  ring

/-- Cauchy integral formula on a rectangle `[a, b] × [-R, R]` around `0` for `F(z) / z`,
using only `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` + `rectIntegral_inv`. -/
lemma rectIntegral_div_eq_two_pi_I_mul {F : ℂ → ℂ} {U : Set ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : Set.Icc a b ×ℂ Set.Icc (-R) R ⊆ U) :
    rectIntegral (fun z : ℂ => F z / z) a b (-R) R = 2 * (Real.pi : ℂ) * I * F 0 := by
  have h0U : (0 : ℂ) ∈ U := hrect ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp; linarith, by simp [hR.le]⟩⟩
  have hF0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (hU.mem_nhds h0U)
  let φ : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else (F z - F 0) / z
  have hφ_cont : ContinuousOn φ (Set.uIcc a b ×ℂ Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -R ≤ R)]
    intro z hz
    have hzU : z ∈ U := hrect hz
    by_cases hz0 : z = 0
    · subst hz0
      have hlim : Tendsto (fun w : ℂ => (F w - F 0) / (w - 0)) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hF0.hasDerivAt).congr fun w => by
          simp [smul_eq_mul, div_eq_inv_mul]
      have hlim' : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := by
        simp only [φ, ↓reduceIte]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
        simp [hw]
      exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
    · have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hU.mem_nhds hzU)
      have hcont_div : ContinuousAt (fun w : ℂ => (F w - F 0) / w) z :=
        (hFz.continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have hev : φ =ᶠ[𝓝 z] fun w : ℂ => (F w - F 0) / w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [φ, hw]
      exact (hcont_div.congr hev.symm).continuousWithinAt
  have hφ_diff : ∀ x ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-R) R) (max (-R) R) \ {0},
      DifferentiableAt ℂ φ x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.2
    have hx_rect : x ∈ Set.Icc a b ×ℂ Set.Icc (-R) R := by
      have hmin1 : min a b = a := min_eq_left (by linarith)
      have hmax1 : max a b = b := max_eq_right (by linarith)
      have hmin2 : min (-R) R = -R := min_eq_left (by linarith)
      have hmax2 : max (-R) R = R := max_eq_right (by linarith)
      rw [hmin1, hmax1, hmin2, hmax2] at hx
      exact ⟨⟨hx.1.1.1.le, hx.1.1.2.le⟩, ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩
    have hFx : DifferentiableAt ℂ F x := hF.differentiableAt (hU.mem_nhds (hrect hx_rect))
    have hd : DifferentiableAt ℂ (fun w : ℂ => (F w - F 0) / w) x :=
      (hFx.sub (differentiableAt_const _)).div differentiableAt_id hx_ne
    have hev : φ =ᶠ[𝓝 x] fun w : ℂ => (F w - F 0) / w := by
      filter_upwards [isOpen_ne.mem_nhds hx_ne] with w hw
      simp [φ, hw]
    exact hd.congr_of_eventuallyEq hev
  have hrect_zero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    φ ((a : ℂ) + ((-R : ℝ) : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) {0} (Set.countable_singleton 0)
    (by simpa using hφ_cont) (by simpa using hφ_diff)
  have hφ_rect0 : rectIntegral φ a b (-R) R = 0 := by
    simpa [rectIntegral, smul_eq_mul] using hrect_zero
  -- Compare rectIntegral φ with rectIntegral (F / z) - F 0 * rectIntegral (z⁻¹)
  have hcont_F : ContinuousOn F (Set.Icc a b ×ℂ Set.Icc (-R) R) :=
    hF.continuousOn.mono hrect
  have hside_bot : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
      F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_top : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + (R : ℂ) * I) =
      F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
      F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + (R : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_right : ∀ y ∈ Set.uIcc (-R) R, φ ((b : ℂ) + (y : ℂ) * I) =
      F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I) -
      F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_left : ∀ y ∈ Set.uIcc (-R) R, φ ((a : ℂ) + (y : ℂ) * I) =
      F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I) -
      F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hint_side : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc a b) →
      IntervalIntegrable g₁ volume a b := fun g₁ hg => hg.intervalIntegrable
  have hint_vert : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc (-R) R) →
      IntervalIntegrable g₁ volume (-R) R := fun g₁ hg => hg.intervalIntegrable
  have hc_bot_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_bot_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_top_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_top_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_right_F : ContinuousOn (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_right_inv : ContinuousOn (fun y : ℝ => F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hc_left_F : ContinuousOn (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_left_inv : ContinuousOn (fun y : ℝ => F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hsplit : rectIntegral φ a b (-R) R =
      rectIntegral (fun z : ℂ => F z / z) a b (-R) R - F 0 * rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R := by
    unfold rectIntegral
    rw [intervalIntegral.integral_congr hside_bot, intervalIntegral.integral_congr hside_top,
      intervalIntegral.integral_congr hside_right, intervalIntegral.integral_congr hside_left,
      intervalIntegral.integral_sub (hint_side _ hc_bot_F) (hint_side _ hc_bot_inv),
      intervalIntegral.integral_sub (hint_side _ hc_top_F) (hint_side _ hc_top_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_right_F) (hint_vert _ hc_right_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_left_F) (hint_vert _ hc_left_inv),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit, rectIntegral_inv ha hb hR] at hφ_rect0
  linear_combination hφ_rect0

/-! ### Part 3.2: Rectangle-Only Newman Tauberian Theorem -/

/-- Entire truncated Laplace transform `g_T(z) = ∫ t in 0..T, h(t) * exp(-z * t)`. -/
lemma differentiable_truncated_laplace {h : ℝ → ℝ} {M : ℝ}
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hrew : (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun z : ℂ => ∫ t : ℝ, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) ∂μ := by
    ext z; exact intervalIntegral.integral_of_le hT
  rw [hrew]
  let B : ℝ := T * max M 0 * Real.exp ((‖z₀‖ + 1) * T)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z t => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t => -(t : ℂ) * (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      have hbdd : ∀ᵐ t ∂μ, ‖(h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))‖ ≤
          max M 0 * Real.exp (‖z₀‖ * T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
          have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
          rw [h1]
          have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (Complex.abs_re_le_norm z₀)
          calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
            _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        exact mul_le_mul (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (le_max_right _ _)
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) μ :=
        ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd)
    (((Complex.continuous_ofReal.measurable.neg.mul
        (Complex.continuous_ofReal.measurable.comp hh_meas)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [h1]
        have h2 : -z.re ≤ ‖z₀‖ + 1 := le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm z)) hz_norm
        calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      dsimp [B]
      exact mul_le_mul (mul_le_mul ht.2 (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
        (abs_nonneg _) hT) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (h t : ℂ)
      refine h2.congr_deriv ?_; ring)
  exact hres.2.differentiableAt

/-- Key kernel bound on the horizontal sides `y = ±R` of `[-R, R] × [-R, R]`:
`‖1 + (x + y * I)^2 / R^2‖ ≤ 3 * |x| / R` when `|y| = R` and `|x| ≤ R`. -/
lemma norm_newman_kernel_horiz {x y R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (hy : y ^ 2 = R ^ 2) :
    ‖(1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R := by
  have hrew : (1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2) =
      (((x : ℂ) / (R : ℂ)) * (((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hyC : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
    field_simp
    ring_nf
    rw [Complex.I_sq, hyC]
    ring
  rw [hrew, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hR.le]
  have hsec : ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖ ≤ 3 := by
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR]
    calc ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
        ≤ ‖(x : ℂ) / (R : ℂ)‖ + ‖2 * ((y : ℂ) / (R : ℂ)) * I‖ := norm_add_le _ _
      _ = |x| / R + 2 * (|y| / R) := by
          rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
          norm_num
      _ ≤ 1 + 2 * 1 := by
          rw [hyabs, div_self hR.ne']
          linarith [div_le_one_of_le₀ hx hR.le]
      _ = 3 := by norm_num
  calc |x| / R * ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
      ≤ |x| / R * 3 := mul_le_mul_of_nonneg_left hsec (by positivity)
    _ = 3 * |x| / R := by ring

/-- Tail Laplace bound on `Re(z) > 0`: `‖(g z - g_T z) * exp(T z)‖ ≤ M / z.re`. -/
lemma norm_laplace_tail_le {h : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) *
      Complex.exp ((T : ℂ) * z)‖ ≤ M / z.re := by
  have hint_Ioi : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul M
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hh_bound t ht.le) (Real.exp_pos _).le
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases hle : t ≤ T; exact Or.inl ⟨ht, hle⟩; exact Or.inr (lt_of_not_ge hle)
    · rintro (h | h); exact h.1; exact lt_of_le_of_lt hT h
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h1.2 h2
  have hsub_eq : g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) =
      ∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [hg z hz, intervalIntegral.integral_of_le hT, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
      add_sub_cancel_left]
  rw [hsub_eq, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hint_T : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi T) volume :=
    hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  have hdom_T : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul M
  have hnorm_le : ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
    calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t in Set.Ioi T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, M * Real.exp (-z.re * t) := by
          refine setIntegral_mono_on hint_T.norm hdom_T measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t (le_trans hT ht.le)) (Real.exp_pos _).le
      _ = M * ∫ t in Set.Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
      _ = M * (-Real.exp (-z.re * T) / (-z.re)) := by
          rw [integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
      _ = M * Real.exp (-z.re * T) / z.re := by ring
  calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
    _ = M / z.re := by rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]

/-- Left half-plane bound for the truncated Laplace transform:
for `z.re < 0`, `‖g_T(z) * exp(T z)‖ ≤ M / (-z.re)`. -/
lemma norm_truncated_laplace_left_le {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖(∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) *
      Complex.exp ((T : ℂ) * z)‖ ≤ M / (-z.re) := by
  have hint : IntervalIntegrable (fun t : ℝ => ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioc 0 T)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤ M * Real.exp (-z.re * T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (t : ℂ)).re = -z.re * t by simp]
      exact mul_le_mul (hh_bound t ht.1.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
        (Real.exp_pos _).le hM
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd).norm)
  rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hnorm_le : ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hdom_cont : Continuous (fun t : ℝ => M * Real.exp (-z.re * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
          refine intervalIntegral.integral_mono_on hT hint (hdom_cont.intervalIntegrable 0 T) fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t ht.1) (Real.exp_pos _).le
      _ = M * ∫ t : ℝ in (0 : ℝ)..T, Real.exp (-z.re * t) := intervalIntegral.integral_const_mul _ _
      _ = M * ((Real.exp (-z.re * T) - Real.exp (-z.re * 0)) / (-z.re)) := by
          congr 1
          have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-z.re * x) / (-z.re))
              (Real.exp (-z.re * t)) t := by
            intro t
            have h1 : HasDerivAt (fun x : ℝ => -z.re * x) (-z.re) t := by
              have := (hasDerivAt_id t).const_mul (-z.re)
              refine this.congr_deriv ?_; ring
            have h2 := h1.exp.div_const (-z.re)
            refine h2.congr_deriv ?_
            have hne : -z.re ≠ 0 := by linarith
            exact mul_div_cancel_right₀ _ hne
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T),
            ← sub_div]
      _ = M * (Real.exp (-z.re * T) - 1) / (-z.re) := by simp [mul_div_assoc]
  calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by
        have hexp1 : Real.exp (-z.re * T) * Real.exp (T * z.re) = 1 := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero]
        calc (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re)
            = M / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re) - Real.exp (T * z.re)) := by ring
          _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by rw [hexp1]
    _ ≤ M / (-z.re) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM (by linarith))
        linarith [Real.exp_pos (T * z.re)]
    _ = M / (-z.re) := mul_one _

/-- Helper: bound the right-half contour integral of `(g - g_T) * kern / z` by `12 * M / R`. -/
lemma newman_right_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc 0 R))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + (R : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc 0 R)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
    ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern Φd
  have hΦd_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φd ((x : ℂ) + (y : ℂ) * I)) (Set.Icc 0 R) →
      ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hx0 : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / x := by
        have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hx0)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_pos hx0]; exact hx.2.le) hy
      rw [abs_of_pos hx0] at h2
      have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [Φd, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / x) * (3 * x / R)) / R := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by field_simp [hx0.ne', hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (0 : ℝ) R] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR_pos.ne]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le hR_pos.le] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp
  have h1_bot := hΦd_horiz (-R) (by ring) hc_bot
  have h2_top := hΦd_horiz R rfl hc_top
  have h3_right : ‖I * ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := (R : ℂ) + (y : ℂ) * I
          have hz_re : z.re = R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_of_pos hR_pos] at this
          have htail : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hR_pos)
            rwa [hz_re] at hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φd, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖
      ≤ ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := by
          linarith [norm_sub_le (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
            (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))]
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- Helper: bound the left-half contour integral of `g_T * kern / z` by `12 * M / R`. -/
lemma newman_leftT_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) 0))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) 0)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let ΦT : ℂ → ℂ := fun z => gT z * kern z / z
    ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern ΦT
  have hΦT_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) →
      ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hnx : 0 < -x := neg_pos.mpr hx.2
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / (-x) := by
        have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; exact hx.2)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_neg hx.2]; linarith [hx.1]) hy
      rw [abs_of_neg hx.2] at h2
      have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [ΦT, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / (-x)) * (3 * (-x) / R)) / R :=
            div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by
            have hx_ne : x ≠ 0 := hx.2.ne
            field_simp [hx_ne, hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (-R) (0 : ℝ)] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith : (-R : ℝ) ≠ 0)]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp
  have h4_bot := hΦT_horiz (-R) (by ring) hc_bot
  have h5_top := hΦT_horiz R rfl hc_top
  have h6_left : ‖I * ∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
          have hz_re : z.re = -R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hR_pos] at this
          have htail : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; linarith)
            rw [hz_re, neg_neg] at hraw
            exact hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [ΦT, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
      ≤ ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
          have := norm_add_le (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
            (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))
          rw [norm_neg] at this; linarith
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- **Newman's Tauberian Theorem** proved via rectangle contours only:
if `h : ℝ → ℝ` is measurable and bounded on `[0, ∞)` and its Laplace transform extends
holomorphically to an open neighborhood `U` of `{z | 0 ≤ z.re}`, then `∫_0^T h(t) dt → g(0)`. -/
theorem newman_tauberian_rect {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_holo : DifferentiableOn ℂ g U)
    (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick R ≥ 1 large enough that 24 * M / (2 * π * R) < ε / 2
  let R : ℝ := max 1 (24 * M / (Real.pi * ε) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_big : 24 * M / R < Real.pi * ε := by
    have hgt : 24 * M / (Real.pi * ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hgt
    rw [div_lt_iff₀ hR_pos]; linarith
  -- By compactness of {0} × [-R, R] ⊆ U, pick δ ∈ (0, 1] such that [-δ, R] × [-R, R] ⊆ U
  let Kvert : Set ℂ := ({0} : Set ℝ) ×ℂ Set.Icc (-R) R
  have hKvert_compact : IsCompact Kvert := isCompact_singleton.reProdIm isCompact_Icc
  have hKvert_sub : Kvert ⊆ U := fun z hz => hU_sub (by simp [Kvert] at hz; exact hz.1.ge)
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hKvert_compact.exists_thickening_subset_open hU hKvert_sub
  let δ : ℝ := min 1 (min R (δ₀ / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_R : δ ≤ R := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(0 : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩)
      · exact ⟨by simp, by simpa using hz.2⟩
      · have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
          rw [dist_eq_norm]
          have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_neg hre]
        linarith [hz.1.1]
  -- Continuous bound B_g on ‖g z‖ over the compact left box [-δ, 0] × [-R, R]
  let BoxL : Set ℂ := Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R
  have hBoxL_sub : BoxL ⊆ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hR_pos.le⟩, hz.2⟩
  have hBoxL_compact : IsCompact BoxL := isCompact_Icc.reProdIm isCompact_Icc
  have hg_cont_box : ContinuousOn (fun z : ℂ => ‖g z‖) BoxL :=
    (hg_holo.continuousOn.mono (Set.Subset.trans hBoxL_sub hrect_sub)).norm
  obtain ⟨Bg, hBg⟩ := hBoxL_compact.exists_bound_of_continuousOn hg_cont_box
  let B : ℝ := max Bg 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hBg' : ∀ z ∈ BoxL, ‖g z‖ ≤ B := fun z hz => by
    have := hBg z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  -- Compute constant C_L for the left g-integrals so total left g-error ≤ C_L * (exp(-T δ) + 1 / T)
  let Kleft : ℝ := B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * (2 * R)
  let Khoriz : ℝ := 2 * (3 * B / R)
  have hKleft_nn : 0 ≤ Kleft := by positivity
  have hKhoriz_nn : 0 ≤ Khoriz := by positivity
  -- Choose T₀ ≥ 1 large enough that Kleft * exp(-T δ) + Khoriz / T < π * ε
  have hlim_left : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ) + Khoriz / T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ => Real.exp (-T * δ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.atTop_mul_const hδ_pos tendsto_id)).congr
            fun T => by simp [neg_mul])
      simpa using hexp.const_mul Kleft
    have h2 : Tendsto (fun T : ℝ => Khoriz / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_left) (Real.pi * ε) (by positivity)
  refine ⟨max 1 T₁, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by linarith
  have hleft_small : Kleft * Real.exp (-T * δ) + Khoriz / T < Real.pi * ε := by
    have h := hT₁ T (le_trans (le_max_right _ _) hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Define g_T and the two holomorphic products F_g, F_T
  let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_truncated_laplace hh_meas hh_bound hT_pos.le
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) := by
    dsimp [gT]; simp
  let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
  have hkern_diff : Differentiable ℂ kern :=
    (differentiable_const _ |>.mul differentiable_id |>.cexp).mul
      ((differentiable_const _).add ((differentiable_id.pow 2).div_const _))
  have hkern0 : kern 0 = 1 := by simp [kern]
  let Fg : ℂ → ℂ := fun z => g z * kern z
  let FT : ℂ → ℂ := fun z => gT z * kern z
  have hFg_diff : DifferentiableOn ℂ Fg U := hg_holo.mul hkern_diff.differentiableOn
  have hFT_diff : DifferentiableOn ℂ FT Set.univ := (hgT_diff.mul hkern_diff).differentiableOn
  -- Apply Cauchy rectangle formula to Fg on [-δ, R] × [-R, R] and FT on [-R, R] × [-R, R]
  have hC_g := rectIntegral_div_eq_two_pi_I_mul (F := Fg) (U := U) (a := -δ) (b := R) (R := R)
    (by linarith) hR_pos hR_pos hU hFg_diff hrect_sub
  have hC_T := rectIntegral_div_eq_two_pi_I_mul (F := FT) (U := Set.univ) (a := -R) (b := R) (R := R)
    (by linarith) hR_pos hR_pos isOpen_univ hFT_diff (Set.subset_univ _)
  have hFg0 : Fg 0 = g 0 := by simp [Fg, hkern0]
  have hFT0 : FT 0 = gT 0 := by simp [FT, hkern0]
  rw [hFg0] at hC_g
  rw [hFT0] at hC_T
  -- Subtract the two rectangle formulas and split horizontal integrals at x = 0!
  let Φg : ℂ → ℂ := fun z => Fg z / z
  let ΦT : ℂ → ℂ := fun z => FT z / z
  let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
  have hΦd_eq : ∀ z : ℂ, Φg z - ΦT z = Φd z := fun z => by dsimp [Φg, ΦT, Φd, Fg, FT]; ring
  have hcont_Φg_bot : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_top : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_bot : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_top : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_right : ContinuousOn (fun y : ℝ => Φg ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp; linarith, by simp⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_right : ContinuousOn (fun y : ℝ => ΦT ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_Φg_left : ContinuousOn (fun y : ℝ => Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_left : ContinuousOn (fun y : ℝ => ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  -- Split horizontal integrals at x = 0 and combine right halves!
  have h2pi_eq : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
      (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
       (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))) +
      ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
       I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) := by
    have hsub_C : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectIntegral Φg (-δ) R (-R) R - rectIntegral ΦT (-R) R (-R) R := by
      rw [mul_sub, hC_g, hC_T]
    rw [hsub_C]
    unfold rectIntegral
    have hsplit_g_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_g_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hcomb_bot : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_top : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + (R : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + (R : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_right : (∫ y : ℝ in (-R)..R, Φg ((R : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ΦT ((R : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_right.intervalIntegrable_of_Icc (by linarith))
        (hcont_ΦT_right.intervalIntegrable_of_Icc (by linarith))]
      exact intervalIntegral.integral_congr fun y _ => hΦd_eq _
    rw [hsplit_g_bot, hsplit_g_top, hsplit_T_bot, hsplit_T_top, ← hcomb_bot, ← hcomb_top, ← hcomb_right]
    ring
  -- Now bound the 3 groups using our helpers!
  have hA : ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_right_piece_bound hM hR_pos hT_pos hh_meas hh_bound hg_lap
      (by
        have h1 := hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
      (by
        have h1 := hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
  have hB_est : ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_leftT_piece_bound hM hR_pos hT_pos hh_meas hh_bound
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Pieces 7 & 8: Left horizontal sides (-δ..0 at y = ±R) for Φg: each ≤ (3 * B / R) / T
  have hΦg_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) →
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖ ≤ (3 * B / R) / T := by
    intro y hy hc
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR_pos]
    have hdom_cont : Continuous (fun x : ℝ => (3 * B / R) * Real.exp (T * x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), ‖Φg ((x : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), (3 * B / R) * Real.exp (T * x) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hc.norm.intervalIntegrable_of_Icc (by linarith))
            (hdom_cont.intervalIntegrable (-δ) 0) fun x hx => ?_
          set z : ℂ := (x : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simpa [z] using hx, by
            have hz_im : z.im = y := by simp [z]
            exact Set.mem_Icc.mpr (by rw [hz_im]; exact abs_le.mp hyabs.le)⟩
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_im_le_norm z
            simpa [z, hyabs] using this
          have hx_abs : |x| ≤ R := by rw [abs_of_nonpos hx.2]; linarith [hx.1, hδ_le_R]
          have hkern : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
            norm_newman_kernel_horiz hR_pos hx_abs hy
          have hkern3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 :=
            le_trans hkern (by
              have : |x| / R ≤ 1 := div_le_one_of_le₀ hx_abs hR_pos.le
              linarith [show 3 * |x| / R = 3 * (|x| / R) by ring])
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * x by simp [z]]
          calc ‖g z‖ * Real.exp (T * x) * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (T * x) * 3) / R :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hkern3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = (3 * B / R) * Real.exp (T * x) := by ring
      _ = (3 * B / R) * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) :=
          intervalIntegral.integral_const_mul _ _
      _ = (3 * B / R) * ((1 - Real.exp (T * (-δ))) / T) := by
          congr 1
          have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
            intro x
            have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
              have := (hasDerivAt_id x).const_mul T
              refine this.congr_deriv ?_; ring
            refine (h1.exp.div_const T).congr_deriv ?_
            exact mul_div_cancel_right₀ _ hT_pos.ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-δ) 0),
            ← sub_div, mul_zero, Real.exp_zero]
      _ ≤ (3 * B / R) * (1 / T) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hT_pos.le) (by positivity)
          linarith [Real.exp_pos (T * (-δ))]
      _ = (3 * B / R) / T := by ring
  have h7_bot : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz (-R) (by ring) (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
  have h8_top : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz R rfl (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Piece 9: Left vertical side (x = -δ, y ∈ [-R, R]) for Φg: ≤ Kleft * exp(-T * δ)
  have h9_left : ‖I * ∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      Kleft * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ)) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simp [z, hδ_pos.le], ⟨by simpa [z] using hy.1.le, by simpa [z] using hy.2⟩⟩
          have hz_re : z.re = -δ := by simp [z]
          have hz_norm : δ ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hδ_pos] at this
          have hk_le : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by
            have hzsq : ‖z‖ ^ 2 ≤ δ ^ 2 + R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = -T * δ by simp [z]]
          calc ‖g z‖ * Real.exp (-T * δ) * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (-T * δ) * (1 + (δ ^ 2 + R ^ 2) / R ^ 2)) / δ :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hk_le (norm_nonneg _) (by positivity)) hδ_pos hz_norm
            _ = B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ) := by ring
      _ = Kleft * Real.exp (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          dsimp [Kleft]; ring
  -- Combine all 3 groups!
  have htot : 2 * Real.pi * ‖g 0 - gT 0‖ < 2 * Real.pi * ε := by
    have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [← hnorm_lhs, h2pi_eq]
    have hC_est : ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        Kleft * Real.exp (-T * δ) + Khoriz / T := by
      calc _ ≤ ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              linarith [norm_sub_le (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
                (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))]
        _ ≤ (3 * B / R) / T + (3 * B / R) / T + Kleft * Real.exp (-T * δ) := by linarith
        _ = Kleft * Real.exp (-T * δ) + Khoriz / T := by dsimp [Khoriz]; ring
    calc _ ≤ 12 * M / R + 12 * M / R + (Kleft * Real.exp (-T * δ) + Khoriz / T) := by
          have h1 := norm_add_le
            (((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
             (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
              (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))))
            ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
             I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
          have h2 := norm_add_le
            ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)))
            (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
             (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
          linarith
      _ < Real.pi * ε + Real.pi * ε := by
          have h24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
          linarith
      _ = 2 * Real.pi * ε := by ring
  rw [dist_eq_norm, ← hgT0, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-! ### Part 3.3: Prime Number Theorem in Residue Class `3 mod 4` and `ψ_a(x) / x → 1/2` -/

end NewmanPNT

end MO216198

namespace OMA.P_mo_216198_R2_H3

open OMA.S_mo_216198 OMA.R_mo_216198_R2 Filter MeasureTheory Finset Complex
open scoped BigOperators Topology ArithmeticFunction Real

private def chi4C : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi4C_apply (n : ℕ) : chi4C (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl

private lemma chi4C_ne_one : chi4C ≠ 1 := by
  intro h
  have h3 : chi4C (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := by rw [h]
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h3
  have hval : chi4C (3 : ZMod 4) = (-1 : ℂ) := by
    change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℂ) = -1
    norm_num [ZMod.χ₄]
  rw [hval] at h3
  norm_num at h3

private lemma chi4_val (k : ℕ) :
    ((ZMod.χ₄ (k : ZMod 4) : ℤ) : ℝ) =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  have hm : (k : ZMod 4) = ((k % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod k 4).symm
  rw [hm]
  have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases h : k % 4 <;> norm_num [ZMod.χ₄]

private lemma sum_chi4_div_eq_leibniz (D : ℕ) :
    (∑ d ∈ Finset.Ioc 0 D, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) / d) =
      ∑ k ∈ Finset.range ((D + 1) / 2), (-1 : ℝ) ^ k / (2 * k + 1) := by
  induction D with
  | zero => simp
  | succ m ih =>
    have hIoc : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih, chi4_val]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      have hmod : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 2 := by omega
      rw [hdiv]
      rcases hmod with h | h <;> simp [h]
    · have hdiv : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have hr_eq : (m + 1) / 2 = r := by omega
      rw [hdiv, Finset.sum_range_succ, hr_eq]
      have hcast : ((m + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
      rw [hcast]
      rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hmod : (m + 1) % 4 = 1 := by omega
        have hpow : (-1 : ℝ) ^ r = 1 := by rw [ht, ← two_mul, pow_mul]; norm_num
        simp [hmod, hpow, add_comm]
      · have hmod : (m + 1) % 4 = 3 := by omega
        have hpow : (-1 : ℝ) ^ r = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
        simp [hmod, hpow, add_comm]

private lemma LFunction_chi4C_one :
    DirichletCharacter.LFunction chi4C 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi4C n / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction chi4C 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun N : ℕ => 2 * (4 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact MO216198.norm_sum_char_div_sub_LFunction_one_le chi4C chi4C_ne_one N hN
  have h2_real : Tendsto (fun D : ℕ => ∑ d ∈ Finset.Ioc 0 D, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) / d)
      atTop (𝓝 (Real.pi / 4)) := by
    have hhalf : Tendsto (fun D : ℕ => (D + 1) / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b => ⟨2 * b, fun D hD => by omega⟩
    exact (Real.tendsto_sum_pi_div_four.comp hhalf).congr fun D => (sum_chi4_div_eq_leibniz D).symm
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, chi4C n / (n : ℂ))
      atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h2_real).congr fun N => ?_
    have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext k; simp; omega
    rw [Function.comp_apply, hI, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [chi4C_apply, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  exact tendsto_nhds_unique h1 h2

private def w (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)

private lemma abs_w_le_one (d : ℕ) : |w d| ≤ 1 := by
  dsimp [w]
  rw [Int.cast_mul, abs_mul]
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    have h1 : |ArithmeticFunction.moebius d| ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    exact_mod_cast h1
  have hc : |((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)| ≤ 1 := by
    rw [chi4_val]; split_ifs <;> norm_num
  nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
    abs_nonneg ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)]

private lemma w_zero : w 0 = 0 := by
  dsimp [w]
  rw [ArithmeticFunction.map_zero, zero_mul, Int.cast_zero]

private lemma LSeries_w_eq_inv_LFunction {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (w n : ℂ)) s = (DirichletCharacter.LFunction chi4C s)⁻¹ := by
  let Waf : ArithmeticFunction ℂ := {
    toFun := fun n => (w n : ℂ)
    map_zero' := by change (w 0 : ℂ) = 0; rw [w_zero]; exact Complex.ofReal_zero
  }
  let Caf : ArithmeticFunction ℂ := {
    toFun := fun n => if n = 0 then 0 else chi4C n
    map_zero' := by simp
  }
  have hWaf (k : ℕ) : Waf k = (w k : ℂ) := rfl
  have hCaf (k : ℕ) : Caf k = if k = 0 then 0 else chi4C k := rfl
  have hmul : Waf * Caf = 1 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply]
    have hterm : ∀ p ∈ n.divisorsAntidiagonal,
        Waf p.1 * Caf p.2 = chi4C n * (ArithmeticFunction.moebius p.1 : ℂ) := by
      intro p hp
      have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp2 : p.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; exact hn hprod.symm
      rw [hWaf, hCaf, if_neg hp2]
      dsimp only [w]
      have hcast : ((ArithmeticFunction.moebius p.1 * ZMod.χ₄ (p.1 : ZMod 4) : ℤ) : ℂ) =
          (ArithmeticFunction.moebius p.1 : ℂ) * chi4C p.1 := by
        rw [Int.cast_mul, chi4C_apply]
      have hcast' : (((ArithmeticFunction.moebius p.1 * ZMod.χ₄ (p.1 : ZMod 4) : ℤ) : ℝ) : ℂ) =
          ((ArithmeticFunction.moebius p.1 * ZMod.χ₄ (p.1 : ZMod 4) : ℤ) : ℂ) :=
        Complex.ofReal_intCast _
      rw [hcast', hcast, mul_assoc, ← map_mul, ← Nat.cast_mul, hprod, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hmz : (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ)) =
        if n = 1 then 1 else 0 := by
      have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
          (1 : ArithmeticFunction ℤ) n := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      have h2 : ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.1 *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) p.2 =
          ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.1 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp2 : p.2 ≠ 0 := by
          intro h0; have := (Nat.mem_divisorsAntidiagonal.mp hp).1; rw [h0, mul_zero] at this; exact hn this.symm
        simp [ArithmeticFunction.zeta_apply, hp2]
      rw [h2] at h1
      have h1c := congr_arg (fun z : ℤ => (z : ℂ)) h1
      push_cast at h1c
      split_ifs at h1c ⊢ <;> simpa using h1c
    rw [hmz]
    split_ifs with h1
    · subst h1; simp
    · simp
  have hWs : LSeriesSummable (fun n => Waf n) s := by
    refine LSeriesSummable_of_sum_norm_bigO (r := 1) ?_ zero_le_one hs
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖Waf k‖
        ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          dsimp [Waf]; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_w_le_one k
      _ = (n : ℝ) := by simp
  have hCs : LSeriesSummable (fun n => Caf n) s := by
    refine LSeriesSummable_of_sum_norm_bigO (r := 1) ?_ zero_le_one hs
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖Caf k‖
        ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          dsimp [Caf]; split_ifs
          · simp
          · exact chi4C.norm_le_one _
      _ = (n : ℝ) := by simp
  have hprod := ArithmeticFunction.LSeries_mul' hWs hCs
  rw [hmul] at hprod
  have hone : LSeries (fun n => (1 : ArithmeticFunction ℂ) n) s = 1 := by
    rw [LSeries, tsum_eq_single 1]
    · simp [LSeries.term]
    · intro n hn
      by_cases h0 : n = 0
      · simp [LSeries.term, h0]
      · simp [LSeries.term, h0, hn]
  have hCeq : LSeries (fun n => Caf n) s = DirichletCharacter.LFunction chi4C s := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi4C hs]
    exact LSeries_congr (fun {n} hn => by rw [hCaf, if_neg hn]) s
  have hLne : DirichletCharacter.LFunction chi4C s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4C (.inl chi4C_ne_one) hs.le
  rw [hone, hCeq] at hprod
  have hWeq : LSeries (fun n => Waf n) s = LSeries (fun n => (w n : ℂ)) s := rfl
  rw [← hWeq]
  exact eq_inv_of_mul_eq_one_left hprod.symm

private noncomputable def M (x : ℝ) : ℝ := ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, w d

private lemma abs_M_le (x : ℝ) (hx : 0 ≤ x) : |M x| ≤ x := by
  dsimp [M]
  calc |∑ d ∈ Finset.Icc 1 ⌊x⌋₊, w d|
      ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, |w d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun d _ => abs_w_le_one d
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

private lemma abs_M_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |M y - M x| ≤ (y - x) + 1 := by
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hsplit : Finset.Icc 1 ⌊y⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdiff : M y - M x = ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w d := by
    dsimp [M]; rw [hsplit, Finset.sum_union hdisj]; ring
  rw [hdiff]
  calc |∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, w d|
      ≤ ∑ d ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, |w d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (1 : ℝ) := Finset.sum_le_sum fun d _ => abs_w_le_one d
    _ = ((⌊y⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by simp
    _ = (⌊y⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by rw [Nat.cast_sub hfl]
    _ ≤ y - (x - 1) := by
          have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (hx.trans hxy)
          have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          linarith
    _ = (y - x) + 1 := by ring

private noncomputable def hFun (u : ℝ) : ℝ := M (Real.exp u) / Real.exp u

private lemma hFun_meas : Measurable hFun := by
  have hM : Measurable M := by
    have hnat : Measurable (fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, w d) := measurable_of_countable _
    exact hnat.comp Nat.measurable_floor
  exact (hM.comp Real.continuous_exp.measurable).div Real.continuous_exp.measurable

private lemma hFun_bound (u : ℝ) : |hFun u| ≤ 1 := by
  dsimp [hFun]
  have hp : 0 < Real.exp u := Real.exp_pos u
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  exact abs_M_le _ hp.le

private lemma tendsto_int_hFun :
    Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T, hFun u) atTop (𝓝 (4 / Real.pi)) := by
  let g : ℂ → ℂ := fun z => (DirichletCharacter.LFunction chi4C (z + 1))⁻¹ / (z + 1)
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunction chi4C (z + 1) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunction chi4C (z + 1) ≠ 0} :=
      isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction chi4C_ne_one).continuous.comp
        (continuous_id.add continuous_const))
    exact h1.inter h2
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hz1 : 1 ≤ (z + 1).re := by simp; exact hz_re
    refine ⟨?_, DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4C (.inl chi4C_ne_one) hz1⟩
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hg_holo : DifferentiableOn ℂ g U := by
    intro z hz
    have hshift : DifferentiableAt ℂ (fun x : ℂ => x + 1) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have hL : DifferentiableAt ℂ (fun x : ℂ => DirichletCharacter.LFunction chi4C (x + 1)) z :=
      DifferentiableAt.comp (f := fun x : ℂ => x + 1) z
        (DirichletCharacter.differentiable_LFunction chi4C_ne_one (z + 1)) hshift
    exact ((hL.inv hz.2).div hshift hz.1).differentiableWithinAt
  have hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (hFun u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs : 1 < s.re := by simp [s]; exact hz
    have hs0 : s ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(w k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n => ?_⟩
      rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      calc ∑ k ∈ Finset.Icc 1 n, ‖(w k : ℂ)‖
          ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_w_le_one k
        _ = (n : ℝ) := by simp
    have hL_int := LSeries_eq_mul_integral' (fun n => (w n : ℂ)) zero_le_one hs hO
    rw [LSeries_w_eq_inv_LFunction hs] at hL_int
    have hsubst : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (w k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
        ∫ u in Set.Ioi (0 : ℝ), (hFun u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
      have hcomp := MeasureTheory.integral_comp_exp_Ioi (a := (0 : ℝ))
        (g := fun t : ℝ => (M t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      rw [Real.exp_zero] at hcomp
      have hLHS : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (w k : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (M t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        dsimp [M]; push_cast; rfl
      rw [hLHS, ← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
      rw [Complex.real_smul, hcpow, Complex.ofReal_exp]
      dsimp [hFun]
      rw [Complex.ofReal_div, Complex.ofReal_exp]
      have hexp_comb : Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)) =
          (Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; simp only [s]; ring
      calc Complex.exp (u : ℂ) * ((M (Real.exp u) : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)))
          = (M (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))) := by ring
        _ = (M (Real.exp u) : ℂ) * ((Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ))) := by rw [hexp_comb]
        _ = (M (Real.exp u) : ℂ) / Complex.exp (u : ℂ) * Complex.exp (-z * (u : ℂ)) := by rw [div_eq_mul_inv]; ring
    rw [hsubst] at hL_int
    dsimp [g]
    exact (eq_div_of_mul_eq hs0 (by rw [mul_comm, ← hL_int])).symm
  have hnewman := MO216198.newman_tauberian_rect (h := hFun) (M := 1) zero_le_one
    hFun_meas (fun t _ => hFun_bound t) hU_open hU_sub hg_holo hg_lap
  have hg0 : g 0 = ((4 / Real.pi : ℝ) : ℂ) := by
    dsimp [g]
    rw [zero_add, div_one, LFunction_chi4C_one]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hg0] at hnewman
  have hre := (Complex.continuous_re.tendsto ((4 / Real.pi : ℝ) : ℂ)).comp hnewman
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun T => ?_
  change (∫ u : ℝ in (0 : ℝ)..T, (hFun u : ℂ)).re = ∫ u : ℝ in (0 : ℝ)..T, hFun u
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]

private lemma tendsto_hFun_zero : Tendsto hFun atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e : ℝ := min ε 1
  have he_pos : 0 < e := lt_min hε zero_lt_one
  have he_le1 : e ≤ 1 := min_le_right _ _
  have he_leε : e ≤ ε := min_le_left _ _
  let δ : ℝ := e / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by dsimp [δ]; linarith
  have hexp_le : Real.exp δ ≤ 1 + 2 * δ := by
    have hneg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h1m : 0 < 1 - δ := by linarith
    have hinv : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1m]
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos δ).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have hrat : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      rw [inv_le_comm₀ h1m (by positivity)]
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact hinv.trans hrat
  have hexp_le2 : Real.exp δ ≤ 2 := by linarith
  let I : ℝ → ℝ := fun T => ∫ u : ℝ in (0 : ℝ)..T, hFun u
  have hIdiff : Tendsto (fun T : ℝ => I (T + δ) - I T) atTop (𝓝 0) := by
    have hshift : Tendsto (fun T : ℝ => I (T + δ)) atTop (𝓝 (4 / Real.pi)) :=
      tendsto_int_hFun.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [sub_self] using hshift.sub tendsto_int_hFun
  have hIdiff_ev := Metric.tendsto_nhds.mp hIdiff (δ * (e / 4)) (by positivity)
  have hexp_ev := Real.tendsto_exp_atTop.eventually_ge_atTop (4 / e)
  filter_upwards [hIdiff_ev, hexp_ev, eventually_ge_atTop (0 : ℝ)] with T hIT hTx hT0
  have hint : ∀ a b : ℝ, IntervalIntegrable hFun volume a b := fun a b => by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      hFun_meas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Real.norm_eq_abs]; exact hFun_bound u
  have hIeq : I (T + δ) - I T = ∫ u : ℝ in T..(T + δ), hFun u := by
    dsimp [I]
    have := intervalIntegral.integral_add_adjacent_intervals (hint 0 T) (hint T (T + δ))
    linarith
  rw [Real.dist_eq, sub_zero] at hIT ⊢
  rw [hIeq] at hIT
  have h1_le : 1 ≤ (e / 4) * Real.exp T := by
    have := mul_le_mul_of_nonneg_left hTx he_pos.le
    have h4 : e * (4 / e) = 4 := by field_simp [he_pos.ne']
    linarith
  by_contra! hbig
  have hge : e ≤ |hFun T| := he_leε.trans hbig
  rcases le_abs.mp hge with hpos | hneg
  · have hlower : ∀ u ∈ Set.Icc T (T + δ), e / 4 ≤ hFun u := by
      intro u hu
      have hx0 : 0 < Real.exp T := Real.exp_pos T
      have hy0 : 0 < Real.exp u := Real.exp_pos u
      have hxy : Real.exp T ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
      have hy_le : Real.exp u ≤ (1 + 2 * δ) * Real.exp T := by
        calc Real.exp u ≤ Real.exp (T + δ) := Real.exp_le_exp.mpr hu.2
          _ = Real.exp δ * Real.exp T := by rw [Real.exp_add, mul_comm]
          _ ≤ (1 + 2 * δ) * Real.exp T := mul_le_mul_of_nonneg_right hexp_le hx0.le
      have hy_le2 : Real.exp u ≤ 2 * Real.exp T := by nlinarith
      have hMT : e * Real.exp T ≤ M (Real.exp T) := (le_div_iff₀ hx0).mp hpos
      have hdiff := (abs_le.mp (abs_M_sub_le hx0.le hxy)).1
      have hMu : (e / 2) * Real.exp T ≤ M (Real.exp u) := by
        have h2δ : 2 * δ = e / 4 := by dsimp [δ]; ring
        nlinarith
      dsimp [hFun]
      rw [le_div_iff₀ hy0]
      nlinarith
    have hint_ge : δ * (e / 4) ≤ ∫ u : ℝ in T..(T + δ), hFun u := by
      have hc : ∫ _u : ℝ in T..(T + δ), (e / 4 : ℝ) = δ * (e / 4) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint T (T + δ)) hlower
    linarith [(abs_lt.mp hIT).2]
  · have hupper : ∀ u ∈ Set.Icc T (T + δ), hFun u ≤ -(e / 4) := by
      intro u hu
      have hx0 : 0 < Real.exp T := Real.exp_pos T
      have hy0 : 0 < Real.exp u := Real.exp_pos u
      have hxy : Real.exp T ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
      have hy_le : Real.exp u ≤ (1 + 2 * δ) * Real.exp T := by
        calc Real.exp u ≤ Real.exp (T + δ) := Real.exp_le_exp.mpr hu.2
          _ = Real.exp δ * Real.exp T := by rw [Real.exp_add, mul_comm]
          _ ≤ (1 + 2 * δ) * Real.exp T := mul_le_mul_of_nonneg_right hexp_le hx0.le
      have hy_le2 : Real.exp u ≤ 2 * Real.exp T := by nlinarith
      have hMT : M (Real.exp T) ≤ -e * Real.exp T := (div_le_iff₀ hx0).mp (by dsimp [hFun] at hneg; linarith)
      have hdiff := (abs_le.mp (abs_M_sub_le hx0.le hxy)).2
      have hMu : M (Real.exp u) ≤ -(e / 2) * Real.exp T := by
        have h2δ : 2 * δ = e / 4 := by dsimp [δ]; ring
        nlinarith
      dsimp [hFun]
      rw [div_le_iff₀ hy0]
      nlinarith
    have hint_le : (∫ u : ℝ in T..(T + δ), hFun u) ≤ -(δ * (e / 4)) := by
      have hc : ∫ _u : ℝ in T..(T + δ), (-(e / 4) : ℝ) = -(δ * (e / 4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      exact intervalIntegral.integral_mono_on (by linarith) (hint T (T + δ)) intervalIntegrable_const hupper
    linarith [(abs_lt.mp hIT).1]

private lemma int_hFun_log_eq (D : ℕ) (hD : 1 ≤ D) :
    (∫ u : ℝ in (0 : ℝ)..Real.log (D : ℝ), hFun u) =
      (∑ d ∈ Finset.Ioc 0 D, w d / (d : ℝ)) - M (D : ℝ) / (D : ℝ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable hFun volume a b := fun a b => by
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const
      hFun_meas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Real.norm_eq_abs]; exact hFun_bound u
  induction D, hD using Nat.le_induction with
  | base =>
    simp [M]
  | succ m hm ih =>
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (Real.log (m : ℝ))) (hint (Real.log (m : ℝ)) (Real.log ((m + 1 : ℕ) : ℝ)))
    rw [← hsplit, ih]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
    have hpiece : (∫ u : ℝ in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ), hFun u) =
        M (m : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      have hae : Set.EqOn hFun (fun u => M (m : ℝ) * Real.exp (-u))
          (Set.Ioo (Real.log (m : ℝ)) (Real.log ((m + 1 : ℕ) : ℝ))) := by
        intro u hu
        have hgt : (m : ℝ) < Real.exp u := by
          rw [← Real.exp_log hm_pos]; exact Real.exp_lt_exp.mpr hu.1
        have hlt : Real.exp u < ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.exp_log hm1_pos]; exact Real.exp_lt_exp.mpr hu.2
        have hfl : ⌊Real.exp u⌋₊ = m := by
          rw [Nat.floor_eq_iff (Real.exp_pos u).le]
          exact ⟨hgt.le, by simpa using hlt⟩
        have hflm : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
        dsimp [hFun, M]
        rw [hfl, hflm, Real.exp_neg, div_eq_mul_inv]
      have hcongr : (∫ u : ℝ in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ), hFun u) =
          ∫ u : ℝ in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ), M (m : ℝ) * Real.exp (-u) := by
        rw [intervalIntegral.integral_of_le hlog_le, intervalIntegral.integral_of_le hlog_le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hae
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_neg (f := Real.exp)
        (a := Real.log (m : ℝ)) (b := Real.log ((m + 1 : ℕ) : ℝ))
      rw [hcomp, integral_exp, Real.exp_neg, Real.exp_neg, Real.exp_log hm_pos, Real.exp_log hm1_pos,
        one_div, one_div]
    rw [hpiece]
    have hIoc : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hMsucc : M ((m + 1 : ℕ) : ℝ) = M (m : ℝ) + w (m + 1) := by
      dsimp [M]
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    rw [hIoc, Finset.sum_insert (by simp), hMsucc]
    ring

theorem h3_proved : OMA.R_mo_216198_R2.H3 := by
  have hlog : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hI := tendsto_int_hFun.comp hlog
  have htail := tendsto_hFun_zero.comp hlog
  have hsum := hI.add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  simp only [Function.comp_apply, int_hFun_log_eq D hD]
  have hh : hFun (Real.log (D : ℝ)) = M (D : ℝ) / (D : ℝ) := by
    dsimp [hFun]; rw [Real.exp_log hD_pos]
  rw [hh]
  change (∑ d ∈ Finset.Ioc 0 D, w d / (d : ℝ)) - M (D : ℝ) / (D : ℝ) + M (D : ℝ) / (D : ℝ) = _
  dsimp only [w]
  ring

end OMA.P_mo_216198_R2_H3

theorem OMA.solution : OMA.R_mo_216198_R2.H3 :=
  OMA.P_mo_216198_R2_H3.h3_proved
