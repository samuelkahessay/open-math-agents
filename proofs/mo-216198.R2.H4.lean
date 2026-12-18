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

/-- Chebyshev `ψ(x; 4, 3) = ∑_{n ≤ x, n ≡ 3 mod 4} Λ(n)`. -/
noncomputable def psi3 (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n

lemma psi3_nonneg (x : ℝ) : 0 ≤ psi3 x :=
  sum_nonneg fun n _ => by
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

lemma psi3_mono : Monotone psi3 := fun x y hxy => by
  unfold psi3
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy)) fun n _ _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma psi3_le_psi (x : ℝ) : psi3 x ≤ ψ x := by
  unfold psi3
  rw [Chebyshev.psi_eq_sum_Icc]
  have h0 : ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    have : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [h0]
  refine sum_le_sum fun n _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- `ψ(x; 4, 3) / x → 1/2` as `x → ∞`, proved via Newman's Tauberian theorem and Mathlib's
`LFunctionResidueClassAux (3 : ZMod 4)`. -/
theorem tendsto_psi3_div_self : Tendsto (fun x : ℝ => psi3 x / x) atTop (𝓝 (1 / 2)) := by
  have ha_unit : IsUnit (3 : ZMod 4) := by decide
  have htot4 : (4 : ℕ).totient = 2 := by decide
  let h : ℝ → ℝ := fun u => psi3 (Real.exp u) / Real.exp u - 1 / 2
  have hh_meas : Measurable h := by
    have h1 : Measurable (fun u : ℝ => psi3 (Real.exp u)) :=
      (psi3_mono.comp Real.exp_monotone).measurable
    exact (h1.div Real.continuous_exp.measurable).sub measurable_const
  let M : ℝ := Real.log 4 + 5
  have hM_nn : 0 ≤ M := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hh_bound : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M := by
    intro u _
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) hexp_pos.le
    have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
      rw [div_le_iff₀ hexp_pos]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self hexp_pos.le)
    dsimp [h, M]
    rw [abs_le]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  let g : ℂ → ℂ := fun z =>
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (3 : ZMod 4) (z + 1) - 1 / 2) / (z + 1)
  let U : Set ℂ :=
    {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0 ∧
      ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0} :=
      isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).continuous.comp
        (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
          DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 4)),
            {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      refine isOpen_biInter_finset fun χ _ => ?_
      by_cases hχ : χ = 1
      · simp [hχ]
      · have hset : {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
            {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
          ext z; simp [hχ]
        rw [hset]
        exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          (continuous_id.add continuous_const))
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hz1 : 1 ≤ (z + 1).re := by simp; exact hz_re
    refine ⟨?_, ?_, fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz1⟩
    · intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    · by_cases hs : z + 1 = 1
      · rw [hs]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 4
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
        exact mul_ne_zero (sub_ne_zero.mpr hs)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 4) (.inr hs) hz1)
  have hg_holo : DifferentiableOn ℂ g U := by
    intro z hz
    have hshift : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have haux : DifferentiableAt ℂ
        (fun w : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (3 : ZMod 4) (w + 1)) z := by
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.sub ?_ ?_
      · have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ 4) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ 4 (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunctionTrivChar₁ 4 (z + 1)) hshift
        exact hd1.neg.div hd0 hz.2.1
      · refine DifferentiableAt.fun_sum fun χ hχ => ?_
        have hne : χ ≠ 1 := by simpa using hχ
        have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunction hne).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunction χ (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunction hne (z + 1)) hshift
        exact (hd1.const_mul _).div hd0 (hz.2.2 χ hne)
    exact ((haux.sub (differentiableAt_const _)).div hshift hz.1).differentiableWithinAt
  -- Verify Laplace transform identity g(z) = ∫_0^∞ h(u) * exp(-z * u) du for 0 < z.re
  have hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs : 1 < s.re := by simp [s]; exact hz
    have hs0 : s ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have haux_eq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha_unit hs
    simp only [htot4, Nat.cast_ofNat, s, add_sub_cancel_right] at haux_eq
    have hf_nonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n := fun n => by
      simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hf_O : (fun n : ℕ => ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k)
        =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨Real.log 4 + 4, eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
      have hnn : 0 ≤ ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k :=
        sum_nonneg fun k _ => hf_nonneg k
      rw [Real.norm_of_nonneg hnn, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have hle : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k ≤ psi3 n := by
        unfold psi3; rw [Nat.floor_natCast]
      exact le_trans hle (le_trans (psi3_le_psi n) (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)))
    have hL_int := LSeries_eq_mul_integral_of_nonneg
      (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4)) zero_le_one hs hf_O hf_nonneg
    -- Change variables t = exp u on (1, ∞) ↔ u ∈ (0, ∞):
    have hsubst : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        ∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ)) := by
      have hcomp := MeasureTheory.integral_comp_exp_Ioi (a := (0 : ℝ))
        (g := fun t : ℝ => (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      rw [Real.exp_zero] at hcomp
      have hLHS_eq : ∫ t in Set.Ioi (1 : ℝ),
            (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
              (t : ℂ) ^ (-(s + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        unfold psi3; push_cast; rfl
      rw [hLHS_eq, ← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
      rw [Complex.real_smul, hcpow, Complex.ofReal_div, Complex.ofReal_exp]
      have hexp_ne : Complex.exp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hexp_comb : Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)) =
          (Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; dsimp [s]; ring
      calc Complex.exp (u : ℂ) * ((psi3 (Real.exp u) : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)))
          = (psi3 (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))) := by ring
        _ = (psi3 (Real.exp u) : ℂ) * ((Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ))) := by
            rw [hexp_comb]
        _ = (psi3 (Real.exp u) : ℂ) / Complex.exp (u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
            rw [div_eq_mul_inv]; ring
    -- Subtract ∫_0^∞ (1/2) * exp(-z * u) du = (1/2) / z
    have hexp_int : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) = z⁻¹ := by
      have h1 := integral_exp_mul_complex_Ioi (a := -z) (by simp; exact hz) 0
      simpa [div_eq_mul_inv] using h1
    have hint1 : IntegrableOn (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      have hmeas : AEStronglyMeasurable (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ))) (volume.restrict (Set.Ioi 0)) :=
        ((Complex.continuous_ofReal.measurable.comp
            ((psi3_mono.comp Real.exp_monotone).measurable.div Real.continuous_exp.measurable)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (psi3_nonneg _) (Real.exp_pos u).le),
        Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (Real.exp_pos u)]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
    have hint2 : IntegrableOn (fun u : ℝ => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)))
        (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      refine Integrable.mono' hdom
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_exp,
        show (-z * (u : ℂ)).re = -z.re * u by simp]
    have hRHS_eq : ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
        (∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ))) - ((1 / 2 : ℂ) * z⁻¹) := by
      have hpt : ∀ u : ℝ, (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
          ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) -
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
        intro u; dsimp [h]; push_cast; ring
      simp_rw [hpt]
      rw [integral_sub hint1 hint2, integral_const_mul, hexp_int]
      push_cast; rfl
    rw [hRHS_eq, ← hsubst]
    have hI_eq : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n : ℂ)) s / s := by
      rw [hL_int, mul_div_cancel_left₀ _ hs0]
    rw [hI_eq]
    dsimp [g]
    rw [haux_eq]
    have hz1 : (z + 1 : ℂ) ≠ 0 := hs0
    have h1z : (1 + z : ℂ) ≠ 0 := by rw [add_comm]; exact hz1
    dsimp [s]
    field_simp [hz1, h1z, hz0]
    ring
  -- Apply Newman's Tauberian theorem to get ∫_0^T h(u) du → g(0)!
  have hnewman := newman_tauberian_rect hM_nn hh_meas hh_bound hU_open hU_sub hg_holo hg_lap
  have hreal_lim : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T, h u) atTop (𝓝 (g 0).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hnewman
    refine h1.congr fun T => ?_
    simp [intervalIntegral.integral_ofReal]
  -- Deduce ψ₃(x) / x → 1/2 from convergence of ∫_0^T (ψ₃(e^u)/e^u - 1/2) du and monotonicity of ψ₃!
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  have hlog_hi : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog_lo : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  -- Differences ∫_T^(T + c) h(u) du → 0 as T → ∞ for c = log(1+δ) and c = -log(1-δ)
  have hdiff_zero : ∀ c : ℝ, Tendsto (fun T : ℝ => ∫ u : ℝ in T..(T + c), h u) atTop (𝓝 0) := by
    intro c
    have hshift : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..(T + c), h u) atTop (𝓝 (g 0).re) :=
      hreal_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub := hshift.sub hreal_lim
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max 0 (-c))] with T hT
    have hT0 : 0 ≤ T := le_trans (le_max_left _ _) hT
    have hTc0 : 0 ≤ T + c := by linarith [le_trans (le_max_right _ _) hT]
    have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable h volume a b := by
      intro a b ha hb
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu0 : 0 ≤ u := by
        rcases le_total a b with hab | hab
        · rw [Set.uIoc_of_le hab] at hu; exact le_trans ha hu.1.le
        · rw [Set.uIoc_of_ge hab] at hu; exact le_trans hb hu.1.le
      simpa [Real.norm_eq_abs] using hh_bound u hu0
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT0)
      (hint T (T + c) hT0 hTc0)
    linarith
  have hev_hi := (hdiff_zero (Real.log (1 + δ))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < Real.log (1 + δ) * (ε / 4)))
  have hev_lo := ((hdiff_zero (-Real.log (1 - δ))).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.log (1 - δ))))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < (-Real.log (1 - δ)) * (ε / 4)))
  have hev_all : ∀ᶠ x : ℝ in atTop, dist (psi3 x / x) (1 / 2) < ε := by
    filter_upwards [Real.tendsto_log_atTop.eventually hev_hi,
      Real.tendsto_log_atTop.eventually hev_lo, eventually_ge_atTop (2 : ℝ)] with x hxhi hxlo hx2
    have hx_pos : 0 < x := by linarith
    have hhint : ∀ a b : ℝ, a ≤ b → IntervalIntegrable h volume a b := fun a b hab => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) (Real.exp_pos u).le
      have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
        rw [div_le_iff₀ (Real.exp_pos u)]
        exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
      rw [Real.norm_eq_abs]; dsimp [h, M]; rw [abs_le]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> linarith
    -- Upper bound from [log x, log x + log(1 + δ)]
    have hupper : psi3 x / x < 1 / 2 + ε := by
      have hmono_int : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) ≤
          ∫ u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)), h u := by
        have hconst : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) =
            ∫ _u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)),
              (psi3 x / ((1 + δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hhint _ _ (by linarith)) fun u hu => ?_
        dsimp [h]
        have h1 : x ≤ Real.exp u := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.1
        have h2 : Real.exp u ≤ (1 + δ) * x := by
          have : Real.exp (Real.log x + Real.log (1 + δ)) = (1 + δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.2
        have hdiv : psi3 x / ((1 + δ) * x) ≤ psi3 (Real.exp u) / Real.exp u := by
          calc psi3 x / ((1 + δ) * x) ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (Real.exp_pos u) h2
            _ ≤ psi3 (Real.exp u) / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
        linarith
      rw [Real.dist_eq, sub_zero] at hxhi
      have hlt_int := (abs_lt.mp hxhi).2
      have hstep : psi3 x / ((1 + δ) * x) - 1 / 2 < ε / 4 := by
        have : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) < Real.log (1 + δ) * (ε / 4) :=
          lt_of_le_of_lt hmono_int hlt_int
        exact lt_of_mul_lt_mul_left this hlog_hi.le
      have hmul : psi3 x / x < (1 + δ) * (1 / 2 + ε / 4) := by
        have : psi3 x / ((1 + δ) * x) = (psi3 x / x) / (1 + δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (div_lt_iff₀ (by linarith : 0 < 1 + δ)).mp (by linarith : (psi3 x / x) / (1 + δ) < 1 / 2 + ε / 4)
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    -- Lower bound from [log x + log(1 - δ), log x]
    have hlower : 1 / 2 - ε < psi3 x / x := by
      have hmono_int : ∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u ≤
          (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
        have hconst : (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) =
            ∫ _u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x,
              (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hhint _ _ (by linarith)) intervalIntegrable_const fun u hu => ?_
        dsimp [h]
        have h1 : Real.exp u ≤ x := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.2
        have h2 : (1 - δ) * x ≤ Real.exp u := by
          have : Real.exp (Real.log x + Real.log (1 - δ)) = (1 - δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.1
        have hdiv : psi3 (Real.exp u) / Real.exp u ≤ psi3 x / ((1 - δ) * x) := by
          calc psi3 (Real.exp u) / Real.exp u ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
            _ ≤ psi3 x / ((1 - δ) * x) :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (mul_pos (by linarith) hx_pos) h2
        linarith
      have hxlo' : dist (∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u) 0 <
          (-Real.log (1 - δ)) * (ε / 4) := by
        simpa [add_assoc, add_neg_cancel, add_zero] using hxlo
      rw [Real.dist_eq, sub_zero] at hxlo'
      have hgt_int := (abs_lt.mp hxlo').1
      have hstep : -(ε / 4) < psi3 x / ((1 - δ) * x) - 1 / 2 := by
        have : (-Real.log (1 - δ)) * (-(ε / 4)) < (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          linarith
        exact lt_of_mul_lt_mul_left this hlog_lo.le
      have hmul : (1 - δ) * (1 / 2 - ε / 4) < psi3 x / x := by
        have : psi3 x / ((1 - δ) * x) = (psi3 x / x) / (1 - δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (lt_div_iff₀ (by linarith : 0 < 1 - δ)).mp (by linarith : 1 / 2 - ε / 4 < (psi3 x / x) / (1 - δ))
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev_all

/-! ### Part 3.4: Bridge from `ψ(x; 4, 3)` to `ψ_a(x) = ∑_{n ≤ x} a(n) Λ(n)` -/

/-- Indicator `a(n) = 1_{classCount n 2 0 = 0}` (no prime divisor `≡ 1 mod 4`). -/
noncomputable def noMod1Ind (n : ℕ) : ℝ :=
  if classCount n 2 0 = 0 then 1 else 0

/-- Weighted Chebyshev sum `ψ_a(x) = ∑_{n ≤ x} a(n) Λ(n)`. -/
noncomputable def psiA (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, noMod1Ind n * Λ n

/-- `ψ_a(x) / x → 1/2` as `x → ∞`, deduced from `tendsto_psi3_div_self` and
`Chebyshev.psi_sub_theta_le_mul_sqrt`. -/
theorem tendsto_psiA_div_self : Tendsto (fun x : ℝ => psiA x / x) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff_bound : ∀ x : ℝ, 1 ≤ x → |psiA x - psi3 x| ≤ Real.log 2 + max C 0 * Real.sqrt x := by
    intro x hx
    unfold psiA psi3
    rw [← sum_sub_distrib]
    have hsplit : ∑ n ∈ Icc 1 ⌊x⌋₊,
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n) =
        (∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)) +
        (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    -- Prime part: vanishes for all odd primes, equals log 2 for p = 2 (if 2 ≤ ⌊x⌋₊)
    have hprime_part : |∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)| ≤ Real.log 2 := by
      have hterm : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
          noMod1Ind p * Λ p - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p =
            if p = 2 then Real.log 2 else 0 := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hpf : p.primeFactors = {p} := Nat.Prime.primeFactors hpr
        by_cases hp2 : p = 2
        · subst hp2
          have hcc : classCount 2 2 0 = 0 := by unfold classCount; rw [hpf]; decide
          have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) 2 = 0 := by
            simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
            rw [if_neg (by decide : ((2 : ℕ) : ZMod 4) ≠ (3 : ZMod 4))]
          simp [noMod1Ind, hcc, hrc, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        · rw [if_neg hp2]
          have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
          have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hmod with h1 | h3
          · have hcc : classCount p 2 0 = 1 := by
              unfold classCount; rw [hpf]; simp [Finset.filter_singleton, h1]
            have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p = 0 := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              have hne : (p : ZMod 4) ≠ (3 : ZMod 4) := by
                intro heq
                have hv := congr_arg ZMod.val heq
                rw [ZMod.val_natCast] at hv
                have h3v : (3 : ZMod 4).val = 3 := by decide
                omega
              rw [if_neg hne]
            simp [noMod1Ind, hcc, hrc]
          · have hcc : classCount p 2 0 = 0 := by
              unfold classCount; rw [hpf]
              have hne1 : p % 4 ≠ 1 := by omega
              simp [Finset.filter_singleton, hne1]
            have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p = Λ p := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              have heq : (p : ZMod 4) = (3 : ZMod 4) := by
                rw [← ZMod.natCast_mod p 4, h3]; rfl
              rw [if_pos heq]
            simp [noMod1Ind, hcc, hrc]
      rw [sum_congr rfl hterm]
      by_cases h2 : 2 ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime
      · rw [sum_ite_eq', if_pos h2, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      · rw [sum_ite_eq', if_neg h2, abs_zero]; exact Real.log_nonneg (by norm_num)
    -- Non-prime part: bounded by ∑_{n ≤ x, ¬n.Prime} Λ n = ψ x - θ x ≤ max C 0 * √x
    have hnonprime_part : |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)| ≤
        max C 0 * Real.sqrt x := by
      calc |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
              (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)|
          ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
              |noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n := by
            refine sum_le_sum fun n _ => ?_
            have hL : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
            have h1 : 0 ≤ noMod1Ind n * Λ n ∧ noMod1Ind n * Λ n ≤ Λ n := by
              unfold noMod1Ind; split_ifs <;> constructor <;> linarith
            have h2 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n ∧
                ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n ≤ Λ n := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              split_ifs <;> constructor <;> linarith
            rw [abs_le]; constructor <;> linarith
        _ = ψ x - θ x := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
            have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp; omega
            rw [hI]
        _ ≤ C * Real.sqrt x := hC x
        _ ≤ max C 0 * Real.sqrt x := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x)
    exact le_trans (abs_add_le _ _) (add_le_add hprime_part hnonprime_part)
  have hdiff_zero : Tendsto (fun x : ℝ => (psiA x - psi3 x) / x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => (Real.log 2 + max C 0 * Real.sqrt x) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log 2 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun x : ℝ => max C 0 / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hterm2 : max C 0 / Real.sqrt x = max C 0 * Real.sqrt x / x := by
        field_simp [hsq_ne, hx.ne']
        rw [sq, hsq]
      rw [add_div, hterm2]
    refine squeeze_zero' (g := fun x : ℝ => (Real.log 2 + max C 0 * Real.sqrt x) / x)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < x by linarith)]
    exact div_le_div_of_nonneg_right (hdiff_bound x hx) (by linarith)
  have hcomb := tendsto_psi3_div_self.add hdiff_zero
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  ring

end NewmanPNT

section LandauRamanujan

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real Polynomial



/-! ### Part 4.1: Completely Multiplicative Structure and Real Euler Product Identity -/

lemma noMod1Ind_nonneg (n : ℕ) : 0 ≤ noMod1Ind n := by
  unfold noMod1Ind; split_ifs <;> norm_num

lemma noMod1Ind_le_one (n : ℕ) : noMod1Ind n ≤ 1 := by
  unfold noMod1Ind; split_ifs <;> norm_num

lemma classCount_two_zero_eq_zero_iff (n : ℕ) :
    classCount n 2 0 = 0 ↔ ∀ p ∈ n.primeFactors, p % 4 ≠ 1 := by
  unfold classCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  norm_num

lemma noMod1Ind_one : noMod1Ind 1 = 1 := by
  simp [noMod1Ind, classCount]

lemma noMod1Ind_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    noMod1Ind (m * n) = noMod1Ind m * noMod1Ind n := by
  have hiff : classCount (m * n) 2 0 = 0 ↔ classCount m 2 0 = 0 ∧ classCount n 2 0 = 0 := by
    rw [classCount_two_zero_eq_zero_iff, classCount_two_zero_eq_zero_iff,
      classCount_two_zero_eq_zero_iff, Nat.primeFactors_mul hm hn]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
             fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨hm', hn'⟩ p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hm' p h1
      · exact hn' p h2
  unfold noMod1Ind
  by_cases h1 : classCount m 2 0 = 0 <;> by_cases h2 : classCount n 2 0 = 0
  · simp [hiff.mpr ⟨h1, h2⟩, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h2 (hiff.mp h).2
    simp [h12, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h1 (hiff.mp h).1
    simp [h12, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h1 (hiff.mp h).1
    simp [h12, h1, h2]

lemma noMod1Ind_prime {p : ℕ} (hp : p.Prime) :
    noMod1Ind p = if p % 4 = 1 then 0 else 1 := by
  have hpf : p.primeFactors = {p} := Nat.Prime.primeFactors hp
  have hiff : classCount p 2 0 = 0 ↔ p % 4 ≠ 1 := by
    rw [classCount_two_zero_eq_zero_iff, hpf]
    simp
  unfold noMod1Ind
  by_cases h : p % 4 = 1
  · have hne : classCount p 2 0 ≠ 0 := by intro hz; exact hiff.mp hz h
    simp [h, hne]
  · simp [h, hiff.mpr h]

/-- Real Dirichlet character mod 4: `1` for `n ≡ 1`, `-1` for `n ≡ 3`, `0` for even `n`. -/
def chi4Real (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4Real_zero : chi4Real 0 = 0 := by simp [chi4Real]
lemma chi4Real_one : chi4Real 1 = 1 := by simp [chi4Real]

lemma chi4Real_mul (m n : ℕ) : chi4Real (m * n) = chi4Real m * chi4Real n := by
  unfold chi4Real
  have hmod : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  rw [hmod]
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

lemma abs_chi4Real_le_one (n : ℕ) : |chi4Real n| ≤ 1 := by
  unfold chi4Real; split_ifs <;> norm_num

/-- Completely multiplicative real Dirichlet summand `n ↦ noMod1Ind n * n^(-σ)`. -/
noncomputable def noMod1PowHom {σ : ℝ} (hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := noMod1Ind n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  map_one' := by simp [noMod1Ind_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    rw [noMod1Ind_mul hm hn, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Completely multiplicative real Dirichlet summand `n ↦ chi4Real n * n^(-σ)`. -/
noncomputable def chi4PowHom {σ : ℝ} (_hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := chi4Real n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [chi4Real_zero]
  map_one' := by simp [chi4Real_one]
  map_mul' m n := by
    rw [chi4Real_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Dirichlet series `F(σ) = ∑' n, a(n) * n^(-σ)`. -/
noncomputable def F_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, noMod1Ind n * (n : ℝ) ^ (-σ)

/-- Dirichlet L-series `L(σ, χ₄) = ∑' n, χ₄(n) * n^(-σ)`. -/
noncomputable def L4_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, chi4Real n * (n : ℝ) ^ (-σ)

lemma summable_noMod1PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖noMod1PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |noMod1Ind n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (noMod1Ind_le_one n)

lemma summable_chi4PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖chi4PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |chi4Real n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (abs_chi4Real_le_one n)

/-- Factor of the convergent `q ≡ 3 mod 4` quadratic Euler product `P₃(σ)`. -/
noncomputable def P3_term (σ : ℝ) (q : ℕ) : ℝ :=
  if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1

/-- Convergent Euler product `P₃(σ) = ∏'_{q ≡ 3 mod 4} (1 - q^{-2σ})⁻¹`. -/
noncomputable def P3_prod (σ : ℝ) : ℝ :=
  ∏' q : ℕ, P3_term σ q

lemma P3_prod_one_eq :
    P3_prod 1 = ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1 := by
  unfold P3_prod P3_term
  congr 1; ext q
  split_ifs
  · rw [mul_one, Real.rpow_two]
  · rfl

lemma P3_term_pos {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) : 0 < P3_term σ q := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by
        have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hpow : (9 : ℝ) ≤ (q : ℝ) ^ (2 * σ) := by
      calc (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq3 (by norm_num)
        _ ≤ (q : ℝ) ^ (2 * σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hinv : ((q : ℝ) ^ (2 * σ))⁻¹ ≤ 1 / 9 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpow
    exact inv_pos.mpr (by linarith)
  · exact zero_lt_one

lemma P3_log_bounds {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) :
    0 ≤ Real.log (P3_term σ q) ∧ Real.log (P3_term σ q) ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hpow_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * σ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set x : ℝ := ((q : ℝ) ^ (2 * σ))⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (lt_of_lt_of_le hq2_pos hpow_ge)
    have hx_le_q2 : x ≤ ((q : ℝ) ^ 2)⁻¹ := inv_anti₀ hq2_pos hpow_ge
    have hx_half : x ≤ 1 / 2 := by
      have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      calc x ≤ ((q : ℝ) ^ 2)⁻¹ := hx_le_q2
        _ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
        _ ≤ 1 / 2 := by norm_num
    have h1mx : 0 < 1 - x := by linarith
    have hinv_ge : 1 ≤ (1 - x)⁻¹ := one_le_inv₀ h1mx |>.mpr (by linarith)
    constructor
    · exact Real.log_nonneg hinv_ge
    · calc Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
        _ = x / (1 - x) := by field_simp [h1mx.ne']; ring
        _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by linarith)
        _ = 2 * x := by ring
        _ ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by linarith
  · rw [Real.log_one]
    exact ⟨le_rfl, by positivity⟩

lemma summable_log_P3_term {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun q : ℕ => Real.log (P3_term σ q)) := by
  have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  exact hdom.of_nonneg_of_le (fun q => (P3_log_bounds hσ q).1) (fun q => (P3_log_bounds hσ q).2)

lemma P3_prod_eq_exp_tsum {σ : ℝ} (hσ : 1 ≤ σ) :
    P3_prod σ = Real.exp (∑' q : ℕ, Real.log (P3_term σ q)) :=
  (Real.rexp_tsum_eq_tprod (P3_term_pos hσ) (summable_log_P3_term hσ)).symm

lemma P3_prod_pos {σ : ℝ} (hσ : 1 ≤ σ) : 0 < P3_prod σ := by
  rw [P3_prod_eq_exp_tsum hσ]; exact Real.exp_pos _

lemma tendsto_P3_partial {σ : ℝ} (hσ : 1 ≤ σ) :
    Tendsto (fun N : ℕ => ∏ q ∈ range N, P3_term σ q) atTop (𝓝 (P3_prod σ)) := by
  have hprod : HasProd (P3_term σ) (P3_prod σ) := by
    rw [P3_prod_eq_exp_tsum hσ]
    exact Real.hasProd_of_hasSum_log (P3_term_pos hσ) (summable_log_P3_term hσ).hasSum
  exact hprod.tendsto_prod_nat

lemma tendsto_P3_prod_one : Tendsto P3_prod (𝓝[>] (1 : ℝ)) (𝓝 (P3_prod 1)) := by
  have hsum_lim : Tendsto (fun σ : ℝ => ∑' q : ℕ, Real.log (P3_term σ q))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' q : ℕ, Real.log (P3_term 1 q))) := by
    have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
    refine tendsto_tsum_of_dominated_convergence hdom (fun q => ?_) ?_
    · unfold P3_term
      split_ifs with hq
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
          exact_mod_cast this
        have h1_pos : 0 < 1 - ((q : ℝ) ^ (2 * (1 : ℝ)))⁻¹ := by
          rw [mul_one, Real.rpow_two]
          have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
          have : ((q : ℝ) ^ 2)⁻¹ ≤ 9⁻¹ := inv_anti₀ (by norm_num) h9
          linarith
        have hc : ContinuousAt (fun σ : ℝ => Real.log ((1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹)) 1 := by
          refine ContinuousAt.log ?_ (inv_ne_zero h1_pos.ne')
          refine ContinuousAt.inv₀ ?_ h1_pos.ne'
          refine continuousAt_const.sub (ContinuousAt.inv₀ ?_ (Real.rpow_pos_of_pos hq_pos _).ne')
          exact ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id) (Or.inl hq0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ q
      have hσ1 : 1 ≤ σ := le_of_lt hσ
      rw [Real.norm_of_nonneg (P3_log_bounds hσ1 q).1]
      exact (P3_log_bounds hσ1 q).2
  have hexp_lim := (Real.continuous_exp.continuousAt.tendsto.comp hsum_lim)
  rw [← P3_prod_eq_exp_tsum le_rfl] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (P3_prod_eq_exp_tsum (le_of_lt hσ)).symm

/-- Exact real Euler-product identity for `σ > 1`:
`F(σ)² * L(σ, χ₄) = (1 - 2^{-σ})⁻¹ * Re(ζ(σ)) * P₃(σ)`. -/
theorem euler_identity_real {σ : ℝ} (hσ : 1 < σ) :
    F_series σ ^ 2 * L4_series σ =
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (riemannZeta (σ : ℂ)).re * P3_prod σ := by
  have hσ0 : 0 < σ := by linarith
  have hF_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - noMod1Ind p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (F_series σ)) := by
    simpa [F_series, noMod1PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_noMod1PowHom hσ)
  have hL_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - chi4Real p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (L4_series σ)) := by
    simpa [L4_series, chi4PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_chi4PowHom hσ)
  have hZ_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 ((riemannZeta (σ : ℂ)).re)) := by
    have hZ_c := Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_eulerProduct (by simpa using hσ : 1 < (σ : ℂ).re))
    refine hZ_c.congr fun N => ?_
    have hprod_eq : ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcp : (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (p : ℂ) ^ (-(σ : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]; simp
      rw [← hcp]
    change (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹).re = _
    rw [hprod_eq, Complex.ofReal_re]
  have hP3_lim := tendsto_P3_partial hσ.le
  have hLHS := (hF_lim.pow 2).mul hL_lim
  have hRHS := ((tendsto_const_nhds (x := (1 - (2 : ℝ) ^ (-σ))⁻¹)).mul hZ_lim).mul hP3_lim
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with N hN
  -- Rewrite P3 partial product as a product over primesBelow N
  have hP3_eq : ∏ q ∈ range N, P3_term σ q =
      ∏ p ∈ Nat.primesBelow N, if p % 4 = 3 then (1 - ((p : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1 := by
    rw [Nat.primesBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun q _ => ?_
    unfold P3_term
    by_cases hp : q.Prime <;> by_cases h3 : q % 4 = 3 <;> simp [hp, h3]
  rw [hP3_eq]
  have h2_mem : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  -- Pull the (1 - 2^{-σ})⁻¹ factor inside the product at p = 2
  have h2_factor : (1 - (2 : ℝ) ^ (-σ))⁻¹ =
      ∏ p ∈ Nat.primesBelow N, if p = 2 then (1 - (2 : ℝ) ^ (-σ))⁻¹ else 1 := by
    rw [Finset.prod_ite_eq', if_pos h2_mem]
  rw [h2_factor, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hps_lt1 : (p : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have h1lt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) hσ0
    exact inv_lt_one_of_one_lt₀ h1lt
  have h1m_ne : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have h1p_ne : 1 + (p : ℝ) ^ (-σ) ≠ 0 := by
    have : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp_pos _
    linarith
  have h2pow : ((p : ℝ) ^ (2 * σ))⁻¹ = ((p : ℝ) ^ (-σ)) ^ 2 := by
    rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [noMod1Ind_prime hpr]
  by_cases hp2 : p = 2
  · subst hp2
    have hc2 : chi4Real 2 = 0 := by unfold chi4Real; norm_num
    simp [hc2, sq]
  · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have hc1 : chi4Real p = 1 := by unfold chi4Real; simp [h1]
      have hne3 : p % 4 ≠ 3 := by omega
      simp only [if_pos h1, if_neg hp2, if_neg hne3, hc1, zero_mul, sub_zero, inv_one, one_pow,
        one_mul, mul_one]
    · have hc3 : chi4Real p = -1 := by unfold chi4Real; simp [h3]
      have hne1 : p % 4 ≠ 1 := by omega
      simp only [if_neg hne1, if_neg hp2, if_pos h3, hc3, one_mul, neg_mul, sub_neg_eq_add]
      rw [h2pow]
      have hsq_ne : 1 - ((p : ℝ) ^ (-σ)) ^ 2 ≠ 0 := by
        have : 1 - ((p : ℝ) ^ (-σ)) ^ 2 = (1 - (p : ℝ) ^ (-σ)) * (1 + (p : ℝ) ^ (-σ)) := by ring
        rw [this]; exact mul_ne_zero h1m_ne h1p_ne
      field_simp [h1m_ne, h1p_ne, hsq_ne]
      ring

/-! ### Part 4.2: Asymptotic `√s * F(1 + s) → √π * zeroCutoffConstant` as `s → 0+` -/

lemma chi4Real_two_mul (k : ℕ) : chi4Real (2 * k) = 0 := by
  have h4 : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
  unfold chi4Real; rcases h4 with h | h <;> simp [h]

lemma chi4Real_two_mul_add_one (k : ℕ) : chi4Real (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chi4Real
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : (2 * (j + j) + 1) % 4 = 1 := by omega
    rw [if_pos h1, show j + j = 2 * j by omega, pow_mul]; norm_num
  · have h3 : (2 * (2 * j + 1) + 1) % 4 = 3 := by omega
    have hne1 : (2 * (2 * j + 1) + 1) % 4 ≠ 1 := by omega
    rw [if_neg hne1, if_pos h3, pow_succ, pow_mul]; norm_num

/-- Exact alternating-series representation `L4(σ) = ∑' k, (-1)^k * (2k+1)^{-σ}` for `σ > 1`. -/
lemma L4_series_eq_tsum_odd {σ : ℝ} (hσ : 1 < σ) :
    L4_series σ = ∑' k : ℕ, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
  unfold L4_series
  have hsum : Summable (fun n : ℕ => chi4Real n * (n : ℝ) ^ (-σ)) :=
    (summable_chi4PowHom hσ).of_norm
  have hodd_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) := by
    refine Summable.of_norm ?_
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hfin : ∀ N : ℕ, ∑ n ∈ range (2 * N), chi4Real n * (n : ℝ) ^ (-σ) =
      ∑ k ∈ range N, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, chi4Real_two_mul, zero_mul, add_zero, chi4Real_two_mul_add_one]
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hL := hsum.hasSum.tendsto_sum_nat.comp h2N
  have hR := hodd_sum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (hL.congr fun N => hfin N) hR

/-- Elementary alternating-series bounds: for antitone summable `a`, `0 ≤ ∑' (-1)^k a_k ≤ a_0`. -/
lemma alternating_tsum_bounds {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sum : Summable a) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ∧ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * a k) := by
    refine Summable.of_norm ?_
    refine ha_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (ha_nn k)]
  have heven_ge0 : ∀ N : ℕ, 0 ≤ ∑ k ∈ range (2 * N), (-1 : ℝ) ^ k * a k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N ≤ 2 * N + 1)]
  have hodd_lea0 : ∀ N : ℕ, ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * a k ≤ a 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N + 1 ≤ 2 * N + 1 + 1)]
  have hlim := hterm_sum.hasSum.tendsto_sum_nat
  constructor
  · exact ge_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall heven_ge0)
  · exact le_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall hodd_lea0)

/-- Uniform alternating-series remainder bound for `L4_series σ` (`σ > 1`). -/
lemma abs_L4_sub_partial_le {σ : ℝ} (hσ : 1 < σ) (m : ℕ) :
    |L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)| ≤
      1 / ((4 * m + 1 : ℕ) : ℝ) := by
  let u : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  have hu_pos : ∀ k, 0 < u k := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hu_anti : Antitone u := by
    intro a b hab
    dsimp [u]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * a + 1 ≤ 2 * b + 1))
        (by linarith))
  have hu_sum : Summable u := by
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun k => (hu_pos k).le) fun k => ?_
    dsimp [u]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * u k) := by
    refine Summable.of_norm ?_
    refine hu_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hu_pos k).le]
  have hdiff : L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * u k =
      ∑' k : ℕ, (-1 : ℝ) ^ k * u (k + 2 * m) := by
    rw [L4_series_eq_tsum_odd hσ, ← hterm_sum.sum_add_tsum_nat_add (2 * m)]
    have hsign : ∀ k : ℕ, (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := fun k => by
      rw [pow_add, pow_mul]; norm_num
    simp_rw [hsign]; ring
  rw [hdiff]
  have hb := alternating_tsum_bounds
    (fun a b hab => hu_anti (by omega : a + 2 * m ≤ b + 2 * m))
    (fun k => (hu_pos (k + 2 * m)).le)
    ((summable_nat_add_iff (2 * m)).mpr hu_sum)
  have hu_le : u (0 + 2 * m) ≤ 1 / ((4 * m + 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [zero_add, show 2 * (2 * m) + 1 = 4 * m + 1 by omega, Real.rpow_neg (by positivity), one_div]
    have hge1 : (1 : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * m + 1)
    have hpow : ((4 * m + 1 : ℕ) : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) ^ σ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 hσ.le
    exact inv_anti₀ (by positivity) hpow
  rw [abs_of_nonneg hb.1]
  exact le_trans hb.2 hu_le

/-- `L(σ, χ₄) → π / 4` as `σ → 1+`, proved directly from Leibniz's series + uniform alternating tail! -/
lemma tendsto_L4_series_pi_div_four :
    Tendsto L4_series (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hleib : Tendsto (fun m : ℕ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) :=
    Real.tendsto_sum_pi_div_four.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hleib) (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (3 / ε)
  let m : ℕ := max m₁ m₂
  have htail : 1 / ((4 * m + 1 : ℕ) : ℝ) < ε / 3 := by
    have hm_gt : 3 / ε < ((4 * m + 1 : ℕ) : ℝ) := by
      have : (m₂ : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (le_trans (le_max_right m₁ m₂) (by omega : m ≤ 4 * m + 1))
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ))]
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hleib_m : |∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4| < ε / 3 := by
    have := hm₁ m (le_max_left m₁ m₂)
    rwa [Real.dist_eq] at this
  have hfin_lim : Tendsto (fun σ : ℝ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
    refine tendsto_finsetSum (range (2 * m)) fun k _ => ?_
    have hc : ContinuousAt (fun σ : ℝ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) 1 :=
      ContinuousAt.mul continuousAt_const
        (ContinuousAt.rpow continuousAt_const continuousAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin_ev : ∀ᶠ σ in 𝓝[>] (1 : ℝ),
      |(∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
       (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))| < ε / 3 := by
    have hlim := (Metric.tendsto_nhds.mp hfin_lim) (ε / 3) (by positivity)
    filter_upwards [hlim] with σ hσ
    rw [Real.dist_eq] at hσ
    have heq : ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) =
        ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]; push_cast; rfl
    rwa [heq] at hσ
  filter_upwards [self_mem_nhdsWithin, hfin_ev] with σ hσ hfin
  rw [Real.dist_eq]
  have h1 := abs_L4_sub_partial_le hσ m
  set A := L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  set B := (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
      (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
  set C := ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4
  have hsum_abc : L4_series σ - Real.pi / 4 = A + B + C := by dsimp [A, B, C]; ring
  rw [hsum_abc]
  have ht1 := abs_add_le (A + B) C
  have ht2 := abs_add_le A B
  linarith

/-- Key Laplace/Dirichlet asymptotic: `√s * F(1 + s) → √π * zeroCutoffConstant` as `s → 0+`. -/
theorem tendsto_sqrt_mul_F :
    Tendsto (fun s : ℝ => Real.sqrt s * F_series (1 + s))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt Real.pi * zeroCutoffConstant)) := by
  have hshift : Tendsto (fun s : ℝ => (1 : ℝ) + s) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hid
    · filter_upwards [self_mem_nhdsWithin] with s hs; simp [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp hs]
  have hzeta_real : Tendsto (fun σ : ℝ => (σ - 1) * (riemannZeta (σ : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have := congr_arg Complex.re heq
      simp at this; linarith [Set.mem_Ioi.mp hσ]
    have hres := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hmap)
    simpa [Function.comp_def] using hres
  have htwo_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
    have hc : ContinuousAt (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) 1 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      exact continuousAt_const.sub (ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by norm_num)))
    have hval : (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ = 2 := by norm_num
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [hval] at h1
  have hnum_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * P3_prod σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (2 * 1 * P3_prod 1)) :=
    (htwo_lim.mul hzeta_real).mul tendsto_P3_prod_one
  have hpi4_ne : Real.pi / 4 ≠ 0 := by positivity
  have hsq_lim : Tendsto (fun σ : ℝ => (σ - 1) * F_series σ ^ 2)
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 * 1 * P3_prod 1) / (Real.pi / 4))) := by
    have hdiv := hnum_lim.div tendsto_L4_series_pi_div_four hpi4_ne
    have hL_ne : ∀ᶠ σ in 𝓝[>] (1 : ℝ), L4_series σ ≠ 0 :=
      tendsto_L4_series_pi_div_four.eventually_ne hpi4_ne
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hL_ne] with σ hσ hL0
    dsimp only [Pi.div_apply]
    have heul := euler_identity_real hσ
    have hmul : (σ - 1) * (F_series σ ^ 2 * L4_series σ) =
        (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * P3_prod σ := by
      rw [heul]; ring
    rw [← hmul]
    field_simp [hL0]
  have hsq_s := hsq_lim.comp hshift
  have hsqrt_s := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_s
  have htarget : Real.sqrt ((2 * 1 * P3_prod 1) / (Real.pi / 4)) = Real.sqrt Real.pi * zeroCutoffConstant := by
    unfold zeroCutoffConstant
    rw [← P3_prod_one_eq]
    have hP3_nn : 0 ≤ P3_prod 1 := (P3_prod_pos le_rfl).le
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hrew : (2 * 1 * P3_prod 1) / (Real.pi / 4) = 8 * P3_prod 1 / Real.pi := by ring
    rw [hrew, Real.sqrt_div (by positivity : 0 ≤ 8 * P3_prod 1)]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hpi_pos.ne', hsqpi_ne]
    rw [sq, hsqpi]
  rw [htarget] at hsqrt_s
  refine hsqrt_s.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hF_nn : 0 ≤ F_series (1 + s) :=
    tsum_nonneg fun n => mul_nonneg (noMod1Ind_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simp only [Function.comp_def, add_sub_cancel_left]
  rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hF_nn]

/-! ### Part 4.3: Karamata's 1931 Real Tauberian Theorem for `∑_{n ≤ X} a(n) / n` -/

/-- Harmonic weight `w(n) = a(n) / n` for `n ≥ 1`, `0` for `n = 0`. -/
noncomputable def noMod1Harm (n : ℕ) : ℝ :=
  if n = 0 then 0 else noMod1Ind n / (n : ℝ)

lemma noMod1Harm_nonneg (n : ℕ) : 0 ≤ noMod1Harm n := by
  unfold noMod1Harm; split_ifs
  · exact le_rfl
  · exact div_nonneg (noMod1Ind_nonneg n) (Nat.cast_nonneg n)

lemma F_series_eq_tsum_harm_exp {s : ℝ} (hs : 0 < s) :
    F_series (1 + s) = ∑' n : ℕ, noMod1Harm n * Real.exp (-s * Real.log n) := by
  unfold F_series
  congr 1; ext n
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

lemma summable_noMod1Harm_mul_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => noMod1Harm n * Real.exp (-s * Real.log n)) := by
  have hsum := (summable_noMod1PowHom (by linarith : 1 < 1 + s)).of_norm
  refine hsum.congr fun n => ?_
  change noMod1Ind n * (n : ℝ) ^ (-(1 + s)) = noMod1Harm n * Real.exp (-s * Real.log n)
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

/-- Moment identity for every monomial `x^k`:
`√s * ∑' n, w(n) * e^{-(k+1) s log n} → zeroCutoffConstant * ∫_0^∞ u^{-1/2} e^{-u} (e^{-u})^k du`. -/
lemma karamata_monomial (k : ℕ) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k =
      Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1) := by
    have hrew : ∀ u : ℝ, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k =
        u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, mul_assoc]
      congr 1
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hk_pos,
      Real.Gamma_one_half_eq, Real.div_rpow zero_le_one hk_pos.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [hint]
  have hscale : Tendsto (fun s : ℝ => ((k : ℝ) + 1) * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul hid
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hk_pos hs
  have hcomp := (tendsto_sqrt_mul_F.comp hscale).const_mul (1 / Real.sqrt ((k : ℝ) + 1))
  have hlim_eq : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt Real.pi * zeroCutoffConstant) =
      zeroCutoffConstant * (Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1)) := by ring
  rw [hlim_eq] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hks_pos : 0 < ((k : ℝ) + 1) * s := mul_pos hk_pos hs_pos
  simp only [Function.comp_def]
  rw [F_series_eq_tsum_harm_exp hks_pos, Real.sqrt_mul hk_pos.le]
  have hsq_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hpref : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt s) = Real.sqrt s := by
    field_simp [hsq_ne]
  rw [← mul_assoc, hpref]
  congr 1; congr 1; ext n; congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- Karamata limit for any real polynomial `P : ℝ[X]`. -/
lemma karamata_polynomial (P : ℝ[X]) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)))) := by
  have hint_mono : ∀ k : ℕ, IntegrableOn (fun u : ℝ =>
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) (Set.Ioi 0) volume := by
    intro k
    have hdom : IntegrableOn (fun u : ℝ => u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-u)) (Set.Ioi 0) volume :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun u _ => mul_comm _ _) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)
        (volume.restrict (Set.Ioi 0)) :=
      (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        ((Real.continuous_exp.measurable.comp measurable_id.neg).pow_const k)).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
    have hu_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) := Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _
    rw [Real.norm_of_nonneg (by positivity), show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    exact mul_le_of_le_one_right (mul_nonneg hu_nn (Real.exp_pos _).le)
      (pow_le_one₀ (Real.exp_pos _).le hexp_le1)
  have hfin_lim : Tendsto (fun s : ℝ => ∑ k ∈ P.support, P.coeff k *
      (Real.sqrt s * ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k))) :=
    tendsto_finsetSum P.support fun k _ => (karamata_monomial k).const_mul (P.coeff k)
  have hRHS_eq : ∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)) := by
    have h1 : ∀ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
        zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
          P.coeff k * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) := by
      intro k _; rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum P.support
      (fun k _ => (hint_mono k).const_mul (P.coeff k))]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hRHS_eq] at hfin_lim
  refine hfin_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ =>
      P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))) := by
    intro k
    have hbase := summable_noMod1Harm_mul_exp (mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hs_pos)
    refine (hbase.mul_left (P.coeff k)).congr fun n => ?_
    congr 1; congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hLHS1 : ∑ k ∈ P.support, P.coeff k * (Real.sqrt s *
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) =
      Real.sqrt s * ∑ k ∈ P.support,
        ∑' n : ℕ, P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]; ring
  rw [hLHS1, ← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  congr 1; congr 1; ext n
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Helper: `∫ u in Ioc 0 1, u ^ (-1/2) = 2`. -/
lemma integral_rpow_neg_half_Ioc_zero_one :
    ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -1 / 2) (Or.inl (by norm_num))
  simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

lemma karamata_dom_int :
    IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioi 0) volume := by
  have h1 := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
    (fun u _ => mul_comm _ _) measurableSet_Ioi
  refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]

lemma karamata_dom_val :
    ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) = Real.sqrt Real.pi := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1) (by norm_num) zero_lt_one
  have hrew : (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) =
      (fun u : ℝ => u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u))) := by
    ext u; rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, one_mul]
  rw [hrew, h1, Real.Gamma_one_half_eq]
  norm_num

/-- Upper Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_upper_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PUp : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (if Real.exp (-1) ≤ x then x⁻¹ else 0) ≤ PUp.eval x) ∧
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 * zeroCutoffConstant + ε / 2 := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    have hP3 := P3_prod_pos le_rfl
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_up : Tendsto (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) 0 := by
      refine continuousAt_const.mul ((ContinuousAt.log (continuousAt_const.sub continuousAt_id)
        (by simp [Real.exp_ne_zero])).neg.sub continuousAt_const)
    have h0 : Real.exp 1 * (-Real.log (e1 - 0) - 1) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < e1 / 2 ∧
      Real.exp 1 * (-Real.log (e1 - δ) - 1) < ε / (4 * zeroCutoffConstant) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < e1 / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h3 := hlim_up.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    filter_upwards [self_mem_nhdsWithin, h1, h3] with δ h0 ha hc
    exact ⟨h0, ha, hc⟩
  obtain ⟨δ, hδ_pos, hδ_e1, herr_up⟩ := hev_δ.exists
  let gUp : ℝ → ℝ := fun x =>
    if x ≤ e1 - δ then 0
    else if x ≤ e1 then Real.exp 1 * ((x - (e1 - δ)) / δ)
    else x⁻¹
  have hgUp_nn : ∀ x : ℝ, 0 < x → 0 ≤ gUp x := fun x hx => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgUp_le_e : ∀ x : ℝ, 0 < x → gUp x ≤ Real.exp 1 := fun x _ => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (Real.exp_pos 1).le
        _ = Real.exp 1 := mul_one _
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (le_of_not_ge h2)
  have hgUp_cont : ContinuousOn gUp (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min (Real.exp 1 * ((x - (e1 - δ)) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gUp]
    split_ifs with hx1 hx2
    · have hle0 : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 - δ < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) :=
        mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ x⁻¹ := by
        have hfrac : (x - (e1 - δ)) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have he_inv : Real.exp 1 ≤ x⁻¹ := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ (by linarith) hx2
        calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
              mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
          _ = Real.exp 1 := mul_one _
          _ ≤ x⁻¹ := he_inv
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := by
        have hfrac : 1 ≤ (x - (e1 - δ)) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ Real.exp 1 := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ he1_pos hgt.le
        calc x⁻¹ ≤ Real.exp 1 := hinv_le
          _ = Real.exp 1 * 1 := (mul_one _).symm
          _ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgu_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (if e1 ≤ x then x⁻¹ else 0) ≤ gUp x := fun x _ => by
    dsimp [gUp]
    by_cases h1 : x ≤ e1 - δ
    · have hne : ¬ e1 ≤ x := by linarith
      simp [h1, hne]
    · by_cases h2 : x ≤ e1
      · by_cases h3 : e1 ≤ x
        · have hx_eq : x = e1 := le_antisymm h2 h3
          subst hx_eq
          simp only [if_neg h1, if_pos le_rfl, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
          simp [e1, Real.exp_neg]
        · simp only [if_neg h1, if_pos h2, if_neg h3]
          exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      · have h3 : e1 ≤ x := le_of_not_ge h2
        simp [h1, h2, h3]
  have hint_up : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gUp :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgUp_nn _ (Real.exp_pos (-u))
      have hle := hgUp_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gUp_le : ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤ 2 + ε / (4 * zeroCutoffConstant) := by
    let b : ℝ := -Real.log (e1 - δ)
    have hb_gt1 : 1 < b := by
      have hlt : Real.log (e1 - δ) < -1 := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log (by linarith) (by linarith)
      dsimp [b]; linarith
    have hint_Ioc01 := hint_up.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) 1) => hu.1)
    have hint_Ioi1 := hint_up.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_Ioc1b := hint_Ioi1.mono_set (fun u (hu : u ∈ Set.Ioc (1 : ℝ) b) => hu.1)
    have hint_Ioib := hint_Ioi1.mono_set (Set.Ioi_subset_Ioi hb_gt1.le)
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsplit2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 b ∪ Set.Ioi b := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ b; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsub1 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 2 := by
      calc ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            have hge : e1 ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
            have heq_gUp : gUp (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
              dsimp [gUp]; split_ifs with h1 h2
              · exfalso; linarith
              · have hx_eq : Real.exp (-u) = e1 := le_antisymm h2 hge
                rw [hx_eq, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
                simp [e1, Real.exp_neg]
              · rfl
            rw [heq_gUp, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
        _ = 2 := integral_rpow_neg_half_Ioc_zero_one
    have hsub3 : ∫ u in Set.Ioi b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hle : Real.exp (-u) ≤ e1 - δ := by
        rw [← Real.exp_log (by linarith : 0 < e1 - δ)]
        exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
      simp [gUp, hle]
    have hsub2 : ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤
        Real.exp 1 * (b - 1) := by
      calc ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          ≤ ∫ _u in Set.Ioc 1 b, Real.exp 1 := by
            refine setIntegral_mono_on hint_Ioc1b (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu1 : 1 ≤ u := hu.1.le
            have hrpow_le1 : u ^ ((-1 / 2 : ℝ)) ≤ 1 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (by norm_num))
            have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hle1 : u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 := by
              calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 * 1 :=
                    mul_le_mul hrpow_le1 hexp_le1 (Real.exp_pos _).le zero_le_one
                _ = 1 := one_mul 1
            calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
                ≤ 1 * Real.exp 1 := mul_le_mul hle1 (hgUp_le_e _ (Real.exp_pos (-u)))
                  (hgUp_nn _ (Real.exp_pos (-u))) zero_le_one
              _ = Real.exp 1 := one_mul _
        _ = Real.exp 1 * (b - 1) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hb_gt1.le, smul_eq_mul, mul_comm]
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc01 hint_Ioi1, hsub1, hsplit2,
      setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
        measurableSet_Ioi hint_Ioc1b hint_Ioib, hsub3, add_zero]
    linarith [herr_up]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PUp, hPUp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gUp x + η) (hgUp_cont.add continuousOn_const) η hη_pos
  refine ⟨PUp, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPUp x hx)).1
    linarith [hgu_ge x hx]
  · have hPUp_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, PUp.eval x ≤ gUp x + 2 * η := fun x hx => by
      have h1 := (abs_lt.mp (hPUp x hx)).2; linarith
    have hint_PUp : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PUp.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PUp.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PUp.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hle : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
        2 * η * Real.sqrt Real.pi := by
      have hrhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) +
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_add hint_up (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hrhs]
      refine setIntegral_mono_on hint_PUp (hint_up.add (karamata_dom_int.const_mul (2 * η)))
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPUp_le _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 + ε / (4 * zeroCutoffConstant) + 2 * η * Real.sqrt Real.pi := by linarith [hle, hint_gUp_le]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Lower Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_lower_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PLo : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, PLo.eval x ≤ (if Real.exp (-1) ≤ x then x⁻¹ else 0)) ∧
      2 * zeroCutoffConstant - ε / 2 ≤ zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    have hP3 := P3_prod_pos le_rfl
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_lo : Tendsto (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) 0 := by
      refine continuousAt_const.mul (continuousAt_const.add
        (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [he1_pos.ne'])))
    have h0 : 2 * Real.exp 1 * (1 + Real.log (e1 + 0)) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hlim_loglo : Tendsto (fun δ : ℝ => -Real.log (e1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ => -Real.log (e1 + δ)) 0 :=
      (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [Real.exp_ne_zero])).neg
    have h0 : -Real.log (e1 + 0) = 1 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < (1 - e1) / 2 ∧
      2 * Real.exp 1 * (1 + Real.log (e1 + δ)) < ε / (4 * zeroCutoffConstant) ∧
      (1 / 2 : ℝ) < -Real.log (e1 + δ) := by
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (1 - e1) / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h4 := hlim_lo.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    have h5 := hlim_loglo.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h2, h4, h5] with δ h0 hb hd he
    exact ⟨h0, hb, hd, he⟩
  obtain ⟨δ, hδ_pos, hδ_1me1, herr_lo, hlog_half⟩ := hev_δ.exists
  let gLo : ℝ → ℝ := fun x =>
    if x ≤ e1 then 0
    else if x ≤ e1 + δ then (e1 + δ)⁻¹ * ((x - e1) / δ)
    else x⁻¹
  have hgLo_nn : ∀ x : ℝ, 0 < x → 0 ≤ gLo x := fun x hx => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgLo_le_e : ∀ x : ℝ, 0 < x → gLo x ≤ Real.exp 1 := fun x _ => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · have hinv : (e1 + δ)⁻¹ ≤ Real.exp 1 := by
        rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
        exact inv_anti₀ he1_pos (by linarith)
      calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (inv_nonneg.mpr (by linarith))
        _ = (e1 + δ)⁻¹ := mul_one _
        _ ≤ Real.exp 1 := hinv
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (by linarith [not_le.mp h2])
  have hgLo_cont : ContinuousOn gLo (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min ((e1 + δ)⁻¹ * ((x - e1) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gLo]
    split_ifs with hx1 hx2
    · have hle0 : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) :=
        mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ x⁻¹ := by
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv_le : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) hx2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ = (e1 + δ)⁻¹ := mul_one _
          _ ≤ x⁻¹ := hinv_le
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 + δ < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := by
        have hfrac : 1 ≤ (x - e1) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ (e1 + δ)⁻¹ := inv_anti₀ (by linarith) hgt.le
        calc x⁻¹ ≤ (e1 + δ)⁻¹ := hinv_le
          _ = (e1 + δ)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgl_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x ≤ (if e1 ≤ x then x⁻¹ else 0) := fun x _ => by
    dsimp [gLo]
    by_cases h1 : x ≤ e1
    · rw [if_pos h1]; split_ifs with h3
      · exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    · have h3 : e1 ≤ x := le_of_not_ge h1
      rw [if_neg h1, if_pos h3]
      by_cases h2 : x ≤ e1 + δ
      · rw [if_pos h2]
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) h2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ ≤ x⁻¹ := by linarith
      · rw [if_neg h2]
  have hint_lo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gLo :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgLo_nn _ (Real.exp_pos (-u))
      have hle := hgLo_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gLo_ge : 2 - ε / (4 * zeroCutoffConstant) ≤ ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
    let a : ℝ := -Real.log (e1 + δ)
    have ha_lt1 : a < 1 := by
      have hgt : -1 < Real.log (e1 + δ) := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log he1_pos (by linarith)
      dsimp [a]; linarith
    have ha_half : (1 / 2 : ℝ) < a := hlog_half
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ a; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hint_Ioc0a := hint_lo.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => hu.1)
    have hint_Ioia := hint_lo.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ a))
    have hge_part2 : 0 ≤ ∫ u in Set.Ioi a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
        (Real.exp_pos _).le) (hgLo_nn _ (Real.exp_pos (-u)))
    have hpart1 : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) =
        ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hge : e1 + δ ≤ Real.exp (-u) := by
        rw [← Real.exp_log (by linarith : 0 < e1 + δ)]
        exact Real.exp_le_exp.mpr (by linarith [hu.2])
      have heq_gLo : gLo (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
        dsimp [gLo]; split_ifs with h1 h2
        · exfalso; linarith
        · have hx_eq : Real.exp (-u) = e1 + δ := le_antisymm h2 hge
          rw [hx_eq, show (e1 + δ - e1) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
        · rfl
      rw [heq_gLo, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
    have hdiff_int : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) =
        2 - ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      have hsp : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a ∪ Set.Ioc a 1 := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩; by_cases ha' : u ≤ a; exact Or.inl ⟨h1, ha'⟩; exact Or.inr ⟨lt_of_not_ge ha', h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) := by
        rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
      have hadd := setIntegral_union hdisj measurableSet_Ioc
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => ⟨hu.1, by linarith [hu.2]⟩))
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc a 1) => ⟨by linarith [hu.1], hu.2⟩))
      rw [← hsp, integral_rpow_neg_half_Ioc_zero_one] at hadd
      linarith
    have hgap_le : ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) ≤ 2 * Real.exp 1 * (1 - a) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc a 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      calc ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ))
          ≤ ∫ _u in Set.Ioc a 1, (2 * Real.exp 1 : ℝ) := by
            refine setIntegral_mono_on hu_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu_ge : (1 / 2 : ℝ) ≤ u := by linarith [hu.1]
            have hrpow_le : u ^ ((-1 / 2 : ℝ)) ≤ 2 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              have hsq : (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
                have h1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ u := by norm_num; linarith
                calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
              have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
              norm_num at hinv; exact hinv
            have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
            linarith
        _ = 2 * Real.exp 1 * (1 - a) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ha_lt1.le, smul_eq_mul, mul_comm]
    have h1ma : 1 - a = 1 + Real.log (e1 + δ) := by dsimp [a]; ring
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc0a hint_Ioia, hpart1, hdiff_int]
    rw [h1ma] at hgap_le
    linarith [herr_lo]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PLo, hPLo⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gLo x - η) (hgLo_cont.sub continuousOn_const) η hη_pos
  refine ⟨PLo, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPLo x hx)).2
    linarith [hgl_le x hx]
  · have hPLo_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x - 2 * η ≤ PLo.eval x := fun x hx => by
      have h1 := (abs_lt.mp (hPLo x hx)).1; linarith
    have hint_PLo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PLo.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PLo.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PLo.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hge : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
        2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      have hlhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) -
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_sub hint_lo (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hlhs]
      refine setIntegral_mono_on (hint_lo.sub (karamata_dom_int.const_mul (2 * η))) hint_PLo
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPLo_ge _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : 2 - ε / (4 * zeroCutoffConstant) - 2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      linarith [hge, hint_gLo_ge]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Karamata's 1931 real Tauberian theorem applied to `w(n) = a(n)/n`:
`√s * ∑_{n ≤ exp(1/s)} a(n) / n → 2 * zeroCutoffConstant` as `s → 0+`. -/
theorem karamata_step_limit :
    Tendsto (fun s : ℝ => Real.sqrt s * ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * zeroCutoffConstant)) := by
  let e1 : ℝ := Real.exp (-1)
  let g : ℝ → ℝ := fun x => if e1 ≤ x then x⁻¹ else 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨PUp, hPUp_ge, hI_PUp⟩ := karamata_upper_poly hε
  obtain ⟨PLo, hPLo_le, hI_PLo⟩ := karamata_lower_poly hε
  -- Step 5: Apply karamata_polynomial to PUp and PLo and sandwich the target sum!
  have hev_up := (Metric.tendsto_nhds.mp (karamata_polynomial PUp)) (ε / 2) (by positivity)
  have hev_lo := (Metric.tendsto_nhds.mp (karamata_polynomial PLo)) (ε / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hev_up, hev_lo] with s hs hup hlo
  have hs_pos : 0 < s := hs
  -- Rewrite the finite sum ∑_{n ≤ exp(1/s)} a(n)/n as ∑' n, w(n) * x_n * g(x_n)
  have hsum_eq : ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ) =
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    have hsupp : ∀ n : ℕ, n ∉ Icc 1 ⌊Real.exp (1 / s)⌋₊ →
        noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [noMod1Harm]
      · have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
          by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨hn_ge1, le_of_not_gt hle⟩)
        have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
          have := Nat.lt_floor_add_one (Real.exp (1 / s))
          have h1 : (⌊Real.exp (1 / s)⌋₊ + 1 : ℕ) ≤ n := hgt_fl
          have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hlog_gt : 1 / s < Real.log n := by
          rw [← Real.log_exp (1 / s)]
          exact Real.log_lt_log (Real.exp_pos _) hgt_exp
        have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
          refine Real.exp_lt_exp.mpr ?_
          have := (div_lt_iff₀ hs_pos).mp hlog_gt
          linarith
        rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
        simp
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hn_le : (n : ℝ) ≤ Real.exp (1 / s) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hn).2
    have hlog_le : Real.log n ≤ 1 / s := by
      rw [← Real.log_exp (1 / s)]
      exact Real.log_le_log (Nat.cast_pos.mpr hn_ge1) hn_le
    have hge_e1 : e1 ≤ Real.exp (-s * Real.log n) := by
      refine Real.exp_le_exp.mpr ?_
      have := (le_div_iff₀ hs_pos).mp hlog_le
      linarith
    simp only [noMod1Harm, if_neg hn0, g, if_pos hge_e1,
      mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  -- Summability for the three series at this s > 0
  have hsum_poly : ∀ P : ℝ[X], Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n)))) := by
    intro P
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
    refine ((summable_noMod1Harm_mul_exp hs_pos).mul_left (max M 0)).of_norm_bounded fun n => ?_
    have hn_log : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (noMod1Harm_nonneg n),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hMb := le_trans (hM _ hexp_mem) (le_max_left M 0)
    have hbase_nn : 0 ≤ noMod1Harm n * Real.exp (-s * Real.log n) :=
      mul_nonneg (noMod1Harm_nonneg n) (Real.exp_pos _).le
    calc noMod1Harm n * (Real.exp (-s * Real.log n) * ‖P.eval (Real.exp (-s * Real.log n))‖)
        = (noMod1Harm n * Real.exp (-s * Real.log n)) * ‖P.eval (Real.exp (-s * Real.log n))‖ := by ring
      _ ≤ (noMod1Harm n * Real.exp (-s * Real.log n)) * max M 0 := mul_le_mul_of_nonneg_left hMb hbase_nn
      _ = max M 0 * (noMod1Harm n * Real.exp (-s * Real.log n)) := by ring
  have hsum_g : Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n)))) := by
    refine summable_of_ne_finset_zero (s := Icc 1 ⌊Real.exp (1 / s)⌋₊) fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [noMod1Harm]
    · have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
      have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp (1 / s))
        have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊Real.exp (1 / s)⌋₊ + 1 ≤ n by omega)
        linarith
      have hlog_gt : 1 / s < Real.log n := by
        rw [← Real.log_exp (1 / s)]; exact Real.log_lt_log (Real.exp_pos _) hgt_exp
      have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
        refine Real.exp_lt_exp.mpr ?_; have := (div_lt_iff₀ hs_pos).mp hlog_gt; linarith
      rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
      simp
  have hsand_up : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PUp.eval (Real.exp (-s * Real.log n))) := by
    refine hsum_g.tsum_le_tsum (fun n => ?_) (hsum_poly PUp)
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPUp_ge _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  have hsand_lo : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PLo.eval (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    refine (hsum_poly PLo).tsum_le_tsum (fun n => ?_) hsum_g
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPLo_le _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  rw [Real.dist_eq] at hup hlo ⊢
  rw [hsum_eq, abs_lt]
  have hup2 := (abs_lt.mp hup).2
  have hlo1 := (abs_lt.mp hlo).1
  have hsq_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hle_tot := mul_le_mul_of_nonneg_left hsand_up hsq_nn
  have hge_tot := mul_le_mul_of_nonneg_left hsand_lo hsq_nn
  constructor <;> linarith

/-- Harmonic sum asymptotic along `X : ℕ`:
`(∑_{n=1}^X a(n) / n) / √(log X) → 2 * zeroCutoffConstant`. -/
theorem tendsto_harmonic_noMod1_div_sqrt_log :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, noMod1Ind n / (n : ℝ)) / Real.sqrt (Real.log X))
      atTop (𝓝 (2 * zeroCutoffConstant)) := by
  have hs_lim : Tendsto (fun X : ℕ => (Real.log X)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
  have hcomp := karamata_step_limit.comp hs_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  change Real.sqrt (Real.log X)⁻¹ * ∑ n ∈ Icc 1 ⌊Real.exp (1 / (Real.log X)⁻¹)⌋₊, noMod1Ind n / (n : ℝ) = _
  rw [one_div, inv_inv, Real.exp_log hX_pos, Nat.floor_natCast, Real.sqrt_inv, inv_mul_eq_div]

/-! ### Part 4.4: Dirichlet Convolution Bridge + Summation by Parts → Clause 4 -/

/-- Exact Dirichlet convolution identity:
`∑_{n=1}^X a(n) log n = ∑_{m=1}^X a(m) * psiA (X / m)`. -/
lemma sum_noMod1_log_eq_conv (X : ℕ) :
    ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
      ∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m) := by
  have h1 : ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
      ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd_dvd; omega
    have hq0 : n / d ≠ 0 := by
      have hmul := Nat.div_mul_cancel hd_dvd
      intro h; rw [h, zero_mul] at hmul; omega
    have hmul_eq : noMod1Ind n = noMod1Ind (n / d) * noMod1Ind d := by
      conv_lhs => rw [← Nat.div_mul_cancel hd_dvd]
      exact noMod1Ind_mul hq0 hd0
    rw [hmul_eq]; ring
  rw [h1]
  have h3 : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) =
      ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d := by
    have hLHS : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) =
        ∑ p ∈ (Icc 1 X).sigma Nat.divisors, noMod1Ind (p.1 / p.2) * (noMod1Ind p.2 * Λ p.2) :=
      Finset.sum_sigma' (Icc 1 X) Nat.divisors (fun n d => noMod1Ind (n / d) * (noMod1Ind d * Λ d))
    have hRHS : ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d =
        ∑ p ∈ (Icc 1 X).sigma (fun m => Icc 1 (X / m)), noMod1Ind p.1 * (noMod1Ind p.2 * Λ p.2) := by
      calc ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d
          = ∑ m ∈ Icc 1 X, ∑ d ∈ Icc 1 (X / m), noMod1Ind m * (noMod1Ind d * Λ d) :=
            Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
        _ = ∑ p ∈ (Icc 1 X).sigma (fun m => Icc 1 (X / m)), noMod1Ind p.1 * (noMod1Ind p.2 * Λ p.2) :=
            Finset.sum_sigma' (Icc 1 X) (fun m => Icc 1 (X / m)) (fun m d => noMod1Ind m * (noMod1Ind d * Λ d))
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hn1, hnX⟩, hd_dvd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have hq_le : n / d ≤ X := le_trans (Nat.div_le_self n d) hnX
      have hd_le : d ≤ X / (n / d) := by
        rw [Nat.le_div_iff_mul_le hq_pos, mul_comm, Nat.div_mul_cancel hd_dvd]
        exact hnX
      exact ⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, hd_le⟩⟩
    · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h1' := Nat.div_mul_cancel hp₁.2.1
      have h2' := Nat.div_mul_cancel hp₂.2.1
      have hn : n₁ = n₂ := by rw [← h1', ← h2', hq]
      subst hn; rfl
    · intro ⟨m, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hm1, _⟩, ⟨hd1, hd_le⟩⟩
      have hmd_le : m * d ≤ X := by
        have := (Nat.le_div_iff_mul_le hm1).mp hd_le
        linarith
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hmd_le⟩, dvd_mul_left d m, by positivity⟩
      · simp [Nat.mul_div_cancel m (by omega : 0 < d)]
    · intro ⟨n, d⟩ _; rfl
  rw [h3]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  unfold psiA
  rw [Nat.floor_div_eq_div]

/-- Tail harmonic bound: `∑_{m ∈ Ioc M X} 1 / m ≤ Real.log (X / M) + 1` for `1 ≤ M ≤ X`. -/
lemma sum_inv_Ioc_le {M X : ℕ} (hM : 1 ≤ M) (hMX : M ≤ X) :
    ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) ≤ Real.log ((X : ℝ) / (M : ℝ)) + 1 := by
  -- Direct telescoping bound: for every m ≥ 2, 1/m ≤ log(m) - log(m-1)
  have hstep : ∀ m : ℕ, 2 ≤ m → (1 : ℝ) / (m : ℝ) ≤ Real.log m - Real.log ((m - 1 : ℕ) : ℝ) := by
    intro m hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← Real.log_div hm_pos.ne' hpos.ne', hcast]
    have hrew : (m : ℝ) / ((m : ℝ) - 1) = (1 - (1 : ℝ) / (m : ℝ))⁻¹ := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      field_simp [hm_pos.ne', hm1]
    rw [hrew, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 - (1 : ℝ) / (m : ℝ) by
      have : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div hm_pos (by norm_num)]; exact_mod_cast hm2
      linarith)
    linarith
  have htelesc : ∑ m ∈ Ioc M X, (Real.log m - Real.log ((m - 1 : ℕ) : ℝ)) =
      Real.log X - Real.log M := by
    induction X, hMX using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Ioc M (k + 1) = insert (k + 1) (Ioc M k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; ring
  have hsum_le : ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ Ioc M X, (Real.log m - Real.log ((m - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun m hm => hstep m (by have := (Finset.mem_Ioc.mp hm).1; omega)
  have hX_ne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htelesc, ← Real.log_div hX_ne hM_ne] at hsum_le
  linarith

/-- Logarithmic-weighted asymptotic: `(∑_{n=1}^X a(n) log n) / (X √(log X)) → zeroCutoffConstant`. -/
theorem tendsto_sum_noMod1_log_div :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)))
      atTop (𝓝 zeroCutoffConstant) := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    exact div_pos (Real.sqrt_pos.mpr (by positivity [P3_prod_pos le_rfl])) Real.pi_pos
  have hpsiA_le : ∀ y : ℝ, 0 ≤ y → psiA y ≤ (Real.log 4 + 4) * y := fun y hy => by
    have h1 : psiA y ≤ ψ y := by
      unfold psiA
      rw [Chebyshev.psi_eq_sum_Icc]
      have h0 : ∑ n ∈ Icc 0 ⌊y⌋₊, Λ n = ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n := by
        have : Icc 0 ⌊y⌋₊ = insert 0 (Icc 1 ⌊y⌋₊) := by ext k; simp; omega
        rw [this, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      rw [h0]
      exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (noMod1Ind_le_one n)
    exact le_trans h1 (Chebyshev.psi_le_const_mul_self hy)
  have hpsiA_nn : ∀ y : ℝ, 0 ≤ psiA y := fun y =>
    Finset.sum_nonneg fun n _ => mul_nonneg (noMod1Ind_nonneg n) ArithmeticFunction.vonMangoldt_nonneg
  -- Compare (∑ a(n) log n) / (X √(log X)) with (1/2) * (∑ a(m)/m) / √(log X)
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) -
      (1 / 2 : ℝ) * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := 2 * zeroCutoffConstant + 1
    have hK_pos : 0 < K := by positivity
    let η : ℝ := ε / (2 * K)
    have hη_pos : 0 < η := by positivity
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp tendsto_psiA_div_self) η hη_pos
    let R : ℕ := max 2 (⌈R₀⌉₊ + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hpsi_close : ∀ y : ℝ, (R : ℝ) ≤ y → |psiA y / y - 1 / 2| < η := fun y hy => by
      have hge : R₀ ≤ y := le_trans (le_trans (Nat.le_ceil R₀)
        (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 2 (⌈R₀⌉₊ + 1))))) hy
      simpa [Real.dist_eq] using hR₀ y hge
    -- Eventually H(X) / √(log X) ≤ K and tail error / √(log X) < ε / 2
    have hev_H : ∀ᶠ X : ℕ in atTop,
        (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X) ≤ K := by
      have h1 := (Metric.tendsto_atTop.mp tendsto_harmonic_noMod1_div_sqrt_log) 1 zero_lt_one
      rw [eventually_atTop]
      obtain ⟨N₁, hN₁⟩ := h1
      exact ⟨N₁, fun X hX => by
        have h := hN₁ X hX
        rw [Real.dist_eq, abs_lt] at h
        dsimp [K]; linarith⟩
    let Ctail : ℝ := (Real.log 4 + 5) * (Real.log (2 * (R : ℝ)) + 1)
    have htail_lim : Tendsto (fun X : ℕ => Ctail / Real.sqrt (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hev_tail : ∀ᶠ X : ℕ in atTop, Ctail / Real.sqrt (Real.log X) < ε / 2 := by
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by positivity)
      rw [eventually_atTop]
      exact ⟨max 2 N₂, fun X hX => by
        have h := hN₂ X (le_trans (le_max_right _ _) hX)
        rw [Real.dist_eq, sub_zero] at h
        exact (abs_lt.mp h).2⟩
    have hev_all := hev_H.and (hev_tail.and (eventually_ge_atTop (2 * R)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
    refine ⟨N, fun X hX => ?_⟩
    rcases hN X hX with ⟨hH_le, htail_lt, hX_big⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    rw [Real.dist_eq, sub_zero, sum_noMod1_log_eq_conv]
    let M : ℕ := X / R
    have hM_ge2 : 2 ≤ M := by
      dsimp [M]; exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr (by omega)
    have hM_leX : M ≤ X := Nat.div_le_self X R
    have hrew : (∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m)) / ((X : ℝ) * Real.sqrt (Real.log X)) -
        (1 / 2 : ℝ) * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)) =
        (∑ m ∈ Icc 1 X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))) /
          ((X : ℝ) * Real.sqrt (Real.log X)) := by
      have hcomb : ∑ m ∈ Icc 1 X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)) =
          (∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m)) -
          (1 / 2 : ℝ) * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hcomb, sub_div]
      congr 1
      field_simp [hX_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hX_pos hsq_pos)]
    -- Split Icc 1 X into Icc 1 M and Ioc M X
    have hsplit : Icc 1 X = Icc 1 M ∪ Ioc M X := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 M) (Ioc M X) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    -- Head part (1 ≤ m ≤ M): X / m ≥ R so |psiA(X/m) - (1/2)*(X/m)| ≤ η * (X / m)
    have hhead : |∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| ≤
        η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
      calc |∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))|
          ≤ ∑ m ∈ Icc 1 M, |noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Icc 1 M, η * (X : ℝ) * (noMod1Ind m / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have hXm_pos : (0 : ℝ) < (X : ℝ) / (m : ℝ) := div_pos hX_pos hm_pos
            have hXm_geR : (R : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hm_pos]
              have hprod : m * R ≤ X := le_trans (Nat.mul_le_mul_right R hmM) (Nat.div_mul_le_self X R)
              exact_mod_cast (by linarith : R * m ≤ X)
            have hcl := (hpsi_close ((X : ℝ) / m) hXm_geR).le
            have hmul_cl : |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)| ≤ η * ((X : ℝ) / m) := by
              set y : ℝ := (X : ℝ) / m
              have h1 : |psiA y - (1 / 2 : ℝ) * y| = |psiA y / y - 1 / 2| * y := by
                calc |psiA y - (1 / 2 : ℝ) * y|
                    = |(psiA y / y - 1 / 2) * y| := by congr 1; field_simp [hXm_pos.ne']
                  _ = |psiA y / y - 1 / 2| * y := by rw [abs_mul, abs_of_pos hXm_pos]
              rw [h1]
              exact mul_le_mul_of_nonneg_right hcl hXm_pos.le
            rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg m)]
            calc noMod1Ind m * |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)|
                ≤ noMod1Ind m * (η * ((X : ℝ) / m)) :=
                  mul_le_mul_of_nonneg_left hmul_cl (noMod1Ind_nonneg m)
              _ = η * (X : ℝ) * (noMod1Ind m / (m : ℝ)) := by ring
        _ = η * (X : ℝ) * (∑ m ∈ Icc 1 M, noMod1Ind m / (m : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM_leX)
              fun m _ _ => div_nonneg (noMod1Ind_nonneg m) (Nat.cast_nonneg m)
    -- Tail part (M < m ≤ X): |psiA(X/m) - (1/2)*(X/m)| ≤ (log 4 + 5) * (X/m)
    have htail : |∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| ≤
        (X : ℝ) * Ctail := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hX_div_M : (X : ℝ) / (M : ℝ) ≤ 2 * (R : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        have h1 : X < (M + 1) * R := by
          dsimp [M]
          have hrem := Nat.div_add_mod X R
          have hlt := Nat.mod_lt X (by omega : 0 < R)
          nlinarith
        have h2 : M + 1 ≤ 2 * M := by omega
        have h3 : X ≤ 2 * R * M := by nlinarith
        exact_mod_cast h3
      calc |∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))|
          ≤ ∑ m ∈ Ioc M X, |noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Ioc M X, (Real.log 4 + 5) * (X : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_pos : (0 : ℝ) < (m : ℝ) := by
              have := (Finset.mem_Ioc.mp hm).1; exact_mod_cast (by omega : 0 < m)
            have hXm_nn : 0 ≤ (X : ℝ) / (m : ℝ) := div_nonneg hX_pos.le hm_pos.le
            have hbound_y : |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)| ≤
                (Real.log 4 + 5) * ((X : ℝ) / m) := by
              have h1 := hpsiA_le ((X : ℝ) / m) hXm_nn
              have h2 := hpsiA_nn ((X : ℝ) / m)
              have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              rw [abs_le]; constructor <;> nlinarith
            rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg m)]
            calc noMod1Ind m * |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)|
                ≤ 1 * ((Real.log 4 + 5) * ((X : ℝ) / m)) :=
                  mul_le_mul (noMod1Ind_le_one m) hbound_y (abs_nonneg _) zero_le_one
              _ = (Real.log 4 + 5) * (X : ℝ) * ((1 : ℝ) / (m : ℝ)) := by ring
        _ = (Real.log 4 + 5) * (X : ℝ) * ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.log 4 + 5) * (X : ℝ) * (Real.log ((X : ℝ) / (M : ℝ)) + 1) := by
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            exact mul_le_mul_of_nonneg_left (sum_inv_Ioc_le (by omega) hM_leX) (by positivity)
        _ ≤ (Real.log 4 + 5) * (X : ℝ) * (Real.log (2 * (R : ℝ)) + 1) := by
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [Real.log_le_log (div_pos hX_pos hM_pos) hX_div_M]
        _ = (X : ℝ) * Ctail := by dsimp [Ctail]; ring
    have htri := abs_add_le
      (∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))
      (∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))
    calc |(∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))) +
          (∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))| /
            ((X : ℝ) * Real.sqrt (Real.log X))
        ≤ (η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) + (X : ℝ) * Ctail) /
            ((X : ℝ) * Real.sqrt (Real.log X)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hX_pos hsq_pos).le
      _ = η * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)) +
            Ctail / Real.sqrt (Real.log X) := by
          field_simp [hX_pos.ne', hsq_pos.ne']
      _ ≤ η * K + Ctail / Real.sqrt (Real.log X) := by
          linarith [mul_le_mul_of_nonneg_left hH_le hη_pos.le]
      _ < ε / 2 + ε / 2 := by
          have hηK : η * K = ε / 2 := by dsimp [η]; field_simp [hK_pos.ne']
          linarith
      _ = ε := by ring
  have hmain := hdiff_zero.add (tendsto_harmonic_noMod1_div_sqrt_log.const_mul (1 / 2 : ℝ))
  have hlim_val : (0 : ℝ) + (1 / 2 : ℝ) * (2 * zeroCutoffConstant) = zeroCutoffConstant := by ring
  rw [hlim_val] at hmain
  refine hmain.congr fun X => by ring

/-- **Clause 4 (Landau–Ramanujan asymptotic):**
`density X {n | classCount n 2 0 = 0} * √(log X) → zeroCutoffConstant` as `X → ∞`. -/
theorem clause4 :
    Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X))
      atTop (𝓝 zeroCutoffConstant) := by
  have hS_eq : ∀ X : ℕ, (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) =
      density X (fun n => classCount n 2 0 = 0) := by
    intro X
    unfold density noMod1Ind
    congr 1
    rw [Finset.sum_boole]
    congr 1
    convert rfl
  -- Summation by parts: 0 ≤ S(X) log X - ∑_{n=1}^X a(n) log n ≤ X
  have hsbp : ∀ X : ℕ, 1 ≤ X →
      0 ≤ (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) ∧
      (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) ≤ (X : ℝ) := by
    intro X hX
    have hsum_id := sum_smul_eq_sub_sum_diff noMod1Ind (fun n => Real.log n) 1 X hX
    simp only [smul_eq_mul] at hsum_id
    have hcomm : ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
        ∑ n ∈ Icc 1 X, Real.log n * noMod1Ind n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    have hdiff_eq : (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X -
        (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) =
        ∑ n ∈ Ico 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
          (∑ k ∈ Icc 1 n, noMod1Ind k) := by
      rw [hcomm, hsum_id]; ring
    rw [hdiff_eq]
    constructor
    · refine Finset.sum_nonneg fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hlog_ge : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
      exact mul_nonneg hlog_ge (Finset.sum_nonneg fun k _ => noMod1Ind_nonneg k)
    · calc ∑ n ∈ Ico 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
            (∑ k ∈ Icc 1 n, noMod1Ind k)
          ≤ ∑ _n ∈ Ico 1 X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hSn_le : ∑ k ∈ Icc 1 n, noMod1Ind k ≤ (n : ℝ) := by
              calc ∑ k ∈ Icc 1 n, noMod1Ind k ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) :=
                    Finset.sum_le_sum fun k _ => noMod1Ind_le_one k
                _ = (n : ℝ) := by simp
            have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) hn_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
              have hrew : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                push_cast; field_simp [hn_pos.ne']; ring
              linarith
            have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
              sub_nonneg.mpr (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * (∑ k ∈ Icc 1 n, noMod1Ind k)
                ≤ (1 / (n : ℝ)) * (n : ℝ) :=
                  mul_le_mul hlog_le hSn_le (Finset.sum_nonneg fun k _ => noMod1Ind_nonneg k) (by positivity)
              _ = 1 := one_div_mul_cancel hn_pos.ne'
        _ = ((X - 1 : ℕ) : ℝ) := by simp
        _ ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
  -- Difference tends to 0 by squeeze with 1 / √(log X)
  have hgap_zero : Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X) -
      (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)))
      atTop (𝓝 0) := by
    have hlim_inv : Tendsto (fun X : ℕ => (1 : ℝ) / Real.sqrt (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (g := fun X : ℕ => (1 : ℝ) / Real.sqrt (Real.log X)) ?_ ?_ hlim_inv
    · filter_upwards [eventually_ge_atTop 2] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsq_mul : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
        Real.mul_self_sqrt hlog_pos.le
      rw [← hS_eq X]
      have hrew : (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) * Real.sqrt (Real.log X) -
          (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) =
          ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
            ((X : ℝ) * Real.sqrt (Real.log X)) := by
        field_simp [hX_pos.ne', hsq_pos.ne']
        rw [sq, hsq_mul]
      rw [hrew]
      exact div_nonneg (hsbp X (by omega)).1 (mul_pos hX_pos hsq_pos).le
    · filter_upwards [eventually_ge_atTop 2] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsq_mul : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
        Real.mul_self_sqrt hlog_pos.le
      rw [← hS_eq X]
      have hrew : (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) * Real.sqrt (Real.log X) -
          (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) =
          ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
            ((X : ℝ) * Real.sqrt (Real.log X)) := by
        field_simp [hX_pos.ne', hsq_pos.ne']
        rw [sq, hsq_mul]
      rw [hrew]
      calc ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
              ((X : ℝ) * Real.sqrt (Real.log X))
          ≤ (X : ℝ) / ((X : ℝ) * Real.sqrt (Real.log X)) :=
            div_le_div_of_nonneg_right (hsbp X (by omega)).2 (mul_pos hX_pos hsq_pos).le
        _ = 1 / Real.sqrt (Real.log X) := by field_simp [hX_pos.ne', hsq_pos.ne']
  have hcomb := hgap_zero.add tendsto_sum_noMod1_log_div
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => by ring

end LandauRamanujan

end MO216198

namespace OMA.P_mo_216198_R2_H2

open OMA.S_mo_216198 OMA.R_mo_216198_R2 Filter Finset
open scoped BigOperators Topology ArithmeticFunction Classical

private lemma chi4_val (k : ℕ) :
    ((ZMod.χ₄ (k : ZMod 4) : ℤ) : ℝ) =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  have hm : (k : ZMod 4) = ((k % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod k 4).symm
  rw [hm]
  have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases h : k % 4 <;> norm_num [ZMod.χ₄]

private lemma sum_chi4_eq (n : ℕ) :
    (∑ d ∈ Finset.Ioc 0 n, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)) =
      if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIoc : Finset.Ioc 0 (m + 1) = insert (m + 1) (Finset.Ioc 0 m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc 0 m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, chi4_val]
    have hr : m % 4 < 4 := Nat.mod_lt m (by decide)
    have h1 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases h : m % 4 <;> norm_num

private lemma sbp_Ioc (c : ℕ → ℝ) (f : ℕ → ℝ) (D M : ℕ) (hDM : D + 1 ≤ M) :
    let S := fun n => ∑ d ∈ Finset.Ioc 0 n, c d
    (∑ d ∈ Finset.Ioc D M, c d * f d) =
      S M * f M - S D * f (D + 1) +
        ∑ d ∈ Finset.Ico (D + 1) M, S d * (f d - f (d + 1)) := by
  intro S
  have hc (k : ℕ) (hk : 1 ≤ k) : c k = S k - S (k - 1) := by
    dsimp [S]
    have hIoc : Finset.Ioc 0 k = insert k (Finset.Ioc 0 (k - 1)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ioc 0 (k - 1) := by simp
    rw [hIoc, Finset.sum_insert hnot]; ring
  induction M, hDM using Nat.le_induction with
  | base =>
    have hIoc : Finset.Ioc D (D + 1) = {D + 1} := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
      hc (D + 1) (by omega), Nat.add_sub_cancel]
    ring
  | succ m hm ih =>
    have hIoc : Finset.Ioc D (m + 1) = insert (m + 1) (Finset.Ioc D m) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc D m := by simp
    have hIco : Finset.Ico (D + 1) (m + 1) = insert m (Finset.Ico (D + 1) m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot' : m ∉ Finset.Ico (D + 1) m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, hIco, Finset.sum_insert hnot',
      hc (m + 1) (by omega), Nat.add_sub_cancel]
    ring

private lemma telescope_Ico (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ d ∈ Finset.Ico a b, (f d - f (d + 1))) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

private lemma abs_sum_chi4_mul_le (f : ℕ → ℝ) (hf_nn : ∀ d, 0 ≤ f d)
    (hf_anti : ∀ a b, 1 ≤ a → a ≤ b → f b ≤ f a) (D M : ℕ) (hDM : D + 1 ≤ M) :
    |∑ d ∈ Finset.Ioc D M, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) * f d| ≤ f (D + 1) := by
  let c : ℕ → ℝ := fun d => ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  let S : ℕ → ℝ := fun n => ∑ d ∈ Finset.Ioc 0 n, c d
  have hS (n : ℕ) : 0 ≤ S n ∧ S n ≤ 1 := by
    dsimp [S, c]; rw [sum_chi4_eq]; split_ifs <;> constructor <;> norm_num
  have hid := sbp_Ioc c f D M hDM
  change (∑ d ∈ Finset.Ioc D M, c d * f d) =
    S M * f M - S D * f (D + 1) + ∑ d ∈ Finset.Ico (D + 1) M, S d * (f d - f (d + 1)) at hid
  rw [show (∑ d ∈ Finset.Ioc D M, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) * f d) =
      ∑ d ∈ Finset.Ioc D M, c d * f d from rfl, hid, abs_le]
  constructor
  · have hsum_nn : 0 ≤ ∑ d ∈ Finset.Ico (D + 1) M, S d * (f d - f (d + 1)) := by
      refine Finset.sum_nonneg fun d hd => mul_nonneg (hS d).1 ?_
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
      exact sub_nonneg.mpr (hf_anti d (d + 1) hd1 (Nat.le_succ d))
    have h1 : 0 ≤ S M * f M := mul_nonneg (hS M).1 (hf_nn M)
    have h2 : S D * f (D + 1) ≤ 1 * f (D + 1) := mul_le_mul_of_nonneg_right (hS D).2 (hf_nn (D + 1))
    linarith
  · have hsum_le : (∑ d ∈ Finset.Ico (D + 1) M, S d * (f d - f (d + 1))) ≤ f (D + 1) - f M := by
      calc (∑ d ∈ Finset.Ico (D + 1) M, S d * (f d - f (d + 1)))
          ≤ ∑ d ∈ Finset.Ico (D + 1) M, (f d - f (d + 1)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
            have hdiff : 0 ≤ f d - f (d + 1) := sub_nonneg.mpr (hf_anti d (d + 1) hd1 (Nat.le_succ d))
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hS d).2 hdiff
        _ = f (D + 1) - f M := telescope_Ico f (D + 1) M hDM
    have h1 : S M * f M ≤ 1 * f M := mul_le_mul_of_nonneg_right (hS M).2 (hf_nn M)
    have h2 : 0 ≤ S D * f (D + 1) := mul_nonneg (hS D).1 (hf_nn (D + 1))
    linarith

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

private lemma tendsto_sum_chi4_div :
    Tendsto (fun D : ℕ => ∑ d ∈ Finset.Ioc 0 D, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) / d)
      atTop (𝓝 (Real.pi / 4)) := by
  have hleib : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * k + 1))
      atTop (𝓝 (Real.pi / 4)) := Real.tendsto_sum_pi_div_four
  have hhalf : Tendsto (fun D : ℕ => (D + 1) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b => ⟨2 * b, fun D hD => by omega⟩
  exact (hleib.comp hhalf).congr fun D => (sum_chi4_div_eq_leibniz D).symm

theorem h2_proved : OMA.R_mo_216198_R2.H2 := by
  let B : ℕ → ℝ := fun Y => (((Finset.Icc 1 Y).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℝ)
  let A : ℕ → ℝ := fun Y => (((Finset.Icc 1 Y).filter (fun n => classCount n 2 0 = 0)).card : ℝ)
  let c : ℕ → ℝ := fun d => ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  let K : ℝ := Real.sqrt (8 * ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1) / 4
  have hB_int (X : ℕ) :
      (((Finset.Icc 1 X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℤ) =
        ∑ d ∈ Finset.Ioc 0 X,
          (ZMod.χ₄ (d : ZMod 4) : ℤ) *
            (((Finset.Icc 1 (X / d)).filter (fun n => classCount n 2 0 = 0)).card : ℤ) := by
    let Af : ArithmeticFunction ℤ :=
      ⟨fun n => if n ≠ 0 ∧ classCount n 2 0 = 0 then 1 else 0, by simp⟩
    let Bf : ArithmeticFunction ℤ :=
      ⟨fun n => if n ≠ 0 ∧ (∃ x y : ℕ, n = x ^ 2 + y ^ 2) then 1 else 0, by simp⟩
    let Cf : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ (n : ZMod 4), by simp⟩
    have rel := OMA.R_mo_216198_R2.coefficient_relations
    have hBC : Bf = Cf * Af := by
      have h1 : Bf = Af * Cf := rel.1
      rw [h1, mul_comm]
    have count (P : ℕ → Prop) [DecidablePred P] (Y : ℕ) :
        (∑ n ∈ Finset.Ioc 0 Y, if n ≠ 0 ∧ P n then (1 : ℤ) else 0) =
          (((Finset.Icc 1 Y).filter P).card : ℤ) := by
      have same : (Finset.Ioc 0 Y).filter (fun n => n ≠ 0 ∧ P n) = (Finset.Icc 1 Y).filter P := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hn, hy⟩, _, hp⟩; exact ⟨⟨hn, hy⟩, hp⟩
        · rintro ⟨⟨hn, hy⟩, hp⟩; exact ⟨⟨hn, hy⟩, by omega, hp⟩
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, same]
    have hBf_sum :
        (((Finset.Icc 1 X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℤ) =
          ∑ n ∈ Finset.Ioc 0 X, Bf n := by
      rw [← count (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2) X]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [Bf]
    calc
      (((Finset.Icc 1 X).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℤ)
          = ∑ n ∈ Finset.Ioc 0 X, Bf n := hBf_sum
      _ = ∑ d ∈ Finset.Ioc 0 X, Cf d * ∑ n ∈ Finset.Ioc 0 (X / d), Af n := by
            rw [hBC, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      _ = _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hAf_sum : (∑ n ∈ Finset.Ioc 0 (X / d), Af n) =
                (((Finset.Icc 1 (X / d)).filter (fun n => classCount n 2 0 = 0)).card : ℤ) := by
              rw [← count (fun n => classCount n 2 0 = 0) (X / d)]
              refine Finset.sum_congr rfl fun n _ => ?_
              dsimp [Af]
            rw [hAf_sum]
            rfl
  have hB_sum (X : ℕ) : B X = ∑ d ∈ Finset.Ioc 0 X, c d * A (X / d) := by
    have h := congr_arg (fun z : ℤ => (z : ℝ)) (hB_int X)
    push_cast at h
    simpa only [B, A, c] using h
  have hA_lim : Tendsto (fun X : ℕ => A X * Real.sqrt (Real.log X) / X) atTop (𝓝 zeroCutoffConstant) := by
    refine MO216198.clause4.congr fun X => ?_
    unfold density
    dsimp only [A]
    rw [div_mul_eq_mul_div]
    congr 3
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hK_eq : zeroCutoffConstant * (Real.pi / 4) = K := by
    unfold zeroCutoffConstant
    dsimp only [K]
    field_simp [Real.pi_ne_zero]
  have hC_lim : Tendsto (fun D : ℕ => zeroCutoffConstant * ∑ d ∈ Finset.Ioc 0 D, c d / d)
      atTop (𝓝 K) := by
    rw [← hK_eq]
    exact tendsto_sum_chi4_div.const_mul zeroCutoffConstant
  have htail_lim : Tendsto (fun D : ℕ => zeroCutoffConstant / ((D + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => ((D + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop h1
  change Tendsto (fun X : ℕ => B X * Real.sqrt (Real.log X) / X) atTop (𝓝 K)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC_ev := Metric.tendsto_nhds.mp hC_lim (ε / 3) (by linarith)
  have hT_ev := Metric.tendsto_nhds.mp htail_lim (ε / 6) (by linarith)
  obtain ⟨D, hCD, hTD⟩ := (hC_ev.and hT_ev).exists
  have hhead : Tendsto
      (fun X : ℕ => (∑ d ∈ Finset.Ioc 0 D, c d * A (X / d)) * Real.sqrt (Real.log X) / X)
      atTop (𝓝 (zeroCutoffConstant * ∑ d ∈ Finset.Ioc 0 D, c d / d)) := by
    have hterms (d : ℕ) (hd : d ∈ Finset.Ioc 0 D) :
        Tendsto (fun X : ℕ => c d * (A (X / d) * Real.sqrt (Real.log X) / X))
          atTop (𝓝 (c d * (zeroCutoffConstant / d))) :=
      (dilate_count A zeroCutoffConstant hA_lim (Finset.mem_Ioc.mp hd).1).const_mul _
    have hsum := tendsto_finsetSum (Finset.Ioc 0 D) hterms
    have heq : (∑ d ∈ Finset.Ioc 0 D, c d * (zeroCutoffConstant / d)) =
        zeroCutoffConstant * ∑ d ∈ Finset.Ioc 0 D, c d / d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [← heq]
    refine hsum.congr fun X => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  have htail_X := dilate_count A zeroCutoffConstant hA_lim (Nat.succ_pos D)
  filter_upwards [Metric.tendsto_nhds.mp hhead (ε / 3) (by linarith),
      Metric.tendsto_nhds.mp htail_X (ε / 6) (by linarith),
      eventually_ge_atTop (D + 1)] with X hX_head hX_tail hDX
  have hB_split : B X * Real.sqrt (Real.log X) / X =
      (∑ d ∈ Finset.Ioc 0 D, c d * A (X / d)) * Real.sqrt (Real.log X) / X +
      (∑ d ∈ Finset.Ioc D X, c d * A (X / d)) * Real.sqrt (Real.log X) / X := by
    rw [hB_sum X, ← Finset.sum_Ioc_consecutive (fun d => c d * A (X / d)) (Nat.zero_le D) (by omega)]
    ring
  have hanti : ∀ a b, 1 ≤ a → a ≤ b → A (X / b) ≤ A (X / a) := by
    intro a b ha hab
    dsimp only [A]
    have hdiv : X / b ≤ X / a := Nat.div_le_div_left hab (by omega)
    exact_mod_cast Finset.card_le_card fun n hn => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans hdiv⟩, hn.2⟩
  have htail_abs :
      |(∑ d ∈ Finset.Ioc D X, c d * A (X / d)) * Real.sqrt (Real.log X) / X| ≤
        A (X / (D + 1)) * Real.sqrt (Real.log X) / X := by
    have hfac_nn : 0 ≤ Real.sqrt (Real.log X) / X := by positivity
    rw [mul_div_assoc, abs_mul, abs_of_nonneg hfac_nn, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_sum_chi4_mul_le (fun d => A (X / d)) (fun _ => Nat.cast_nonneg _) hanti D X hDX) hfac_nn
  rw [Real.dist_eq] at hCD hTD hX_head hX_tail ⊢
  rw [sub_zero] at hTD
  rw [abs_lt] at hCD hTD hX_head hX_tail
  rw [abs_le] at htail_abs
  rw [hB_split, abs_lt]
  constructor <;> linarith

end OMA.P_mo_216198_R2_H2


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


namespace OMA.P_mo_216198_R2_H4

open OMA.S_mo_216198 OMA.R_mo_216198_R2 Filter Finset
open scoped BigOperators Topology ArithmeticFunction Classical

theorem h4_proved : OMA.R_mo_216198_R2.H4 := by
  let K : ℝ := Real.sqrt (8 * ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1) / 4
  let B : ℕ → ℝ := fun Y : ℕ => (((Finset.Icc 1 Y).filter (fun n => ∃ x y : ℕ, n = x ^ 2 + y ^ 2)).card : ℝ)
  let w : ℕ → ℝ := fun d : ℕ => ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)
  let C (D : ℕ) : ℝ := K * ∑ d ∈ Finset.Ioc 0 D, w d / d
  let V (D X : ℕ) : ℝ := (∑ d ∈ Finset.Ioc 0 D, w d * B (X / d)) * Real.sqrt (Real.log X) / X
  let W (D X : ℕ) : ℝ := (∑ d ∈ Finset.Ioc D X, w d * B (X / d)) * Real.sqrt (Real.log X) / X
  let Z (X : ℕ) : ℝ := density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X)
  have hlandau : H2 := OMA.P_mo_216198_R2_H2.h2_proved
  have hrecip : H3 := OMA.P_mo_216198_R2_H3.h3_proved
  have value : K * (4 / Real.pi) = zeroCutoffConstant := by
    unfold K zeroCutoffConstant
    ring
  have limit : Tendsto C atTop (𝓝 zeroCutoffConstant) := by
    rw [← value]
    exact (show Tendsto _ _ _ from hrecip).const_mul K
  have fixed (D : ℕ) : Tendsto (V D) atTop (𝓝 (C D)) := by
    have terms (d : ℕ) (hd : d ∈ Finset.Ioc 0 D) :
        Tendsto (fun X : ℕ => w d * (B (X / d) * Real.sqrt (Real.log X) / X))
          atTop (𝓝 (w d * (K / d))) :=
      (dilate_count B K hlandau (Finset.mem_Ioc.mp hd).1).const_mul _
    have sum := tendsto_finsetSum (Finset.Ioc 0 D) terms
    have eq : (∑ d ∈ Finset.Ioc 0 D, w d * (K / d)) = C D := by
      dsimp [C]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [← eq]
    refine sum.congr fun X => ?_
    dsimp [V]
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  have splitAt (D X : ℕ) (hDX : D ≤ X) : Z X = V D X + W D X := by
    have a : (((Finset.Icc 1 X).filter (fun n => classCount n 2 0 = 0)).card : ℝ) =
        ∑ d ∈ Finset.Ioc 0 X, w d * B (X / d) := by
      have h := congr_arg (fun z : ℤ => (z : ℝ)) (zero_cutoff_sum X)
      push_cast at h
      simpa only [w, B, Int.cast_mul] using h
    have id : density X (fun n => classCount n 2 0 = 0) =
        (∑ d ∈ Finset.Ioc 0 X, w d * B (X / d)) / X := by
      unfold density
      rw [← a]
      congr 2
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
    dsimp only [Z, V, W]
    rw [id, ← Finset.sum_Ioc_consecutive (fun d => w d * B (X / d)) (Nat.zero_le D) hDX]
    ring
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp limit (ε / 2) (by linarith)] with D hD
  filter_upwards [Metric.tendsto_nhds.mp MO216198.clause4 (ε / 4) (by linarith),
      Metric.tendsto_nhds.mp (fixed D) (ε / 4) (by linarith),
      eventually_ge_atTop D] with X hZX hVX hDX
  change |W D X| < ε
  have hW : W D X = Z X - V D X := by linarith [splitAt D X hDX]
  rw [Real.dist_eq, abs_lt] at hD hZX hVX
  rw [hW, abs_lt]
  constructor <;> linarith

end OMA.P_mo_216198_R2_H4

theorem OMA.solution : OMA.R_mo_216198_R2.H4 :=
  OMA.P_mo_216198_R2_H4.h4_proved
