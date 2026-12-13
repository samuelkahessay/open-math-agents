import OMAStatements.S_mo_393579

/-!
# Sparse moduli and the centering of the prime counting error

Credit: @samuelkahessay

There are two separate issues in the question.

* For any choice of error function, a uniform estimate with every logarithmic
  power over arbitrary sets of size O(log log x) is equivalent to such estimates
  on single moduli. One direction takes singletons. The other spends an extra
  power of log x to cover all terms. This also applies to π(y)/φ(q) centering.
* For the displayed y/(φ(q) log y) centering, a bound Cx/log³ x fails for every
  fixed positive modulus, even at y=x. The final counterexample uses q=2.

The proof of the second assertion only needs elementary prime estimates.
An eventual upper bound π(n) ≤ D + n/log n + C n/log³ n would give
ψ(n) ≤ n − c n/log n for a positive constant c. Indeed, in bounding θ(n)
by π(n) log n each prime at most n/2 saves log 2. Chebyshev's lower bound
provides enough such primes, and ψ(n) − θ(n) is O(√n).

Summing log k by divisors gives ∑_{d≤n} Λ(d)/d ≥ log n − 1. Hence by
summation by parts, ∑_{k≤n} (k−ψ(k))/(k(k+1)) stays bounded above whenever
n−ψ(n) is nonnegative. The proposed deficit forces this sum to grow at
least as a positive multiple of log log n, a contradiction.

Finally, summing over reduced residues loses at most q primes at modulus q.
The entire discrepancy π(n) − n/log n survives in the sum of the centering
differences. The obstruction therefore concerns the displayed estimate and
leaves the classical Bombieri–Vinogradov theorem intact.
-/

namespace SparseModuli
open OMA.S_mo_393579 Real Finset Filter Chebyshev
open ArithmeticFunction hiding log id
open scoped Nat.Prime

noncomputable section

private lemma log_step (n : ℕ) :
    (n : ℝ) * (log ((n+1 : ℕ) : ℝ) - log n) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have H := Real.log_le_sub_one_of_pos (show 0 < ((n+1 : ℕ) : ℝ) / n by positivity)
  rw [Real.log_div (by positivity) h.ne'] at H
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left H h.le
    _ = 1 := by push_cast; field_simp; ring

private theorem logsum_lower (n : ℕ) :
    (n : ℝ) * log n - n ≤ ∑ k ∈ range n, log ((k+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := log_step n
    push_cast at *
    linarith

private lemma divisors_by_indicator (n k : ℕ) (hk : k ∈ range n) :
    log ((k+1 : ℕ) : ℝ) =
      ∑ d ∈ Icc 1 n, if d ∣ k+1 then Λ d else 0 := by
  rw [← Finset.sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
  have he : (k+1).divisors = (Icc 1 n).filter fun d => d ∣ k+1 := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _), (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans
        (mem_range.mp hk)⟩, h.1⟩
    · exact fun h => ⟨h.2, Nat.succ_ne_zero _⟩
  rw [he]

private theorem logsum_upper (n : ℕ) :
    (∑ k ∈ range n, log ((k+1 : ℕ) : ℝ)) ≤
      (n : ℝ) * ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
  calc
    _ = ∑ k ∈ range n, ∑ d ∈ Icc 1 n, if d ∣ k+1 then Λ d else 0 :=
      sum_congr rfl (fun k hk => divisors_by_indicator n k hk)
    _ = ∑ d ∈ Icc 1 n, ((n/d : ℕ) : ℝ) * Λ d := by
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro d _
      rw [← Finset.sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum ?_
      intro d _
      exact (mul_le_mul_of_nonneg_right (Nat.cast_div_le (m := n) (n := d))
        (vonMangoldt_nonneg (n := d))).trans_eq (by ring)

/-- Count each divisor with multiplicity at most n/d in log(n!). -/
private theorem mertens_lower (n : ℕ) (hn : 0 < n) :
    log n - 1 ≤ ∑ d ∈ Icc 1 n, Λ d / (d : ℝ) := by
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_sub, mul_one]
  exact (logsum_lower n).trans (logsum_upper n)

private def deficit (n : ℕ) : ℝ := (n : ℝ) - ψ n

private theorem deficit_step (n : ℕ) :
    deficit (n+1) = deficit n + (1 - Λ (n+1)) := by
  simp only [deficit, Chebyshev.psi, Nat.floor_natCast]
  rw [sum_Ioc_succ_top (by omega), Nat.cast_add_one]
  ring

private def accumulation (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, deficit k / ((k : ℝ) * (k+1 : ℝ))

private theorem abel (n : ℕ) :
    accumulation n + deficit n / (n+1 : ℝ) =
      ∑ d ∈ Icc 1 n, ((1 : ℝ) / d - Λ d / (d : ℝ)) := by
  induction n with
  | zero => simp [accumulation, deficit]
  | succ n ih =>
    unfold accumulation at ih ⊢
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega) (fun d => (1 : ℝ)/d - Λ d / (d : ℝ))]
    rw [← ih, deficit_step, Nat.cast_add_one]
    field_simp
    ring

private theorem accumulation_bound (n : ℕ) (hn : 0 < n) (hd : 0 ≤ deficit n) :
    accumulation n ≤ 2 := by
  have h := abel n
  have hh := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  rw [sum_sub_distrib] at h
  simp only [one_div] at h
  have hpos : 0 ≤ deficit n / (n+1 : ℝ) := by positivity
  linarith only [h, hh, hpos, mertens_lower n hn]


private lemma loglog_step (n : ℕ) (hn : 1 < n) :
    log (log ((n+1 : ℕ) : ℝ)) - log (log n) ≤ 2 / (((n+1 : ℕ) : ℝ) * log n) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hm : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_lt hn
  have hp := Real.log_pos hn'
  have hq := Real.log_pos hm
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hdiff : 0 ≤ log ((n+1 : ℕ) : ℝ) - log (n : ℝ) := sub_nonneg.mpr
    (Real.log_le_log (by positivity) (by push_cast; linarith))
  have hs := mul_le_mul_of_nonneg_right
    (show ((n+1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) by push_cast; linarith) hdiff
  refine h.trans ?_
  field_simp
  linarith only [hs, log_step n]

private theorem accumulation_step {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 1 < n)
    (hd : c * (n : ℝ) / log n ≤ deficit n) :
    c / 2 * (log (log ((n+1 : ℕ) : ℝ)) - log (log n)) ≤
      deficit n / ((n : ℝ) * (n+1 : ℝ)) := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.log_pos h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (loglog_step n hn) (show 0 ≤ c/2 by positivity)
    _ = c * n / log n / ((n : ℝ) * (n+1 : ℝ)) := by
      push_cast
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hd (by positivity)

/-- Telescope a log-log lower bound against the upper bound from summation by parts. -/
private theorem deficit_not_large {c : ℝ} (hc : 0 < c) :
    ¬ (∀ᶠ n : ℕ in atTop, c * (n : ℝ) / log n ≤ deficit n) := by
  intro he
  obtain ⟨M, hM⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 1))
  let C := c/2 * log (log ((M+1 : ℕ) : ℝ)) - accumulation M
  have hlower (n : ℕ) (h : M ≤ n) :
      c/2 * log (log ((n+1 : ℕ) : ℝ)) ≤ accumulation n + C := by
    induction n, h using Nat.le_induction with
    | base => unfold C; linarith
    | succ n h ih =>
      obtain ⟨hd, hn⟩ := hM (n+1) (by omega)
      have hs := accumulation_step hc (n+1) hn hd
      have ha : accumulation (n+1) = accumulation n + deficit (n+1) /
          (((n+1 : ℕ) : ℝ) * (((n+1 : ℕ) : ℝ)+1)) := by
        unfold accumulation
        exact sum_Icc_succ_top (by omega) _
      linarith only [ih, ha, hs]
  have ht : Tendsto (fun n : ℕ => log (log ((n+1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop M).and
    (ht.eventually (eventually_gt_atTop ((2+C)/(c/2))))).exists
  obtain ⟨hd, hgt⟩ := hM n hn
  have hp := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hgt)
  have hu := accumulation_bound n (by omega) (le_trans (by positivity) hd)
  have hlarge := (div_lt_iff₀ (by positivity : 0 < c/2)).mp hn'
  linarith only [hlower n hn, hu, hlarge]

private lemma theta_gap (n : ℕ) (hn : 2 ≤ n) :
    θ n + (Nat.primeCounting ⌊(n : ℝ)/2⌋₊ : ℝ) * log 2 ≤
      (Nat.primeCounting n : ℝ) * log n := by
  let m := ⌊(n : ℝ)/2⌋₊
  have hm : m ≤ n := Nat.floor_le_of_le (by linarith [show (0:ℝ) ≤ n by positivity])
  have hs := Nat.primesLE_mono hm
  have he : (∑ p ∈ n.primesLE, if p ∈ m.primesLE then log 2 else 0) =
      (Nat.primeCounting m : ℝ) * log 2 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const,
      Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul]
  change θ n + (Nat.primeCounting m : ℝ) * log 2 ≤ _
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← he, ← sum_add_distrib,
    ← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  split_ifs with hpm
  · rw [← Real.log_mul hpos.ne' (by norm_num)]
    apply Real.log_le_log (by positivity)
    have h := Nat.le_floor_iff (show 0 ≤ (n:ℝ)/2 by positivity) |>.mp (Nat.mem_primesLE.mp hpm).1
    linarith
  · rw [add_zero]
    exact Real.log_le_log hpos (by exact_mod_cast hpn)


private lemma log_pow_small (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (n : ℝ) ^ r ≤ c * Real.sqrt n := by
  have he := (isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ) < 1/2)).def hc
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually he] with n hn
  rw [Real.sqrt_eq_rpow]
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/2:ℝ))] using hn)

private lemma half_prime_lower :
    ∀ᶠ n : ℕ in atTop, (log 2)^2 / 4 * n ≤
      (Nat.primeCounting ⌊(n : ℝ)/2⌋₊ : ℝ) * log 2 * log n := by
  have l2 : 0 < log 2 := Real.log_pos (by norm_num)
  have he := Real.isLittleO_log_id_atTop.def (show 0 < log 2 / 8 by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually he, eventually_ge_atTop 8] with n hs hn
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 < (n : ℝ) / 2 := by linarith
  have h := (div_le_iff₀ (Real.log_pos hx)).mp (Chebyshev.pi_ge' hx)
  have h' : log ((n : ℝ)/2+2) ≤ log n :=
    Real.log_le_log (by positivity) (by linarith)
  have h'' : log (n : ℝ) ≤ log 2 / 8 * n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
      abs_of_nonneg (Real.log_natCast_nonneg n)] using hs
  have h₁ : (n : ℝ)/4 * log 2 ≤
      (Nat.primeCounting ⌊(n : ℝ)/2⌋₊ : ℝ) * log ((n : ℝ) / 2) := by
    nlinarith only [h, h', h'', mul_le_mul_of_nonneg_right h8 l2.le]
  have h₂ : log ((n : ℝ)/2) ≤ log n := Real.log_le_log (by positivity) (by linarith)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right h₃ l2.le]

private theorem prime_count_not_tight (D C : ℝ) :
    ¬ (∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ D + n / log n + C * n / (log n)^3) := by
  intro he
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c := (log 2)^2/16
  have hc : 0 < c := by have h : 0 < log 2 := Real.log_pos (by norm_num); unfold c; positivity
  apply deficit_not_large hc
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogs := Real.isLittleO_pow_log_id_atTop (n := 2) |>.def
    (show 0 < c / (|D|+1) by positivity)
  have hC := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/c))
  have hsmall := log_pow_small 1 (show 0 < c / (|K|+1) by positivity)
  filter_upwards [he, eventually_ge_atTop 2, half_prime_lower, ht.eventually hlogs,
    ht.eventually hC, hsmall] with n hπ hn hhalf hd hcl hk
  have h₀ : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos h₀
  have hn' : 0 < (n:ℝ) := by linarith
  have hD : D * (log (n:ℝ))^2 ≤ c * n := by
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg (log (n:ℝ))), abs_of_nonneg hn'.le] at hd
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hd
    have hz : D ≤ |D| + 1 := by linarith [le_abs_self D]
    exact (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans (by linarith only [hd])
  have hC' : C * (n:ℝ) / log n ≤ c * n := by
    apply (div_le_iff₀ hl).mpr
    have hh := (div_le_iff₀ hc).mp hcl
    linarith only [mul_le_mul_of_nonneg_right hh hn'.le]
  have hK' : K * Real.sqrt n * log n ≤ c * n := by
    rw [Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hk
    have hz : K ≤ |K| + 1 := by linarith [le_abs_self K]
    have h := (mul_le_mul_of_nonneg_left hz hl.le).trans hk
    calc
      _ ≤ c * Real.sqrt n * Real.sqrt n := by
        linarith only [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (n:ℝ))]
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hn'.le]
  have hπ' := mul_le_mul_of_nonneg_right hπ (sq_nonneg (log n))
  rw [add_mul, add_mul, show (n:ℝ)/log n * log n ^ 2 = n * log n by field_simp,
    show C * n / log (n : ℝ)^3 * log n ^ 2 = C * n / log n by field_simp] at hπ'
  have hθ := mul_le_mul_of_nonneg_right (theta_gap n hn) hl.le
  have hψ := mul_le_mul_of_nonneg_right (hK n) hl.le
  have hhalf' : 4*c*n ≤ (Nat.primeCounting ⌊(n : ℝ)/2⌋₊ : ℝ) * log 2 * log n := by
    unfold c
    linarith only [hhalf]
  apply (div_le_iff₀ hl).mpr
  unfold deficit
  linarith only [hhalf',hπ',hD,hC',hK',hθ,hψ]


private def residues (q : ℕ) : Finset ℕ := (range q).filter (fun a => q.Coprime a)

/-- All primes omitted by the reduced residue classes divide q and hence lie in [1,q]. -/
private theorem total_count (q n : ℕ) (hq : 1 ≤ q) :
    Nat.primeCounting n ≤ q + ∑ a ∈ residues q, OMA.S_mo_393579.count n q a := by
  let P := n.primesLE
  let R := residues q
  have hs : (∑ a ∈ R, OMA.S_mo_393579.count n q a) =
      (P.filter fun p => p % q ∈ R).card := by
    simp only [OMA.S_mo_393579.count, Nat.floor_natCast]
    exact sum_card_fiberwise_eq_card_filter P R (fun p => p%q)
  have hbad : (P.filter fun p => p % q ∉ R) ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hd : p ∣ q := by
      by_contra h
      have hcop := ((hprime.coprime_iff_not_dvd).mpr h).symm
      apply hn
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hq), ?_⟩
      apply Nat.Coprime.symm
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
      exact hcop.gcd_eq_one
    exact mem_Icc.mpr ⟨hprime.pos, Nat.le_of_dvd hq hd⟩
  have hsmall := card_le_card hbad
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsmall
  have h := Finset.card_filter_add_card_filter_not (s := P) (fun p => p % q ∈ R)
  rw [← Nat.primesLE_card_eq_primeCounting, hs]
  change P.card ≤ _
  omega

private theorem fixed_bound (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) (L : ℝ)
    (h : ∀ a < q, a.Coprime q → err n q a ≤ L) :
    (Nat.primeCounting n : ℝ) ≤ q + n / log n + (Nat.totient q : ℝ) * L := by
  have hp : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hs : (Nat.primeCounting n : ℝ) ≤
      (q : ℝ) + ∑ a ∈ residues q, (OMA.S_mo_393579.count n q a : ℝ) := by
    exact_mod_cast total_count q n hq
  apply hs.trans
  calc
    _ ≤ (q : ℝ) + ∑ _ ∈ residues q, ((n:ℝ) / ((Nat.totient q : ℝ) * log n) + L) := by
      refine add_le_add_right (sum_le_sum ?_) _
      intro a ha
      obtain ⟨hlt, hcop⟩ := mem_filter.mp ha
      have hv := h a (mem_range.mp hlt) hcop.symm
      unfold err at hv
      exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hv)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show (residues q).card = Nat.totient q from
        (Nat.totient_eq_card_coprime q).symm]
      field_simp
      ring

/-- The centering bias summed over all reduced residues equals the corresponding
bias of the ordinary prime counting function, for every fixed positive modulus. -/
theorem centering_gap (q n : ℕ) (hq : 1 ≤ q) (hn : 2 ≤ n) :
    (∑ a ∈ (range q).filter (fun a => q.Coprime a),
      (((OMA.S_mo_393579.count n q a : ℝ) - (n:ℝ) / ((Nat.totient q : ℝ) * log n)) -
       ((OMA.S_mo_393579.count n q a : ℝ) - (Nat.primeCounting n : ℝ) / Nat.totient q))) =
    (Nat.primeCounting n : ℝ) - (n:ℝ) / log n := by
  have hp : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  simp only [sub_sub_sub_cancel_left, sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
  field_simp

/-- No fixed positive modulus admits the required third-logarithmic-power
bound at every sufficiently large integer endpoint. -/
theorem fixed_obstruction (q : ℕ) (hq : 1 ≤ q) (C : ℝ) :
    ¬ (∀ᶠ n : ℕ in atTop, ∀ a < q, a.Coprime q →
        err n q a ≤ C * n / (log n)^3) := by
  intro he
  apply prime_count_not_tight q (Nat.totient q * C)
  filter_upwards [he, eventually_ge_atTop 2] with n h hn
  exact (fixed_bound q n hq hn _ h).trans_eq (by ring)

/-- Each positive fixed modulus eventually lies in the range, however large
the logarithmic cutoff exponent. -/
private lemma fixed_in_range (q : ℕ) (hq : 1 ≤ q) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (q : ℝ) ≤ Real.sqrt n * (log (n:ℝ)) ^ (-B) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  filter_upwards [log_pow_small B (show 0 < 1/(q:ℝ) by positivity),
    eventually_ge_atTop 2] with n h hn
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hl B)]
  rw [one_div, le_inv_mul_iff₀ hp] at h
  exact h


/- The following comparison applies to the error from any choice of main term.
It separates the effect of the size constraint from the choice of centering. -/

def sparse (E : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ S : Finset ℕ, (S.card : ℝ) ≤ K * log (log x) →
      (∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ Real.sqrt x * (log x) ^ (-B)) →
      ∀ (a : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ q ∈ S, a q < q ∧ (a q).Coprime q ∧ 2 ≤ y q ∧ y q ≤ x) →
      ∑ q ∈ S, E (y q) q (a q) ≤ ε * x / (log x) ^ A

def single (E : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.sqrt x * (log x) ^ (-B) →
    ∀ a : ℕ, a < q → a.Coprime q → ∀ y : ℝ, 2 ≤ y → y ≤ x →
      E y q a ≤ C * x / (log x) ^ A

/-- The uniform family of estimates on arbitrary sparse sets is equivalent
to the family of uniform estimates for a single modulus. The reverse direction
uses one extra logarithmic power to absorb the entire set size. -/
theorem sparse_iff_single (E : ℝ → ℕ → ℕ → ℝ) : sparse E ↔ single E := by
  constructor
  · intro h A hA
    obtain ⟨B, hB, h⟩ := h A hA
    obtain ⟨X, hx⟩ := h 1 (by norm_num) 1 (by norm_num)
    have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 1))
    refine ⟨B,hB,1,by norm_num,max X Y, ?_⟩
    intro x hxy q hq he a ha hc y hy hyx
    obtain ⟨hX,hY'⟩ := max_le_iff.mp hxy
    have hh := hx x hX {q} (by simpa using hY x hY')
      (by simp only [mem_singleton]; rintro _ rfl; exact ⟨hq,he⟩)
      (fun _ => a) (fun _ => y)
      (by simp only [mem_singleton]; rintro _ rfl; exact ⟨ha,hc,hy,hyx⟩)
    simpa only [Finset.sum_singleton] using hh
  · intro h A hA
    obtain ⟨B, hB, C, hC, X, hx⟩ := h (A+1) (by linarith)
    refine ⟨B,hB,?_⟩
    intro K hK ε hε
    have he := Real.tendsto_log_atTop.eventually
      (Real.isLittleO_log_id_atTop.def (show 0 < ε/(K*C) by positivity))
    obtain ⟨Y, hY⟩ := eventually_atTop.mp he
    refine ⟨max 2 (max X Y), ?_⟩
    intro x hx' S hS hq a y ha
    obtain ⟨hx₂,hxy⟩ := max_le_iff.mp hx'
    obtain ⟨hX,hY'⟩ := max_le_iff.mp hxy
    have hl : 0 < log x := Real.log_pos (by linarith)
    have hp : 0 < x := by linarith
    have hlog : log (log x) ≤ ε/(K*C) * log x := by
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos hl] using hY x hY')
    have hcard : (S.card : ℝ)*C / log x ≤ ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlog
      rw [div_le_iff₀ hl]
      linarith only [hlog, mul_le_mul_of_nonneg_right hS hC.le]
    calc
      _ ≤ ∑ _ ∈ S, C * x / (log x) ^ (A+1) := by
        apply Finset.sum_le_sum
        intro q h
        obtain ⟨h₁,h₂,h₃,h₄⟩ := ha q h
        exact hx x hX q (hq q h).1 (hq q h).2 (a q) h₁ h₂ (y q) h₃ h₄
      _ = ((S.card : ℝ)*C / log x) * (x / (log x)^A) := by
        rw [sum_const, nsmul_eq_mul, Real.rpow_add hl, Real.rpow_one]
        ring
      _ ≤ ε * (x / (log x)^A) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

def centered (y : ℝ) (q a : ℕ) : ℝ :=
  |(OMA.S_mo_393579.count y q a : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ) / Nat.totient q|

theorem centered_comparison : sparse centered ↔ single centered := sparse_iff_single _

end
end SparseModuli

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393579.main) := by
  intro h
  have hs := (SparseModuli.sparse_iff_single OMA.S_mo_393579.err).mp h
  obtain ⟨B, _, C, _, X, hx⟩ := hs 3 (by norm_num)
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  apply SparseModuli.fixed_obstruction 2 (by decide) C
  filter_upwards [ht.eventually (Filter.eventually_ge_atTop X),
    SparseModuli.fixed_in_range 2 (by decide) B, Filter.eventually_ge_atTop 2]
    with n hn he hn2
  intro a ha hcop
  simpa only [Real.rpow_ofNat] using hx n hn 2 (by decide) he a ha hcop n (by exact_mod_cast hn2) le_rfl
