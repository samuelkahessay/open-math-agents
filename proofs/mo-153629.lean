import OMAStatements.S_mo_153629

/-!
Count downward crossings via adjacent prime jumps. A zero predecessor can
transmit a positive sign only at the consecutive primes 2 and 3, since all
other prime jumps after 2 have a strictly increasing preceding step. The
change in the positive sign flag then recovers upward crossings as well.

To bound the count independently of π, trap the ranks of all downward jumps
between the normalization constant and that constant plus li(C)+1. Splitting
the logarithmic integral at C^α gives the asymptotic coefficient 2.
-/

namespace PrimeChanges
open OMA.S_mo_153629 Real Finset Filter MeasureTheory
noncomputable section

private lemma continuous_invlog {u v : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ => 1 / log t) (Set.Icc u v) := by
  refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
  · intro x h
    exact show x ≠ 0 from by linarith [h.1]
  · intro x h
    exact (Real.log_pos (by linarith [h.1] : 1 < x)).ne'

private lemma integrable_invlog {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) :
    IntervalIntegrable (fun t : ℝ => 1 / log t) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le h]
  exact continuous_invlog hu

private lemma li_diff {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) :
    li v = li u + ∫ t in u..v, 1 / log t :=
  (intervalIntegral.integral_add_adjacent_intervals (integrable_invlog le_rfl hu)
    (integrable_invlog hu h)).symm

private lemma li_strict {u v : ℝ} (hu : 2 ≤ u) (h : u < v) : li u < li v := by
  rw [li_diff hu h.le]
  apply lt_add_of_pos_right
  apply intervalIntegral.integral_pos h (continuous_invlog hu)
  · intro x hx
    exact one_div_nonneg.mpr (Real.log_nonneg (by linarith [hx.1]))
  · exact ⟨u, ⟨le_rfl,h.le⟩, one_div_pos.mpr (Real.log_pos (by linarith))⟩

private lemma li_mono {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) : li u ≤ li v :=
  h.eq_or_lt.elim (fun e => by rw [e]) (fun h => (li_strict hu h).le)

private lemma li_nonneg {v : ℝ} (hv : 2 ≤ v) : 0 ≤ li v := by
  simpa [li] using li_mono (u := 2) le_rfl hv

private lemma integral_bound {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) :
    (∫ t in u..v, 1 / log t) ≤ (v-u)/log u := by
  have hp : 1 < u := by linarith
  calc
    _ ≤ ∫ _ in u..v, 1 / log u := by
      refine intervalIntegral.integral_mono_on h (integrable_invlog hu h)
        intervalIntegrable_const ?_
      intro x hx
      exact one_div_le_one_div_of_le (Real.log_pos hp)
        (Real.log_le_log (by linarith) hx.1)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma split_bound (T x : ℝ) (ht : 2 ≤ T) (hx : T ≤ x) :
    li x ≤ (T-2)/log 2 + (x-T)/log T := by
  rw [li_diff ht hx]
  exact add_le_add (integral_bound le_rfl ht) (integral_bound ht hx)

private lemma pi_step (n : ℕ) : Nat.primeCounting (n+1) =
    Nat.primeCounting n + if (n+1).Prime then 1 else 0 := by
  have hn : n+1 ∉ n.primesLE := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ]
  split_ifs <;> simp [hn]

private lemma nonprime_increase (a b : ℝ) (n : ℕ) (hn : 2 ≤ n) (hp : ¬ (n+1).Prime) :
    difference a b n < difference a b (n+1) := by
  simp only [difference, if_neg (show ¬ n < 2 by omega), if_neg (show ¬ n+1 < 2 by omega),
    pi_step n, if_neg hp, add_zero]
  have h := li_strict (show (2:ℝ) ≤ n by exact_mod_cast hn)
    (show (n:ℝ) < ((n+1:ℕ):ℝ) by exact_mod_cast Nat.lt_succ_self n)
  linarith

private lemma empty_eq (f : ℕ → ℝ) (n : ℕ) :
    firstValue f n = 0 ↔ lastValue f n = 0 := by
  induction n with
  | zero => simp [firstValue, lastValue]
  | succ n ih =>
    rw [firstValue, lastValue]
    split_ifs <;> grind

private lemma last_pos (f : ℕ → ℝ) (n : ℕ) :
    0 < lastValue f (n+1) ↔ 0 < f (n+1) ∨ (f (n+1) = 0 ∧ 0 < lastValue f n) := by
  rw [lastValue]
  split_ifs with h <;> simp [h]

private lemma last_eq (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (h : f n ≠ 0) :
    lastValue f n = f n := by
  cases n with
  | zero => omega
  | succ n => rw [lastValue, if_neg h]

private lemma down_iff (a b : ℝ) (n : ℕ) : let f := difference a b
    (0 < lastValue f n ∧ f (n+1) < 0) ↔
    ((n+1).Prime ∧ f (n+1) < 0 ∧ (0 < f n ∨ (n+1 = 3 ∧ f 2 = 0 ∧ 0 < f 1))) := by
  let f := difference a b
  change (0 < lastValue f n ∧ f (n+1) < 0) ↔
    ((n+1).Prime ∧ f (n+1) < 0 ∧ (0 < f n ∨ (n+1 = 3 ∧ f 2 = 0 ∧ 0 < f 1)))
  by_cases hn : n = 0
  · subst n
    simp [lastValue, Nat.not_prime_one]
  have haux : 0 < lastValue f n ↔ 0 < f n ∨ (f n = 0 ∧ 0 < lastValue f (n-1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa using last_pos f m
  have hone : 0 < lastValue f 1 ↔ 0 < f 1 := by
    simpa [lastValue] using last_pos f 0
  constructor
  · rintro ⟨hl,hneg⟩
    have hnon : 0 ≤ f n := (haux.mp hl).elim (fun h => h.le) (fun h => h.1.ge)
    have hp : (n+1).Prime := by
      by_contra h
      have h2 : 2 ≤ n := by
        by_contra! hlt
        have : n = 1 := by omega
        subst n
        exact h Nat.prime_two
      have hinc : f n < f (n+1) := nonprime_increase a b n h2 h
      linarith
    refine ⟨hp,hneg,?_⟩
    rcases haux.mp hl with h|⟨hz,hprev⟩
    · exact Or.inl h
    · by_cases hn1 : n = 1
      · subst n
        simp [lastValue] at hprev
      by_cases hn2 : n = 2
      · subst n
        exact Or.inr ⟨rfl,hz,hone.mp hprev⟩
      have hn3 : 3 ≤ n := by omega
      have hnp : ¬ n.Prime := by
        intro h
        have h1 := h.eq_two_or_odd
        have h2 := hp.eq_two_or_odd
        omega
      have hs : n-1+1 = n := by omega
      have hlt : f (n-1) < f n := by
        have hi := nonprime_increase a b (n-1) (by omega) (by rwa [hs])
        rw [hs] at hi
        exact hi
      rw [last_eq f (n-1) (by omega) (by linarith)] at hprev
      linarith
  · rintro ⟨_,hneg,h⟩
    refine ⟨haux.mpr ?_, hneg⟩
    rcases h with h|⟨hn2,hz,h1⟩
    · exact Or.inl h
    · have : n = 2 := by omega
      subst n
      exact Or.inr ⟨hz,hone.mpr h1⟩


private lemma drop_step (a b : ℝ) (n : ℕ) : let f := difference a b
    (drops f (n+1)).card = (drops f n).card +
      if 0 < lastValue f n ∧ f (n+1) < 0 then 1 else 0 := by
  let f := difference a b
  change (drops f (n+1)).card = (drops f n).card +
      if 0 < lastValue f n ∧ f (n+1) < 0 then 1 else 0
  have hd : (0 < lastValue f n ∧ f (n+1) < 0) ↔
      ((n+1).Prime ∧ f (n+1) < 0 ∧ (0 < f n ∨ (n+1 = 3 ∧ f 2 = 0 ∧ 0 < f 1))) :=
    down_iff a b n
  have hn : n+1 ∉ n.primesLE := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
  have hnd : n+1 ∉ drops f n := fun h => hn (mem_filter.mp h).1
  rw [if_congr hd rfl rfl]
  unfold drops at *
  rw [Nat.primesLE_succ]
  by_cases hp : (n+1).Prime
  · rw [if_pos hp, filter_insert]
    simp only [hp, true_and, Nat.add_sub_cancel]
    split_ifs <;> simp [hnd]
  · simp [hp]

private lemma balance_step (first last z : ℝ) (hz : first = 0 ↔ last = 0) :
    (if last*z < 0 then 1 else 0) + posFlag (if first = 0 then z else first) + posFlag last =
      2 * (if 0 < last ∧ z < 0 then 1 else 0) +
      posFlag (if z = 0 then last else z) + posFlag first := by
  by_cases hl : last = 0
  · by_cases e : z = 0 <;> simp [hl, hz.mpr hl, e, posFlag]
  have hf : first ≠ 0 := mt hz.mp hl
  rw [if_neg hf, if_congr mul_neg_iff rfl rfl]
  rcases lt_or_gt_of_ne hl with h|h <;> rcases lt_trichotomy z 0 with e|e|e
  · simp [h, h.not_gt, e, e.ne, e.not_gt, posFlag]
  · simp [e, posFlag, add_comm]
  · simp [h, h.not_gt, e, e.ne', e.not_gt, posFlag]
  · simp [h, h.not_gt, e, e.ne, e.not_gt, posFlag]
    omega
  · simp [e, posFlag, add_comm]
  · simp [h, h.not_gt, e, e.ne', e.not_gt, posFlag, add_comm]

private lemma balance (a b : ℝ) (C : ℕ) : let f := difference a b
    changes f C + posFlag (firstValue f C) =
      2 * (drops f C).card + posFlag (lastValue f C) := by
  induction C with
  | zero => simp [changes, firstValue, lastValue, drops]
  | succ n ih =>
    dsimp only at *
    rw [changes, firstValue, lastValue, drop_step]
    have h := balance_step _ _ (difference a b (n+1)) (empty_eq (difference a b) n)
    omega


private lemma count_bound (a b : ℝ) (C : ℕ) : let f := difference a b
    changes f C ≤ 2 * (drops f C).card + 1 := by
  have h := balance a b C
  have hl : posFlag (lastValue (difference a b) C) ≤ 1 := by
    unfold posFlag
    split <;> omega
  dsimp only at *
  omega

private lemma prime_bound (a b : ℝ) (C : ℕ) :
    changes (difference a b) C ≤ 2 * C.primeCounting + 1 := by
  have h : (drops (difference a b) C).card ≤ C.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  exact (count_bound a b C).trans (by omega)

private lemma pi_mono : Monotone Nat.primeCounting := by
  intro m n h
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card (Nat.primesLE_mono h)

private lemma pi_lt {m n : ℕ} (h : m < n) (hp : n.Prime) :
    m.primeCounting < n.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply card_lt_card
  exact (ssubset_iff_of_subset (Nat.primesLE_mono h.le)).mpr
    ⟨n, Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩, fun h' => h.not_ge (Nat.mem_primesLE.mp h').1⟩

/-- A set of primes contained between ranks π(p) and π(q) has at most
π(q) - π(p) + 1 members. -/
private lemma rank_span (S : Finset ℕ) (hs : S.Nonempty) (hp : ∀ r ∈ S, Nat.Prime r) :
    S.card + (S.min' hs).primeCounting ≤ (S.max' hs).primeCounting + 1 := by
  have h : S.card ≤ (Icc (S.min' hs).primeCounting (S.max' hs).primeCounting).card := by
    apply card_le_card_of_injOn Nat.primeCounting
    · intro r hr
      exact mem_Icc.mpr ⟨pi_mono (S.min'_le r hr), pi_mono (S.le_max' r hr)⟩
    · intro r hr s ht he
      rcases lt_trichotomy r s with h|h|h
      · exact ((pi_lt h (hp s ht)).ne he).elim
      · exact h
      · exact ((pi_lt h (hp r hr)).ne he.symm).elim
  rw [Nat.card_Icc] at h
  have hm := pi_mono (S.min'_le _ (S.max'_mem hs))
  omega

/-- A negative value at a drop forces its rank to exceed b. At a final
drop q ≥ 3, the preceding nonnegative value forces rank at most b+li(C)+1.
The arbitrary normalization disappears on subtracting the ranks. -/
private lemma li_bound (a b : ℝ) (C : ℕ) (hc : 2 ≤ (C:ℝ)) :
    ((drops (difference a b) C).card : ℝ) ≤ li C + 2 := by
  let f := difference a b
  let S := drops f C
  change (S.card : ℝ) ≤ li C + 2
  by_cases hsmall : S.card ≤ 1
  · have hs : (S.card:ℝ) ≤ 1 := by exact_mod_cast hsmall
    linarith [li_nonneg hc]
  have hs : S.Nonempty := card_pos.mp (by omega)
  let p := S.min' hs
  let q := S.max' hs
  have hp : p ∈ S := S.min'_mem hs
  have hq : q ∈ S := S.max'_mem hs
  have hprime : ∀ r ∈ S, Nat.Prime r := fun _ h =>
    (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hq3 : 3 ≤ q := by
    by_contra! h
    have hall : S ⊆ {2} := by
      intro r hr
      have h2 := (hprime r hr).two_le
      have hle : r ≤ q := S.le_max' r hr
      exact mem_singleton.mpr (by omega)
    exact hsmall (by simpa using card_le_card hall)
  have hlow : b < (p.primeCounting:ℝ) := by
    have hneg : f p < 0 := (mem_filter.mp hp).2.1
    have hp2 := (hprime p hp).two_le
    rw [show f p = b + li p - p.primeCounting from if_neg (by omega)] at hneg
    linarith [li_nonneg (v := p) (by exact_mod_cast hp2)]
  have hupp : (q.primeCounting:ℝ) ≤ b + li C + 1 := by
    have hprev : 0 ≤ f (q-1) := by
      rcases (mem_filter.mp hq).2.2 with h | ⟨h3,h0,_⟩
      · exact h.le
      · rw [h3]
        exact h0.ge
    rw [show f (q-1) = b + li (q-1:ℕ) - (q-1).primeCounting from if_neg (by omega)] at hprev
    have hqC : q ≤ C := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1
    have hli : li (q-1:ℕ) ≤ li C :=
      li_mono (by exact_mod_cast (show 2 ≤ q-1 by omega))
        (by exact_mod_cast (show q-1 ≤ C by omega))
    have hpi := pi_step (q-1)
    rw [show q-1+1 = q by omega, if_pos (hprime q hq)] at hpi
    rw [hpi, Nat.cast_add, Nat.cast_one]
    linarith
  have hspan : (S.card:ℝ) + p.primeCounting ≤ (q.primeCounting:ℝ) + 1 := by
    exact_mod_cast rank_span S hs hprime
  linarith


private lemma explicit_bound (a b : ℝ) (C : ℕ) (T : ℝ) (ht : 2 ≤ T) (hc : T ≤ C) :
    (changes (difference a b) C : ℝ) ≤ 2 * ((T-2)/log 2 + ((C:ℝ)-T)/log T) + 5 := by
  have h : (changes (difference a b) C : ℝ) ≤ 2 * ((drops (difference a b) C).card : ℝ) + 1 := by
    exact_mod_cast count_bound a b C
  linarith [li_bound a b C (ht.trans hc), split_bound T C ht hc]

private lemma coarse_split (T x : ℝ) (ht : 2 ≤ T) :
    2 * ((T-2)/log 2 + (x-T)/log T) + 5 ≤ (2/log 2 + 5) * T + 2*x/log T := by
  have h1 := div_le_div_of_nonneg_right (sub_le_self T (by norm_num : (0:ℝ) ≤ 2))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h2 := div_le_div_of_nonneg_right (sub_le_self x (show 0 ≤ T by linarith))
    (Real.log_nonneg (show 1 ≤ T by linarith))
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

/-- With T = x^α, the portion below T is negligible relative to x/log x
for every fixed 0 < α < 1. -/
private lemma little_bound (L α ε : ℝ) (hl : 0 < L) (ha : α < 1) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, L * x ^ α ≤ (ε/2)*x/log x := by
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < 1-α by linarith)).def
    (show 0 < (ε/2)/L by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (1:ℝ)] with x h hx
  have hx0 : 0 < x := by linarith
  have hp := Real.log_pos hx
  have ht := Real.rpow_pos_of_pos hx0 α
  simp only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hx0 (1-α))] at h
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ L * x ^ α * ((ε/2)/L * x ^ (1-α)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (ε/2)*(x ^ α * x ^ (1-α)) := by field_simp
    _ = _ := by rw [← Real.rpow_add hx0, show α+(1-α) = 1 by ring, Real.rpow_one]

private lemma asymptotic_bound (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ C : ℕ, N ≤ C → ∀ a b : ℝ,
      (changes (difference a b) C : ℝ) ≤ (2+ε) * C / log C := by
  let α := 2/(2+ε/2)
  have ha0 : 0 < α := by unfold α; positivity
  have ha : α < 1 := (div_lt_one (by positivity : 0 < 2+ε/2)).mpr (by linarith)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hsmall := little_bound (2/log 2 + 5) α ε (by positivity) ha he
  have ht : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [ht.eventually hsmall, ht.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop ha0).comp ht).eventually (eventually_ge_atTop (2:ℝ))] with C h h1 hT a b
  let x : ℝ := C
  change 1 < x at h1
  change 2 ≤ x ^ α at hT
  have hx0 : 0 < x := by linarith
  have hTx : x ^ α ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1.le ha.le
  have hlog := Real.log_pos h1
  calc
    _ ≤ _ := explicit_bound a b C (x ^ α) hT hTx
    _ ≤ _ := coarse_split (x ^ α) x hT
    _ ≤ (ε/2) * x/log x + 2*x/log (x ^ α) := add_le_add h le_rfl
    _ = (2+ε)*x/log x := by
      rw [Real.log_rpow hx0]
      unfold α
      field_simp
      ring

end
end PrimeChanges

theorem OMA.solution : type_of% @OMA.S_mo_153629.main := by
  refine ⟨?_, PrimeChanges.asymptotic_bound⟩
  intro a b C
  exact ⟨PrimeChanges.balance a b C, PrimeChanges.prime_bound a b C,
    PrimeChanges.explicit_bound a b C⟩
