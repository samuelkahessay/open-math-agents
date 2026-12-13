import OMAStatements.S_mo_499063

open OMA.S_mo_499063 Module
namespace OMA.P_mo_499063
noncomputable section

lemma dimJ (n : ℕ) : finrank ℝ (Jet n) * 2 = (n+1)*(n+2) := by
  rw [finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1), Finset.sum_add_distrib, add_mul,
    Finset.sum_range_id_mul_two]
  simp
  ring

lemma dimV (e n : ℕ) : finrank ℝ (Fin e → Jet n) = e * finrank ℝ (Jet n) := by
  rw [finrank_pi_fintype]
  simp

lemma read_cut (n : ℕ) (a : A) (i j : ℕ) (h : i+j ≤ n) :
    readJ (cutJ n a) i j = a i j := by
  simp [readJ, h, cutJ]

lemma cut_read {n : ℕ} (u : Jet n) : cutJ n (readJ u) = u := by
  funext p
  rcases p with ⟨⟨k,hk⟩,⟨i,hi⟩⟩
  change readJ u i (k-i) = _
  have hi : i < k+1 := hi
  unfold readJ
  rw [dif_pos (by omega)]
  congr 1
  have h : i + (k-i) = k := by omega
  apply Sigma.ext (Fin.ext h)
  have aux : ∀ {a b : ℕ} (x : Fin a) (y : Fin b), a = b → x.val = y.val → HEq x y := by
    intro a b x y hab hxy
    subst b
    exact heq_of_eq (Fin.ext hxy)
  exact aux _ _ (congrArg Nat.succ h) rfl

def low (s : ℕ) : Jet (s+3) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) where
  toFun u p := readJ u p.1.val p.2.val
  map_add' := by
    intro u v
    funext p
    simp only [Pi.add_apply,readJ]
    split <;> simp
  map_smul' := by
    intro c u
    funext p
    simp only [RingHom.id_apply,Pi.smul_apply,readJ]
    split <;> simp

lemma cut_iff (s : ℕ) (a b : A) : cutJ s a = cutJ s b ↔ EqJ s a b := by
  constructor
  · intro h i j ht
    rw [← read_cut _ a i j ht, ← read_cut _ b i j ht, h]
  intro h
  funext p
  exact h p.2.val (p.1.val-p.2.val) (by
    have hi : p.2.val < p.1.val+1 := p.2.isLt
    have hk : p.1.val < s+1 := p.1.isLt
    omega)

lemma connect (s : ℕ) (u : Jet (s+3)) (a b c d e f : A) :
    prolong s u = ![cutJ s a,cutJ s b,cutJ s c,cutJ s d,cutJ s e,cutJ s f] ↔
    Six s (readJ u) a b c d e f := by
  simp only [Six,Pair,Full,← cut_iff]
  constructor
  · intro h
    exact ⟨⟨congrFun h 0,congrFun h 1⟩,congrFun h 2,congrFun h 3,congrFun h 4,congrFun h 5⟩
  rintro ⟨⟨ha,hb⟩,hc,hd,he,hf⟩
  funext k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

lemma high_zero {s : ℕ} {u : Jet (s+3)} (h : prolong s u = 0)
    (i j : ℕ) (ht : i+j ≤ s+3) (hn : 2 ≤ i ∨ 2 ≤ j) : readJ u i j = 0 := by
  have coord (k : Fin 6) (x y : ℕ) (hxy : x+y ≤ s) :
      readJ u (x+(multi k).1) (y+(multi k).2) = 0 := by
    have a := congrFun h k
    change cutJ s (fun i j => readJ u (i+(multi k).1) (j+(multi k).2)) = 0 at a
    have b := read_cut s (fun i j => readJ u (i+(multi k).1) (j+(multi k).2)) x y hxy
    rw [a] at b
    exact b.symm.trans (by simp [readJ])
  by_cases hi : 3 ≤ i
  · have b : readJ u (i-3+3) j = 0 := coord 2 (i-3) j (by omega)
    rwa [Nat.sub_add_cancel hi] at b
  by_cases hj : 3 ≤ j
  · have b : readJ u i (j-3+3) = 0 := coord 5 i (j-3) (by omega)
    rwa [Nat.sub_add_cancel hj] at b
  by_cases hi2 : i = 2
  · subst i
    by_cases hj0 : j = 0
    · subst j
      exact coord 0 0 0 (by omega)
    have b : readJ u 2 (j-1+1) = 0 := coord 3 0 (j-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at b
  have hj2 : j = 2 := by omega
  subst j
  by_cases hi0 : i = 0
  · subst i
    exact coord 1 0 0 (by omega)
  have hi1 : i = 1 := by omega
  subst i
  exact coord 4 0 0 (by omega)

lemma ker_bound (s : ℕ) : finrank ℝ (LinearMap.ker (prolong s)) ≤ 4 := by
  let L := (low s).comp (LinearMap.ker (prolong s)).subtype
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    change u.val = 0
    rw [← cut_read u.val]
    funext p
    let i := p.2.val
    let j := p.1.val-i
    change readJ u.val i j = 0
    by_cases hh : 2 ≤ i ∨ 2 ≤ j
    · apply high_zero (LinearMap.mem_ker.mp u.property) i j _ hh
      have a : i < p.1.val+1 := p.2.isLt
      have b := p.1.isLt
      unfold j
      omega
    exact congrFun hu (⟨i, by omega⟩, ⟨j, by omega⟩)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa [finrank_pi] using h

lemma no_short (q e : ℕ) : ¬ Short q e := by
  intro h
  have count (s : ℕ) : ∃ k : ℕ, k ≤ 4 ∧
      6 * ((s+q+1)*(s+q+2)) + k*2 =
      (s+q+3+1)*(s+q+3+2) + e*((s+1)*(s+2)) := by
    obtain ⟨L,hex,hs⟩ := h s
    refine ⟨_,ker_bound (s+q),?_⟩
    have a := (prolong (s+q)).finrank_range_add_finrank_ker
    have b := L.finrank_range_add_finrank_ker
    rw [hex] at a
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,dimV,dimV] at b
    rw [← dimJ, ← dimJ, ← dimJ, ← mul_assoc 6, ← mul_assoc e, ← add_mul, ← add_mul]
    rw [← b, ← a]
    ac_rfl
  obtain ⟨a,ha,h₀⟩ := count 0
  obtain ⟨b,hb,h₈⟩ := count 8
  obtain ⟨c,hc,h₁₆⟩ := count 16
  ring_nf at h₀ h₈ h₁₆
  omega

lemma jd {s : ℕ} {a b : A} : EqJ s (a-b) 0 ↔ EqJ s a b := by
  simp only [EqJ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

def glue (a b : A) : A := fun i j => if 2 ≤ i then a (i-2) j else b i (j-2)

lemma makePair (n : ℕ) (a b : A)
    (hc : ∀ i j, i+j+2 ≤ n → a i (j+2) = b (i+2) j) : Pair n (glue a b) a b := by
  constructor
  · intro i j _
    simp [X, glue]
  intro i j h
  change glue a b i (j+2) = b i j
  by_cases hi : 2 ≤ i
  · simp only [glue, if_pos hi]
    simpa [Nat.sub_add_cancel hi] using hc (i-2) j (by omega)
  simp [glue,hi]

def iy (w : A) : A := fun i j => w i (j-1)
def ix (w : A) : A := fun i j => w (i-1) j
lemma iy_ok (w : A) : Y (iy w) = w := by funext i j; simp [Y,iy]
lemma ix_ok (w : A) : X (ix w) = w := by funext i j; simp [X,ix]

lemma complexD : ComplexD := by
  have compat (s : ℕ) (a b : A) : (∃ u, Pair (s+2) u a b) ↔ EqJ s (cross a b) 0 := by
    rw [cross,jd]
    constructor
    · rintro ⟨u,ha,hb⟩ i j h
      change a i (j+2) = b (i+2) j
      rw [← ha _ _ (by omega), ← hb _ _ (by omega)]
      rfl
    · intro h
      exact ⟨_,makePair _ _ _ (fun i j hij => h i j (by omega))⟩
  refine ⟨compat, fun w => ⟨iy (iy w),0,?_⟩, ?_⟩
  · rw [cross,iy_ok,iy_ok]
    exact sub_zero _
  · refine ⟨fun _ _ => 1,0,fun h => ?_⟩
    have t := (compat 0 _ _).mp h 0 0 (by decide)
    norm_num [cross,Y,X] at t

def liftH (c d e f : A) : A := fun i j =>
  if 3 ≤ i then c (i-3) j else if i = 2 then d 0 (j-1)
  else if i = 1 then e 0 (j-2) else f 0 (j-3)

lemma curl_of {s : ℕ} {a b w : A} (ha : EqJ (s+1) (X w) a)
    (hb : EqJ (s+1) (Y w) b) : EqJ s (curl a b) 0 := by
  rw [curl, jd]
  intro i j hij
  change a i (j+1) = b (i+1) j
  rw [← ha _ _ (by omega), ← hb _ _ (by omega)]
  rfl

lemma next_row {s : ℕ} {a b w : A} (h : EqJ s (curl a b) 0)
    (ha : EqJ (s+1) (X w) a) (hz : ∀ j, w 0 (j+1) = b 0 j) :
    EqJ (s+1) (Y w) b := by
  rw [curl, jd] at h
  intro i j hij
  cases i with
  | zero => exact hz j
  | succ i => exact (ha i (j+1) (by omega)).trans (h i j (by omega))

lemma complexH : ComplexH := by
  have compat (s : ℕ) (c d e f : A) : (∃ u, Full (s+1) u c d e f) ↔
      EqJ s (curl c d) 0 ∧ EqJ s (curl d e) 0 ∧ EqJ s (curl e f) 0 := by
    constructor
    · rintro ⟨u,hc,hd,he,hf⟩
      exact ⟨curl_of hc hd, curl_of (w := Y (X u)) hd he, curl_of he hf⟩
    rintro ⟨hl,hm,hv⟩
    let u := liftH c d e f
    have hc : EqJ (s+1) (X (X (X u))) c := by
      intro i j _
      simp [X,u,liftH]
    have hd := next_row hl hc (by intro j; simp [X,u,liftH])
    have he := next_row (w := Y (X u)) hm hd (by intro j; simp [Y,X,u,liftH])
    have hf := next_row (w := Y (Y u)) hv he (by intro j; simp [Y,u,liftH])
    exact ⟨u,hc,hd,he,hf⟩
  refine ⟨compat, ?_,?_⟩
  · intro l m v
    let d := ix (Y 0 - l)
    let e := ix (Y d - m)
    refine ⟨0,d,e,ix (Y e - v),?_,?_,?_⟩ <;> simp only [curl,d,e,ix_ok,sub_sub_cancel]
  · refine ⟨fun _ _ => 1,0,0,0,fun h => ?_⟩
    have t := ((compat 0 _ _ _ _).mp h).1 0 0 (by decide)
    norm_num [curl,Y,X] at t

lemma seven_first (s : ℕ) (a b c d e f : A) :
    (∃ u, Six (s+1) u a b c d e f) ↔ Seven s a b c d e f 0 0 0 0 0 0 0 := by
  simp only [Seven, curl, jd]
  constructor
  · rintro ⟨u,⟨ha,hb⟩,hc,hd,he,hf⟩
    have comp := (complexH.1 s c d e f).mp ⟨u,hc,hd,he,hf⟩
    simp only [curl,jd] at comp
    exact ⟨fun i j h => (hc i j (by omega)).symm.trans (ha (i+1) j (by omega)),
      fun i j h => (hd i j (by omega)).symm.trans (ha i (j+1) (by omega)),
      fun i j h => (he i j (by omega)).symm.trans (hb (i+1) j (by omega)),
      fun i j h => (hf i j (by omega)).symm.trans (hb i (j+1) (by omega)), comp⟩
  rintro ⟨hp,hq,hr,ht,hl,hm,hv⟩
  have g := makePair (s+1) a b (by
    intro i j hij
    exact (hq i (j+1) (by omega)).symm.trans
      ((hm i j (by omega)).trans (hr (i+1) j (by omega))))
  have r : ∃ u, Full (s+1) u c d e f := by
    apply (complexH.1 s c d e f).mpr
    simp only [curl,jd]
    exact ⟨hl,hm,hv⟩
  obtain ⟨u,hc,hd,he,hf⟩ := r
  let w : A := fun i j => if 3 ≤ i+j then u i j else glue a b i j
  have hw (i j : ℕ) (h : 3 ≤ i+j) : w i j = u i j := if_pos h
  refine ⟨w,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i j hij
    change w (i+2) j = a i j
    by_cases h : 3 ≤ i+2+j
    · rw [hw _ _ h]
      cases i with
      | succ i => exact (hc i j (by omega)).trans (hp i j (by omega))
      | zero =>
        cases j with
        | zero => omega
        | succ j => exact (hd 0 j (by omega)).trans (hq 0 j (by omega))
    exact (if_neg h).trans (g.1 i j hij)
  · intro i j hij
    change w i (j+2) = b i j
    by_cases h : 3 ≤ i+(j+2)
    · rw [hw _ _ h]
      cases i with
      | succ i => exact (he i j (by omega)).trans (hr i j (by omega))
      | zero =>
        cases j with
        | zero => omega
        | succ j => exact (hf 0 j (by omega)).trans (ht 0 j (by omega))
    exact (if_neg h).trans (g.2 i j hij)
  · exact fun i j h => (hw (i+3) j (by omega)).trans (hc i j h)
  · exact fun i j h => (hw (i+2) (j+1) (by omega)).trans (hd i j h)
  · exact fun i j h => (hw (i+1) (j+2) (by omega)).trans (he i j h)
  · exact fun i j h => (hw i (j+3) (by omega)).trans (hf i j h)

lemma syzygy {s : ℕ} {a c d p q l : A}
    (hp : EqJ (s+1) (c - X a) p) (hq : EqJ (s+1) (d - Y a) q)
    (hl : EqJ (s+1) (curl c d) l) : EqJ s (curl p q - l) 0 := by
  rw [jd]
  intro i j h
  change p i (j+1) - q (i+1) j = l i j
  rw [← hp _ _ (by omega), ← hq _ _ (by omega), ← hl _ _ (by omega)]
  simp only [Pi.sub_apply,curl,Y,X]
  ring

/-- Choose the free top row of the jet by integrating in y. -/
lemma extend_curl {s : ℕ} {p q l : A} (h : EqJ s (curl p q - l) 0) :
    ∃ P : A, EqJ (s+1) P p ∧ curl P q = l := by
  rw [jd] at h
  refine ⟨fun i j => if j = 0 then p i 0 else l i (j-1) + q (i+1) (j-1), ?_, ?_⟩
  · intro i j hij
    cases j with
    | zero => simp
    | succ j =>
      have t : p i (j+1) - q (i+1) j = l i j := h i j (by omega)
      simp [← t]
  · funext i j
    simp [curl,X,Y]

lemma seven_second (s : ℕ) (p q r t l m v : A) :
    (∃ a b c d e f, Seven (s+1) a b c d e f p q r t l m v) ↔ Two s p q r t l v 0 0 := by
  constructor
  · rintro ⟨a,b,c,d,e,f,hp,hq,hr,ht,hl,_,hv⟩
    exact ⟨syzygy hp hq hl, syzygy hr ht hv⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨P,hP,hL⟩ := extend_curl h₁
  obtain ⟨R,hR,hV⟩ := extend_curl h₂
  let a := iy (iy (m - curl q R))
  have hc : curl (P + X a) (q + Y a) = l := by
    rw [← hL]
    funext i j
    simp only [Pi.add_apply,Pi.sub_apply,curl,X,Y]
    ring
  have hd : curl (q + Y a) R = m := by
    have w : Y (Y a) = m - curl q R := by simp only [a,iy_ok]
    funext i j
    have w' := congrFun (congrFun w i) j
    simp only [curl,X,Y,Pi.add_apply,Pi.sub_apply] at w' ⊢
    linarith
  refine ⟨a,0,P + X a,q + Y a,R,t,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [add_sub_cancel_right]
  · rw [add_sub_cancel_right]
    exact fun _ _ _ => rfl
  · change EqJ _ (R-0) _
    rwa [sub_zero]
  · change EqJ _ (t-0) _
    rw [sub_zero]
    exact fun _ _ _ => rfl
  · rw [hc]
    exact fun _ _ _ => rfl
  · rw [hd]
    exact fun _ _ _ => rfl
  · rw [hV]
    exact fun _ _ _ => rfl

lemma complexP : ComplexP := by
  refine ⟨seven_first,seven_second,fun w z => ⟨0,0,0,0,-w,-z,?_,?_⟩⟩ <;>
    funext i j <;> simp [curl,X,Y]

lemma pair_ker (s : ℕ) (u : A) : Pair s u 0 0 ↔ Box (s+2) u := by
  constructor
  · rintro ⟨ha,hb⟩ i j ht (hi|hj)
    · have t : u (i-2+2) j = 0 := ha (i-2) j (by omega)
      rwa [Nat.sub_add_cancel hi] at t
    · have t : u i (j-2+2) = 0 := hb i (j-2) (by omega)
      rwa [Nat.sub_add_cancel hj] at t
  intro h
  exact ⟨fun i j t => h (i+2) j (by omega) (by omega),
    fun i j t => h i (j+2) (by omega) (by omega)⟩

lemma full_ker (s : ℕ) (u : A) : Full s u 0 0 0 0 ↔ Quadratic (s+3) u := by
  constructor
  · rintro ⟨hc,hd,he,hf⟩ i j ht hn
    by_cases hi : 3 ≤ i
    · have a : u (i-3+3) j = 0 := hc (i-3) j (by omega)
      rwa [Nat.sub_add_cancel hi] at a
    by_cases hj : 3 ≤ j
    · have a : u i (j-3+3) = 0 := hf i (j-3) (by omega)
      rwa [Nat.sub_add_cancel hj] at a
    by_cases hi2 : i = 2
    · subst i
      have a : u 2 (j-1+1) = 0 := hd 0 (j-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at a
    have hi1 : i = 1 := by omega
    have hj2 : j = 2 := by omega
    subst i j
    exact he 0 0 (by omega)
  intro h
  exact ⟨fun i j t => h (i+3) j (by omega) (by omega),
    fun i j t => h (i+2) (j+1) (by omega) (by omega),
    fun i j t => h (i+1) (j+2) (by omega) (by omega),
    fun i j t => h i (j+3) (by omega) (by omega)⟩

lemma six_ker (s : ℕ) (u : A) : Six s u 0 0 0 0 0 0 ↔ Box (s+3) u := by
  rw [Six,pair_ker,full_ker]
  constructor
  · rintro ⟨ha,hb⟩ i j ht hn
    by_cases h : 3 ≤ i+j
    · exact hb i j ht h
    exact ha i j (by omega) hn
  intro h
  exact ⟨fun i j ht hn => h i j (by omega) hn,
    fun i j ht hn => h i j ht (by omega)⟩

lemma truncate (n : ℕ) (u : A) : ∃ v : A, EqJ n v u ∧
    (∀ i j, v i j = 0 ∨ (i+j ≤ n ∧ v i j = u i j)) := by
  refine ⟨fun i j => if i+j ≤ n then u i j else 0,fun i j h => if_pos h,?_⟩
  intro i j
  by_cases h : i+j ≤ n
  · exact Or.inr ⟨h,if_pos h⟩
  exact Or.inl (if_neg h)

lemma symbols : Symbols := by
  refine ⟨pair_ker,six_ker,full_ker,?_,?_,?_,?_⟩
  · refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0,(pair_ker _ _).mpr ?_,by simp⟩
    exact fun i j _ hn => if_neg (by omega)
  · intro s u h
    obtain ⟨v,hv,ht⟩ := truncate (s+2) u
    refine ⟨v,hv,fun t => (pair_ker _ _).mpr ?_⟩
    intro i j _ hn
    exact (ht i j).elim id (fun w => w.2.trans ((pair_ker _ _).mp h i j w.1 hn))
  · intro s u h
    obtain ⟨v,hv,ht⟩ := truncate (s+3) u
    refine ⟨v,hv,fun t => (six_ker _ _).mpr ?_⟩
    intro i j _ hn
    exact (ht i j).elim id (fun w => w.2.trans ((six_ker _ _).mp h i j w.1 hn))
  · intro s u h
    obtain ⟨v,hv,ht⟩ := truncate (s+3) u
    refine ⟨v,hv,fun t => (full_ker _ _).mpr ?_⟩
    intro i j _ hn
    exact (ht i j).elim id (fun w => w.2.trans ((full_ker _ _).mp h i j w.1 hn))

end
end OMA.P_mo_499063

open OMA.P_mo_499063

theorem OMA.solution : type_of% @OMA.S_mo_499063.main := by
  exact ⟨symbols,complexD,complexH,complexP,connect,no_short⟩

