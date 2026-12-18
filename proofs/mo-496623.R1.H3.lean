import OMAReductions.R_mo_496623_R1
namespace OMA.P_mo_496623
open OMA.S_mo_496623
theorem sign_zero : sign 0 = 1 := rfl
theorem rat_neg_one_mul_neg_one : (-1 : Rat) * (-1 : Rat) = 1 := by
  rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
theorem rat_half_add_half : ((1 : Rat) / 2) + ((1 : Rat) / 2) = 1 := by
  have h2 : (2 : Rat) ≠ 0 := by intro h; cases h
  have h1 : ((1 : Rat) / 2) + ((1 : Rat) / 2) = (1 + 1) * (2 : Rat)⁻¹ := by
    rw [Rat.div_def, Rat.one_mul, Rat.add_mul, Rat.one_mul]
  rw [h1]
  have h11 : (1 : Rat) + 1 = 2 := by
    change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
    rw [← Rat.natCast_add]
  rw [h11]
  exact Rat.mul_inv_cancel 2 h2
theorem rat_sub_self (x : Rat) : x - x = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem sign_succ (k : Nat) : sign (k + 1) = - sign k := by
  unfold sign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]
theorem sign_add (a b : Nat) : sign (a + b) = sign a * sign b := by
  unfold sign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    simp [ha, hb, hab] <;> exact rat_neg_one_mul_neg_one.symm
theorem sign_mul_self (k : Nat) : sign k * sign k = 1 := by
  unfold sign
  by_cases h : k % 2 = 0 <;> simp [h] <;> exact rat_neg_one_mul_neg_one
theorem sign_even {k : Nat} (h : k % 2 = 0) : sign k = 1 := by
  unfold sign; simp [h]
theorem sign_odd {k : Nat} (h : k % 2 = 1) : sign k = -1 := by
  unfold sign; simp [h]
theorem mulMono_comm (a b : Nat) : mulMono a b = mulMono b a := by
  unfold mulMono
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb]
theorem mulMono_zero_left (b : Nat) : mulMono 0 b = 1 := by
  unfold mulMono; simp
theorem mulMono_zero_right (a : Nat) : mulMono a 0 = 1 := by
  unfold mulMono; simp
theorem mulMono_assoc (a b c : Nat) :
    mulMono a b * mulMono (a + b) c = mulMono b c * mulMono a (b + c) := by
  unfold mulMono
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    (have hbc : (b + c) % 2 = (b % 2 + c % 2) % 2 := by omega) <;>
    simp [ha, hb, hc, hab, hbc]
theorem chainAdd_comm {q n : Nat} (c1 c2 : Chain q n) : chainAdd c1 c2 = chainAdd c2 c1 := by
  funext t; exact Rat.add_comm _ _
theorem chainAdd_assoc {q n : Nat} (c1 c2 c3 : Chain q n) :
    chainAdd (chainAdd c1 c2) c3 = chainAdd c1 (chainAdd c2 c3) := by
  funext t; exact Rat.add_assoc _ _ _
theorem chainAdd_zero {q n : Nat} (c : Chain q n) : chainAdd c chainZero = c := by
  funext t; exact Rat.add_zero _
theorem chainZero_add {q n : Nat} (c : Chain q n) : chainAdd chainZero c = c := by
  funext t; exact Rat.zero_add _
theorem chainSmul_zero {q n : Nat} (α : Rat) : chainSmul α (chainZero : Chain q n) = chainZero := by
  funext t; exact Rat.mul_zero α
theorem zero_chainSmul {q n : Nat} (c : Chain q n) : chainSmul 0 c = chainZero := by
  funext t; exact Rat.zero_mul (c t)
theorem one_chainSmul {q n : Nat} (c : Chain q n) : chainSmul 1 c = c := by
  funext t; exact Rat.one_mul (c t)
theorem chainSmul_smul {q n : Nat} (α β : Rat) (c : Chain q n) :
    chainSmul α (chainSmul β c) = chainSmul (α * β) c := by
  funext t; exact (Rat.mul_assoc α β (c t)).symm
theorem chainSmul_add {q n : Nat} (α : Rat) (c1 c2 : Chain q n) :
    chainSmul α (chainAdd c1 c2) = chainAdd (chainSmul α c1) (chainSmul α c2) := by
  funext t; exact Rat.mul_add α (c1 t) (c2 t)
theorem chainSmul_sub {q n : Nat} (α : Rat) (c1 c2 : Chain q n) :
    chainSmul α (chainSub c1 c2) = chainSub (chainSmul α c1) (chainSmul α c2) := by
  funext t; unfold chainSmul chainSub
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
theorem chainSub_self {q n : Nat} (c : Chain q n) : chainSub c c = chainZero := by
  funext t; unfold chainSub chainZero
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem chainSub_zero {q n : Nat} (c : Chain q n) : chainSub c chainZero = c := by
  funext t; unfold chainSub chainZero
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
theorem sumFin_snoc_eq {m : Nat} (f : Fin m → Nat) (k : Nat) :
    sumFin (snocFin f k) = sumFin f + k := by
  change sumFin (fun i : Fin m => snocFin f k i.castSucc) +
      snocFin f k ⟨m, Nat.lt_succ_self m⟩ = sumFin f + k
  have h1 : (fun i : Fin m => snocFin f k i.castSucc) = f := by
    funext i; simp [snocFin, Fin.castSucc, i.isLt]
  have h2 : snocFin f k ⟨m, Nat.lt_succ_self m⟩ = k := by simp [snocFin]
  rw [h1, h2]
theorem snocFin_init_last {m : Nat} (f : Fin (m + 1) → Nat) :
    snocFin (fun i : Fin m => f i.castSucc) (f ⟨m, Nat.lt_succ_self m⟩) = f := by
  funext i
  unfold snocFin
  by_cases hi : i.val < m
  · simp [hi, Fin.castSucc]
  · simp only [hi, ↓reduceDIte]
    have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
    rw [heq]
theorem snocFin_inj {m : Nat} {f1 f2 : Fin m → Nat} {k1 k2 : Nat}
    (h : snocFin f1 k1 = snocFin f2 k2) : f1 = f2 ∧ k1 = k2 := by
  constructor
  · funext i
    have hi := congrFun h i.castSucc
    simp [snocFin, Fin.castSucc, i.isLt] at hi
    exact hi
  · have hm := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simp [snocFin] at hm
    exact hm
theorem allFinTuples_mem : ∀ (m n : Nat) (t : { f : Fin m → Nat // sumFin f = n }),
    t ∈ allFinTuples m n
  | 0, 0, t => by
    have ht : t = ⟨Fin.elim0, rfl⟩ := Subtype.ext (funext fun i => Fin.elim0 i)
    subst ht
    simp [allFinTuples]
  | 0, n + 1, t => by
    have := t.2
    simp [sumFin] at this
  | m + 1, n, t => by
    unfold allFinTuples
    rw [List.mem_flatMap]
    let k := t.1 ⟨m, Nat.lt_succ_self m⟩
    have hsum : sumFin (fun i : Fin m => t.1 i.castSucc) + k = n := t.2
    have hk : k ≤ n := by omega
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    simp only [hk, ↓reduceDIte, List.mem_map]
    let p : { f : Fin m → Nat // sumFin f = n - k } :=
      ⟨fun i : Fin m => t.1 i.castSucc, by omega⟩
    refine ⟨p, allFinTuples_mem m (n - k) p, ?_⟩
    apply Subtype.ext
    exact snocFin_init_last t.1
theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons]
    have hcons := List.nodup_cons.mp hl
    refine ⟨?_, ih hcons.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact hcons.1 (hinj x a hfx ▸ hx)
theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have hnd_a : (f a).Nodup := hf a (List.mem_cons_self ..)
    have hcons := List.nodup_cons.mp hl
    have hnd_l : (l.flatMap f).Nodup := ih hcons.2
      (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy b hb => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy b hb)
    rw [List.nodup_append]
    refine ⟨hnd_a, hnd_l, ?_⟩
    intro b hb1 c hc2 hbc
    subst hbc
    rw [List.mem_flatMap] at hc2
    rcases hc2 with ⟨a2, ha2, hb2⟩
    have hne : a ≠ a2 := fun h => hcons.1 (h ▸ ha2)
    exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) hne b hb1 hb2
theorem allFinTuples_nodup : ∀ (m n : Nat), (allFinTuples m n).Nodup
  | 0, 0 => by simp [allFinTuples]
  | 0, _ + 1 => by simp [allFinTuples]
  | m + 1, n => by
    unfold allFinTuples
    apply nodup_flatMap_aux (List.nodup_range)
    · intro k _
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceDIte]
        apply nodup_map_inj _ (allFinTuples_nodup m (n - k))
        intro p1 p2 heq
        have hval := congrArg Subtype.val heq
        exact Subtype.ext (snocFin_inj hval).1
      · simp [hk]
    · intro k1 _ k2 _ hne t ht1 ht2
      by_cases hk1 : k1 ≤ n
      · simp only [hk1, ↓reduceDIte, List.mem_map] at ht1
        rcases ht1 with ⟨p1, _, hp1⟩
        by_cases hk2 : k2 ≤ n
        · simp only [hk2, ↓reduceDIte, List.mem_map] at ht2
          rcases ht2 with ⟨p2, _, hp2⟩
          have heq : snocFin p1.1 k1 = snocFin p2.1 k2 :=
            congrArg Subtype.val (hp1.trans hp2.symm)
          exact hne (snocFin_inj heq).2
        · simp [hk2] at ht2
      · simp [hk1] at ht1
theorem allTuples_mem {q n : Nat} (t : Tuple q n) : t ∈ allTuples q n :=
  allFinTuples_mem (q + 1) n t
theorem allTuples_nodup (q n : Nat) : (allTuples q n).Nodup :=
  allFinTuples_nodup (q + 1) n
theorem foldl_add_shift {α : Type} (l : List α) (g : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (init + g a), ih (0 + g a), Rat.zero_add, Rat.add_assoc]
theorem foldl_add_cons {α : Type} (a : α) (l : List α) (g : α → Rat) :
    (a :: l).foldl (fun acc x => acc + g x) 0 = g a + l.foldl (fun acc x => acc + g x) 0 := by
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_add_shift l g (g a)
theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Rat)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [foldl_add_cons, Rat.zero_add, ih]
theorem foldl_add_ext {α : Type} (l : List α) (g1 g2 : α → Rat) (h : ∀ x ∈ l, g1 x = g2 x) :
    l.foldl (fun acc x => acc + g1 x) 0 = l.foldl (fun acc x => acc + g2 x) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
theorem foldl_add_eq_zero {α : Type} (l : List α) (g : α → Rat) (h : ∀ x ∈ l, g x = 0) :
    l.foldl (fun acc x => acc + g x) 0 = 0 :=
  (foldl_add_ext l g (fun _ => 0) h).trans (foldl_add_zero l)
theorem foldl_add_distrib {α : Type} (l : List α) (g1 g2 : α → Rat) :
    l.foldl (fun acc x => acc + (g1 x + g2 x)) 0 =
    l.foldl (fun acc x => acc + g1 x) 0 + l.foldl (fun acc x => acc + g2 x) 0 := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g2 a), Rat.add_comm (g2 a), Rat.add_assoc, Rat.add_assoc]
theorem foldl_add_smul_left {α : Type} (l : List α) (c : Rat) (g : α → Rat) :
    l.foldl (fun acc x => acc + c * g x) 0 = c * l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, ih, Rat.mul_add]
theorem foldl_add_smul_right {α : Type} (l : List α) (g : α → Rat) (c : Rat) :
    l.foldl (fun acc x => acc + g x * c) 0 = l.foldl (fun acc x => acc + g x) 0 * c := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, ih, Rat.add_mul]
theorem foldl_add_comm {α β : Type} (l1 : List α) (l2 : List β) (g : α → β → Rat) :
    l1.foldl (fun acc a => acc + l2.foldl (fun acc2 b => acc2 + g a b) 0) 0 =
    l2.foldl (fun acc2 b => acc2 + l1.foldl (fun acc a => acc + g a b) 0) 0 := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact foldl_add_zero l2
  | cons a l1 ih =>
    rw [foldl_add_cons, ih]
    rw [← foldl_add_distrib]
    apply foldl_add_ext
    intro b _
    rw [foldl_add_cons]
theorem foldl_add_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (g : α → Rat) :
    l.foldl (fun acc x => acc + (if x = a then 1 else 0) * g x) 0 = g a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [foldl_add_cons]
    have hcons := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hrest : l.foldl (fun acc y => acc + (if y = x then 1 else 0) * g y) 0 = 0 := by
        apply foldl_add_eq_zero
        intro y hy
        have hyx : y ≠ x := fun h => hcons.1 (h ▸ hy)
        simp [hyx, Rat.zero_mul]
      rw [hrest, Rat.add_zero]
      simp [Rat.one_mul]
    · have hal : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      simp only [hxa, ↓reduceIte, Rat.zero_mul, Rat.zero_add]
      exact ih hcons.2 hal
theorem foldl_add_single_val {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (g : α → Rat) (hzero : ∀ x ∈ l, x ≠ a → g x = 0) :
    l.foldl (fun acc x => acc + g x) 0 = g a := by
  have heq : l.foldl (fun acc x => acc + g x) 0 =
      l.foldl (fun acc x => acc + (if x = a then 1 else 0) * g x) 0 := by
    apply foldl_add_ext
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp [Rat.one_mul]
    · simp [hxa, hzero x hx hxa]
  rw [heq]
  exact foldl_add_single l hnd a ha g
theorem leD {q q' n : Nat} (f : Tuple q n → Chain q' n) (t : Tuple q n) :
    linExt f (delta t) = f t := by
  funext u
  unfold linExt delta
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) t (allTuples_mem t) (fun x => f x u)
theorem leZ {q q' n : Nat} (f : Tuple q n → Chain q' n) :
    linExt f chainZero = chainZero := by
  funext u
  unfold linExt chainZero
  apply foldl_add_eq_zero
  intro t _
  exact Rat.zero_mul _
theorem leA {q q' n : Nat} (f : Tuple q n → Chain q' n) (c1 c2 : Chain q n) :
    linExt f (chainAdd c1 c2) = chainAdd (linExt f c1) (linExt f c2) := by
  funext u
  unfold linExt chainAdd
  rw [← foldl_add_distrib]
  apply foldl_add_ext
  intro t _
  exact Rat.add_mul (c1 t) (c2 t) (f t u)
theorem leS {q q' n : Nat} (f : Tuple q n → Chain q' n) (α : Rat) (c : Chain q n) :
    linExt f (chainSmul α c) = chainSmul α (linExt f c) := by
  funext u
  unfold linExt chainSmul
  rw [← foldl_add_smul_left]
  apply foldl_add_ext
  intro t _
  exact Rat.mul_assoc α (c t) (f t u)
theorem linExt_sub {q q' n : Nat} (f : Tuple q n → Chain q' n) (c1 c2 : Chain q n) :
    linExt f (chainSub c1 c2) = chainSub (linExt f c1) (linExt f c2) := by
  have hsub : ∀ {p : Nat} (a b : Chain p n), chainSub a b = chainAdd a (chainSmul (-1) b) := by
    intro p a b; funext t; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub c1 c2, leA, leS, ← hsub]
theorem leSCF {q q' n : Nat} (f : Tuple q n → Chain q' n) :
    ∀ {m : Nat} (g : Fin m → Chain q n),
      linExt f (sumChainFin g) = sumChainFin (fun i => linExt f (g i))
  | 0, _ => leZ f
  | m + 1, g => by
    simp only [sumChainFin]
    rw [leA, leSCF f (fun i : Fin m => g i.castSucc)]
theorem leC {q1 q2 q3 n : Nat}
    (g : Tuple q2 n → Chain q3 n) (f : Tuple q1 n → Chain q2 n) (c : Chain q1 n) :
    linExt g (linExt f c) = linExt (fun t => linExt g (f t)) c := by
  funext u
  unfold linExt
  have h1 :
      (allTuples q2 n).foldl
        (fun acc t2 => acc + ((allTuples q1 n).foldl (fun acc1 t1 => acc1 + c t1 * f t1 t2) 0) * g t2 u) 0 =
      (allTuples q2 n).foldl
        (fun acc t2 => acc + (allTuples q1 n).foldl (fun acc1 t1 => acc1 + c t1 * (f t1 t2 * g t2 u)) 0) 0 := by
    apply foldl_add_ext
    intro t2 _
    rw [← foldl_add_smul_right]
    apply foldl_add_ext
    intro t1 _
    exact Rat.mul_assoc (c t1) (f t1 t2) (g t2 u)
  rw [h1, foldl_add_comm]
  apply foldl_add_ext
  intro t1 _
  rw [foldl_add_smul_left]
theorem linExt_delta_id {q n : Nat} (c : Chain q n) : linExt delta c = c := by
  funext u
  unfold linExt delta
  have h1 :
      (allTuples q n).foldl (fun acc t => acc + c t * (if u = t then 1 else 0)) 0 =
      (allTuples q n).foldl (fun acc t => acc + (if t = u then 1 else 0) * c t) 0 := by
    apply foldl_add_ext
    intro t _
    by_cases h : t = u
    · subst h; simp [Rat.mul_one, Rat.one_mul]
    · have h' : u ≠ t := fun heq => h heq.symm
      simp [h, h', Rat.mul_zero, Rat.zero_mul]
  rw [h1]
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) u (allTuples_mem u) c
theorem linExt_eq_of_basis {q q' n : Nat} {f g : Tuple q n → Chain q' n}
    (h : ∀ t : Tuple q n, f t = g t) : linExt f = linExt g := by
  funext c u
  unfold linExt
  apply foldl_add_ext
  intro t _
  rw [h t]
def pair {q n : Nat} (φ : Tuple q n → Rat) (c : Chain q n) : Rat :=
  (allTuples q n).foldl (fun acc t => acc + c t * φ t) 0
theorem pair_delta {q n : Nat} (φ : Tuple q n → Rat) (t : Tuple q n) :
    pair φ (delta t) = φ t := by
  unfold pair delta
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) t (allTuples_mem t) φ
theorem pair_zero {q n : Nat} (φ : Tuple q n → Rat) : pair φ chainZero = 0 := by
  unfold pair chainZero
  apply foldl_add_eq_zero
  intro t _
  exact Rat.zero_mul _
theorem pair_add {q n : Nat} (φ : Tuple q n → Rat) (c1 c2 : Chain q n) :
    pair φ (chainAdd c1 c2) = pair φ c1 + pair φ c2 := by
  unfold pair chainAdd
  rw [← foldl_add_distrib]
  apply foldl_add_ext
  intro t _
  exact Rat.add_mul (c1 t) (c2 t) (φ t)
theorem pair_smul {q n : Nat} (φ : Tuple q n → Rat) (α : Rat) (c : Chain q n) :
    pair φ (chainSmul α c) = α * pair φ c := by
  unfold pair chainSmul
  rw [← foldl_add_smul_left]
  apply foldl_add_ext
  intro t _
  exact Rat.mul_assoc α (c t) (φ t)
theorem pair_sub {q n : Nat} (φ : Tuple q n → Rat) (c1 c2 : Chain q n) :
    pair φ (chainSub c1 c2) = pair φ c1 - pair φ c2 := by
  have hsub : chainSub c1 c2 = chainAdd c1 (chainSmul (-1) c2) := by
    funext t; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub, pair_add, pair_smul, Rat.neg_mul, Rat.one_mul, ← Rat.sub_eq_add_neg]
def srf : ∀ {m : Nat}, (Fin m → Rat) → Rat
  | 0, _ => 0
  | m + 1, g => srf (fun i : Fin m => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩
theorem srfZ : ∀ {m : Nat} (g : Fin m → Rat),
    (∀ i : Fin m, g i = 0) → srf g = 0
  | 0, _, _ => rfl
  | m + 1, g, h => by
    unfold srf
    rw [srfZ _ (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩, Rat.add_zero]
theorem srf1 : ∀ {m : Nat} (k : Fin m) (g : Fin m → Rat),
    (∀ i : Fin m, i ≠ k → g i = 0) → srf g = g k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, g, h => by
    unfold srf
    by_cases hk : k.val < m
    · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = 0 := h _ (fun heq => by
        have := congrArg Fin.val heq; simp at this; omega)
      rw [hlast, Rat.add_zero]
      have hprev := srf1 ⟨k.val, hk⟩ (fun i : Fin m => g i.castSucc)
        (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this; exact this))))
      rw [hprev]
      rfl
    · have heq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show k.val = m by have := k.isLt; omega)
      subst heq
      have hprev : srf (fun i : Fin m => g i.castSucc) = 0 :=
        srfZ _ (fun i => h i.castSucc (fun heq => by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this; have := i.isLt; omega))
      rw [hprev, Rat.zero_add]
theorem pair_sumChainFin {q n : Nat} (φ : Tuple q n → Rat) :
    ∀ {m : Nat} (g : Fin m → Chain q n),
      pair φ (sumChainFin g) = srf (fun i => pair φ (g i))
  | 0, _ => pair_zero φ
  | m + 1, g => by
    simp only [sumChainFin, srf, pair_add]
    rw [pair_sumChainFin φ (fun i : Fin m => g i.castSucc)]
theorem pair_linExt {q q' n : Nat} (φ : Tuple q' n → Rat) (f : Tuple q n → Chain q' n)
    (c : Chain q n) :
    pair φ (linExt f c) = pair (fun t => pair φ (f t)) c := by
  unfold pair linExt
  have h1 :
      (allTuples q' n).foldl
        (fun acc u => acc + ((allTuples q n).foldl (fun acc1 t => acc1 + c t * f t u) 0) * φ u) 0 =
      (allTuples q' n).foldl
        (fun acc u => acc + (allTuples q n).foldl (fun acc1 t => acc1 + c t * (f t u * φ u)) 0) 0 := by
    apply foldl_add_ext
    intro u _
    rw [← foldl_add_smul_right]
    apply foldl_add_ext
    intro t _
    exact Rat.mul_assoc (c t) (f t u) (φ u)
  rw [h1, foldl_add_comm]
  apply foldl_add_ext
  intro t _
  rw [foldl_add_smul_left]
theorem pair_cyclicBoundary_zero {q n : Nat} (φ : Tuple q n → Rat)
    (hb : ∀ t : Tuple (q + 1) n, pair φ (bBasis t) = 0)
    (hcyc : ∀ t : Tuple q n, sign q * φ (cycTuple t) = φ t)
    {c : Chain q n} (hc : IsCyclicBoundary q n c) :
    pair φ c = 0 := by
  rcases hc with ⟨v, w, rfl⟩
  rw [pair_add, pair_sub]
  have hbv : pair φ (b v) = 0 := by
    unfold b
    rw [pair_linExt]
    change (allTuples (q + 1) n).foldl (fun acc t => acc + v t * pair φ (bBasis t)) 0 = 0
    apply foldl_add_eq_zero
    intro t _
    rw [hb t, Rat.mul_zero]
  have hcw : pair φ (cycOp w) = pair φ w := by
    unfold cycOp
    rw [pair_linExt]
    change (allTuples q n).foldl (fun acc t => acc + w t * pair φ (chainSmul (sign q) (delta (cycTuple t)))) 0 =
      (allTuples q n).foldl (fun acc t => acc + w t * φ t) 0
    apply foldl_add_ext
    intro t _
    rw [pair_smul, pair_delta, hcyc t]
  rw [hbv, hcw, Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem unique_coeff_of_cocycle {q n : Nat} (φ : Tuple q n → Rat)
    (hb : ∀ t : Tuple (q + 1) n, pair φ (bBasis t) = 0)
    (hcyc : ∀ t : Tuple q n, sign q * φ (cycTuple t) = φ t)
    {r c : Chain q n} (hrep : pair φ r ≠ 0)
    {α β : Rat}
    (hα : IsCyclicBoundary q n (chainSub c (chainSmul α r)))
    (hβ : IsCyclicBoundary q n (chainSub c (chainSmul β r))) :
    β = α := by
  have h1 := pair_cyclicBoundary_zero φ hb hcyc hα
  have h2 := pair_cyclicBoundary_zero φ hb hcyc hβ
  rw [pair_sub, pair_smul] at h1 h2
  have hdiff : (α - β) * pair φ r = 0 := by
    have hsub : (pair φ c - β * pair φ r) - (pair φ c - α * pair φ r) = 0 := by
      rw [h1, h2]; exact rat_sub_self 0
    have hrew : (pair φ c - β * pair φ r) - (pair φ c - α * pair φ r) = (α - β) * pair φ r := by
      let x := pair φ c
      let y := pair φ r
      change (x - β * y) - (x - α * y) = (α - β) * y
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.add_mul, Rat.neg_mul]
      rw [Rat.add_comm (-x) (α * y), ← Rat.add_assoc, Rat.add_assoc x,
        Rat.add_comm (-(β * y)) (α * y), ← Rat.add_assoc, Rat.add_assoc (x + α * y),
        Rat.add_comm (-(β * y)) (-x), ← Rat.add_assoc, Rat.add_comm x (α * y),
        Rat.add_assoc (α * y), Rat.add_neg_cancel, Rat.add_zero]
    rw [← hrew]; exact hsub
  have hab : α - β = 0 := by
    by_cases h0 : α - β = 0
    · exact h0
    · exfalso
      have hmul : (α - β) * pair φ r * (pair φ r)⁻¹ = 0 := by rw [hdiff, Rat.zero_mul]
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hrep, Rat.mul_one] at hmul
      exact h0 hmul
  have hba : β = β + (α - β) := by rw [hab, Rat.add_zero]
  rw [hba, Rat.sub_eq_add_neg, Rat.add_comm α, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
theorem sumFin_eq_zero_iff : ∀ {m : Nat} {f : Fin m → Nat},
    sumFin f = 0 → ∀ i : Fin m, f i = 0
  | 0, _, _, i => Fin.elim0 i
  | m + 1, f, h, i => by
    have h1 : sumFin (fun j : Fin m => f j.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = 0 := h
    have hprev : sumFin (fun j : Fin m => f j.castSucc) = 0 := by omega
    have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    by_cases hi : i.val < m
    · exact sumFin_eq_zero_iff hprev ⟨i.val, hi⟩
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
      rw [heq]; exact hlast
theorem tuple_zero_eq {q : Nat} (t : Tuple q 0) : t = zeroTuple q := by
  apply Subtype.ext
  funext i
  exact sumFin_eq_zero_iff t.2 i
theorem chain_zero_eq_smul {q : Nat} (c : Chain q 0) :
    c = chainSmul (c (zeroTuple q)) (delta (zeroTuple q)) := by
  funext t
  rw [tuple_zero_eq t]
  simp [chainSmul, delta, Rat.mul_one]
theorem cycOp_zero_delta (q : Nat) :
    cycOp (delta (zeroTuple q)) = chainSmul (sign q) (delta (zeroTuple q)) := by
  unfold cycOp
  rw [leD, tuple_zero_eq (cycTuple (zeroTuple q))]
theorem sumChainFin_const_zeroTuple (m q : Nat) :
    sumChainFin (fun i : Fin m => chainSmul (sign i.val) (delta (zeroTuple q))) =
    chainSmul (if m % 2 = 0 then 0 else 1) (delta (zeroTuple q)) := by
  induction m with
  | zero =>
    simp [sumChainFin, zero_chainSmul]
  | succ m ih =>
    simp only [sumChainFin]
    change chainAdd (sumChainFin (fun i : Fin m => chainSmul (sign i.val) (delta (zeroTuple q)))) _ = _
    rw [ih]
    funext t
    rw [tuple_zero_eq t]
    unfold chainAdd chainSmul delta sign
    simp only [↓reduceIte, Rat.mul_one]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1, Rat.zero_add]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1, Rat.add_neg_cancel]
theorem b_zero_delta (q : Nat) :
    b (delta (zeroTuple (q + 1))) =
    chainSmul (if q % 2 = 0 then 0 else 1) (delta (zeroTuple q)) := by
  unfold b
  rw [leD]
  unfold bBasis
  have h1 : (fun i : Fin (q + 1) =>
      chainSmul (sign i.val * mulMono ((zeroTuple (q + 1)).1 ⟨i.val, by omega⟩)
          ((zeroTuple (q + 1)).1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i (zeroTuple (q + 1))))) =
      (fun i : Fin (q + 1) => chainSmul (sign i.val) (delta (zeroTuple q))) := by
    funext i
    rw [tuple_zero_eq (faceTuple i (zeroTuple (q + 1)))]
    simp [zeroTuple, mulMono, Rat.mul_one]
  rw [h1, sumChainFin_const_zeroTuple (q + 1) q,
    tuple_zero_eq (faceLastTuple (zeroTuple (q + 1)))]
  funext t
  rw [tuple_zero_eq t]
  unfold chainAdd chainSmul delta sign zeroTuple mulMono
  simp only [↓reduceIte, Rat.mul_one]
  by_cases hq : q % 2 = 0
  · have hq1 : (q + 1) % 2 ≠ 0 := by omega
    simp [hq, hq1, Rat.add_neg_cancel]
  · have hq1 : (q + 1) % 2 = 0 := by omega
    simp [hq, hq1, Rat.zero_add]
theorem case_n_zero (q : Nat) :
    (IsNonzero q 0 →
      IsCyclicCycle q 0 (repCycle q 0) ∧
      ¬ IsCyclicBoundary q 0 (repCycle q 0) ∧
      ∀ c : Chain q 0, IsCyclicCycle q 0 c →
        ∃ α : Rat,
          IsCyclicBoundary q 0 (chainSub c (chainSmul α (repCycle q 0))) ∧
          ∀ β : Rat,
            IsCyclicBoundary q 0 (chainSub c (chainSmul β (repCycle q 0))) → β = α) ∧
    (¬ IsNonzero q 0 →
      ∀ c : Chain q 0, IsCyclicCycle q 0 c → IsCyclicBoundary q 0 c) := by
  constructor
  · intro hnz
    have hqeven : q % 2 = 0 := by
      rcases hnz with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
    have hrep : repCycle q 0 = delta (zeroTuple q) := by
      unfold repCycle; simp [hqeven]
    rw [hrep]
    have hbd_zero : ∀ c : Chain q 0, IsCyclicBoundary q 0 c → c = chainZero := by
      intro c ⟨v, w, hvw⟩
      rw [hvw, chain_zero_eq_smul v, chain_zero_eq_smul w]
      unfold b cycOp
      rw [leS, leS]
      change chainAdd (chainSmul (v (zeroTuple (q + 1))) (b (delta (zeroTuple (q + 1)))))
          (chainSub (chainSmul (w (zeroTuple q)) (delta (zeroTuple q)))
            (chainSmul (w (zeroTuple q)) (cycOp (delta (zeroTuple q))))) = chainZero
      rw [b_zero_delta q, cycOp_zero_delta q, sign_even hqeven, one_chainSmul]
      simp only [hqeven, ↓reduceIte, zero_chainSmul, chainSmul_zero, chainZero_add, chainSub_self]
    refine ⟨?_, ?_, ?_⟩
    · cases q with
      | zero => trivial
      | succ q' =>
        have hq'odd : q' % 2 = 1 := by omega
        have hq'ne : q' % 2 ≠ 0 := by omega
        refine ⟨chainSmul ((1 : Rat) / 2) (delta (zeroTuple q')), ?_⟩
        rw [b_zero_delta q']
        simp only [hq'ne, ↓reduceIte, one_chainSmul]
        unfold cycOp
        rw [leS]
        change delta (zeroTuple q') =
          chainSub (chainSmul ((1 : Rat) / 2) (delta (zeroTuple q')))
            (chainSmul ((1 : Rat) / 2) (cycOp (delta (zeroTuple q'))))
        rw [cycOp_zero_delta q', sign_odd hq'odd]
        funext t
        rw [tuple_zero_eq t]
        unfold chainSub chainSmul delta
        simp only [↓reduceIte, Rat.mul_one]
        rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg]
        exact rat_half_add_half.symm
    · intro hbd
      have h0 := hbd_zero _ hbd
      have hval := congrFun h0 (zeroTuple q)
      simp [delta, chainZero] at hval
    · intro c _
      refine ⟨c (zeroTuple q), ?_, ?_⟩
      · refine ⟨chainZero, chainZero, ?_⟩
        unfold b cycOp; rw [leZ, leZ, chainSub_self, chainAdd_zero]
        conv => lhs; arg 1; rw [chain_zero_eq_smul c]
        exact chainSub_self _
      · intro β hβ
        have h0 := hbd_zero _ hβ
        have hval := congrFun h0 (zeroTuple q)
        unfold chainSub chainSmul delta chainZero at hval
        simp only [↓reduceIte, Rat.mul_one] at hval
        have heq : β = β + (c (zeroTuple q) - β) := by rw [hval, Rat.add_zero]
        rw [heq, Rat.sub_eq_add_neg, Rat.add_comm (c (zeroTuple q)), ← Rat.add_assoc,
          Rat.add_neg_cancel, Rat.zero_add]
  · intro hnnz c _
    have hqodd : q % 2 = 1 := by
      have : ¬ (q % 2 = 0) := fun h => hnnz (Or.inl ⟨rfl, h⟩)
      omega
    refine ⟨chainZero, chainSmul ((1 : Rat) / 2) c, ?_⟩
    rw [chain_zero_eq_smul c]
    unfold b cycOp
    rw [leZ, chainZero_add, chainSmul_smul, leS]
    change chainSmul (c (zeroTuple q)) (delta (zeroTuple q)) =
      chainSub (chainSmul ((1 : Rat) / 2 * c (zeroTuple q)) (delta (zeroTuple q)))
        (chainSmul ((1 : Rat) / 2 * c (zeroTuple q)) (cycOp (delta (zeroTuple q))))
    rw [cycOp_zero_delta q, sign_odd hqodd]
    funext t
    rw [tuple_zero_eq t]
    unfold chainSub chainSmul delta
    simp only [↓reduceIte, Rat.mul_one]
    rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg, ← Rat.add_mul]
    have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := rat_half_add_half
    rw [hhalf, Rat.one_mul]
theorem sumFin_repFun_eq (q a : Nat) : sumFin (repFun q a) = a + q := by
  induction q with
  | zero => simp [sumFin, repFun]
  | succ k ih =>
    change sumFin (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) +
      repFun (k + 1) a ⟨k + 1, by omega⟩ = a + (k + 1)
    have hcur : repFun (k + 1) a ⟨k + 1, by omega⟩ = 1 := by simp [repFun]
    have hprev : (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) = repFun k a := by
      funext i; rfl
    rw [hcur, hprev, ih]
    omega
def repTuple {q n : Nat} (a : Nat) (h : a + q = n) : Tuple q n :=
  ⟨repFun q a, (sumFin_repFun_eq q a).trans h⟩
theorem b_repTuple_zero {q n a : Nat} (h : a + (q + 1) = n)
    (hcond : q % 2 = 0 ∨ a % 2 = 1) :
    b (delta (repTuple a h)) = chainZero := by
  unfold b
  rw [leD]
  unfold bBasis
  have hinner :
      sumChainFin (fun i : Fin (q + 1) =>
        chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩)
            ((repTuple a h).1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i (repTuple a h)))) =
      chainSmul (mulMono a 1) (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h))) := by
    have haux : ∀ (m : Nat) (hm : m ≤ q + 1),
        sumChainFin (fun i : Fin m =>
          chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩)
              ((repTuple a h).1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple ⟨i.val, by omega⟩ (repTuple a h)))) =
        if m = 0 then chainZero
        else chainSmul (mulMono a 1) (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h))) := by
      intro m
      induction m with
      | zero => intro _; simp [sumChainFin]
      | succ m ih =>
        intro hm
        simp only [sumChainFin]
        have hcast : (fun i : Fin m => chainSmul (sign i.castSucc.val * mulMono ((repTuple a h).1 ⟨i.castSucc.val, by omega⟩) ((repTuple a h).1 ⟨i.castSucc.val + 1, by omega⟩)) (delta (faceTuple ⟨i.castSucc.val, by omega⟩ (repTuple a h)))) = (fun i : Fin m => chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩) ((repTuple a h).1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple ⟨i.val, by omega⟩ (repTuple a h)))) := rfl
        rw [hcast, ih (by omega)]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, chainZero_add]
          simp [repTuple, repFun, sign_zero, Rat.one_mul]
        · have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
          simp only [hm0, hne, ↓reduceIte]
          have hzero : mulMono ((repTuple a h).1 ⟨m, by omega⟩)
              ((repTuple a h).1 ⟨m + 1, by omega⟩) = 0 := by
            simp [repTuple, repFun, hm0, mulMono]
          rw [hzero, Rat.mul_zero, zero_chainSmul, chainAdd_zero]
    have hfin := haux (q + 1) (Nat.le_refl _)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hfin
    exact hfin
  rw [hinner]
  have hface_eq : faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h) = faceLastTuple (repTuple a h) := by
    apply Subtype.ext
    funext j
    unfold faceTuple faceFun faceLastTuple faceLastFun repTuple repFun
    by_cases hj : j.val = 0
    · simp [hj]; omega
    · simp [hj]
  rw [hface_eq]
  have hlast_mul : mulMono ((repTuple a h).1 ⟨q + 1, by omega⟩) ((repTuple a h).1 ⟨0, by omega⟩) =
      mulMono a 1 := by
    simp [repTuple, repFun, mulMono_comm]
  rw [hlast_mul]
  rcases hcond with hqeven | haodd
  · have hs : sign (q + 1) = -1 := by rw [sign_succ, sign_even hqeven]
    rw [hs]
    funext u
    unfold chainAdd chainSmul chainZero
    rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.add_neg_cancel]
  · have hm : mulMono a 1 = 0 := by unfold mulMono; simp [haodd]
    rw [hm, Rat.mul_zero, zero_chainSmul, chainAdd_zero]
theorem repCycle_isCyclicCycle (q n : Nat) (hnz : IsNonzero q n) :
    IsCyclicCycle q n (repCycle q n) := by
  by_cases h0 : n = 0
  · subst h0
    exact (case_n_zero q).1 hnz |>.1
  · cases q with
    | zero => trivial
    | succ q' =>
      have hodd : n % 2 = 1 ∧ q' + 1 < n := by
        rcases hnz with ⟨h, _⟩ | ⟨_, _, h⟩ | h
        · exact absurd h h0
        · exact absurd h (Nat.succ_ne_zero q')
        · exact h
      have hrep : repCycle (q' + 1) n =
          delta (repTuple (n - (q' + 1)) (by omega)) := by
        unfold repCycle
        simp only [h0, Nat.succ_ne_zero, hodd, and_self, ↓reduceDIte]
        rfl
      rw [hrep]
      refine ⟨chainZero, ?_⟩
      unfold cycOp; rw [leZ, chainSub_self]
      apply b_repTuple_zero
      by_cases hq' : q' % 2 = 0
      · exact Or.inl hq'
      · right; omega
def oddCount : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => oddCount (fun i : Fin m => f i.castSucc) + (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0)
theorem oddCount_le : ∀ {m : Nat} (f : Fin m → Nat), oddCount f ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    unfold oddCount
    have := oddCount_le (fun i : Fin m => f i.castSucc)
    split <;> omega
theorem oddCount_eq_len_iff : ∀ {m : Nat} (f : Fin m → Nat),
    oddCount f = m ↔ ∀ i : Fin m, f i % 2 = 1
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, f => by
    unfold oddCount
    have hle := oddCount_le (fun i : Fin m => f i.castSucc)
    constructor
    · intro h i
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by
        split at h <;> omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 := by
        by_contra hne
        simp [hne] at h
        omega
      by_cases hi : i.val < m
      · exact (oddCount_eq_len_iff (fun j : Fin m => f j.castSucc)).mp hprev ⟨i.val, hi⟩
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
        rw [heq]; exact hlast
    · intro hall
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m :=
        (oddCount_eq_len_iff _).mpr (fun j => hall j.castSucc)
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 := hall ⟨m, Nat.lt_succ_self m⟩
      simp [hprev, hlast]
theorem oddCount_cycFun {q : Nat} (f : Fin (q + 1) → Nat) :
    oddCount (cycFun f) = oddCount f := by
  have hcons : ∀ (m : Nat) (c : Nat) (g : Fin m → Nat),
      oddCount (fun j : Fin (m + 1) => if h : j.val = 0 then c else g ⟨j.val - 1, by omega⟩) =
      (if c % 2 = 1 then 1 else 0) + oddCount g := by
    intro m
    induction m with
    | zero => intro c g; simp [oddCount]
    | succ m ih =>
      intro c g
      change oddCount (fun i : Fin (m + 1) =>
          if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) +
        (if (if h : m + 1 = 0 then c else g ⟨m + 1 - 1, by omega⟩) % 2 = 1 then 1 else 0) =
        (if c % 2 = 1 then 1 else 0) +
          (oddCount (fun r : Fin m => g r.castSucc) + (if g ⟨m, by omega⟩ % 2 = 1 then 1 else 0))
      have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
      have hprev :
          (fun i : Fin (m + 1) =>
            if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) =
          (fun i : Fin (m + 1) =>
            if h : i.val = 0 then c else (fun r : Fin m => g r.castSucc) ⟨i.val - 1, by omega⟩) := by
        funext i
        by_cases hi : i.val = 0 <;> simp [hi, Fin.castSucc]
      rw [hprev, ih c (fun r : Fin m => g r.castSucc)]
      omega
  have h1 :
      cycFun f =
      (fun j : Fin (q + 1) =>
        if h : j.val = 0 then f ⟨q, by omega⟩
        else (fun r : Fin q => f r.castSucc) ⟨j.val - 1, by omega⟩) := by
    funext j
    unfold cycFun
    by_cases hj : j.val = 0 <;> (simp [hj]; try rfl)
  rw [h1, hcons q (f ⟨q, by omega⟩) (fun r : Fin q => f r.castSucc)]
  change (if f ⟨q, by omega⟩ % 2 = 1 then 1 else 0) + oddCount (fun r : Fin q => f r.castSucc) =
    oddCount (fun r : Fin q => f r.castSucc) + (if f ⟨q, by omega⟩ % 2 = 1 then 1 else 0)
  omega
def cocycleQ0 (n : Nat) : Tuple 0 n → Rat := fun _ => 1
theorem cocycleQ0_b (n : Nat) (t : Tuple 1 n) : pair (cocycleQ0 n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin]
  simp only [srf, Rat.zero_add, pair_smul, pair_delta, cocycleQ0, Rat.mul_one]
  have hs0 : sign (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).val = 1 := rfl
  have hs1 : sign 1 = -1 := rfl
  rw [hs0, hs1, Rat.one_mul, Rat.neg_mul, Rat.one_mul,
    mulMono_comm (t.1 ⟨1, by omega⟩) (t.1 ⟨0, by omega⟩), Rat.add_neg_cancel]
theorem cocycleQ0_cyc (n : Nat) (t : Tuple 0 n) :
    sign 0 * cocycleQ0 n (cycTuple t) = cocycleQ0 n t := by
  simp [sign_zero, cocycleQ0]
def cocycleOddEven (q n : Nat) (t : Tuple q n) : Rat :=
  if oddCount t.1 = q + 1 then 1 else 0
theorem cocycleOddEven_cyc {q n : Nat} (hq : q % 2 = 0) (t : Tuple q n) :
    sign q * cocycleOddEven q n (cycTuple t) = cocycleOddEven q n t := by
  unfold cocycleOddEven cycTuple
  rw [sign_even hq, Rat.one_mul, oddCount_cycFun]
def cocycleOddOdd (q n : Nat) (t : Tuple q n) : Rat :=
  if oddCount t.1 = q then
    srf (fun i : Fin (q + 1) =>
      if t.1 i % 2 = 0 then sign i.val * ((t.1 i / 2 : Nat) : Rat) else 0)
  else 0
theorem cocycleOddOdd_cyc {q n : Nat} (hq : q % 2 = 1) (t : Tuple q n) :
    sign q * cocycleOddOdd q n (cycTuple t) = cocycleOddOdd q n t := by
  unfold cocycleOddOdd
  have hc : oddCount (cycTuple t).1 = oddCount t.1 := oddCount_cycFun t.1
  rw [hc]
  by_cases hcnt : oddCount t.1 = q
  · simp only [hcnt, ↓reduceIte]
    have hex : ∃ k : Fin (q + 1), t.1 k % 2 = 0 ∧ ∀ i : Fin (q + 1), i ≠ k → t.1 i % 2 = 1 := by
      have haux : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 1 = m →
          ∃ k : Fin m, f k % 2 = 0 ∧ ∀ i : Fin m, i ≠ k → f i % 2 = 1 := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro f h
          have h1 : oddCount (fun j : Fin m => f j.castSucc) +
              (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 1 = m + 1 := h
          have hle := oddCount_le (fun j : Fin m => f j.castSucc)
          by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
          · simp only [hlast, ↓reduceIte] at h1
            rcases ih (fun j : Fin m => f j.castSucc) (by omega) with ⟨k, hk0, hk1⟩
            refine ⟨k.castSucc, hk0, fun i hi => ?_⟩
            by_cases him : i.val < m
            · exact hk1 ⟨i.val, him⟩ (fun heq => hi (Fin.ext (by
                have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
            · have heq : i = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext (show i.val = m by have := i.isLt; omega)
              rw [heq]; exact hlast
          · simp only [hlast, ↓reduceIte] at h1
            have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by omega
            have hall := (oddCount_eq_len_iff _).mp hprev
            refine ⟨⟨m, Nat.lt_succ_self m⟩, by omega, fun i hi => ?_⟩
            have him : i.val < m := by
              have := i.isLt
              by_contra hge
              exact hi (Fin.ext (by simp; omega))
            exact hall ⟨i.val, him⟩
      exact haux (q + 1) t.1 (by omega)
    rcases hex with ⟨k, hk0, hk1⟩
    have hrhs :
        srf (fun i : Fin (q + 1) =>
          if t.1 i % 2 = 0 then sign i.val * ((t.1 i / 2 : Nat) : Rat) else 0) =
        sign k.val * ((t.1 k / 2 : Nat) : Rat) := by
      rw [srf1 k _ (fun i hi => by have := hk1 i hi; simp [show t.1 i % 2 ≠ 0 by omega])]
      simp [hk0]
    rw [hrhs]
    let k' : Fin (q + 1) :=
      if hkq : k.val < q then ⟨k.val + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ q⟩
    have hk'val : (cycTuple t).1 k' = t.1 k := by
      unfold cycTuple cycFun k'
      by_cases hkq : k.val < q
      · simp [hkq]
      · have hkeq : k = ⟨q, by omega⟩ := Fin.ext (show k.val = q by have := k.isLt; omega)
        simp [hkq]; rw [← hkeq]
    have hlhs :
        srf (fun i : Fin (q + 1) =>
          if (cycTuple t).1 i % 2 = 0 then sign i.val * (((cycTuple t).1 i / 2 : Nat) : Rat) else 0) =
        sign k'.val * ((t.1 k / 2 : Nat) : Rat) := by
      rw [srf1 k' _ (fun i hi => ?_)]
      · simp [hk'val, hk0]
      · have hi1 : (cycTuple t).1 i % 2 = 1 := by
          unfold cycTuple cycFun
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            apply hk1
            intro heq
            apply hi
            apply Fin.ext
            unfold k'
            have : k.val = q := by rw [← heq]
            simp [hi0, this]
          · simp only [hi0, ↓reduceDIte]
            apply hk1
            intro heq
            apply hi
            apply Fin.ext
            unfold k'
            have hkval : k.val = i.val - 1 := congrArg Fin.val heq.symm
            have hkq : k.val < q := by have := i.isLt; omega
            simp [hkq]; omega
        simp [show (cycTuple t).1 i % 2 ≠ 0 by omega]
    rw [hlhs, ← Rat.mul_assoc]
    have hsgn : sign q * sign k'.val = sign k.val := by
      unfold k'
      by_cases hkq : k.val < q
      · simp only [hkq, ↓reduceDIte]
        rw [sign_odd hq, sign_succ, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
      · have hkeq : k.val = q := by have := k.isLt; omega
        simp only [hkq, ↓reduceDIte]
        rw [hkeq, sign_zero, Rat.mul_one]
    rw [hsgn]
  · simp [hcnt, Rat.mul_zero]
theorem oddCount_faceFun {q : Nat} (i : Fin (q + 1)) (f : Fin (q + 2) → Nat)
    (hm : ¬ (f ⟨i.val, by omega⟩ % 2 = 1 ∧ f ⟨i.val + 1, by omega⟩ % 2 = 1)) :
    oddCount (faceFun i f) = oddCount f := by
  have haux : ∀ (m : Nat) (g : Fin (m + 1) → Nat) (k : Nat) (hk : k < m),
      ¬ (g ⟨k, by omega⟩ % 2 = 1 ∧ g ⟨k + 1, by omega⟩ % 2 = 1) →
      oddCount (fun j : Fin m =>
        if h1 : j.val < k then g ⟨j.val, by omega⟩
        else if h2 : j.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
        else g ⟨j.val + 1, by omega⟩) = oddCount g := by
    intro m
    induction m with
    | zero => intro _ _ hk _; exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro g k hk hnot
      change oddCount (fun j : Fin m =>
          if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
          else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
          else g ⟨j.castSucc.val + 1, by omega⟩) +
        (if (if h1 : m < k then g ⟨m, by omega⟩
             else if h2 : m = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨m + 1, by omega⟩) % 2 = 1 then 1 else 0) =
        oddCount (fun j : Fin (m + 1) => g j.castSucc) +
          (if g ⟨m + 1, by omega⟩ % 2 = 1 then 1 else 0)
      by_cases hlast : k = m
      · subst hlast
        have hprev :
            (fun j : Fin k =>
              if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
              else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
              else g ⟨j.castSucc.val + 1, by omega⟩) =
            (fun j : Fin k => g j.castSucc.castSucc) := by
          funext j
          have hj : j.val < k := j.isLt
          simp [hj]; rfl
        have hcur :
            (if h1 : k < k then g ⟨k, by omega⟩
             else if h2 : k = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨k + 1, by omega⟩) = g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩ := by simp
        rw [hprev, hcur]
        change oddCount (fun j : Fin k => g j.castSucc.castSucc) +
            (if (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 then 1 else 0) =
          (oddCount (fun j : Fin k => g j.castSucc.castSucc) +
            (if g ⟨k, by omega⟩ % 2 = 1 then 1 else 0)) +
            (if g ⟨k + 1, by omega⟩ % 2 = 1 then 1 else 0)
        by_cases h1 : g ⟨k, by omega⟩ % 2 = 1 <;> by_cases h2 : g ⟨k + 1, by omega⟩ % 2 = 1
        · exact absurd ⟨h1, h2⟩ hnot
        · have hsum : (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 := by omega
          simp [h1, h2, hsum]
        · have hsum : (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 := by omega
          simp [h1, h2, hsum]
        · have hsum : ¬ ((g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1) := by omega
          simp [h1, h2, hsum]
      · have hkm : k < m := by omega
        have ih' := ih (fun j : Fin (m + 1) => g j.castSucc) k hkm hnot
        have hcur :
            (if h1 : m < k then g ⟨m, by omega⟩
             else if h2 : m = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨m + 1, by omega⟩) = g ⟨m + 1, by omega⟩ := by
          have h1 : ¬ m < k := by omega
          have h2 : m ≠ k := by omega
          simp [h1, h2]
        rw [hcur]
        have hprev :
            (fun j : Fin m =>
              if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
              else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
              else g ⟨j.castSucc.val + 1, by omega⟩) =
            (fun j : Fin m =>
              if h1 : j.val < k then (fun r : Fin (m + 1) => g r.castSucc) ⟨j.val, by omega⟩
              else if h2 : j.val = k then
                (fun r : Fin (m + 1) => g r.castSucc) ⟨k, by omega⟩ +
                (fun r : Fin (m + 1) => g r.castSucc) ⟨k + 1, by omega⟩
              else (fun r : Fin (m + 1) => g r.castSucc) ⟨j.val + 1, by omega⟩) := rfl
        rw [hprev, ih']
  exact haux (q + 1) f i.val i.isLt hm
theorem oddCount_faceLastFun {q : Nat} (f : Fin (q + 2) → Nat)
    (hm : ¬ (f ⟨q + 1, by omega⟩ % 2 = 1 ∧ f ⟨0, by omega⟩ % 2 = 1)) :
    oddCount (faceLastFun f) = oddCount f := by
  have h0 : faceLastFun f = faceFun ⟨0, Nat.zero_lt_succ q⟩ (cycFun f) := by
    funext j
    unfold faceLastFun faceFun cycFun
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  rw [h0, oddCount_faceFun]
  · exact oddCount_cycFun f
  · simpa [cycFun] using hm
theorem mulMono_eq_zero {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : mulMono a b = 0 := by
  unfold mulMono; simp only [ha, hb, and_self, ↓reduceIte]
theorem mulMono_eq_one {a b : Nat} (h : ¬ (a % 2 = 1 ∧ b % 2 = 1)) : mulMono a b = 1 := by
  unfold mulMono; simp only [h, ↓reduceIte]
theorem srfA : ∀ {m : Nat} (g1 g2 : Fin m → Rat),
    srf (fun i => g1 i + g2 i) = srf g1 + srf g2
  | 0, _, _ => by simp [srf, Rat.add_zero]
  | m + 1, g1, g2 => by
    unfold srf
    rw [srfA (fun i : Fin m => g1 i.castSucc) (fun i : Fin m => g2 i.castSucc)]
    rw [Rat.add_assoc, ← Rat.add_assoc (srf (fun i : Fin m => g2 i.castSucc)),
      Rat.add_comm (srf (fun i : Fin m => g2 i.castSucc)), Rat.add_assoc, Rat.add_assoc]
theorem sumRatFin_two {m : Nat} (k1 k2 : Fin m) (hne : k1 ≠ k2) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → g i = 0) :
    srf g = g k1 + g k2 := by
  have hdecomp : g = fun i => (if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [hne, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, Rat.zero_add]
      · simp [h1, h2, hzero i h1 h2, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2]
theorem sumRatFin_three {m : Nat} (k1 k2 k3 : Fin m)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → i ≠ k3 → g i = 0) :
    srf g = g k1 + g k2 + g k3 := by
  have hdecomp : g = fun i =>
      ((if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0)) +
      (if i = k3 then g k3 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [h12, h13, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, h23, Rat.zero_add, Rat.add_zero]
      · by_cases h3 : i = k3
        · subst h3; simp [h1, h2, Rat.zero_add]
        · simp [h1, h2, h3, hzero i h1 h2 h3, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA, srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  have hs3 : srf (fun i : Fin m => if i = k3 then g k3 else 0) = g k3 := by
    rw [srf1 k3 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2, hs3]
theorem sumRatFin_four {m : Nat} (k1 k2 k3 k4 : Fin m)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → i ≠ k3 → i ≠ k4 → g i = 0) :
    srf g = g k1 + g k2 + g k3 + g k4 := by
  have hdecomp : g = fun i =>
      (((if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0)) +
       (if i = k3 then g k3 else 0)) +
      (if i = k4 then g k4 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [h12, h13, h14, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, h23, h24, Rat.zero_add, Rat.add_zero]
      · by_cases h3 : i = k3
        · subst h3; simp [h1, h2, h34, Rat.zero_add, Rat.add_zero]
        · by_cases h4 : i = k4
          · subst h4; simp [h1, h2, h3, Rat.zero_add]
          · simp [h1, h2, h3, h4, hzero i h1 h2 h3 h4, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA, srfA, srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  have hs3 : srf (fun i : Fin m => if i = k3 then g k3 else 0) = g k3 := by
    rw [srf1 k3 _ (fun i hi => by simp [hi])]; simp
  have hs4 : srf (fun i : Fin m => if i = k4 then g k4 else 0) = g k4 := by
    rw [srf1 k4 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2, hs3, hs4]
theorem exists_one_even : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 1 = m →
    ∃ k : Fin m, f k % 2 = 0 ∧ ∀ j : Fin m, j ≠ k → f j % 2 = 1
  | 0, _, h => by omega
  | m + 1, f, h => by
    have h1 : oddCount (fun j : Fin m => f j.castSucc) +
        (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 1 = m + 1 := h
    have hle := oddCount_le (fun j : Fin m => f j.castSucc)
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_one_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨k, hk0, hk1⟩
      refine ⟨k.castSucc, hk0, fun j hj => ?_⟩
      by_cases hjm : j.val < m
      · exact hk1 ⟨j.val, hjm⟩ (fun heq => hj (Fin.ext (by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
      · have heq : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (show j.val = m by have := j.isLt; omega)
        rw [heq]; exact hlast
    · simp only [hlast, ↓reduceIte] at h1
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by omega
      have hall := (oddCount_eq_len_iff _).mp hprev
      refine ⟨⟨m, Nat.lt_succ_self m⟩, by omega, fun j hj => ?_⟩
      have hjm : j.val < m := by
        have := j.isLt; by_contra hge; exact hj (Fin.ext (by simp; omega))
      exact hall ⟨j.val, hjm⟩
theorem exists_two_even : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 2 = m →
    ∃ a b : Fin m, a.val < b.val ∧ f a % 2 = 0 ∧ f b % 2 = 0 ∧
      ∀ j : Fin m, j ≠ a → j ≠ b → f j % 2 = 1
  | 0, _, h => by omega
  | m + 1, f, h => by
    have h1 : oddCount (fun j : Fin m => f j.castSucc) +
        (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 2 = m + 1 := h
    have hle := oddCount_le (fun j : Fin m => f j.castSucc)
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_two_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨a, b, hab, ha0, hb0, hrest⟩
      refine ⟨a.castSucc, b.castSucc, hab, ha0, hb0, fun j hja hjb => ?_⟩
      by_cases hjm : j.val < m
      · exact hrest ⟨j.val, hjm⟩
          (fun heq => hja (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
          (fun heq => hjb (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
      · have heq : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (show j.val = m by have := j.isLt; omega)
        rw [heq]; exact hlast
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_one_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨a, ha0, hrest⟩
      refine ⟨a.castSucc, ⟨m, Nat.lt_succ_self m⟩, a.isLt, ha0, by omega, fun j hja hjb => ?_⟩
      have hjm : j.val < m := by
        have := j.isLt; by_contra hge; exact hjb (Fin.ext (by simp; omega))
      exact hrest ⟨j.val, hjm⟩
        (fun heq => hja (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
theorem cocycleOddEven_b {q n : Nat} (hq : q % 2 = 0) (t : Tuple (q + 1) n) :
    pair (cocycleOddEven q n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin, pair_smul, pair_delta]
  by_cases hcnt : oddCount t.1 = q + 1
  · rcases exists_one_even (q + 2) t.1 (by omega) with ⟨k, hk0, hk1⟩
    have hterm : ∀ i : Fin (q + 1),
        pair (cocycleOddEven q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t))) =
        if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0 := by
      intro i
      rw [pair_smul, pair_delta]
      by_cases hi : i.val = k.val ∨ i.val + 1 = k.val
      · simp only [hi, ↓reduceIte]
        have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
          rcases hi with h1 | h2
          · have heq : (⟨i.val, by omega⟩ : Fin (q + 2)) = k := Fin.ext h1
            rw [heq]; omega
          · have heq : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = k := Fin.ext h2
            rw [heq]; omega
        rw [mulMono_eq_one hnot, Rat.mul_one]
        have hc1 : cocycleOddEven q n (faceTuple i t) = 1 := by
          unfold cocycleOddEven faceTuple
          rw [oddCount_faceFun i t.1 hnot, hcnt]; simp
        rw [hc1, Rat.mul_one]
      · simp only [hi, ↓reduceIte]
        have h1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
          hk1 ⟨i.val, by omega⟩ (fun heq => hi (Or.inl (congrArg Fin.val heq)))
        have h2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
          hk1 ⟨i.val + 1, by omega⟩ (fun heq => hi (Or.inr (congrArg Fin.val heq)))
        rw [mulMono_eq_zero h1 h2, Rat.mul_zero, Rat.zero_mul]
    have hfun_eq :
        (fun i : Fin (q + 1) =>
          pair (cocycleOddEven q n)
            (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
              (delta (faceTuple i t)))) =
        (fun i : Fin (q + 1) => if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) :=
      funext hterm
    rw [hfun_eq]
    by_cases hk0' : k.val = 0
    · have hsum : srf (fun i : Fin (q + 1) =>
          if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) = 1 := by
        rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun i hi => by
          have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
        simp [hk0', sign_zero]
      have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
        have heq : (⟨0, by omega⟩ : Fin (q + 2)) = k := Fin.ext hk0'.symm
        rw [heq]; omega
      have hc1 : cocycleOddEven q n (faceLastTuple t) = 1 := by
        unfold cocycleOddEven faceLastTuple
        rw [oddCount_faceLastFun t.1 hnot, hcnt]; simp
      rw [hsum, mulMono_eq_one hnot, hc1, Rat.mul_one, Rat.mul_one, sign_succ, sign_even hq,
        Rat.add_neg_cancel]
    · by_cases hklast : k.val = q + 1
      · have hsum : srf (fun i : Fin (q + 1) =>
            if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) = 1 := by
          rw [srf1 ⟨q, Nat.lt_succ_self q⟩ _ (fun i hi => by
            have : i.val ≠ q := fun hq' => hi (Fin.ext hq')
            simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
          simp [hklast, sign_even hq]
        have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
          have heq : (⟨q + 1, by omega⟩ : Fin (q + 2)) = k := Fin.ext hklast.symm
          rw [heq]; omega
        have hc1 : cocycleOddEven q n (faceLastTuple t) = 1 := by
          unfold cocycleOddEven faceLastTuple
          rw [oddCount_faceLastFun t.1 hnot, hcnt]; simp
        rw [hsum, mulMono_eq_one hnot, hc1, Rat.mul_one, Rat.mul_one, sign_succ, sign_even hq,
          Rat.add_neg_cancel]
      · have h1 : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
          hk1 ⟨q + 1, by omega⟩ (fun heq => hklast (congrArg Fin.val heq).symm)
        have h2 : t.1 ⟨0, by omega⟩ % 2 = 1 :=
          hk1 ⟨0, by omega⟩ (fun heq => hk0' (congrArg Fin.val heq).symm)
        rw [mulMono_eq_zero h1 h2, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        have hklt : k.val < q + 1 := by have := k.isLt; omega
        have hkm1 : k.val - 1 < q + 1 := by omega
        rw [sumRatFin_two ⟨k.val - 1, hkm1⟩ ⟨k.val, hklt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1' h2' => by
            have hn1 : i.val ≠ k.val - 1 := fun h => h1' (Fin.ext h)
            have hn2 : i.val ≠ k.val := fun h => h2' (Fin.ext h)
            simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
        simp only [show k.val - 1 + 1 = k.val by omega, or_true, true_or, ↓reduceIte]
        have hk1eq : k.val = (k.val - 1) + 1 := by omega
        conv => lhs; arg 2; rw [hk1eq, sign_succ]
        exact Rat.add_neg_cancel _
  · have hsum0 : srf (fun i : Fin (q + 1) =>
        pair (cocycleOddEven q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t)))) = 0 := by
      apply srfZ
      intro i
      rw [pair_smul, pair_delta]
      by_cases hm : t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddEven q n (faceTuple i t) = 0 := by
          unfold cocycleOddEven faceTuple
          rw [oddCount_faceFun i t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    have hlast0 :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddEven q n (faceLastTuple t) = 0 := by
      by_cases hm : t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddEven q n (faceLastTuple t) = 0 := by
          unfold cocycleOddEven faceLastTuple
          rw [oddCount_faceLastFun t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    rw [hsum0, hlast0, Rat.add_zero]
theorem cocycleOddOdd_eval_unique {q n : Nat} (t : Tuple q n) (k : Fin (q + 1))
    (hk0 : t.1 k % 2 = 0) (hk1 : ∀ j : Fin (q + 1), j ≠ k → t.1 j % 2 = 1) :
    cocycleOddOdd q n t = sign k.val * ((t.1 k / 2 : Nat) : Rat) := by
  have hcnt : oddCount t.1 = q := by
    have haux : ∀ (m : Nat) (f : Fin m → Nat) (r : Fin m),
        f r % 2 = 0 → (∀ j : Fin m, j ≠ r → f j % 2 = 1) → oddCount f + 1 = m := by
      intro m
      induction m with
      | zero => intro _ r; exact Fin.elim0 r
      | succ m ih =>
        intro f r hr0 hr1
        unfold oddCount
        by_cases hrm : r.val < m
        · have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 :=
            hr1 _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
          have hprev := ih (fun j : Fin m => f j.castSucc) ⟨r.val, hrm⟩ hr0
            (fun j hj => hr1 j.castSucc (fun heq => hj (Fin.ext (by
              have := congrArg Fin.val heq; simp [Fin.castSucc] at this; exact this))))
          simp [hlast]; omega
        · have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show r.val = m by have := r.isLt; omega)
          subst heq
          have hall : ∀ j : Fin m, f j.castSucc % 2 = 1 := fun j =>
            hr1 j.castSucc (fun h => by have := congrArg Fin.val h; simp [Fin.castSucc] at this; have := j.isLt; omega)
          have hprev := (oddCount_eq_len_iff (fun j : Fin m => f j.castSucc)).mpr hall
          simp [show f ⟨m, Nat.lt_succ_self m⟩ % 2 ≠ 1 by omega, hprev]
    have := haux (q + 1) t.1 k hk0 hk1
    omega
  unfold cocycleOddOdd
  simp only [hcnt, ↓reduceIte]
  rw [srf1 k _ (fun i hi => by have := hk1 i hi; simp [show t.1 i % 2 ≠ 0 by omega])]
  simp [hk0]
theorem cocycleOddOdd_face_merge_odd {q n : Nat} (t : Tuple (q + 1) n)
    (a b : Fin (q + 2)) (_ha0 : t.1 a % 2 = 0) (hb0 : t.1 b % 2 = 0)
    (hrest : ∀ j : Fin (q + 2), j ≠ a → j ≠ b → t.1 j % 2 = 1)
    (i : Fin (q + 1)) (k : Fin (q + 1))
    (hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1))
    (hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1)
    (hk_val : (faceTuple i t).1 k = t.1 b)
    (hk_src : ∀ j : Fin (q + 1), j ≠ k → j.val ≠ i.val →
      (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (q + 2)) else ⟨j.val + 1, by omega⟩) ≠ a ∧
      (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (q + 2)) else ⟨j.val + 1, by omega⟩) ≠ b) :
    pair (cocycleOddOdd q n)
      (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i t))) =
    sign i.val * sign k.val * ((t.1 b / 2 : Nat) : Rat) := by
  rw [pair_smul, pair_delta, mulMono_eq_one hnot, Rat.mul_one, Rat.mul_assoc]
  congr 1
  rw [cocycleOddOdd_eval_unique (faceTuple i t) k (by rw [hk_val]; exact hb0) (fun j hj => ?_), hk_val]
  unfold faceTuple faceFun
  by_cases h1 : j.val < i.val
  · simp only [h1, ↓reduceDIte]
    have hsrc := hk_src j hj (by omega)
    simp only [h1, ↓reduceIte] at hsrc
    exact hrest _ hsrc.1 hsrc.2
  · by_cases h2 : j.val = i.val
    · simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      exact hmerge
    · simp only [h1, h2, ↓reduceDIte]
      have hsrc := hk_src j hj h2
      simp only [h1, ↓reduceIte] at hsrc
      exact hrest _ hsrc.1 hsrc.2
theorem cocycleOddOdd_b {q n : Nat} (hq : q % 2 = 1) (t : Tuple (q + 1) n) :
    pair (cocycleOddOdd q n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin, pair_smul, pair_delta]
  by_cases hcnt : oddCount t.1 = q
  · rcases exists_two_even (q + 2) t.1 (by omega) with ⟨a, b, hab, ha0, hb0, hrest⟩
    let da : Rat := ((t.1 a / 2 : Nat) : Rat)
    let db : Rat := ((t.1 b / 2 : Nat) : Rat)
    let term : Fin (q + 1) → Rat := fun i =>
      pair (cocycleOddOdd q n)
        (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i t)))
    change srf term +
      sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
        cocycleOddOdd q n (faceLastTuple t) = 0
    have hsign_q1 : sign (q + 1) = 1 := by rw [sign_succ, sign_odd hq, Rat.neg_neg]
    have hsign_q : sign q = -1 := sign_odd hq
    have hterm_eval : ∀ i : Fin (q + 1),
        term i =
          (if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
          (if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) := by
      intro i
      by_cases hia : i.val = a.val ∨ i.val + 1 = a.val
      · by_cases hib : i.val = b.val ∨ i.val + 1 = b.val
        ·
          have hia_eq : i.val = a.val := by omega
          have hib_eq : b.val = a.val + 1 := by omega
          simp only [hia, hib, ↓reduceIte]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            have : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext hia_eq
            rw [this]; omega
          have hfval : (faceTuple i t).1 i = t.1 a + t.1 b := by
            unfold faceTuple faceFun
            simp only [Nat.lt_irrefl, ↓reduceDIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext hia_eq
            have h2 : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext (by dsimp; try omega)
            rw [h1, h2]
          unfold term
          rw [pair_smul, pair_delta, mulMono_eq_one hnot, Rat.mul_one]
          rw [cocycleOddOdd_eval_unique (faceTuple i t) i (by rw [hfval]; omega) (fun j hj => by
            unfold faceTuple faceFun
            by_cases h1 : j.val < i.val
            · simp only [h1, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
            · have h2 : j.val ≠ i.val := fun h => hj (Fin.ext h)
              simp only [h1, h2, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => by have := congrArg Fin.val heq; simp at this; omega))]
          rw [hfval, ← Rat.mul_assoc, sign_mul_self, Rat.one_mul]
          have hdiv : (t.1 a + t.1 b) / 2 = t.1 a / 2 + t.1 b / 2 := by omega
          rw [hdiv, Rat.natCast_add]
          have hc1 : (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) = i.val := by split_ifs <;> omega
          have hc2 : (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) = i.val := by split_ifs <;> omega
          rw [hc1, hc2, sign_mul_self, Rat.one_mul, Rat.one_mul]
        ·
          simp only [hia, hib, ↓reduceIte, Rat.zero_add]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            rcases hia with h1 | h2
            · have : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext h1; rw [this]; omega
            · have : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = a := Fin.ext h2; rw [this]; omega
          have hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1 := by
            rcases hia with h1 | h2
            · have ha' : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext h1
              have ho : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [ha']; omega
            · have ha' : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = a := Fin.ext h2
              have ho : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [ha']; omega
          have hbi : i.val < b.val := by omega
          have hbm1 : b.val - 1 < q + 1 := by have := b.isLt; omega
          have hcond : (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
          rw [hcond]
          exact cocycleOddOdd_face_merge_odd t a b ha0 hb0 hrest i ⟨b.val - 1, hbm1⟩ hnot hmerge
            (by unfold faceTuple faceFun
                have h1 : ¬ (b.val - 1 < i.val) := by omega
                have h2 : ¬ (b.val - 1 = i.val) := by omega
                simp only [h1, h2, ↓reduceDIte]
                exact congrArg t.1 (Fin.ext (by simp; omega)))
            (fun j hj hji => by
              have hjne : j.val ≠ b.val - 1 := fun h => hj (Fin.ext h)
              by_cases h1 : j.val < i.val
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩)
      · by_cases hib : i.val = b.val ∨ i.val + 1 = b.val
        ·
          simp only [hia, hib, ↓reduceIte, Rat.add_zero]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            rcases hib with h1 | h2
            · have : (⟨i.val, by omega⟩ : Fin (q + 2)) = b := Fin.ext h1; rw [this]; omega
            · have : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext h2; rw [this]; omega
          have hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1 := by
            rcases hib with h1 | h2
            · have hb' : (⟨i.val, by omega⟩ : Fin (q + 2)) = b := Fin.ext h1
              have ho : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
            · have hb' : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext h2
              have ho : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
          have hai : a.val < i.val := by omega
          have ha_lt : a.val < q + 1 := by have := i.isLt; omega
          have hcond : (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) = a.val := by split_ifs <;> omega
          rw [hcond]
          exact cocycleOddOdd_face_merge_odd t b a hb0 ha0 (fun j h1 h2 => hrest j h2 h1) i ⟨a.val, ha_lt⟩ hnot hmerge
            (by unfold faceTuple faceFun; simp only [hai, ↓reduceDIte])
            (fun j hj hji => by
              have hjne : j.val ≠ a.val := fun h => hj (Fin.ext h)
              by_cases h1 : j.val < i.val
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => hjne (congrArg Fin.val heq)⟩
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩)
        ·
          simp only [hia, hib, ↓reduceIte, Rat.add_zero]
          unfold term
          rw [pair_smul, pair_delta]
          have ho1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => hia (Or.inl (congrArg Fin.val heq)))
              (fun heq => hib (Or.inl (congrArg Fin.val heq)))
          have ho2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => hia (Or.inr (congrArg Fin.val heq)))
              (fun heq => hib (Or.inr (congrArg Fin.val heq)))
          rw [mulMono_eq_zero ho1 ho2, Rat.mul_zero, Rat.zero_mul]
    have hlast_eval :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddOdd q n (faceLastTuple t) =
        (if b.val = q + 1 then sign a.val * da else 0) +
        (if a.val = 0 then sign b.val * db else 0) := by
      rw [hsign_q1, Rat.one_mul]
      by_cases ha0' : a.val = 0
      · by_cases hblast : b.val = q + 1
        · simp only [ha0', hblast, ↓reduceIte]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have hfval : (faceLastTuple t).1 ⟨0, Nat.zero_lt_succ q⟩ = t.1 b + t.1 a := by
            unfold faceLastTuple faceLastFun; simp only [↓reduceDIte]
            have h1 : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm
            have h2 : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm
            rw [h1, h2]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨0, Nat.zero_lt_succ q⟩ (by rw [hfval]; omega) (fun j hj => by
            unfold faceLastTuple faceLastFun
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp only [hj0, ↓reduceDIte]
            exact hrest _ (fun heq => by have : j.val = a.val := congrArg Fin.val heq; omega)
              (fun heq => by have : j.val = b.val := congrArg Fin.val heq; have := j.isLt; omega))]
          rw [hfval, sign_zero, Rat.one_mul, hsign_q1, Rat.one_mul, Rat.one_mul]
          have hdiv : (t.1 b + t.1 a) / 2 = t.1 b / 2 + t.1 a / 2 := by omega
          rw [hdiv, Rat.natCast_add, Rat.add_comm]
        · simp only [ha0', hblast, ↓reduceIte, Rat.zero_add]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have hblt : b.val < q + 1 := by have := b.isLt; omega
          have hfval : (faceLastTuple t).1 ⟨b.val, hblt⟩ = t.1 b := by
            unfold faceLastTuple faceLastFun
            simp only [show b.val ≠ 0 by omega, ↓reduceDIte]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨b.val, hblt⟩ (by rw [hfval]; exact hb0) (fun j hj => by
            unfold faceLastTuple faceLastFun
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceDIte]
              have ha' : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm
              have ho : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => hblast (congrArg Fin.val heq).symm)
              rw [ha']; omega
            · simp only [hj0, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; exact this))))]
          rw [hfval]
      · by_cases hblast : b.val = q + 1
        · simp only [ha0', hblast, ↓reduceIte, Rat.add_zero]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have halt : a.val < q + 1 := by have := b.isLt; omega
          have hfval : (faceLastTuple t).1 ⟨a.val, halt⟩ = t.1 a := by
            unfold faceLastTuple faceLastFun
            simp only [ha0', ↓reduceDIte]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨a.val, halt⟩ (by rw [hfval]; exact ha0) (fun j hj => by
            unfold faceLastTuple faceLastFun
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceDIte]
              have hb' : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm
              have ho : t.1 ⟨0, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => ha0' (congrArg Fin.val heq).symm)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
            · simp only [hj0, ↓reduceDIte]
              exact hrest _ (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; exact this)))
                (fun heq => by have : j.val = b.val := congrArg Fin.val heq; have := j.isLt; omega))]
          rw [hfval]
        · simp only [ha0', hblast, ↓reduceIte, Rat.add_zero]
          have ho1 : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              (fun heq => hblast (congrArg Fin.val heq).symm)
          have ho2 : t.1 ⟨0, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => ha0' (congrArg Fin.val heq).symm)
              (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
          rw [mulMono_eq_zero ho1 ho2, Rat.zero_mul]
    rw [show term = fun i =>
          (if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
          (if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) from funext hterm_eval]
    rw [srfA, hlast_eval]
    have hda_zero :
        srf (fun i : Fin (q + 1) =>
          if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
        (if b.val = q + 1 then sign a.val * da else 0) = 0 := by
      have hbm1 : b.val - 1 < q + 1 := by have := b.isLt; omega
      by_cases hblast : b.val = q + 1
      · simp only [hblast, ↓reduceIte]
        rw [srf1 ⟨q, Nat.lt_succ_self q⟩ _ (fun i hi => by
          have : i.val ≠ q := fun h => hi (Fin.ext h)
          have := i.isLt
          simp only [show ¬ (i.val = q + 1 ∨ i.val + 1 = q + 1) by omega, ↓reduceIte])]
        have hcond : (if a.val < q then a.val else if a.val = q then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        simp only [or_true, ↓reduceIte, hcond, hsign_q, Rat.neg_mul, Rat.one_mul]
        rw [Rat.add_comm, Rat.add_neg_cancel]
      · simp only [hblast, ↓reduceIte, Rat.add_zero]
        have hblt : b.val < q + 1 := by have := b.isLt; omega
        rw [sumRatFin_two ⟨b.val - 1, hbm1⟩ ⟨b.val, hblt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1 h2 => by
            have hn1 : i.val ≠ b.val - 1 := fun h => h1 (Fin.ext h)
            have hn2 : i.val ≠ b.val := fun h => h2 (Fin.ext h)
            simp [show ¬ (i.val = b.val ∨ i.val + 1 = b.val) by omega])]
        have hc1 : (if a.val < b.val - 1 then a.val else if a.val = b.val - 1 then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        have hc2 : (if a.val < b.val then a.val else if a.val = b.val then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        simp only [show b.val - 1 + 1 = b.val by omega, or_true, true_or, ↓reduceIte, hc1, hc2]
        have hsb : b.val = (b.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; arg 1; rw [hsb, sign_succ]
        rw [Rat.neg_mul, Rat.neg_mul, Rat.add_neg_cancel]
    have hdb_zero :
        srf (fun i : Fin (q + 1) =>
          if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) +
        (if a.val = 0 then sign b.val * db else 0) = 0 := by
      have halt : a.val < q + 1 := by have := b.isLt; omega
      by_cases ha0' : a.val = 0
      · simp only [ha0', ↓reduceIte]
        rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun i hi => by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp only [show ¬ (i.val = 0 ∨ i.val + 1 = 0) by omega, ↓reduceIte])]
        have hcond : (if b.val < 0 then b.val else if b.val = 0 then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        simp only [true_or, ↓reduceIte, hcond, sign_zero, Rat.one_mul]
        have hsb : b.val = (b.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; rw [hsb, sign_succ]
        rw [Rat.neg_mul, Rat.add_neg_cancel]
      · simp only [ha0', ↓reduceIte, Rat.add_zero]
        have ham1 : a.val - 1 < q + 1 := by omega
        rw [sumRatFin_two ⟨a.val - 1, ham1⟩ ⟨a.val, halt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1 h2 => by
            have hn1 : i.val ≠ a.val - 1 := fun h => h1 (Fin.ext h)
            have hn2 : i.val ≠ a.val := fun h => h2 (Fin.ext h)
            simp [show ¬ (i.val = a.val ∨ i.val + 1 = a.val) by omega])]
        have hc1 : (if b.val < a.val - 1 then b.val else if b.val = a.val - 1 then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        have hc2 : (if b.val < a.val then b.val else if b.val = a.val then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        simp only [show a.val - 1 + 1 = a.val by omega, or_true, true_or, ↓reduceIte, hc1, hc2]
        have hsa : a.val = (a.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; arg 1; rw [hsa, sign_succ]
        rw [Rat.neg_mul, Rat.neg_mul, Rat.add_neg_cancel]
    have hrearr : ∀ x1 x2 y1 y2 : Rat, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
      rw [Rat.add_assoc, ← Rat.add_assoc x2 y1 y2, Rat.add_comm x2 y1, Rat.add_assoc y1 x2 y2, ← Rat.add_assoc]
    rw [hrearr, hda_zero, hdb_zero, Rat.add_zero]
  · have hsum0 : srf (fun i : Fin (q + 1) =>
        pair (cocycleOddOdd q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t)))) = 0 := by
      apply srfZ
      intro i
      rw [pair_smul, pair_delta]
      by_cases hm : t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddOdd q n (faceTuple i t) = 0 := by
          unfold cocycleOddOdd faceTuple
          rw [oddCount_faceFun i t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    have hlast0 :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddOdd q n (faceLastTuple t) = 0 := by
      by_cases hm : t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddOdd q n (faceLastTuple t) = 0 := by
          unfold cocycleOddOdd faceLastTuple
          rw [oddCount_faceLastFun t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    rw [hsum0, hlast0, Rat.add_zero]
end OMA.P_mo_496623

-- Adapted from the Apache-2.0 merged proof proofs/mo-496623.lean.
open OMA.S_mo_496623 OMA.P_mo_496623 in
private theorem oma_mkPairFunctional {q n : Nat} (φ : Tuple q n → Rat)
    (hb : ∀ t : Tuple (q + 1) n, pair φ (bBasis t) = 0)
    (hcyc : ∀ t : Tuple q n, sign q * φ (cycTuple t) = φ t)
    (hne : pair φ (repCycle q n) ≠ 0) :
    ∃ L : Chain q n →ₗ[Rat] Rat, L (repCycle q n) = 1 ∧
      ∀ c : Chain q n, IsCyclicBoundary q n c → L c = 0 := by
  refine ⟨{ toFun := fun c => (pair φ (repCycle q n))⁻¹ * pair φ c
            map_add' := fun x y => by
              change (pair φ (repCycle q n))⁻¹ * pair φ (chainAdd x y) =
                (pair φ (repCycle q n))⁻¹ * pair φ x + (pair φ (repCycle q n))⁻¹ * pair φ y
              rw [pair_add, Rat.mul_add]
            map_smul' := fun α x => by
              change (pair φ (repCycle q n))⁻¹ * pair φ (chainSmul α x) =
                α * ((pair φ (repCycle q n))⁻¹ * pair φ x)
              rw [pair_smul, ← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc] }, ?_, ?_⟩
  · change (pair φ (repCycle q n))⁻¹ * pair φ (repCycle q n) = 1
    exact Rat.inv_mul_cancel _ hne
  · intro c hc
    change (pair φ (repCycle q n))⁻¹ * pair φ c = 0
    rw [pair_cyclicBoundary_zero φ hb hcyc hc, Rat.mul_zero]

open OMA.S_mo_496623 OMA.P_mo_496623 in
private theorem oma_exists_detecting_functional (q n : Nat) (hnz : IsNonzero q n) :
    ∃ L : Chain q n →ₗ[Rat] Rat, L (repCycle q n) = 1 ∧
      ∀ c : Chain q n, IsCyclicBoundary q n c → L c = 0 := by
  by_cases h0 : n = 0
  · subst h0
    have hqeven : q % 2 = 0 := by
      rcases hnz with ⟨_, hq⟩ | ⟨h', _, _⟩ | ⟨h', _⟩ <;> omega
    have hrep : repCycle q 0 = delta (zeroTuple q) := by unfold repCycle; simp [hqeven]
    have hbd0 : ∀ x : Chain q 0, IsCyclicBoundary q 0 x → x = chainZero := by
      intro x ⟨v, w, hvw⟩
      rw [hvw, chain_zero_eq_smul v, chain_zero_eq_smul w]
      unfold b cycOp
      rw [leS, leS]
      change chainAdd (chainSmul (v (zeroTuple (q + 1))) (b (delta (zeroTuple (q + 1)))))
          (chainSub (chainSmul (w (zeroTuple q)) (delta (zeroTuple q)))
            (chainSmul (w (zeroTuple q)) (cycOp (delta (zeroTuple q))))) = chainZero
      rw [b_zero_delta q, cycOp_zero_delta q, sign_even hqeven, one_chainSmul]
      simp only [hqeven, ↓reduceIte, zero_chainSmul, chainSmul_zero, chainZero_add, chainSub_self]
    refine ⟨{ toFun := fun c => c (zeroTuple q)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }, ?_, ?_⟩
    · change repCycle q 0 (zeroTuple q) = 1
      rw [hrep]; simp [delta]
    · intro c hc
      change c (zeroTuple q) = 0
      rw [hbd0 c hc]; rfl
  · by_cases hq0 : q = 0
    · subst hq0
      have hrep : repCycle 0 n = delta (repTuple n (by omega)) := by
        unfold repCycle; simp only [h0, ↓reduceDIte]; rfl
      have hne : pair (cocycleQ0 n) (repCycle 0 n) ≠ 0 := by
        rw [hrep, pair_delta]; unfold cocycleQ0; intro h; cases h
      exact oma_mkPairFunctional (cocycleQ0 n) (cocycleQ0_b n) (cocycleQ0_cyc n) hne
    · have hodd : n % 2 = 1 ∧ q < n := by
        rcases hnz with ⟨h, _⟩ | ⟨_, _, h⟩ | h
        · exact absurd h h0
        · exact absurd h hq0
        · exact h
      have hrep : repCycle q n = delta (repTuple (n - q) (by omega)) := by
        unfold repCycle; simp only [h0, hq0, hodd, and_self, ↓reduceDIte]; rfl
      by_cases hqe : q % 2 = 0
      · have hne : pair (cocycleOddEven q n) (repCycle q n) ≠ 0 := by
          rw [hrep, pair_delta]
          have hall : oddCount (repTuple (n - q) (by omega : n - q + q = n)).1 = q + 1 := by
            rw [oddCount_eq_len_iff]
            intro i
            unfold repTuple repFun
            by_cases hi : i.val = 0
            · simp [hi]; omega
            · simp [hi]
          unfold cocycleOddEven
          simp only [hall, ↓reduceIte]
          intro h; cases h
        exact oma_mkPairFunctional (cocycleOddEven q n) (cocycleOddEven_b hqe) (cocycleOddEven_cyc hqe) hne
      · have hqo : q % 2 = 1 := by omega
        have hne : pair (cocycleOddOdd q n) (repCycle q n) ≠ 0 := by
          rw [hrep, pair_delta]
          have hev := cocycleOddOdd_eval_unique (repTuple (n - q) (by omega : n - q + q = n))
            ⟨0, Nat.zero_lt_succ q⟩
            (by unfold repTuple repFun; simp; omega)
            (fun j hj => by
              unfold repTuple repFun
              have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
              simp [hj0])
          rw [hev, sign_zero, Rat.one_mul]
          unfold repTuple repFun
          simp only [↓reduceIte]
          have hpos : (n - q) / 2 ≠ 0 := by omega
          intro h
          exact hpos (Rat.natCast_inj.mp h)
        exact oma_mkPairFunctional (cocycleOddOdd q n) (cocycleOddOdd_b hqo) (cocycleOddOdd_cyc hqo) hne

theorem OMA.solution : OMA.R_mo_496623_R1.H3 := by
  unfold OMA.R_mo_496623_R1.H3
  intro q n _ hnz
  exact oma_exists_detecting_functional q n hnz
