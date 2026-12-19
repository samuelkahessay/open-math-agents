import OMAReductions.R_mo_491521_R3
import Mathlib


-- Hailin Wang's Hamming-ball inequality with at most k changes.
-- Credit: @mariebks (original full proof, PR #260296, Apache-2.0).
-- Adapted by @lee-young-jik. New Pascal induction for the boundary prefix
-- replaces the binomial ratio argument. Original priority belongs to @mariebks.
-- The gap has nonnegative alternating differences of order l on n+l >= 2d+1.
-- At equality a symmetric distance band gives a shorter-radius comparison.
-- The remaining binomial inequality follows from discrete concavity.

namespace Wang

/-- Sum over subsets of an n-element set, using their size as argument. -/
def av : ℕ → (ℤ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => av n f + av n (fun i => f (i+1))

theorem congrAv (n : ℕ) {f g : ℤ → ℤ} (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → f i = g i) :
    av n f = av n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by omega) (by omega)
  | succ n ih =>
    rw [av, av]
    exact congrArg₂ (· + ·) (ih (fun i hi hj => h i hi (by omega)))
      (ih (fun i hi hj => h (i+1) (by omega) (by omega)))

theorem avNonneg (n : ℕ) {f : ℤ → ℤ} (h : ∀ i : ℤ, 0 ≤ i → i ≤ n → 0 ≤ f i) :
    0 ≤ av n f := by
  induction n generalizing f with
  | zero => exact h 0 (by omega) (by omega)
  | succ n ih =>
    rw [av]
    exact add_nonneg (ih (fun i hi hj => h i hi (by omega)))
      (ih (fun i hi hj => h (i+1) (by omega) (by omega)))

theorem avAdd (n : ℕ) (f g : ℤ → ℤ) :
    av n (fun i => f i + g i) = av n f + av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [av, ih]
    omega

theorem avSub (n : ℕ) (f g : ℤ → ℤ) :
    av n (fun i => f i - g i) = av n f - av n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [av, ih]
    omega

@[simp] theorem avZero (n : ℕ) : av n (fun _ => 0) = 0 := by
  induction n <;> simp_all [av]

theorem avFlip (n : ℕ) (f : ℤ → ℤ) : av n (fun i => f (n-i)) = av n f := by
  induction n generalizing f with
  | zero => simp [av]
  | succ n ih =>
    rw [av, av, add_comm (av n f)]
    congr 1
    · refine Eq.trans ?_ (ih (fun i => f (i+1)))
      apply congrAv
      intro i _ _
      exact congrArg f (by omega)
    · refine Eq.trans ?_ (ih f)
      apply congrAv
      intro i _ _
      exact congrArg f (by omega)

theorem avComm (n m : ℕ) (f : ℤ → ℤ → ℤ) :
    av n (fun i => av m (f i)) = av m (fun j => av n (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [av, avAdd]
    rw [ih f, ih (fun i => f (i+1))]

theorem avJoin (n m : ℕ) (f : ℤ → ℤ) :
    av (n+m) f = av n (fun i => av m (fun j => f (i+j))) := by
  induction m generalizing f with
  | zero => simp [av]
  | succ m ih =>
    change av ((n+m)+1) f = _
    rw [av, ih, ih]
    simp only [av, avAdd, add_assoc]

def wt (n : ℕ) (k : ℤ) := av n (fun i => if i = k then 1 else 0)

def Nice (f : ℤ → ℤ) : Prop :=
  (∀ i, f (-i) = -f i) ∧ (∀ i, 0 < i → f (i+1) + f (i-1) ≤ 2 * f i)

theorem Nice.zero {f : ℤ → ℤ} (h : Nice f) : f 0 = 0 := by
  have a := h.1 0
  simp only [neg_zero] at a
  omega

theorem Nice.smooth {f : ℤ → ℤ} (h : Nice f) :
    Nice (fun i => f (i+1) + f (i-1)) := by
  constructor
  · intro i
    dsimp only
    rw [show -i+1 = -(i-1) by omega, show -i-1 = -(i+1) by omega, h.1, h.1]
    omega
  · intro i hi
    dsimp only
    have a := h.2 (i+1) (by omega)
    have b : f (i-1+1) + f (i-1-1) ≤ 2 * f (i-1) := by
      by_cases e : i = 1
      · subst i
        norm_num [h.zero, h.1]
      · exact h.2 _ (by omega)
    rw [show i+1-1=i by omega, show i-1+1=i by omega] at *
    omega

def pref (l : ℕ) (q : ℤ) (f : ℤ → ℤ) :=
  av l (fun t => (if t ≤ q then f t else 0) - (if t < q then f (↑l-t) else 0))

theorem prefFlip (l : ℕ) (q : ℤ) (f : ℤ → ℤ) : pref l (↑l-q) f = pref l q f := by
  have aux (r : ℤ) : pref l r f = av l (fun t =>
      (if t ≤ r then f t else 0) - (if ↑l-t < r then f t else 0)) := by
    unfold pref
    rw [avSub, avSub, ← avFlip l (fun t => if t < r then f (↑l-t) else 0)]
    simp only [sub_sub_cancel]
  rw [aux, aux]
  apply congrAv
  intro i _ _
  split_ifs <;> omega

/-- Slopes decrease on the nonnegative half-line. -/
theorem Nice.slopes {f : ℤ → ℤ} (h : Nice f) {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) :
    f (j+1) - f j ≤ f (i+1) - f i := by
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h.2 (i + ↑n + 1) (by omega)
    rw [add_sub_cancel_right] at e
    rw [Nat.cast_succ, ← add_assoc]
    omega

/-- Pascal expansion leaves only differences of slopes. -/
theorem prefGood (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (h : Nice f) : 0 ≤ pref l q f := by
  induction l generalizing q with
  | zero =>
    simp only [pref, av, Nat.cast_zero, h.zero, ite_self, sub_self, le_refl]
  | succ l ih =>
    suffices low : ∀ p : ℤ, 2*p ≤ ↑l+1 → 0 ≤ pref (l+1) p f by
      by_cases e : 2*q ≤ ↑l+1
      · exact low q e
      rw [← prefFlip]
      exact low _ (by omega)
    intro p hp
    apply le_trans (add_nonneg (ih p) (ih (p-1)))
    apply sub_nonneg.mp
    unfold pref
    rw [av, ← avAdd, ← avAdd, ← avSub]
    apply avNonneg
    intro i hi _
    rw [Nat.cast_succ, show (l:ℤ)+1-(i+1) = ↑l-i by omega,
        show (l:ℤ)+1-i = ↑l-i+1 by omega]
    by_cases e : i < p
    · have w := h.slopes hi (show i ≤ ↑l-i by omega)
      split_ifs <;> omega
    · split_ifs <;> omega

end Wang

namespace Wang

def sg (x : ℤ) : ℤ := if x < 0 then -1 else if x=0 then 0 else 1

theorem niceSg : Nice sg := by
  constructor
  · intro i; unfold sg; split_ifs <;> omega
  · intro i hi; unfold sg; split_ifs <;> omega

def middle (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (x y : ℤ) :=
  pref l (q-x-y) (fun u => f (x-y+u))

theorem middleStep (l : ℕ) (q : ℤ) (f : ℤ → ℤ) (x y : ℤ) :
    middle l q f (x+1) y + middle l q f x (y+1) =
    middle l (q-1) (fun i => f (i+1) + f (i-1)) x y := by
  unfold middle pref
  rw [← avAdd]
  apply congrAv
  intro i _ _
  dsimp only
  rw [show q-(x+1)-y=q-1-x-y by omega, show q-x-(y+1)=q-1-x-y by omega,
    show x+1-y+i=x-y+i+1 by omega, show x-(y+1)+i=x-y+i-1 by omega,
    show x+1-y+(↑l-i)=x-y+(↑l-i)+1 by omega,
    show x-(y+1)+(↑l-i)=x-y+(↑l-i)-1 by omega]
  split_ifs <;> omega

theorem bothGood (a l : ℕ) (q : ℤ) (f : ℤ → ℤ) (h : Nice f) :
    0 ≤ av a (fun x => av a (middle l q f x)) := by
  induction a generalizing q f with
  | zero => simpa [av, middle] using prefGood l q f h
  | succ a ih =>
    have e : av (a+1) (fun x => av (a+1) (middle l q f x)) =
        av a (fun x => av a (middle l q f x)) +
        av a (fun x => av a (middle l (q-2) f x)) +
        av a (fun x => av a (middle l (q-1) (fun i => f (i+1) + f (i-1)) x)) := by
      rw [av, ← avAdd, ← avAdd, ← avAdd]
      apply congrAv
      intro x _ _
      rw [av, av, ← avAdd, ← avAdd, ← avAdd, ← avAdd, ← avAdd]
      apply congrAv
      intro y _ _
      have both : middle l q f (x+1) (y+1) = middle l (q-2) f x y := by
        unfold middle
        rw [show q-(x+1)-(y+1)=q-2-x-y by omega, show x+1-(y+1)=x-y by omega]
      rw [both, ← middleStep]
      omega
    rw [e]
    exact add_nonneg (add_nonneg (ih q f h) (ih _ f h)) (ih _ _ h.smooth)

/-- The length-differenced constant count with d available ones and b other sites. -/
def formula (d b l : ℕ) (k : ℤ) :=
  av d (fun x => av b (fun y =>
    if x+y+↑l ≤ k then 1 + sg (x-y-↑l) else 0))

theorem formulaNonneg (d b l : ℕ) (k : ℤ) :
    0 ≤ formula d b l k := by
  apply avNonneg
  intro x _ _
  apply avNonneg
  intro y _ _
  unfold sg
  split_ifs <;> omega

theorem formulaDiff (d b l : ℕ) (k : ℤ) :
    formula d (b+1) l k - formula d b l k = formula d b (l+1) k := by
  unfold formula
  rw [← avSub]
  apply congrAv
  intro x _ _
  rw [av, add_sub_cancel_left]
  apply congrAv
  intro y _ _
  rw [show x+(y+1)+↑l=x+y+↑(l+1) by omega, show x-(y+1)-↑l=x-y-↑(l+1) by omega]

theorem boundary (a l : ℕ) (k : ℤ) :
    formula (a+l) a l k + wt (a+(a+l)) (k-↑l+1) ≥ formula a (a+l) 0 (k-↑l+1) := by
  let p := k-↑l+1
  let A (x y t : ℤ) := if y+t+x+↑l ≤ k then 1+sg (y+t-x-↑l) else 0
  let B (x y t : ℤ) := if y+(x+t)+(↑(0:ℕ):ℤ) ≤ p then
    1+sg (y-(x+t)-(↑(0:ℕ):ℤ)) else 0
  let W (x y t : ℤ) : ℤ := if x+(y+t) = p then 1 else 0
  have hx : formula (a+l) a l k = av a (fun x => av a (fun y => av l (A x y))) := by
    unfold formula
    rw [avComm (a+l) a]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have hw : wt (a+(a+l)) p = av a (fun x => av a (fun y => av l (W x y))) := by
    unfold wt
    rw [avJoin]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have hb : formula a (a+l) 0 p = av a (fun x => av a (fun y => av l (B x y))) := by
    unfold formula
    rw [avComm a a (fun x y => av l (B x y))]
    apply congrAv
    intro x _ _
    rw [avJoin]
  have he : formula (a+l) a l k + wt (a+(a+l)) p - formula a (a+l) 0 p =
      av a (fun x => av a (middle l p sg x)) := by
    rw [hx, hw, hb, ← avAdd, ← avSub]
    apply congrAv
    intro x _ _
    rw [← avAdd, ← avSub]
    apply congrAv
    intro y _ _
    unfold middle pref
    rw [← avAdd, ← avSub]
    apply congrAv
    intro t _ _
    dsimp only [A, B, W]
    rw [show y+t-x-↑l= -(x-y+(↑l-t)) by omega, niceSg.1,
        show y-(x+t)-(↑(0:ℕ):ℤ)= -(x-y+t) by omega, niceSg.1]
    dsimp only [p]
    split_ifs <;> omega
  exact sub_nonneg.mp (he.symm ▸ bothGood a l p sg niceSg : 0 ≤
    formula (a+l) a l k + wt (a+(a+l)) p - formula a (a+l) 0 p)

end Wang

namespace Wang
abbrev State := Bool → ℤ → ℤ → ℤ

def push (c : Bool) (E : State) : State := fun i k d =>
  E i k (d - if i = c then 0 else 1) + E (!i) (k-1) (d - if i = c then 0 else 1)

def V (E : State) (k d : ℤ) : ℤ := E false k d + E true k d

def total (m : ℕ) (k : ℤ) : ℤ := av m (fun i => if i ≤ k then 1 else 0)

theorem totalSucc (m : ℕ) (k : ℤ) : total (m+1) k = total m k + total m (k-1) := by
  unfold total
  rw [av]
  congr 1
  apply congrAv
  intro i _ _
  simp only [show i+1≤k ↔ i≤k-1 by omega]

theorem totalDiff (m : ℕ) (k : ℤ) : total m k - total m (k-1) = wt m k := by
  unfold total wt
  rw [← avSub]
  apply congrAv
  intro i _ _
  split_ifs <;> omega

def start (c : Bool) : State := fun i k d =>
  if 0 ≤ k ∧ (if i=c then 0 else 1) ≤ d then 1 else 0

/-- m counts edges in the word, so there are m+1 letters. -/
inductive Valid : ℕ → State → Prop where
  | single (c : Bool) : Valid 0 (start c)
  | extend {m : ℕ} {E : State} (c : Bool) : Valid m E → Valid (m+1) (push c E)

theorem Valid.flip {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ) :
    E b k d + E (!b) k (m-d) = total m k := by
  induction h generalizing b k d with
  | single c =>
    cases b <;> cases c <;> simp [start, total, av] <;> split_ifs <;> omega
  | @extend m E c h ih =>
    rw [totalSucc]
    have a := ih b k (d - if b = c then 0 else 1)
    have e := ih (!b) (k-1) (d - if b = c then 0 else 1)
    cases b <;> cases c <;> simp only [push, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, sub_zero, Nat.cast_succ,
      show (m:ℤ)+1-d=m-(d-1) by omega, show (m:ℤ)-(d-1)-1=m-d by omega] at a e ⊢ <;> omega

theorem Valid.neg {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ)
    (hd : d < 0) : E b k d = 0 := by
  induction h generalizing b k d with
  | single c => unfold start; split_ifs <;> omega
  | extend c h ih =>
    unfold push
    rw [ih _ _ _ (by split <;> omega), ih _ _ _ (by split <;> omega), add_zero]

theorem Valid.mono {m : ℕ} {E : State} (h : Valid m E) (b : Bool) (k d : ℤ) :
    E b (k-1) d ≤ E b k d := by
  induction h generalizing b k d with
  | single c => unfold start; split_ifs <;> omega
  | extend c h ih =>
    unfold push
    exact add_le_add (ih _ _ _) (ih _ _ _)

def H (l : ℕ) (b : Bool) (E : State) (k d : ℤ) : ℤ :=
  E b (k-l) (d-l) + E (!b) (k-l) d + E (!b) (k-l+1) (d-l) - E (!b) (k-l+1) d

theorem Hzero (b : Bool) (E : State) (k d : ℤ) : H 0 b E k d = V E k d := by
  cases b <;> simp [H, V, add_comm]

theorem Hdiff (l : ℕ) (b : Bool) (E : State) (k d : ℤ) :
    H l (!b) (push b E) k d - H l (!b) E k d = H (l+1) b E k d := by
  simp only [H, push, Bool.not_not, Bool.not_eq_self, if_false, if_true, sub_zero,
    Nat.cast_succ, add_sub_cancel_right]
  rw [show k-(↑l+1)=k-↑l-1 by omega, show d-(↑l+1)=d-↑l-1 by omega,
    show k-↑l-1+1=k-↑l by omega]
  omega

theorem Hrepeat (l : ℕ) (b : Bool) (E : State) (k d : ℤ) :
    H (l+1) b (push b E) k d = H (l+1) b E k (d-1) + H l (!b) E (k-2) (d-1) := by
  simp only [H, push, Bool.not_not, Bool.not_eq_self, if_false, if_true, sub_zero,
    Nat.cast_succ, add_sub_cancel_right]
  rw [show k-2-↑l=k-(↑l+1)-1 by omega, show d-1-↑l=d-(↑l+1) by omega,
      show d-1-(↑l+1)=d-(↑l+1)-1 by omega, show k-(↑l+1)-1+1=k-(↑l+1) by omega]
  omega

theorem Hbound {m : ℕ} {E : State} (h : Valid m E) (l : ℕ) (b : Bool) (k d : ℤ)
    (hm : (m:ℤ) = 2*d-l) :
    H l b E k d = V E (k-↑l+1) (d-l) - wt m (k-↑l+1) := by
  rw [← totalDiff, show k-↑l+1-1=k-↑l by omega]
  have e := h.flip b (k-↑l+1) (d-l)
  have f := h.flip b (k-↑l) (d-l)
  rw [show (m:ℤ)-(d-l)=d by omega] at e f
  unfold V H
  cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega

theorem Hlarge {m : ℕ} {E : State} (h : Valid m E) (l : ℕ) (b : Bool) (k d : ℤ)
    (hd : d < l) : H l b E k d ≤ 0 := by
  unfold H
  rw [h.neg b _ _ (by omega), h.neg (!b) (k-↑l+1) (d-↑l) (by omega)]
  have a := h.mono (!b) (k-↑l+1) d
  rw [add_sub_cancel_right] at a
  omega

end Wang

namespace Wang

def flat : ℕ → State
  | 0 => start false
  | m+1 => push false (flat m)

theorem validFlat (m : ℕ) : Valid m (flat m) := by
  induction m with
  | zero => exact .single false
  | succ m ih => exact .extend false ih

theorem Vflip {m : ℕ} {E : State} (h : Valid m E) (k d : ℤ) :
    V E k d + V E k (m-d) = 2 * total m k := by
  have a := h.flip false k d
  have b := h.flip true k d
  simp only [Bool.not_false, Bool.not_true] at *
  unfold V
  omega

theorem flatLow (m : ℕ) (k : ℤ) :
    V (flat m) k 0 = if 0 ≤ k then 1 else 0 := by
  have h (n : ℕ) (p : ℤ) : flat n true p 0 = 0 := by
    cases n with
    | zero => simp [flat, start]
    | succ n =>
      simp only [flat, push, Bool.true_eq_false, if_false]
      rw [(validFlat n).neg _ _ _ (by omega), (validFlat n).neg _ _ _ (by omega), add_zero]
  induction m with
  | zero => simp [V, flat, start]
  | succ m ih =>
    unfold V at *
    rw [h] at ih
    rw [h, flat]
    simp only [push, if_true, sub_zero, Bool.not_false, h, add_zero] at *
    exact ih

theorem baseLow (b : ℕ) (k : ℤ) :
    formula 0 b 0 k = if 0 ≤ k then 1 else 0 := by
  induction b with
  | zero => simp [formula, av, sg]
  | succ b ih =>
    unfold formula at *
    simp only [av] at *
    rw [ih]
    have h : av b (fun y => if (0:ℤ)+(y+1)+↑(0:ℕ) ≤ k then
        1 + sg (0-(y+1)-↑(0:ℕ)) else 0) = 0 := by
      refine Eq.trans ?_ (avZero b)
      apply congrAv
      intro i hi _
      unfold sg
      split_ifs <;> omega
    rw [h, add_zero]

theorem baseHigh (d : ℕ) (k : ℤ) :
    formula d 0 0 k + formula 0 d 0 k = 2 * total d k := by
  unfold formula total
  simp only [av]
  rw [two_mul, ← avAdd, ← avAdd]
  apply congrAv
  intro i _ _
  unfold sg
  split_ifs <;> omega

theorem formulaMatch (d b l : ℕ) (k : ℤ) :
    formula (d+1) b (l+1) k =
      formula d b (l+1) k + formula d b l (k-2) := by
  unfold formula
  rw [av]
  congr 1
  apply congrAv
  intro x _ _
  apply congrAv
  intro y _ _
  rw [show x+1-y-↑(l+1)=x-y-↑l by omega]
  simp only [show x+1+y+↑(l+1) ≤ k ↔ x+y+↑l ≤ k-2 by omega]

theorem flatRec (m : ℕ) (k d : ℤ) :
    V (flat (m+2)) k (d+1) - V (flat (m+1)) k (d+1) =
      V (flat (m+1)) k d - V (flat m) k d + V (flat m) (k-2) d := by
  have s := Hrepeat 0 false (flat m) k (d+1)
  rw [← Hdiff, ← Hdiff, Hzero, Hzero, Hzero, Hzero, Hzero, add_sub_cancel_right] at s
  exact s

theorem flatFormula (d b : ℕ) (k : ℤ) :
    V (flat (d+b)) k d = formula d b 0 k := by
  induction d generalizing b k with
  | zero => simp [flatLow, baseLow]
  | succ d ih =>
    induction b with
    | zero =>
      rw [Nat.add_zero]
      have h := Vflip (validFlat (d+1)) k (↑(d+1))
      rw [sub_self, flatLow] at h
      have e := baseHigh (d+1) k
      rw [baseLow] at e
      omega
    | succ b hb =>
      have r := flatRec (d+b) k d
      rw [show d+b+1=d+(b+1) by omega, ih (b+1) k, ih b k, ih b (k-2)] at r
      rw [show d+1+b=d+(b+1) by omega, Nat.cast_succ] at hb
      rw [show d+1+(b+1)=d+b+2 by omega, Nat.cast_succ]
      have r1 := formulaDiff (d+1) b 0 k
      have r2 := formulaDiff d b 0 k
      have r3 := formulaMatch d b 0 k
      omega

end Wang

namespace Wang

theorem Valid.peel {m : ℕ} {E : State} (h : Valid (m+1) E) :
    ∃ c F, E = push c F ∧ Valid m F := by
  cases h with
  | extend c h => exact ⟨c, _, rfl, h⟩

/-- The induction is simultaneous over every difference order and both initial bits. -/
theorem tower (s d r l : ℕ) (b : Bool) (E : State) (k : ℤ)
    (hs : d + r + d = s) (h : Valid (d+r) E) (hr : d ≤ r+l) :
    H l b E k d ≤ formula d r l k := by
  induction s using Nat.strong_induction_on generalizing d r l b E k with
  | h s ih =>
    by_cases hd : d < l
    · exact (Hlarge h l b k d (by omega)).trans (formulaNonneg d r l k)
    by_cases eq : d = r+l
    · subst d
      have he := Hbound h l b k (↑(r+l)) (by omega)
      rw [he]
      have e : r+l+r = r+(r+l) := by omega
      rw [e] at h ⊢
      have major : V E (k-↑l+1) r ≤ formula r (r+l) 0 (k-↑l+1) := by
        by_cases hl : l = 0
        · subst l
          rw [← flatFormula]
          have a := Vflip h (k-↑(0:ℕ)+1) r
          have c := Vflip (validFlat (r+(r+0))) (k-↑(0:ℕ)+1) r
          rw [show (↑(r+(r+0)) : ℤ) - ↑r = ↑r by omega] at a c
          omega
        · rw [← Hzero false]
          exact ih (r+(r+l)+r) (by omega) r (r+l) 0 false E _ rfl h (by omega)
      have m := boundary r l k
      rw [show (↑(r+l) : ℤ) - ↑l = ↑r by omega]
      omega
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨c, F, rfl, hf⟩ := Valid.peel (m:=d+r) h
      cases l with
      | zero =>
        rw [Hzero, ← Hzero (!c)]
        have x := ih (d+r+d) (by omega) d r 0 (!c) F k rfl hf (by omega)
        have y := ih (d+r+d) (by omega) d r 1 c F k rfl hf (by omega)
        have diff := Hdiff 0 c F k d
        have diff' := formulaDiff d r 0 k
        simp only [Nat.zero_add] at diff diff'
        omega
      | succ l =>
        by_cases bc : c=b
        · subst c
          cases d with
          | zero => omega
          | succ d =>
            rw [Hrepeat, formulaMatch, Nat.cast_succ, add_sub_cancel_right]
            rw [show d+1+r=d+(r+1) by omega] at hf
            apply add_le_add
            · exact ih (d+(r+1)+d) (by omega) d (r+1) (l+1) b F k rfl hf (by omega)
            · exact ih (d+(r+1)+d) (by omega) d (r+1) l (!b) F (k-2) rfl hf (by omega)
        · have x := ih (d+r+d) (by omega) d r (l+1) b F k rfl hf (by omega)
          have y := ih (d+r+d) (by omega) d r (l+1+1) c F k rfl hf (by omega)
          have diff := Hdiff (l+1) c F k d
          have diff' := formulaDiff d r (l+1) k
          rw [show (!c) = b by cases b <;> cases c <;> simp_all] at diff
          omega

theorem mainBound (m : ℕ) (E : State) (k : ℤ) (d : ℕ)
    (h : Valid m E) (hd : 2*d ≤ m) : V E k d ≤ V (flat m) k d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ m by omega)
  rw [flatFormula, ← Hzero false]
  exact tower (d+r+d) d r 0 false E k rfl h (by omega)

end Wang

namespace Wang

open OMA.S_mo_491521

abbrev Word (n : ℕ) := Fin n → Fin 2
def bit (b : Bool) : Fin 2 := if b then 0 else 1
def addBit {m : ℕ} (b : Bool) (x : Word m) : Word (m+1) := Fin.cons (bit b) x

@[simp] theorem firstBit {m : ℕ} (b : Bool) (x : Word m) :
    addBit b x 0 = bit b := rfl

@[simp] theorem nextBit {m : ℕ} (b : Bool) (x : Word m) (i : Fin m) :
    addBit b x i.succ = x i := by simp [addBit]

theorem existsBit {m : ℕ} (x : Word (m+1)) : ∃ b y, x = addBit b y := by
  have hb : ∃ b, bit b = x 0 := by
    by_cases e : x 0 = 0
    · exact ⟨true, e.symm⟩
    · exact ⟨false, show (1 : Fin 2) = x 0 by omega⟩
  obtain ⟨b,h⟩ := hb
  exact ⟨b, Fin.tail x, by rw [addBit, h, Fin.cons_self_tail]⟩

theorem sumWords (m : ℕ) (b : Bool) (f : Word (m+1) → ℤ) :
    (∑ x, f x) = (∑ y : Word m, f (addBit b y)) + ∑ y : Word m, f (addBit (!b) y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)) f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  cases b <;> first | rfl | exact add_comm _ _

theorem jumpHead {m : ℕ} (x : Word (m+1)) (b : Bool) :
    jumps (addBit b x) = (if bit b = x 0 then 0 else 1) + jumps x := by
  unfold jumps
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  congr 1
  · have h : (∃ j : Fin (m+2), j.val = (0 : Fin (m+2)).val + 1 ∧
        addBit b x 0 ≠ addBit b x j) ↔ bit b ≠ x 0 := by
      constructor
      · rintro ⟨j,hj,hne⟩
        have e : j = (0 : Fin (m+1)).succ := Fin.ext hj
        simpa only [e, firstBit, nextBit] using hne
      · exact fun h => ⟨(0 : Fin (m+1)).succ,rfl,by simpa only [firstBit, nextBit] using h⟩
    simp only [h]
    split_ifs <;> simp_all
  · apply Finset.sum_congr rfl
    intro i _
    have h : (∃ j : Fin (m+2), j.val = i.succ.val+1 ∧
        addBit b x i.succ ≠ addBit b x j) ↔
        ∃ j : Fin (m+1), j.val = i.val+1 ∧ x i ≠ x j := by
      constructor
      · rintro ⟨j,hj,hne⟩
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by intro e; subst j; simp at hj)
        exact ⟨j, by simp only [Fin.val_succ] at hj; omega, by simpa only [nextBit] using hne⟩
      · rintro ⟨j,hj,hne⟩
        exact ⟨j.succ, by simp only [Fin.val_succ]; omega, by simpa only [nextBit] using hne⟩
    simp only [h]

theorem distHead {m : ℕ} (x y : Word m) (b c : Bool) :
    hammingDist (addBit b x) (addBit c y) =
      (if b = c then 0 else 1) + hammingDist x y := by
  unfold hammingDist
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  cases b <;> cases c <;> simp [bit]

def count {m : ℕ} (y : Word (m+1)) : State := fun b k d =>
  ∑ x : Word m, if (jumps (addBit b x) : ℤ) ≤ k ∧
    (hammingDist (addBit b x) y : ℤ) ≤ d then 1 else 0

theorem countOne (c : Bool) (y : Word 0) : count (addBit c y) = start c := by
  funext b k d
  have z (x : Word 0) : jumps (addBit b x) = 0 := by
    simp [jumps]
  have e (x : Word 0) : hammingDist x y = 0 := by simp [hammingDist]
  simp [count, start, distHead, z, e, apply_ite (Nat.cast : ℕ → ℤ)]

theorem countPush {m : ℕ} (c : Bool) (y : Word (m+1)) :
    count (addBit c y) = push c (count y) := by
  funext b k d
  unfold push count
  rw [sumWords m b]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;>
    rw [jumpHead, firstBit, distHead] <;>
    cases b <;> cases c <;> simp [bit] <;> split_ifs <;> omega

theorem countValid {m : ℕ} (y : Word (m+1)) : Valid m (count y) := by
  induction m with
  | zero =>
    obtain ⟨c,y,rfl⟩ := existsBit y
    rw [countOne]
    exact .single c
  | succ m ih =>
    obtain ⟨c,y,rfl⟩ := existsBit y
    rw [countPush]
    exact .extend c (ih _)

theorem countConst (m : ℕ) : count (fun _ : Fin (m+1) => 1) = flat m := by
  have c (n : ℕ) : (fun _ : Fin (n+1) => (1 : Fin 2)) =
      addBit false (fun _ : Fin n => 1) := by
    funext i
    cases i using Fin.cases <;> simp [bit]
  induction m with
  | zero => rw [c, countOne, flat]
  | succ m ih => rw [c, countPush, ih, flat]

theorem volCount {m : ℕ} (y : Word (m+1)) (k d : ℕ) :
    (volume (m+1) k d y : ℤ) = V (count y) k d := by
  unfold volume V count
  rw [Finset.card_filter, Nat.cast_sum, sumWords m false]
  simp [apply_ite (Nat.cast : ℕ → ℤ)]

theorem solve : ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d < n →
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  intro n k d y _ hd
  cases n with
  | zero => omega
  | succ m =>
    have h := mainBound m _ k d (countValid y) (by omega)
    rw [← countConst, ← volCount, ← volCount] at h
    exact_mod_cast h

end Wang



namespace WangR3Bridge

open Finset Wang OMA.S_mo_491521

lemma av_eq_sum (n : ℕ) (f : ℤ → ℤ) :
    av n f = ∑ i ∈ range (n + 1), ((n.choose i : ℕ) : ℤ) * f i := by
  induction n generalizing f with
  | zero => simp [av]
  | succ n ih =>
    rw [av, ih f, ih (fun i => f (i + 1))]
    rw [Finset.sum_range_succ' (fun i => (((n + 1).choose i : ℕ) : ℤ) * f i) (n + 1)]
    rw [Finset.sum_range_succ' (fun i => ((n.choose i : ℕ) : ℤ) * f i) n]
    rw [Finset.sum_range_succ (fun i => ((n.choose i : ℕ) : ℤ) * f (i + 1)) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero,
      Nat.cast_add]
    rw [Finset.sum_range_succ (fun i => (((n + 1).choose (i + 1) : ℕ) : ℤ) * f ((i : ℤ) + 1)) n]
    simp only [Nat.choose_self, Nat.cast_one, one_mul]
    have hsplit : ∑ i ∈ range n, (((n + 1).choose (i + 1) : ℕ) : ℤ) * f ((i : ℤ) + 1) =
        (∑ i ∈ range n, ((n.choose i : ℕ) : ℤ) * f ((i : ℤ) + 1)) +
        (∑ i ∈ range n, ((n.choose (i + 1) : ℕ) : ℤ) * f ((i : ℤ) + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [hsplit]
    ring

lemma formula_one_eq_allowance (N k r : ℕ) :
    formula (r + 1) (N - r - 2) 1 (k : ℤ) =
      ((∑ l ∈ range (k / 2), (N - r - 2).choose l *
        ((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j)) : ℕ) : ℤ) := by
  unfold formula
  rw [av_eq_sum (r + 1)]
  simp_rw [av_eq_sum (N - r - 2)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (l : ℕ) :
      (∑ x ∈ range (r + 2), (((r + 1).choose x : ℕ) : ℤ) *
        ((((N - r - 2).choose l : ℕ) : ℤ) *
          (if (x : ℤ) + (l : ℤ) + (1 : ℕ) ≤ (k : ℤ) then 1 + sg ((x : ℤ) - (l : ℤ) - (1 : ℕ)) else 0))) =
      (((N - r - 2).choose l : ℕ) : ℤ) *
        (if l < k / 2 then
          (((r + 1).choose (l + 1) +
            2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j) : ℕ) : ℤ)
         else 0) := by
    have hpull : ∀ x ∈ range (r + 2),
        (((r + 1).choose x : ℕ) : ℤ) *
          ((((N - r - 2).choose l : ℕ) : ℤ) *
            (if (x : ℤ) + (l : ℤ) + (1 : ℕ) ≤ (k : ℤ) then 1 + sg ((x : ℤ) - (l : ℤ) - (1 : ℕ)) else 0)) =
        (((N - r - 2).choose l : ℕ) : ℤ) *
          ((((r + 1).choose x : ℕ) : ℤ) *
            (if (x : ℤ) + (l : ℤ) + (1 : ℕ) ≤ (k : ℤ) then 1 + sg ((x : ℤ) - (l : ℤ) - (1 : ℕ)) else 0)) := by
      intro x _; ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
    congr 1
    by_cases hl : l < k / 2
    · rw [if_pos hl]
      have hterm (x : ℕ) :
          (((r + 1).choose x : ℕ) : ℤ) *
            (if (x : ℤ) + (l : ℤ) + (1 : ℕ) ≤ (k : ℤ) then 1 + sg ((x : ℤ) - (l : ℤ) - (1 : ℕ)) else 0) =
          (if x = l + 1 then (((r + 1).choose x : ℕ) : ℤ) else 0) +
          (if l + 2 ≤ x ∧ x + l + 1 ≤ k then 2 * (((r + 1).choose x : ℕ) : ℤ) else 0) := by
        unfold sg
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have hpart1 : (∑ x ∈ range (r + 2), if x = l + 1 then (((r + 1).choose x : ℕ) : ℤ) else 0) =
          (((r + 1).choose (l + 1) : ℕ) : ℤ) := by
        by_cases hlt : l + 1 < r + 2
        · rw [Finset.sum_ite_eq' (range (r + 2)) (l + 1)]
          simp [mem_range.mpr hlt]
        · rw [Finset.sum_eq_zero]
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · intro x hx; rw [mem_range] at hx; rw [if_neg (by omega)]
      have hpart2 : (∑ x ∈ range (r + 2),
            if l + 2 ≤ x ∧ x + l + 1 ≤ k then 2 * (((r + 1).choose x : ℕ) : ℤ) else 0) =
          2 * ∑ j ∈ range (k - (2 * l + 2)), (((r + 1).choose (l + 2 + j) : ℕ) : ℤ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        let M := max (r + 2) k
        have h1 : (∑ x ∈ (range (r + 2)).filter (fun x => l + 2 ≤ x ∧ x + l + 1 ≤ k),
              (((r + 1).choose x : ℕ) : ℤ)) =
            ∑ x ∈ (range M).filter (fun x => l + 2 ≤ x ∧ x + l + 1 ≤ k),
              (((r + 1).choose x : ℕ) : ℤ) := by
          refine (Finset.sum_subset ?_ ?_)
          · intro x hx
            simp only [mem_filter, mem_range] at hx ⊢
            exact ⟨lt_of_lt_of_le hx.1 (le_max_left _ _), hx.2⟩
          · intro x hx hnot
            simp only [mem_filter, mem_range] at hx hnot
            have hge : r + 2 ≤ x := by omega
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [h1]
        refine Finset.sum_bij (fun x _ => x - (l + 2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_range] at hx ⊢
          omega
        · intro x hx y hy hxy
          simp only [mem_filter] at hx hy
          omega
        · intro j hj
          rw [mem_range] at hj
          refine ⟨l + 2 + j, ?_, by omega⟩
          simp only [mem_filter, mem_range]
          exact ⟨lt_of_lt_of_le (by omega : l + 2 + j < k) (le_max_right _ _), by omega, by omega⟩
        · intro x hx
          simp only [mem_filter] at hx
          congr 1; congr 1; omega
      rw [hpart1, hpart2]
      push_cast; ring
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold sg
      split_ifs <;> omega
  simp_rw [hinner]
  rw [Nat.cast_sum]
  let M := max (N - r - 2 + 1) (k / 2)
  have hL : (∑ l ∈ range (N - r - 2 + 1), (((N - r - 2).choose l : ℕ) : ℤ) *
        (if l < k / 2 then (((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j) : ℕ) : ℤ) else 0)) =
      ∑ l ∈ range M, (((N - r - 2).choose l : ℕ) : ℤ) *
        (if l < k / 2 then (((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j) : ℕ) : ℤ) else 0) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
    intro l hl hnot
    rw [mem_range] at hl hnot
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hR : (∑ l ∈ range (k / 2), ((((N - r - 2).choose l *
        ((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j)) : ℕ) : ℤ))) =
      ∑ l ∈ range M, (((N - r - 2).choose l : ℕ) : ℤ) *
        (if l < k / 2 then (((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j) : ℕ) : ℤ) else 0) := by
    symm
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right (N - r - 2 + 1) (k / 2)))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      rw [if_pos hl, Nat.cast_mul]
    · intro l hl hnot
      rw [mem_range] at hl hnot
      rw [if_neg hnot, mul_zero]
  have hEq := hL.trans hR.symm
  simpa only [Finset.mul_sum] using hEq

lemma H_one_eq_vol_sub_shell (m k r : ℕ) (hk : 1 ≤ k) (b : Bool) (z : Word (m + 3)) :
    H 1 b (count z) (k : ℤ) ((r + 1 : ℕ) : ℤ) =
      (volume (m + 3) (k - 1) r z : ℤ) -
        ((univ.filter (fun x : Fin (m + 3) → Fin 2 =>
          hammingDist x z = r + 1 ∧ jumps x = k ∧ x 0 ≠ bit b)).card : ℤ) := by
  have hvol : (volume (m + 3) (k - 1) r z : ℤ) =
      count z b ((k : ℤ) - 1) (r : ℤ) + count z (!b) ((k : ℤ) - 1) (r : ℤ) := by
    have hv := volCount z (k - 1) r
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hv, hk1]
    unfold V
    cases b <;> simp [add_comm]
  have hshell :
      ((univ.filter (fun x : Fin (m + 3) → Fin 2 =>
          hammingDist x z = r + 1 ∧ jumps x = k ∧ x 0 ≠ bit b)).card : ℤ) =
      count z (!b) (k : ℤ) ((r + 1 : ℕ) : ℤ) - count z (!b) (k : ℤ) (r : ℤ) -
      count z (!b) ((k : ℤ) - 1) ((r + 1 : ℕ) : ℤ) + count z (!b) ((k : ℤ) - 1) (r : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, sumWords (m + 2) b]
    have hfirst_zero :
        (∑ y : Word (m + 2),
          ((if hammingDist (addBit b y) z = r + 1 ∧ jumps (addBit b y) = k ∧
              addBit b y 0 ≠ bit b then (1 : ℕ) else 0 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [firstBit]
    rw [hfirst_zero, zero_add]
    unfold count
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hne : addBit (!b) y 0 ≠ bit b := by
      rw [firstBit]; cases b <;> decide
    simp only [hne, and_true, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_one, Nat.cast_zero]
    split_ifs <;> omega
  unfold H
  simp only [Nat.cast_one, Nat.cast_add, add_sub_cancel_right] at hshell ⊢
  rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by omega]
  omega

lemma wang_r3_core (m k r : ℕ) (hk : 1 ≤ k) (hNr : 2 * r + 4 ≤ m + 3)
    (b : Fin 2) (z : Fin (m + 3) → Fin 2) :
    volume (m + 3) (k - 1) r z ≤
      (∑ l ∈ range (k / 2), (m + 3 - r - 2).choose l *
        ((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j))) +
      (univ.filter (fun x : Fin (m + 3) → Fin 2 =>
        hammingDist x z = r + 1 ∧ jumps x = k ∧ x 0 ≠ b)).card := by
  let bb : Bool := b == 0
  have hbb : bit bb = b := by
    fin_cases b <;> decide
  have hvalid : Valid (m + 2) (count z) := countValid z
  have hsum : (r + 1) + (m + 1 - r) = m + 2 := by omega
  have hvalid' : Valid ((r + 1) + (m + 1 - r)) (count z) := hsum.symm ▸ hvalid
  have ht := tower ((r + 1) + (m + 1 - r) + (r + 1)) (r + 1) (m + 1 - r) 1 bb (count z)
    (k : ℤ) rfl hvalid' (by omega)
  have hEq := H_one_eq_vol_sub_shell m k r hk bb z
  rw [hbb] at hEq
  have hF := formula_one_eq_allowance (m + 3) k r
  have hm_eq : m + 3 - r - 2 = m + 1 - r := by omega
  rw [hm_eq] at hF
  rw [hEq, hF] at ht
  rw [hm_eq]
  omega

lemma choose_sum_eq_ball_card (N r : ℕ) (z : Fin N → Fin 2) :
    (∑ e ∈ range (r + 1), N.choose e) =
      (univ.filter (fun x : Fin N → Fin 2 => hammingDist x z ≤ r)).card := by
  classical
  let f : (Fin N → Fin 2) → Finset (Fin N) := fun x => univ.filter (fun i => x i ≠ z i)
  have hf_card (x : Fin N → Fin 2) : (f x).card = hammingDist x z := by
    simp [f, hammingDist]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    funext i
    have hi : (x i ≠ z i) ↔ (y i ≠ z i) := by
      have := congrArg (fun s : Finset (Fin N) => i ∈ s) hxy
      simpa [f] using this
    have hdec : ∀ a b c : Fin 2, (a ≠ c ↔ b ≠ c) → a = b := by decide
    exact hdec (x i) (y i) (z i) hi
  have hf_surj : Function.Surjective f := by
    intro S
    refine ⟨fun i => if i ∈ S then 1 - z i else z i, ?_⟩
    ext i
    simp only [f, mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ S
    · simp only [hi, if_true, iff_true]
      have hdec : ∀ c : Fin 2, 1 - c ≠ c := by decide
      exact hdec (z i)
    · simp [hi]
  have hball : (univ.filter (fun x : Fin N → Fin 2 => hammingDist x z ≤ r)).card =
      (univ.filter (fun S : Finset (Fin N) => S.card ≤ r)).card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rwa [hf_card]
    · intro x _ y _ h; exact hf_inj h
    · intro S hS
      obtain ⟨x, rfl⟩ := hf_surj S
      refine ⟨x, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      rwa [← hf_card]
  rw [hball]
  have hpart : (univ.filter (fun S : Finset (Fin N) => S.card ≤ r)) =
      (range (r + 1)).biUnion (fun e => (univ : Finset (Fin N)).powersetCard e) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨e, he, rfl⟩; omega
  rw [hpart, card_biUnion]
  · refine sum_congr rfl fun e _ => ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSa hSb
    rw [mem_powersetCard] at hSa hSb
    exact hab (hSa.2.symm.trans hSb.2)

lemma wang_r3_h2_fin (m k r : ℕ) (hk : 1 ≤ k) (hNr : 2 * r + 4 ≤ m + 3)
    (z : Fin (m + 3) → Fin 2) :
    (∑ e ∈ range (r + 1), (m + 3).choose e) ≤
      (∑ l ∈ range (k / 2), (m + 3 - r - 2).choose l *
        ((r + 1).choose (l + 1) +
          2 * ∑ j ∈ range (k - (2 * l + 2)), (r + 1).choose (l + 2 + j))) +
      (univ.filter (fun x : Fin (m + 3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m + 3) → Fin 2 =>
        (jumps x = k ∧ hammingDist x z = r + 1) ∧ x 0 = 1)).card := by
  classical
  rw [choose_sum_eq_ball_card (m + 3) r z]
  have hsplit : (univ.filter (fun x : Fin (m + 3) → Fin 2 => hammingDist x z ≤ r)).card =
      volume (m + 3) (k - 1) r z +
      (univ.filter (fun x : Fin (m + 3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card := by
    unfold volume
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega
  rw [hsplit]
  have hcore := wang_r3_core m k r hk hNr 0 z
  have hshell_eq :
      (univ.filter (fun x : Fin (m + 3) → Fin 2 =>
        hammingDist x z = r + 1 ∧ jumps x = k ∧ x 0 ≠ 0)).card =
      (univ.filter (fun x : Fin (m + 3) → Fin 2 =>
        (jumps x = k ∧ hammingDist x z = r + 1) ∧ x 0 = 1)).card := by
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    have hdec : ∀ c : Fin 2, c ≠ 0 ↔ c = 1 := by decide
    rw [hdec (x 0)]; tauto
  rw [hshell_eq] at hcore
  omega

end WangR3Bridge


namespace Mo491521R3H2FC
open scoped BigOperators
open Finset


/- Summation by parts, retaining the weights as an arbitrary integer sequence. -/
private theorem prefix_score (a w : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, a i * w i) =
      a n * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n, (a i - a (i+1)) * (∑ j ∈ range (i+1), w j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (a i - a (i+1)) * _)]
    rw [sum_range_succ w]
    ring

/- The prefix count goes up precisely at a marked edge. -/
private theorem prefix_card (S : Finset ℕ) (i : ℕ) :
    (S.filter (· < i+1)).card = (S.filter (· < i)).card + if i ∈ S then 1 else 0 := by
  classical
  by_cases hi : i ∈ S
  · have he : S.filter (· < i+1) = insert i (S.filter (· < i)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hj'⟩
        by_cases h : j=i
        · exact Or.inl h
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj,hj'⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [he]
    simp [hi]
  · have he : S.filter (· < i+1) = S.filter (· < i) := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨hj,hj'⟩
        refine ⟨hj, ?_⟩
        have h : j ≠ i := fun h => hi (h ▸ hj)
        omega
      · rintro ⟨hj,hj'⟩
        exact ⟨hj,by omega⟩
    rw [he]
    simp [hi]

/- The marked-edge score is the sum of signs at the individual coordinates. -/
private theorem marked_score (S : Finset ℕ) (w : ℕ → ℤ) (n : ℕ)
    (hS : ∀ i ∈ S, i < n) :
    (∑ i ∈ range n, (-1 : ℤ)^(S.filter (· < i)).card * w i) =
      (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n,
          (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
            (∑ j ∈ range (i+1), w j) := by
  classical
  rw [prefix_score (fun i => (-1 : ℤ)^(S.filter (· < i)).card)]
  simp only [filter_eq_self.mpr hS]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prefix_card]
  by_cases hi : i ∈ S
  · simp only [hi, if_true, pow_succ]
    ring
  · simp [hi]

/- A matching coordinate contributes one and a mismatch contributes minus one. -/
private theorem sign_eq_hamming {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (∑ i : ι, if x i = y i then (1 : ℤ) else -1) =
      (Fintype.card ι : ℤ) - 2 * (hammingDist x y : ℤ) := by
  classical
  have hsign (i : ι) : (if x i = y i then (1 : ℤ) else -1) =
      1 - 2 * (if x i ≠ y i then (1 : ℤ) else 0) := by
    by_cases h : x i = y i <;> simp [h]
  simp_rw [hsign]
  rw [sum_sub_distrib, ← mul_sum]
  have hc : (∑ i : ι, if x i ≠ y i then (1 : ℤ) else 0) =
      ((univ.filter fun i => x i ≠ y i).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [hc]
  simp [hammingDist]

/- The starting bit and equality pattern on the edges recover all the bits
up to the final coordinate. -/
private theorem determined_by_edges (n : ℕ) (x y : ℕ → Bool) (hstart : x 0 = y 0)
    (hedge : ∀ i < n, x i = x (i+1) ↔ y i = y (i+1)) :
    ∀ i ≤ n, x i = y i := by
  intro i
  induction i with
  | zero => exact fun _ => hstart
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have h := hedge i (by omega)
    rw [← hprev] at h
    change x (i+1) = y (i+1)
    cases hx : x i <;> cases hu : x (i+1) <;> cases hv : y (i+1) <;>
      simp [hx,hu,hv] at h ⊢

/- For the residual split, the two outer score cutoffs are exactly the
inside-ball conditions for one word or its complement. -/
private theorem symmetric_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)
      ↔ d ≤ r ∨ n-d ≤ r := by
  omega

/- The asymmetric score cutoff includes one side of the next sphere. -/
private theorem boundary_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d)
      ↔ d ≤ r+1 ∨ n-d ≤ r := by
  omega

/- The signed predicate becomes two inside-ball cases and one boundary
case, written in terms of the number of jumps. -/
private theorem residual_predicate {n r s d j k : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((k < j ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)) ∨
      (j = k ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d))) ↔
    (k ≤ j ∧ (d ≤ r ∨ n-d ≤ r)) ∨ (j = k ∧ d = r+1) := by
  rw [symmetric_cutoff hn hd, boundary_cutoff hn hd]
  omega

private theorem map_compl (j : Fin 2) :
    finTwoEquiv (1-j) = !(finTwoEquiv j) := by
  decide +revert

set_option maxHeartbeats 2000000 in
theorem finite_count (m k r s : ℕ) (z : Fin (m+3) → Fin 2)
    (hn : m+3 = 2*r+s+2) (hk : k ≤ m+2) :
    let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
    let a : ℕ → Fin 2 := Nat.rec 1 (fun _ a => 1-a)
    let w (i : ℕ) : ℤ := @ite ℤ (bit i = a i) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)
    let P (i : ℕ) := ∑ j ∈ range i, w j
    let score (S : Finset (Fin (m+2))) :=
      (-1:ℤ)^S.card * P (m+3) + ∑ i : Fin (m+2),
        (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card else 0) *
          P (i.val+1)
    (univ.filter (fun S : Finset (Fin (m+2)) =>
      (S.card < m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score S)) ∨
      (S.card = m+2-k ∧ (score S ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score S)))).card =
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        k ≤ OMA.S_mo_491521.jumps x ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        (OMA.S_mo_491521.jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card := by
  classical
  /- Start with the alternating word and flip its phase at each marked edge. -/
  let markedBit (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ) : Bool :=
    if Even (S.filter (· < i)).card then alt i else !(alt i)

  /- For an alternating baseline, consecutive encoded bits agree exactly
  at the marked edges. -/
  have marked_eq_next_iff (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ)
      (halt : alt (i+1) = !(alt i)) :
      markedBit S alt i = markedBit S alt (i+1) ↔ i ∈ S := by
    dsimp only [markedBit]
    rw [prefix_card, halt]
    by_cases hi : i ∈ S <;> by_cases he : Even (S.filter (· < i)).card <;>
      cases ha : alt i <;> simp [hi, he, Nat.even_add_one]


  /- The score appearing in the residual split is the number of agreements
  minus the number of disagreements with the word encoded by the marks. -/
  have score_eq_distance (S : Finset ℕ) (n : ℕ) (hS : ∀ i ∈ S, i < n)
      (alt y : ℕ → Bool) :
      let w (i : ℕ) : ℤ := if alt i = y i then 1 else -1
      (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
          (∑ i ∈ range n,
            (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
              (∑ j ∈ range (i+1), w j)) =
        (n : ℤ) - 2 * (hammingDist (fun i : Fin n => markedBit S alt i.val)
          (fun i : Fin n => y i.val) : ℤ) := by
    dsimp
    rw [← marked_score S _ n hS]
    have hsign (i : ℕ) :
        (-1 : ℤ)^(S.filter (· < i)).card * (if alt i = y i then 1 else -1) =
          (if markedBit S alt i = y i then 1 else -1) := by
      rcases Nat.even_or_odd (S.filter (· < i)).card with h | h
      · simp [markedBit, h, h.neg_one_pow]
      · rw [h.neg_one_pow]
        cases ha : alt i <;> cases hy : y i <;> simp [markedBit,h,ha]
    simp_rw [hsign]
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
      if markedBit S alt i = y i then (1 : ℤ) else -1)]
    simpa only [Fintype.card_fin] using
      (sign_eq_hamming (fun i : Fin n => markedBit S alt i.val) (fun i => y i.val))

  /- The alternating reference word begins with one. -/
  let alt : ℕ → Bool := Nat.rec true (fun _ bit => !bit)

  /- Encode a set of equal edges as a word whose first bit is one. -/
  let encode : {n : ℕ} → Finset (Fin n) → Fin (n+1) → Bool := fun {_} S i =>
    markedBit (S.map Fin.valEmbedding) alt i.val

  /- Recover the equal edges of a word. -/
  let decode : {n : ℕ} → (Fin (n+1) → Bool) → Finset (Fin n) := fun {_} x =>
    univ.filter (fun i => x i.castSucc = x i.succ)

  have encode_start {n : ℕ} (S : Finset (Fin n)) : encode S 0 = true := by
    simp [encode, markedBit, alt]

  have encode_edges {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
      encode S i.castSucc = encode S i.succ ↔ i ∈ S := by
    change markedBit (S.map Fin.valEmbedding) alt i.val =
      markedBit (S.map Fin.valEmbedding) alt (i.val+1) ↔ i ∈ S
    rw [marked_eq_next_iff _ _ _ (by rfl)]
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := mem_map.mp h
      exact (Fin.ext he) ▸ hj
    · intro h
      exact mem_map.mpr ⟨i,h,rfl⟩

  have decode_encode {n : ℕ} (S : Finset (Fin n)) : decode (encode S) = S := by
    ext i
    simp [decode, encode_edges]

  have encode_decode {n : ℕ} (x : Fin (n+1) → Bool) (hx : x 0 = true) :
      encode (decode x) = x := by
    let pad (y : Fin (n+1) → Bool) (i : ℕ) : Bool :=
      if h : i < n+1 then y ⟨i,h⟩ else false
    let y := encode (decode x)
    have h0 : pad y 0 = pad x 0 := by
      have hpos : 0 < n+1 := Nat.zero_lt_succ n
      simp only [pad, hpos, dite_true]
      change y 0 = x 0
      rw [hx]
      exact encode_start _
    have he (i : ℕ) (hi : i < n) :
        pad y i = pad y (i+1) ↔ pad x i = pad x (i+1) := by
      have h1 : i < n+1 := by omega
      have h2 : i+1 < n+1 := by omega
      simp only [pad, h1, h2, dite_true]
      change y (Fin.castSucc ⟨i,hi⟩) = y (Fin.succ ⟨i,hi⟩) ↔
        x (Fin.castSucc ⟨i,hi⟩) = x (Fin.succ ⟨i,hi⟩)
      rw [encode_edges]
      simp [decode]
    funext i
    have hi : i.val ≤ n := by have := i.isLt; omega
    have hh := determined_by_edges n (pad y) (pad x) h0 he i.val hi
    simpa only [pad, i.isLt, dite_true] using hh

  /- The number of unequal edges is the complement of the number of marks. -/
  have jumps_encode {n : ℕ} (S : Finset (Fin n)) :
      (univ.filter (fun i : Fin n => encode S i.castSucc ≠ encode S i.succ)).card =
        n - S.card := by
    have he : univ.filter (fun i : Fin n => encode S i.castSucc ≠ encode S i.succ) =
        univ \ S := by
      ext i
      simp [encode_edges]
    rw [he, card_sdiff_of_subset (subset_univ S)]
    simp

  /- Count a word predicate by its restriction to words starting with one
  and the same predicate on their complementary words. -/
  have count_complement_split (n : ℕ) (P : (Fin (n+1) → Bool) → Prop)
      [DecidablePred P] :
      ((univ : Finset (Fin (n+1) → Bool)).filter P).card =
        ((univ : Finset (Finset (Fin n))).filter (fun S => P (encode S))).card +
        ((univ : Finset (Finset (Fin n))).filter
          (fun S => P (fun i => !(encode S i)))).card := by
    classical
    let all := (univ : Finset (Fin (n+1) → Bool)).filter P
    let ones := all.filter (fun x => x 0 = true)
    let zeros := all.filter (fun x => x 0 = false)
    have hsplit : all.card = ones.card + zeros.card := by
      have h := card_filter_add_card_filter_not (s := all) (p := fun x => x 0 = true)
      simpa [ones,zeros,Bool.not_eq_true] using h.symm
    have hones : ones.card =
        ((univ : Finset (Finset (Fin n))).filter (fun S => P (encode S))).card := by
      symm
      refine card_bij (fun S _ => encode S) ?_ ?_ ?_
      · intro S hS
        simp only [ones,all,mem_filter,mem_univ,true_and]
        exact ⟨(mem_filter.mp hS).2,encode_start S⟩
      · intro S _ T _ h
        exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) h).trans (decode_encode T))
      · intro x hx
        have h : P x ∧ x 0 = true := by simpa [ones,all] using hx
        refine ⟨decode x,mem_filter.mpr ⟨mem_univ _,?_⟩,encode_decode x h.2⟩
        simpa [encode_decode x h.2] using h.1
    have hzeros : zeros.card =
        ((univ : Finset (Finset (Fin n))).filter
          (fun S => P (fun i => !(encode S i)))).card := by
      symm
      refine card_bij (fun S _ i => !(encode S i)) ?_ ?_ ?_
      · intro S hS
        simp only [zeros,all,mem_filter,mem_univ,true_and]
        exact ⟨(mem_filter.mp hS).2,by simp [encode_start]⟩
      · intro S _ T _ h
        have hh : encode S = encode T := by
          funext j
          exact Bool.not_inj (congrFun h j)
        exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) hh).trans (decode_encode T))
      · intro x hx
        have h : P x ∧ x 0 = false := by simpa [zeros,all] using hx
        let y : Fin (n+1) → Bool := fun i => !(x i)
        have hy : y 0 = true := by simp [y,h.2]
        have he : (fun i => !(encode (decode y) i)) = x := by
          rw [encode_decode y hy]
          funext i
          simp [y]
        refine ⟨decode y,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
        simpa [he] using h.1
    exact hsplit.trans (congrArg₂ (· + ·) hones hzeros)


  /- The signed expression with a sum over the actual edge indices,
  as used in the project's H2 statement. -/
  have finite_score_eq_distance {n : ℕ} (S : Finset (Fin n)) (z : ℕ → Bool) :
      let w (i : ℕ) : ℤ := @ite ℤ (alt i = z i) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)
      let P (t : ℕ) := ∑ j ∈ range t, w j
      (-1 : ℤ)^S.card * P (n+1) + (∑ i : Fin n,
        (if i ∈ S then 2*(-1 : ℤ)^(S.filter (fun j => j.val < i.val)).card else 0) *
          P (i.val+1)) =
        (n+1 : ℤ) - 2 * (hammingDist (encode S) (fun i => z i.val) : ℤ) := by
    classical
    let T := S.map Fin.valEmbedding
    have hT (j : ℕ) (hj : j ∈ T) : j < n := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact i.isLt
    have hS (i : Fin n) : i.val ∈ T ↔ i ∈ S := by
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := mem_map.mp h
        exact (Fin.ext he) ▸ hj
      · intro h
        exact mem_map.mpr ⟨i,h,rfl⟩
    have hcard (i : Fin n) :
        (T.filter (· < i.val)).card = (S.filter (fun j => j.val < i.val)).card := by
      rw [show T.filter (· < i.val) =
        (S.filter (fun j => j.val < i.val)).map Fin.valEmbedding by
          ext j
          simp only [T, mem_filter, mem_map, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨⟨a,ha,rfl⟩,hj⟩
            exact ⟨a,⟨ha,hj⟩,rfl⟩
          · rintro ⟨a,⟨ha,hj⟩,rfl⟩
            exact ⟨⟨a,ha,rfl⟩,hj⟩]
      exact card_map _
    have h := score_eq_distance T (n+1) (fun j hj => (hT j hj).trans (Nat.lt_succ_self _)) alt z
    dsimp only at h ⊢
    rw [sum_range_succ (n := n) (f := fun j : ℕ =>
      (if j ∈ T then (2:ℤ)*(-1)^(T.filter (· < j)).card else 0) *
        (∑ a ∈ range (j+1), @ite ℤ (alt a = z a) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)))] at h
    have hlast : n ∉ T := fun hm => (Nat.lt_irrefl n) (hT n hm)
    -- Only the edge sum drops its final, unmarked term.
    simp only [if_neg hlast, zero_mul, add_zero] at h
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (if j ∈ T then (2:ℤ)*(-1)^(T.filter (· < j)).card else 0) *
        (∑ a ∈ range (j+1), @ite ℤ (alt a = z a) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)))] at h
    simp only [hS,hcard,show T.card = S.card from card_map _] at h
    exact h


  let jumps : {n : ℕ} → (Fin (n+1) → Bool) → ℕ := fun {n} x =>
    (univ.filter (fun i : Fin n => x i.castSucc ≠ x i.succ)).card

  have jumps_complement {n : ℕ} (x : Fin (n+1) → Bool) :
      jumps (fun i => !(x i)) = jumps x := by
    dsimp only [jumps]
    congr 1
    ext i
    cases hx : x i.castSucc <;> cases hy : x i.succ <;> simp [hx,hy]

  have distance_complement {n : ℕ} (x z : Fin (n+1) → Bool) :
      hammingDist (fun i => !(x i)) z = n+1-hammingDist x z := by
    classical
    have he : (univ : Finset (Fin (n+1))).filter (fun i => (!(x i)) ≠ z i) =
        univ \ (univ.filter (fun i => x i ≠ z i)) := by
      ext i
      cases hx : x i <;> cases hz : z i <;> simp [hx,hz]
    unfold hammingDist
    rw [he, card_sdiff_of_subset (subset_univ _)]
    simp

  have anchor_count (n : ℕ) (Q : (Fin (n+1) → Bool) → Prop)
      [DecidablePred Q] :
      ((univ : Finset (Finset (Fin n))).filter (fun S => Q (encode S))).card =
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => Q x ∧ x 0 = true)).card := by
    classical
    refine card_bij (fun S _ => encode S) ?_ ?_ ?_
    · intro S hS
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2, encode_start S⟩
    · intro S _ T _ h
      exact (decode_encode S).symm.trans ((congrArg (decode (n := n)) h).trans (decode_encode T))
    · intro x hx
      have h := (mem_filter.mp hx).2
      refine ⟨decode x, mem_filter.mpr ⟨mem_univ _, ?_⟩,encode_decode x h.2⟩
      simpa only [encode_decode x h.2] using h.1

  /- The signed residual count is exactly an ordinary ball count and an
  anchored next-sphere count. The condition on n excludes double counting
  a word and its complement inside the ball. -/
  have residual_count (n k r s : ℕ) (z : Fin (n+1) → Bool)
      (hn : n+1 = 2*r+s+2) :
      ((univ : Finset (Finset (Fin n))).filter (fun S =>
        let d := hammingDist (encode S) z
        let j := n-S.card
        let score := (n+1 : ℤ)-2*d
        (k < j ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ score)) ∨
        (j = k ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ score)))).card =
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
        ((univ : Finset (Fin (n+1) → Bool)).filter
          (fun x => (jumps x = k ∧ hammingDist x z = r+1) ∧ x 0 = true)).card := by
    classical
    let P (x : Fin (n+1) → Bool) := k ≤ jumps x ∧ hammingDist x z ≤ r
    let Q (x : Fin (n+1) → Bool) := jumps x = k ∧ hammingDist x z = r+1
    let t0 := univ.filter (fun S : Finset (Fin n) => P (encode S))
    let t1 := univ.filter (fun S : Finset (Fin n) => P (fun i => !(encode S i)))
    let t2 := univ.filter (fun S : Finset (Fin n) => Q (encode S))
    have d0 (S : Finset (Fin n)) : hammingDist (encode S) z ≤ n+1 := by
      unfold hammingDist
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hj (S : Finset (Fin n)) : jumps (encode S) = n-S.card := jumps_encode S
    have hsets :
        ((univ : Finset (Finset (Fin n))).filter (fun S =>
          let d := hammingDist (encode S) z
          let j := n-S.card
          let score := (n+1 : ℤ)-2*d
          (k < j ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ score)) ∨
          (j = k ∧ (score ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ score)))) =
            (t0 ∪ t1) ∪ t2 := by
      ext S
      simp only [t0,t1,t2,mem_union,mem_filter,mem_univ,true_and,P,Q,
        jumps_complement,distance_complement,hj]
      have hp := residual_predicate (j := n-S.card) (k := k) hn (d0 S)
      push_cast at hp
      rw [hp]
      tauto
    rw [hsets]
    have h01 : Disjoint t0 t1 := by
      apply disjoint_left.mpr
      intro S h0 h1
      have h0' := ((mem_filter.mp h0).2).2
      have h1' := ((mem_filter.mp h1).2).2
      rw [distance_complement] at h1'
      have := d0 S
      omega
    have h02 : Disjoint (t0 ∪ t1) t2 := by
      apply disjoint_left.mpr
      intro S h01' h2
      have h2' := ((mem_filter.mp h2).2).2
      rcases mem_union.mp h01' with h0 | h1
      · have h0' := ((mem_filter.mp h0).2).2
        omega
      · have h1' := ((mem_filter.mp h1).2).2
        rw [distance_complement] at h1'
        omega
    rw [card_union_of_disjoint h02, card_union_of_disjoint h01]
    change t0.card + t1.card + t2.card = (univ.filter P).card +
      (univ.filter (fun x => Q x ∧ x 0 = true)).card
    rw [count_complement_split n P, ← anchor_count n Q]


  let asBool : {n : ℕ} → (Fin n → Fin 2) → Fin n → Bool := fun {_} x =>
    fun i => finTwoEquiv (x i)

  have dist_asBool {n : ℕ} (x y : Fin n → Fin 2) :
      hammingDist (asBool x) (asBool y) = hammingDist x y := by
    unfold hammingDist
    congr 1
    ext i
    simp [asBool]

  have jumps_asBool {n : ℕ} (x : Fin (n+1) → Fin 2) :
      jumps (asBool x) = OMA.S_mo_491521.jumps x := by
    dsimp only [jumps, OMA.S_mo_491521.jumps]
    refine card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, i.succ, rfl, ?_⟩
      exact fun h => (mem_filter.mp hi).2 (congrArg finTwoEquiv h)
    · exact fun _ _ _ _ h => Fin.castSucc_injective n h
    · intro i hi
      obtain ⟨j, hj, hd⟩ := (mem_filter.mp hi).2
      have hlt : i.val < n := by have := j.isLt; omega
      let a : Fin n := ⟨i.val,hlt⟩
      have ha : a.castSucc = i := Fin.ext rfl
      have hb : a.succ = j := Fin.ext hj.symm
      refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩
      simpa [asBool,ha,hb] using hd

  /- Transport a filtered cardinality from finite-two words to Boolean words. -/
  have count_asBool {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
      ((univ : Finset (Fin n → Fin 2)).filter (fun x => P (asBool x))).card =
        ((univ : Finset (Fin n → Bool)).filter P).card := by
    classical
    refine card_bij (fun x _ => asBool x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      funext i
      exact finTwoEquiv.injective (congrFun h i)
    · intro x hx
      let y : Fin n → Fin 2 := fun i => finTwoEquiv.symm (x i)
      have h : asBool y = x := by ext i; simp [asBool,y]
      refine ⟨y, mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩
      rw [h]
      exact (mem_filter.mp hx).2


  have alt_agree (i : ℕ) :
      finTwoEquiv (Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) = alt i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change finTwoEquiv (1 - Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) = !(alt i)
      rw [← ih, map_compl]
  dsimp only
  let digit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let b (i : ℕ) : Bool := finTwoEquiv (digit i)
  have hb : (fun i : Fin (m+3) => b i.val) = asBool z := by
    funext i
    simp [b,digit,i.isLt,asBool]
  have hw (i : ℕ) :
      (@ite ℤ (digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) =
        (@ite ℤ (alt i = b i) ((inferInstance : DecidableEq Bool) _ _) 1 (-1)) := by
    have hiff : (digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i) ↔
        alt i = b i := by
      rw [← alt_agree i]
      constructor
      · intro h
        exact congrArg finTwoEquiv h.symm
      · intro h
        exact finTwoEquiv.injective h.symm
    by_cases h : digit i = Nat.rec (1 : Fin 2) (fun _ a => 1-a) i
    · simp only [if_pos h, if_pos (hiff.mp h)]
    · simp only [if_neg h, if_neg (fun he => h (hiff.mpr he))]
  have hscore (S : Finset (Fin (m+2))) :
      (-1:ℤ)^S.card *
        (∑ j ∈ range (m+3), @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) +
        (∑ i : Fin (m+2), (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card
           else 0) * (∑ j ∈ range (i.val+1),
             @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1))) =
       (m+3 : ℤ) - 2 * (hammingDist (encode S) (asBool z) : ℤ) := by
    simp_rw [hw, ← hb]
    have hf := finite_score_eq_distance S b
    push_cast at hf
    convert hf using 1 <;> push_cast <;> try ring
  change (univ.filter (fun S : Finset (Fin (m+2)) =>
    let score := (-1:ℤ)^S.card *
        (∑ j ∈ range (m+3), @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)) +
        (∑ i : Fin (m+2), (if i ∈ S then 2*(-1:ℤ)^(S.filter (fun j => j.val < i.val)).card
           else 0) * (∑ j ∈ range (i.val+1),
             @ite ℤ (digit j = Nat.rec (1 : Fin 2) (fun _ a => 1-a) j) ((inferInstance : DecidableEq (Fin 2)) _ _) 1 (-1)))
    (S.card < m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
    (S.card = m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))).card = _
  simp only [hscore]
  have hmap :
      (univ.filter (fun S : Finset (Fin (m+2)) =>
        let score := (m+3 : ℤ) - 2*(hammingDist (encode S) (asBool z):ℤ)
        (S.card < m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
        (S.card = m+2-k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))) =
      (univ.filter (fun S : Finset (Fin (m+2)) =>
        let score := (m+3 : ℤ) - 2*(hammingDist (encode S) (asBool z):ℤ)
        (k < m+2-S.card ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ)+2 ≤ score)) ∨
        (m+2-S.card = k ∧ (score ≤ -(s:ℤ)-2 ∨ (s:ℤ) ≤ score)))) := by
    ext S
    simp only [mem_filter,mem_univ,true_and]
    have hS : S.card ≤ m+2 := (card_le_univ S).trans_eq (Fintype.card_fin _)
    omega
  -- The actual H2 hypotheses include k ≤ n. It is only needed at
  -- cutoff zero; for k > n the two equality cutoffs differ.
  rw [hmap]
  have he := residual_count (m+2) k r s (asBool z) (by omega)
  push_cast at he
  have hlen : (m : ℤ) + 2 + 1 = (m : ℤ) + 3 := by ring
  simp only [hlen] at he
  rw [he]
  congr 1
  · simpa only [jumps_asBool,dist_asBool] using
      (count_asBool (n := m+3) (fun x =>
        k ≤ jumps x ∧ hammingDist x (asBool z) ≤ r)).symm
  · have h (x : Fin (m+3) → Fin 2) : asBool x 0 = true ↔ x 0 = 1 := by
      change finTwoEquiv (x 0) = finTwoEquiv 1 ↔ _
      exact finTwoEquiv.apply_eq_iff_eq
    simpa only [jumps_asBool,dist_asBool,h] using
      (count_asBool (n := m+3) (fun x =>
        (jumps x = k ∧ hammingDist x (asBool z) = r+1) ∧
          x 0 = true)).symm


end Mo491521R3H2FC

theorem OMA.solution : OMA.R_mo_491521_R3.H2 := by
  intro m k r s hlo hhi hlen hmax hdensity hs hsl z hj
  dsimp only
  intro _ _
  have hk : k ≤ m + 2 := by omega
  have he := Mo491521R3H2FC.finite_count m k r s z hs hk
  dsimp only at he ⊢
  rw [he, ← add_assoc]
  exact WangR3Bridge.wang_r3_h2_fin m k r (by omega) hlen z
