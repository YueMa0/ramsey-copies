/- The facts about squares modulo q from a primitive root.  Everything with two variables is proved here by hand, so that
   for a given q only lists of length about q have to be computed. -/
import RamseyCopies.Excess
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Copies.Double
open Finset SimpleGraph Search

variable {q : ℕ} [NeZero q] {sq p g : ℕ} {nu : Fin q}

/-- What is computed for a given prime q = 1 mod 4: `sq` is the mask of the even powers of the primitive root `g`,
`nu` a non-square, `p` an odd number such that 2^d ≠ 1 modulo p for 0 < d < 6(q+1). -/
structure Small (q sq p g : ℕ) [NeZero q] (nu : Fin q) : Prop where
  small : sq < 2^q
  even : 2 ∣ q-1
  two : 2 < q
  zero : sq.testBit 0 = false
  per : g^(q-1) % q = 1
  pow : ∀ k < q-1, g^k % q ≠ 0 ∧ sq.testBit (g^k % q) = (k % 2 == 0)
  onto : ∀ x : Fin q, x ≠ 0 → ∃ k < q-1, g^k % q = x.val
  minus : qr sq (-Fin.ofNat q 1) = true ∧ -Fin.ofNat q 1 ≠ 0
  non : nu ≠ 0 ∧ qr sq nu = false
  inv : ∀ t : Fin q, qr sq t = true → ∃ s : Fin q, qr sq s = true ∧ s*t = Fin.ofNat q 1
  turn1 : ∀ x : Fin q, x ≠ 0 → turn x ≠ 0 ∧ turn (turn x) = x ∧ qr sq (turn x) = qr sq x
  turn3 : ∀ x : Fin q, x ≠ 0 → turn x * x = -Fin.ofNat q 1
  odd : Nat.Coprime 2 p
  dist : ∀ d < 3*(2*(q+1)), 0 < d → 2^d % p ≠ 1
  large : 3*(2*(q+1)) ≤ p

/-! ### Multiplication -/

theorem powers (h : Small q sq p g nu) (n : ℕ) : g^n % q ≠ 0 ∧ sq.testBit (g^n % q) = (n % 2 == 0) := by
  have pos : 0 < q-1 := by have := h.two; omega
  have e : g^n % q = g^(n % (q-1)) % q := by
    conv_lhs => rw [← Nat.div_add_mod n (q-1),pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,h.per,one_pow,
      Nat.mod_eq_of_lt (show 1 < q by have := h.two; omega),one_mul,Nat.mod_mod]
  have := h.pow _ (Nat.mod_lt n pos)
  rw [Nat.mod_mod_of_dvd n h.even] at this
  rwa [e]

/-- The product of two nonzero classes is nonzero, and a square exactly when both or none of the two are squares. -/
theorem mul_ok (h : Small q sq p g nu) {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) :
    a*b ≠ 0 ∧ qr sq (a*b) = (qr sq a == qr sq b) := by
  obtain ⟨k,hk,ek⟩ := h.onto a ha
  obtain ⟨l,hl,el⟩ := h.onto b hb
  have v : (a*b).val = g^(k+l) % q := by
    rw [Fin.val_mul,← ek,← el,← Nat.mul_mod,pow_add]
  obtain ⟨n,t⟩ := powers h (k+l)
  have ta := (powers h k).2
  have tb := (powers h l).2
  rw [ek] at ta
  rw [el] at tb
  constructor
  · intro z
    rw [z] at v
    exact n (by rw [← v]; rfl)
  · unfold qr
    rw [v,t,ta,tb]
    rcases Nat.mod_two_eq_zero_or_one k with a|a <;> rcases Nat.mod_two_eq_zero_or_one l with b|b <;>
      simp [Nat.add_mod,a,b]

theorem one_mul' (h : Small q sq p g nu) (d : Fin q) : Fin.ofNat q 1 * d = d := by
  apply Fin.ext
  have := h.two
  have := d.isLt
  rw [Fin.val_mul,Fin.val_ofNat,Nat.mod_eq_of_lt (show 1 < q by omega),one_mul,Nat.mod_eq_of_lt d.isLt]

theorem s_zero (h : Small q sq p g nu) : qr sq (0 : Fin q) = false := h.zero

theorem s_neg (h : Small q sq p g nu) (d : Fin q) : qr sq (-d) = qr sq d := by
  by_cases z : d = 0
  · rw [z,neg_zero]
  · have := (mul_ok h h.minus.2 z).2
    rw [neg_mul,one_mul' h,h.minus.1] at this
    rw [this]
    cases qr sq d <;> rfl

theorem s_scale (h : Small q sq p g nu) (s d : Fin q) (hs : qr sq s = true) :
    qr sq (s*d) = qr sq d ∧ (s*d = 0 → d = 0) := by
  have s0 : s ≠ 0 := by
    rintro rfl
    rw [s_zero h] at hs
    cases hs
  by_cases z : d = 0
  · rw [z,mul_zero]
    exact ⟨rfl,fun _ => rfl⟩
  · obtain ⟨a,b⟩ := mul_ok h s0 z
    refine ⟨?_,fun c => (a c).elim⟩
    rw [b,hs]
    cases qr sq d <;> rfl

theorem s_twist (h : Small q sq p g nu) (d : Fin q) (hd : d ≠ 0) : qr sq (nu*d) = !qr sq d ∧ nu*d ≠ 0 := by
  obtain ⟨a,b⟩ := mul_ok h h.non.1 hd
  refine ⟨?_,a⟩
  rw [b,h.non.2]
  cases qr sq d <;> rfl

open scoped Fin.CommRing in
theorem s_turn2 (h : Small q sq p g nu) (x y : Fin q) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    qr sq (turn x - turn y) = (qr sq (x-y) ^^ (qr sq x ^^ qr sq y)) := by
  have a := h.turn3 x hx
  have b := h.turn3 y hy
  have o : Fin.ofNat q 1 = (1 : Fin q) := rfl
  rw [o] at a b
  have key : (turn x - turn y) * (x*y) = x - y := by linear_combination y*a - x*b
  have d : turn x - turn y ≠ 0 := by
    intro z
    rw [z,zero_mul] at key
    exact ne (sub_eq_zero.mp key.symm)
  obtain ⟨c1,c2⟩ := mul_ok h hx hy
  have c3 := (mul_ok h d c1).2
  rw [key,c2] at c3
  rw [c3]
  cases qr sq (turn x - turn y) <;> cases qr sq x <;> cases qr sq y <;> rfl

/-! ### The neighbourhoods -/

omit [NeZero q] in
theorem rot_bit {m x y : ℕ} (hm : m < 2^q) (hx : x < q) (hy : y < q) :
    (rot q m x).testBit y = m.testBit ((q - x + y) % q) := by
  unfold rot
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases c : x ≤ y
  · have e : (q - x + y) % q = y - x := by
      rw [show q - x + y = (y - x) + q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have z : m.testBit (q - x + y) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [e,z]
    simp [c,hy]
  · rw [Nat.mod_eq_of_lt (show q - x + y < q by omega)]
    simp [c,hy]

omit [NeZero q] in
theorem rot_high {m x y : ℕ} (hy : q ≤ y) : (rot q m x).testBit y = false := by
  unfold rot
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  simp [hy]

/-- Two halves of q+1 bits: the first is moved to the side i, the second to the other side. -/
theorem halves {n a b t : ℕ} (ha : a < 2^n) (hb : b < 2^n) (ht : t < n) (i j : Bool) :
    ((a <<< (if i then n else 0)) ||| (b <<< (n - if i then n else 0))).testBit (t + if j then n else 0) =
      if i = j then a.testBit t else b.testBit t := by
  have a1 : a.testBit (t+n) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
  have b1 : b.testBit (t+n) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  cases i <;> cases j <;> simp [a1,b1,ht]

omit [NeZero q] in
theorem nbr_bit {s t : ℕ} (hs : s < q+1) (ht : t < q+1) (i j : Bool) :
    (nbr q sq (s + if i then q+1 else 0)).testBit (t + if j then q+1 else 0) =
      if i = j then (if s = q then 2^q-1 else rot q sq s ||| 2^q).testBit t
      else (if s = q then 2^q else rot q ((2^q-2) ^^^ sq) s ||| 2^s).testBit t := by
  have m : (s + if i then q+1 else 0) % (q+1) = s := by cases i <;> simp [Nat.mod_eq_of_lt hs]
  have d : (q+1) * ((s + if i then q+1 else 0) / (q+1)) = if i then q+1 else 0 := by
    cases i <;> simp [Nat.div_eq_of_lt hs]
  have up : (2:ℕ)^q < 2^(q+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have r : ∀ m x : ℕ, rot q m x < 2^(q+1) := fun m x =>
    lt_of_le_of_lt (Nat.and_le_right.trans (Nat.sub_le _ _)) up
  unfold nbr
  simp only [m,d,beq_iff_eq]
  by_cases e : s = q
  · simp only [e,ite_true]
    exact halves (by omega) up ht i j
  · simp only [e,ite_false]
    exact halves (Nat.or_lt_two_pow (r _ _) up)
      (Nat.or_lt_two_pow (r _ _) (Nat.pow_lt_pow_right (by decide) hs)) ht i j

theorem comp_bit (h : Small q sq p g nu) {k : ℕ} (hk : k < q) :
    ((2^q-2) ^^^ sq).testBit k = if k = 0 then false else !sq.testBit k := by
  have two := h.two
  have e : (2^q-2).testBit k = if k = 0 then false else true := by
    have : 2^q - 2 = 2 * (2^(q-1) - 1) := by
      rw [Nat.mul_sub,← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    rw [this]
    obtain _|k := k
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ,Nat.mul_div_cancel_left _ (by decide),Nat.testBit_two_pow_sub_one]
      simp
      omega
  rw [Nat.testBit_xor,e]
  by_cases z : k = 0
  · simp [z,h.zero]
  · simp [z]

/-- The rows of the masks are the rows of the base graph. -/
theorem s_rows (h : Small q sq p g nu) (u v : W q) : (nbr q sq (num u)).testBit (num v) = mat sq u v := by
  have back : ∀ x y : Fin q, sq.testBit ((q - x.val + y.val) % q) = qr sq (x-y) := by
    intro x y
    rw [← s_neg h (x-y),neg_sub]
    rfl
  obtain ⟨(_|x),i⟩ := u <;> obtain ⟨(_|y),j⟩ := v
  · refine (nbr_bit (s := q) (t := q) (by omega) (by omega) i j).trans ?_
    simp only [ite_true]
    cases i <;> cases j <;> simp [mat,link]
  · have := y.isLt
    refine (nbr_bit (s := q) (t := y.val) (by omega) (by omega) i j).trans ?_
    have n : q ≠ y.val := by omega
    simp only [ite_true]
    cases i <;> cases j <;> simp [mat,link,n]
  · have := x.isLt
    refine (nbr_bit (s := x.val) (t := q) (by omega) (by omega) i j).trans ?_
    have n : x.val ≠ q := by omega
    have r : ∀ m, (rot q m x.val).testBit q = false := fun m => rot_high le_rfl
    simp only [n,ite_false,Nat.testBit_or,r]
    cases i <;> cases j <;> simp [mat,link,n]
  · have lx := x.isLt
    have ly := y.isLt
    refine (nbr_bit (s := x.val) (t := y.val) (by omega) (by omega) i j).trans ?_
    have n : x.val ≠ q := by omega
    have m : q ≠ y.val := by omega
    have lt : (2^q-2) ^^^ sq < 2^q := Nat.xor_lt_two_pow (by have := Nat.two_pow_pos q; omega) h.small
    have z : (q - x.val + y.val) % q = 0 ↔ x = y := by
      have e : (y - x).val = (q - x.val + y.val) % q := rfl
      rw [← e]
      constructor
      · intro c
        exact (sub_eq_zero.mp (Fin.ext c : y - x = 0)).symm
      · rintro rfl
        rw [sub_self]
        rfl
    simp only [n,ite_false,Nat.testBit_or,rot_bit h.small lx ly,rot_bit lt lx ly,
      comp_bit h (Nat.mod_lt _ (show 0 < q by omega)),z,back,Nat.testBit_two_pow]
    by_cases e : x = y
    · subst e
      simp only [sub_self,s_zero h]
      cases i <;> cases j <;> simp [mat,link,m]
    · have e' : x.val ≠ y.val := fun c => e (Fin.ext c)
      cases i <;> cases j <;> simp [mat,link,m,e,e']

/-! ### The table of logarithms -/

omit [NeZero q] in
theorem dlog_ok {p r j : ℕ} (hj : 2^j % p = r) : ∀ t i, i ≤ j → j < i + t → (∀ k, i ≤ k → k < j → 2^k % p ≠ r) →
    dlog p r t i (2^i % p) = j := by
  intro t
  induction t with
  | zero => intro i a b; omega
  | succ t ih =>
    intro i a b no
    have step : dlog p r (t+1) i (2^i % p) =
        (Bool.rec (dlog p r t (i+1) (2^(i+1) % p)) i (Nat.beq (2^i % p) r) : ℕ) := by
      have e : Nat.mod (Nat.mul 2 (2^i % p)) p = 2^(i+1) % p := by
        change 2 * (2^i % p) % p = _
        rw [Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.pow_succ']
      rw [← e]
      rfl
    rw [step]
    rcases Nat.lt_or_eq_of_le a with lt|e
    · have : Nat.beq (2^i % p) r = false := by
        cases c : Nat.beq (2^i % p) r
        · rfl
        · exact (no i le_rfl lt (Nat.eq_of_beq_eq_true c)).elim
      rw [this]
      exact ih (i+1) lt (by omega) fun k c d => no k (by omega) d
    · subst e
      rw [hj]
      have : Nat.beq r r = true := Nat.beq_refl r
      rw [this]

theorem s_log (h : Small q sq p g nu) (i : ℕ) (hi : i < 3*(2*(q+1))) : dlog p (2^i % p) p 0 1 = i := by
  have large := h.large
  have one : 2^0 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have := dlog_ok (p := p) (r := 2^i % p) (j := i) rfl p 0 (Nat.zero_le _) (by omega) ?_
  · rwa [one] at this
  · intro k _ lt e
    have d := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide) lt.le)).mp e
    have s : 2^i - 2^k = 2^k * (2^(i-k) - 1) := by
      rw [Nat.mul_sub,← pow_add,Nat.add_sub_cancel' lt.le,Nat.mul_one]
    rw [s] at d
    have c : p ∣ 2^(i-k) - 1 := (Nat.Coprime.pow_right k h.odd.symm).dvd_of_dvd_mul_left d
    have t := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := i-k))).mpr c
    refine h.dist (i-k) (by omega) (by omega) ?_
    have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    exact (show 2^(i-k) % p = 1 % p from t.symm).trans this

/-! ### The three start words -/

theorem all_bit {n a j : ℕ} (lt : j < n) : ((2^n-1) ^^^ a).testBit j = !a.testBit j := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [lt]

theorem row_inf (h : Small q sq p g nu) (u : W q) : (nbr q sq q).testBit (num u) = mat sq (inf q) u :=
  s_rows h (inf q) u

theorem row_zero (h : Small q sq p g nu) (u : W q) : (nbr q sq 0).testBit (num u) = mat sq (Double.zero q) u := by
  have e : num (Double.zero q) = 0 := by simp [num]
  rw [← s_rows h,e]

theorem num_one (h : Small q sq p g nu) : num (one q) = q+2 := by
  have : 1 % q = 1 := Nat.mod_eq_of_lt (by have := h.two; omega)
  simp only [num,Fin.val_ofNat,this,ite_true]
  omega

theorem row_one (h : Small q sq p g nu) (u : W q) : (nbr q sq (q+2)).testBit (num u) = mat sq (one q) u := by
  rw [← s_rows h,num_one h]

/-- The points joined to neither ∞ nor 0, without (1,true). -/
theorem far_bit (h : Small q sq p g nu) {u : W q} (a : mat sq (inf q) u = false) (b : mat sq (Double.zero q) u = false)
    (c : u ≠ one q) : (((2^(2*(q+1))-1) ^^^ (nbr q sq q ||| nbr q sq 0)) &&&
      ((2^(2*(q+1))-1) ^^^ 2^(q+2))).testBit (num u) = true := by
  have ne : q+2 ≠ num u := fun e => c (num_inj (e.symm.trans (num_one h).symm))
  rw [Nat.testBit_and,all_bit (num_lt u),all_bit (num_lt u),Nat.testBit_or,row_inf h,row_zero h,a,b,Nat.testBit_two_pow]
  simp [ne]

theorem and_bit {a b j : ℕ} (x : a.testBit j = true) (y : b.testBit j = true) : (a &&& b).testBit j = true := by
  rw [Nat.testBit_and,x,y]
  rfl

theorem shift_bit {a n j : ℕ} (x : a.testBit j = true) : (a <<< n).testBit (n + j) = true := by
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,x]
  simp

theorem facts_of_small (h : Small q sq p g nu) : Facts q sq p nu where
  neg := s_neg h
  scale := s_scale h
  inv := h.inv
  twist := s_twist h
  zero := s_zero h
  turn1 := h.turn1
  turn2 := s_turn2 h
  rff i j x y := s_rows h (some x,i) (some y,j)
  rfn i j x := by rw [s_rows h]; rfl
  rnf i j y := by rw [s_rows h]; rfl
  rnn i j := by rw [s_rows h]; rfl
  log := s_log h
  st0 u a b c := by
    simp only [start,Nat.testBit_or,Nat.testBit_and,all_bit (num_lt u),row_inf h,row_zero h,row_one h,a,b,c]
    simp
  st1 u a b c := by
    have ne : u ≠ one q := by
      rintro rfl
      simp [mat,link] at c
    have := far_bit h a b ne
    simp only [start]
    rw [Nat.testBit_or,Nat.testBit_or,shift_bit (and_bit this ((row_one h u).trans c))]
    simp
  st2 u a b c _ _ ne := by
    have := far_bit h a b ne
    simp only [start]
    rw [Nat.testBit_or,shift_bit (n := 2*(2*(q+1))) (and_bit this (by rw [all_bit (num_lt u),row_one h,c]; rfl))]
    simp
  stK u a b := by
    rw [startK,Nat.testBit_and,row_inf h,row_zero h,a,b]
    rfl

theorem factsE_of_small (h : Small q sq p g nu) : FactsE q sq where
  e0 u a b c := by
    simp only [startE,Nat.testBit_or,Nat.testBit_and,all_bit (num_lt u),row_inf h,row_zero h,row_one h,a,b,c]
    simp
  e1 u a b c _ _ ne := by
    have := far_bit h a b ne
    simp only [startE]
    rw [Nat.testBit_or,shift_bit (and_bit this (by rw [all_bit (num_lt u),row_one h,c]; rfl))]
    simp

end Copies.Double
