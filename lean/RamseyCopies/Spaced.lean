/- Sets of small numbers ("slots") as natural numbers with one bit for every slot, at distance s: the slot t is the bit s*t.
   With this distance the kernel gets what a search needs from a few accelerated operations.  For the number X of a set S of
   slots below T, where T < d = 2^s-1:
     |S| = X mod d,
     gcd X 2^(sT) = 2^(st) for the least element t of S,   2^(st) mod d^2 = t*d + 1. -/
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

namespace Copies.Spaced
open Finset

/-- The number of a set of slots. -/
def enc (s : ℕ) (S : Finset ℕ) : ℕ := ∑ t ∈ S, 2^(s*t)

theorem enc_insert {s t : ℕ} {S : Finset ℕ} (h : t ∉ S) : enc s (insert t S) = 2^(s*t) + enc s S := by
  simp [enc,sum_insert h]

theorem enc_lt {s : ℕ} (hs : 0 < s) (S : Finset ℕ) : ∀ {T : ℕ}, (∀ t ∈ S, t < T) → enc s S < 2^(s*T) := by
  induction S using Finset.induction_on_max with
  | empty => intro T _; simp [enc]
  | insert a S lt ih =>
    intro T hT
    have na : a ∉ S := fun m => lt_irrefl a (lt a m)
    rw [enc_insert na]
    have x := ih (T := a) lt
    have y : 2^(s*a) + 2^(s*a) ≤ 2^(s*T) := by
      rw [← two_mul,← pow_succ']
      refine Nat.pow_le_pow_right (by decide) ?_
      have := Nat.mul_le_mul_left s (show a+1 ≤ T from hT a (mem_insert_self a S))
      rw [Nat.mul_add] at this
      omega
    omega

theorem two_powers {s a i x : ℕ} (hx : x < 2^(s*a)) (l : s*a < i) : 2^(s*a) + x < 2^i := by
  have : 2^(s*a) + 2^(s*a) ≤ 2^i := by
    rw [← two_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) l
  omega

theorem enc_bit {s : ℕ} (hs : 0 < s) (S : Finset ℕ) (t : ℕ) : (enc s S).testBit (s*t) = decide (t ∈ S) := by
  induction S using Finset.induction_on_max with
  | empty => simp [enc]
  | insert a S lt ih =>
    have na : a ∉ S := fun m => lt_irrefl a (lt a m)
    have x := enc_lt hs S lt
    rw [enc_insert na]
    rcases lt_trichotomy t a with l|rfl|l
    · rw [Nat.testBit_two_pow_add_gt (Nat.mul_lt_mul_of_pos_left l hs),ih]
      simp [l.ne]
    · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow x]
      simp
    · rw [Nat.testBit_lt_two_pow (two_powers x (Nat.mul_lt_mul_of_pos_left l hs))]
      have : t ∉ S := fun m => absurd (lt t m) (by omega)
      simp [this,l.ne']

theorem bit_enc {s : ℕ} (hs : 0 < s) (S : Finset ℕ) {i : ℕ} (h : (enc s S).testBit i = true) : ∃ t ∈ S, i = s*t := by
  induction S using Finset.induction_on_max with
  | empty => simp [enc] at h
  | insert a S lt ih =>
    have na : a ∉ S := fun m => lt_irrefl a (lt a m)
    have x := enc_lt hs S lt
    rw [enc_insert na] at h
    rcases lt_trichotomy i (s*a) with l|e|l
    · rw [Nat.testBit_two_pow_add_gt l] at h
      obtain ⟨t,m,e⟩ := ih h
      exact ⟨t,mem_insert_of_mem m,e⟩
    · exact ⟨a,mem_insert_self a S,e⟩
    · rw [Nat.testBit_lt_two_pow (two_powers x l)] at h
      cases h

/-- A number whose bits are the multiples of s given by S is the number of S. -/
theorem eq_enc {s X : ℕ} (hs : 0 < s) {S : Finset ℕ} (h1 : ∀ i, X.testBit i = true → ∃ t, i = s*t)
    (h2 : ∀ t, X.testBit (s*t) = decide (t ∈ S)) : X = enc s S := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases m : ∃ t, i = s*t
  · obtain ⟨t,rfl⟩ := m
    rw [h2,enc_bit hs]
  · have a : X.testBit i = false := by
      by_contra c
      exact m (h1 i (by simpa using c))
    have b : (enc s S).testBit i = false := by
      by_contra c
      obtain ⟨t,_,e⟩ := bit_enc hs S (by simpa using c)
      exact m ⟨t,e⟩
    rw [a,b]

/-! ### Operations -/

theorem land_enc {s : ℕ} (hs : 0 < s) (S : Finset ℕ) (m : ℕ) :
    Nat.land (enc s S) m = enc s (S.filter fun t => m.testBit (s*t) = true) := by
  refine eq_enc hs (fun i h => ?_) fun t => ?_
  · have h : (enc s S &&& m).testBit i = true := h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,_,e⟩ := bit_enc hs S h.1
    exact ⟨t,e⟩
  · change (enc s S &&& m).testBit (s*t) = _
    rw [Nat.testBit_and,enc_bit hs]
    by_cases a : t ∈ S <;> simp [a]

/-- The slots of S, and those of them that are at least h also moved down by h. -/
def doubled (h : ℕ) (S : Finset ℕ) : Finset ℕ := S ∪ (S.filter (h ≤ ·)).image (· - h)

theorem mem_doubled {h t : ℕ} {S : Finset ℕ} : t ∈ doubled h S ↔ t ∈ S ∨ h+t ∈ S := by
  simp only [doubled,mem_union,mem_image,mem_filter]
  constructor
  · rintro (a|⟨u,⟨a,b⟩,c⟩)
    · exact Or.inl a
    · right
      have : h+t = u := by omega
      rwa [this]
  · rintro (a|a)
    · exact Or.inl a
    · exact Or.inr ⟨h+t,⟨a,by omega⟩,by omega⟩

theorem lor_enc {s : ℕ} (hs : 0 < s) (S : Finset ℕ) (h : ℕ) :
    Nat.lor (enc s S) (Nat.shiftRight (enc s S) (s*h)) = enc s (doubled h S) := by
  refine eq_enc hs (fun i hi => ?_) fun t => ?_
  · have hi : (enc s S ||| (enc s S >>> (s*h))).testBit i = true := hi
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hi
    rcases hi with a|a
    · obtain ⟨t,_,e⟩ := bit_enc hs S a
      exact ⟨t,e⟩
    · obtain ⟨t,_,e⟩ := bit_enc hs S a
      refine ⟨t-h,?_⟩
      rw [Nat.mul_sub]
      omega
  · change (enc s S ||| (enc s S >>> (s*h))).testBit (s*t) = _
    rw [Nat.testBit_or,Nat.testBit_shiftRight,← Nat.mul_add,enc_bit hs,enc_bit hs]
    by_cases a : t ∈ S <;> by_cases b : h+t ∈ S <;> simp [a,b,mem_doubled]

theorem low_enc {s : ℕ} (hs : 0 < s) (S : Finset ℕ) (m : ℕ) :
    Nat.mod (enc s S) (2^(s*m)) = enc s (S.filter (· < m)) := by
  refine eq_enc hs (fun i h => ?_) fun t => ?_
  · have h : (enc s S % 2^(s*m)).testBit i = true := h
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
    obtain ⟨t,_,e⟩ := bit_enc hs S h.2
    exact ⟨t,e⟩
  · change (enc s S % 2^(s*m)).testBit (s*t) = _
    rw [Nat.testBit_mod_two_pow,enc_bit hs]
    have : s*t < s*m ↔ t < m := Nat.mul_lt_mul_left hs
    by_cases a : t ∈ S <;> by_cases b : t < m <;> simp [a,b,this]

/-- The slots t < T with bit s*t of m; everything else in m is dropped. -/
def clean (s T m : ℕ) : ℕ := Nat.land (Nat.div (Nat.sub (2^(s*T)) 1) (Nat.sub (2^s) 1)) m

theorem clean_eq {s : ℕ} (hs : 0 < s) (T m : ℕ) :
    clean s T m = enc s ((range T).filter fun t => m.testBit (s*t) = true) := by
  have two : 2 ≤ 2^s := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
  have full : (2^(s*T)-1) / (2^s-1) = enc s (range T) := by
    rw [pow_mul,← Nat.geomSum_eq two]
    simp only [enc,pow_mul]
  unfold clean
  rw [← land_enc hs]
  exact congrArg (Nat.land · m) full

/-! ### Number of elements, least element -/

theorem enc_mod {s : ℕ} {S : Finset ℕ} (small : S.card < 2^s-1) : Nat.mod (enc s S) (2^s-1) = S.card := by
  have one : ∀ t, 2^(s*t) % (2^s-1) = 1 % (2^s-1) := by
    intro t
    have a : 1 ≡ 2^s [MOD 2^s-1] := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl
    have b := (a.symm).pow t
    rwa [one_pow,← pow_mul] at b
  change enc s S % (2^s-1) = S.card
  unfold enc
  rw [Finset.sum_nat_mod,sum_congr rfl fun t _ => one t,← Finset.sum_nat_mod,← card_eq_sum_ones,
    Nat.mod_eq_of_lt small]

theorem gcd_enc {s t T : ℕ} (hs : 0 < s) {S : Finset ℕ} (ht : t ∈ S) (min : ∀ u ∈ S, t ≤ u) (lt : t < T) :
    Nat.gcd (enc s S) (2^(s*T)) = 2^(s*t) := by
  obtain ⟨r,hr⟩ : ∃ r, enc s S = 2^(s*t) * (2*r+1) := by
    have a : enc s S = 2^(s*t) + enc s (S.erase t) := by
      rw [← enc_insert (notMem_erase t S),insert_erase ht]
    have d : 2^(s*t) * 2 ∣ enc s (S.erase t) := by
      refine Finset.dvd_sum fun u hu => ?_
      obtain ⟨ne,hu⟩ := mem_erase.mp hu
      have l : t+1 ≤ u := lt_of_le_of_ne (min u hu) (Ne.symm ne)
      have := Nat.mul_le_mul_left s l
      rw [Nat.mul_add] at this
      rw [← pow_succ]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨r,e⟩ := d
    exact ⟨r,by rw [a,e]; ring⟩
  obtain ⟨m,hm⟩ : ∃ m, s*T = s*t + m := ⟨s*T - s*t,by have := Nat.mul_le_mul_left s lt.le; omega⟩
  have odd : Nat.Coprime (2*r+1) (2^m) := Nat.Coprime.pow_right m (by simp)
  rw [hr,hm,pow_add,Nat.gcd_mul_left,odd,mul_one]

theorem key_enc {s t : ℕ} (lt : t+1 < 2^s-1) : 2^(s*t) % ((2^s-1)*(2^s-1)) = t*(2^s-1) + 1 := by
  obtain ⟨d,hd⟩ : ∃ d, 2^s = d+1 := ⟨2^s-1,by have := Nat.one_le_two_pow (n := s); omega⟩
  have lt : t+1 < d := by omega
  rw [pow_mul,hd,Nat.add_sub_cancel]
  have key : ∀ t, ∃ r, (d+1)^t = t*d + 1 + d*d*r := by
    intro t
    induction t with
    | zero => exact ⟨0,by ring⟩
    | succ t ih =>
      obtain ⟨r,e⟩ := ih
      exact ⟨t + r*(d+1),by rw [pow_succ,e]; ring⟩
  obtain ⟨r,e⟩ := key t
  have : (t+1)*d < d*d := Nat.mul_lt_mul_of_pos_right lt (by omega)
  rw [Nat.add_mul] at this
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-! ### The loop over the lowest slots -/

/-- For the j lowest slots t of X: `g n X'` with n = t*d, where d = 2^s-1, and X' = the slots of X above t.
`big` is 2^(sT) and `dd` is d^2. -/
noncomputable def each (big dd : ℕ) (g : ℕ → ℕ → Bool) (j : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true)
    (fun _ f X => Nat.rec false
      (fun n _ => Bool.rec false (f (Nat.sub X (Nat.gcd X big))) (g n (Nat.sub X (Nat.gcd X big))))
      (Nat.mod (Nat.gcd X big) dd)) j

/-- X without its j lowest slots. -/
noncomputable def skip (big : ℕ) (j : ℕ) : ℕ → ℕ :=
  Nat.rec (fun X => X) (fun _ f X => f (Nat.sub X (Nat.gcd X big))) j

theorem each_add (big dd : ℕ) (g : ℕ → ℕ → Bool) (a b : ℕ) : ∀ X,
    each big dd g a X = true → each big dd g b (skip big a X) = true → each big dd g (a+b) X = true := by
  induction a with
  | zero =>
    intro X _ h
    rw [Nat.zero_add]
    exact h
  | succ a ih =>
    intro X h1 h2
    rw [Nat.succ_add]
    change (Nat.rec false (fun n _ => Bool.rec false (each big dd g a (Nat.sub X (Nat.gcd X big)))
      (g n (Nat.sub X (Nat.gcd X big)))) (Nat.mod (Nat.gcd X big) dd) : Bool) = true at h1
    change (Nat.rec false (fun n _ => Bool.rec false (each big dd g (a+b) (Nat.sub X (Nat.gcd X big)))
      (g n (Nat.sub X (Nat.gcd X big)))) (Nat.mod (Nat.gcd X big) dd) : Bool) = true
    generalize Nat.mod (Nat.gcd X big) dd = r at h1 ⊢
    cases r with
    | zero => cases h1
    | succ n =>
      change (Bool.rec false (each big dd g a (Nat.sub X (Nat.gcd X big))) (g n (Nat.sub X (Nat.gcd X big))) : Bool) = true at h1
      change (Bool.rec false (each big dd g (a+b) (Nat.sub X (Nat.gcd X big))) (g n (Nat.sub X (Nat.gcd X big))) : Bool) = true
      cases c : g n (Nat.sub X (Nat.gcd X big))
      · rw [c] at h1
        cases h1
      · rw [c] at h1
        exact ih _ h1 h2

/-- The parts of a loop, from the last one to the first. -/
theorem each_skip {big dd : ℕ} {g : ℕ → ℕ → Bool} {a b c X : ℕ} (h1 : each big dd g b (skip big a X) = true)
    (h2 : each big dd g c (skip big (a+b) X) = true) : each big dd g (b+c) (skip big a X) = true := by
  refine each_add big dd g b c _ h1 ?_
  have e : ∀ a X, skip big b (skip big a X) = skip big (a+b) X := by
    intro a
    induction a with
    | zero => intro X; rw [Nat.zero_add]; rfl
    | succ a ih =>
      intro X
      rw [Nat.succ_add]
      exact ih _
  rwa [e]

variable {s T : ℕ}

/-- The sizes: T slots at distance s, one after the other. -/
structure Room (s T : ℕ) : Prop where
  pos : 0 < s
  lt : T < 2^s-1

theorem each_succ (rm : Room s T) {S : Finset ℕ} {j t : ℕ} {g : ℕ → ℕ → Bool} (sub : ∀ u ∈ S, u < T) (ht : t ∈ S)
    (min : ∀ u ∈ S, t ≤ u) (h : each (2^(s*T)) ((2^s-1)*(2^s-1)) g (j+1) (enc s S) = true) :
    g (t*(2^s-1)) (enc s (S.erase t)) = true ∧ each (2^(s*T)) ((2^s-1)*(2^s-1)) g j (enc s (S.erase t)) = true := by
  have e1 := gcd_enc rm.pos ht min (sub t ht)
  have e2 : Nat.mod (2^(s*t)) ((2^s-1)*(2^s-1)) = t*(2^s-1) + 1 :=
    key_enc (by have := sub t ht; have := rm.lt; omega)
  have e3 : Nat.sub (enc s S) (2^(s*t)) = enc s (S.erase t) := by
    have a : enc s S = 2^(s*t) + enc s (S.erase t) := by
      rw [← enc_insert (notMem_erase t S),insert_erase ht]
    change enc s S - 2^(s*t) = _
    omega
  change (Nat.rec false (fun n _ => Bool.rec false
    (each (2^(s*T)) ((2^s-1)*(2^s-1)) g j (Nat.sub (enc s S) (Nat.gcd (enc s S) (2^(s*T)))))
    (g n (Nat.sub (enc s S) (Nat.gcd (enc s S) (2^(s*T))))))
    (Nat.mod (Nat.gcd (enc s S) (2^(s*T))) ((2^s-1)*(2^s-1))) : Bool) = true at h
  rw [e1,e2,e3] at h
  change (Bool.rec false (each (2^(s*T)) ((2^s-1)*(2^s-1)) g j (enc s (S.erase t)))
    (g (t*(2^s-1)) (enc s (S.erase t))) : Bool) = true at h
  cases c : g (t*(2^s-1)) (enc s (S.erase t))
  · rw [c] at h
    cases h
  · rw [c] at h
    exact ⟨rfl,h⟩

/-- If the loop over j of at most j+m slots succeeds, `g` is true at every slot t with more than m slots from t on. -/
theorem each_ok (rm : Room s T) {g : ℕ → ℕ → Bool} (j : ℕ) : ∀ (S : Finset ℕ), (∀ u ∈ S, u < T) → ∀ m, S.card ≤ j+m →
    each (2^(s*T)) ((2^s-1)*(2^s-1)) g j (enc s S) = true → ∀ t ∈ S, m < (S.filter (t ≤ ·)).card →
    g (t*(2^s-1)) (enc s (S.filter (t < ·))) = true := by
  induction j with
  | zero =>
    intro S _ m card _ t _ big
    have := card_filter_le S (t ≤ ·)
    omega
  | succ j ih =>
    intro S sub m card h t ht big
    obtain ⟨a,ha,min⟩ := S.exists_min_image id ⟨t,ht⟩
    simp only [id] at min
    obtain ⟨h1,h2⟩ := each_succ rm sub ha min h
    by_cases e : a = t
    · subst e
      have : S.filter (a < ·) = S.erase a := by
        ext u
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun ⟨x,y⟩ => ⟨by omega,x⟩
        · exact fun ⟨x,y⟩ => ⟨y,lt_of_le_of_ne (min u y) (Ne.symm x)⟩
      rw [this]
      exact h1
    · have at' : a < t := lt_of_le_of_ne (min t ht) e
      have f1 : (S.erase a).filter (t ≤ ·) = S.filter (t ≤ ·) := by
        ext u
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun ⟨x,y⟩ => ⟨x.2,y⟩
        · exact fun ⟨x,y⟩ => ⟨⟨by omega,x⟩,y⟩
      have f2 : (S.erase a).filter (t < ·) = S.filter (t < ·) := by
        ext u
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun ⟨x,y⟩ => ⟨x.2,y⟩
        · exact fun ⟨x,y⟩ => ⟨⟨by omega,x⟩,y⟩
      have := ih (S.erase a) (fun u hu => sub u (mem_of_mem_erase hu)) m
        (by rw [card_erase_of_mem ha]; omega) h2 t (mem_erase.mpr ⟨Ne.symm e,ht⟩) (by rw [f1]; exact big)
      rwa [f2] at this

/-! ### The test before a level -/

/-- `child j Y` with j = |Y|+1-k, the number of slots that can be the first of k; true if there are fewer than k slots. -/
noncomputable def test (d : ℕ) (child : ℕ → ℕ → Bool) (k Y : ℕ) : Bool :=
  Nat.rec true (fun j _ => child (Nat.succ j) Y) (Nat.sub (Nat.succ (Nat.mod Y d)) k)

theorem test_split {child : ℕ → ℕ → Bool} {k : ℕ} {S : Finset ℕ} (small : S.card < 2^s-1)
    (h : test (2^s-1) child k (enc s S) = true) :
    S.card < k ∨ ∃ j, S.card + 1 = j + k ∧ child j (enc s S) = true := by
  unfold test at h
  rw [enc_mod small] at h
  have e : Nat.sub (Nat.succ S.card) k = S.card + 1 - k := rfl
  rw [e] at h
  cases c : S.card + 1 - k with
  | zero => left; omega
  | succ j =>
    right
    rw [c] at h
    exact ⟨j+1,by omega,h⟩

theorem card_room (rm : Room s T) {S : Finset ℕ} (sub : ∀ u ∈ S, u < T) : S.card < 2^s-1 := by
  have := card_le_card (show S ⊆ range T from fun u hu => mem_range.mpr (sub u hu))
  rw [card_range] at this
  exact lt_of_le_of_lt this rm.lt

end Copies.Spaced
