/- Finite sets of natural numbers as numbers: `word d S` has the digit 1 in base 2^d at the places i ∈ S and the digit 0 elsewhere.
   With d ≥ 2 the kernel can intersect two sets, turn a set around modulo N and count its elements with single operations on natural
   numbers:  a turn is a multiplication modulo 2^(dN)-1, the number of elements is the remainder modulo 2^d-1. -/
import RamseyCopies.SearchOk
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Copies.Wheel
open Finset Search

/-- The number with the digit 1 at the places of S and 0 elsewhere, in base 2^d. -/
def word (d : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^(d*i)

variable {d : ℕ}

theorem word_lt (hd : 0 < d) {a : ℕ} (S : Finset ℕ) (h : ∀ i ∈ S, i < a) : word d S < 2^(d*a) := by
  induction S using Finset.induction_on_max generalizing a with
  | empty => simp [word]
  | insert b S hb ih =>
    have nb : b ∉ S := fun m => lt_irrefl _ (hb b m)
    have e : word d (insert b S) = 2^(d*b) + word d S := sum_insert nb
    have h1 := ih hb
    have h2 : 2^(d*b) * 2 ≤ 2^(d*a) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) ((Nat.mul_lt_mul_left hd).mpr (h b (mem_insert_self b S)))
    omega

theorem word_bit (hd : 0 < d) (S : Finset ℕ) (n : ℕ) : (word d S).testBit n = decide (d ∣ n ∧ n/d ∈ S) := by
  induction S using Finset.induction_on_max with
  | empty => simp [word]
  | insert b S hb ih =>
    have nb : b ∉ S := fun m => lt_irrefl _ (hb b m)
    have e : word d (insert b S) = 2^(d*b) + word d S := sum_insert nb
    have lt := word_lt hd S hb
    rw [e]
    rcases lt_trichotomy n (d*b) with c|c|c
    · rw [Nat.testBit_two_pow_add_gt c,ih]
      have : n/d ≠ b := (Nat.div_lt_of_lt_mul c).ne
      simp [mem_insert,this]
    · subst c
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]
      simp [Nat.mul_div_cancel_left _ hd]
    · have big : 2^(d*b) + word d S < 2^n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show d*b+1 ≤ n by omega)
        rw [pow_succ] at this
        omega
      rw [Nat.testBit_lt_two_pow big]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨m,rfl⟩,hm⟩
      rw [Nat.mul_div_cancel_left _ hd,mem_insert] at hm
      have : m ≤ b := by
        rcases hm with rfl|hm
        · exact le_rfl
        · exact (hb m hm).le
      have := Nat.mul_le_mul_left d this
      omega

theorem word_digit (hd : 0 < d) (S : Finset ℕ) (i : ℕ) : (word d S).testBit (d*i) = decide (i ∈ S) := by
  rw [word_bit hd]
  simp [Nat.mul_div_cancel_left _ hd]

/-- A number and a word: the word of the common digits. -/
theorem land_word (hd : 0 < d) (X : ℕ) (T : Finset ℕ) :
    Nat.land X (word d T) = word d (T.filter fun i => X.testBit (d*i) = true) := by
  apply Nat.eq_of_testBit_eq
  intro n
  change (X &&& word d T).testBit n = _
  rw [Nat.testBit_and,word_bit hd,word_bit hd]
  by_cases a : d ∣ n
  · have e : d*(n/d) = n := Nat.mul_div_cancel' a
    by_cases c : n/d ∈ T <;> cases b : X.testBit n <;> simp [a,c,b,e]
  · simp [a]

theorem word_land (hd : 0 < d) (S T : Finset ℕ) : Nat.land (word d S) (word d T) = word d (S ∩ T) := by
  apply Nat.eq_of_testBit_eq
  intro n
  change (word d S &&& word d T).testBit n = _
  rw [Nat.testBit_and,word_bit hd,word_bit hd,word_bit hd]
  by_cases a : d ∣ n <;> by_cases b : n/d ∈ S <;> by_cases c : n/d ∈ T <;> simp [a,b,c]

theorem word_xor (hd : 0 < d) {S T : Finset ℕ} (sub : T ⊆ S) : Nat.xor (word d S) (word d T) = word d (S \ T) := by
  apply Nat.eq_of_testBit_eq
  intro n
  change (word d S ^^^ word d T).testBit n = _
  rw [Nat.testBit_xor,word_bit hd,word_bit hd,word_bit hd]
  have := @sub (n/d)
  by_cases a : d ∣ n <;> by_cases b : n/d ∈ S <;> by_cases c : n/d ∈ T <;> simp_all

theorem word_clr (hd : 0 < d) {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (least : ∀ i ∈ S, x ≤ i) :
    clr (word d S) = word d (S.erase x) ∧ Nat.xor (word d S) (clr (word d S)) = 2^(d*x) := by
  have low : (word d S).testBit (d*x) = true := by
    rw [word_digit hd]
    exact decide_eq_true hx
  have l2 : ∀ j, (word d S).testBit j = true → d*x ≤ j := by
    intro j hj
    rw [word_bit hd,decide_eq_true_iff] at hj
    obtain ⟨⟨m,rfl⟩,hm⟩ := hj
    rw [Nat.mul_div_cancel_left _ hd] at hm
    exact Nat.mul_le_mul_left d (least m hm)
  have e : word d S ^^^ clr (word d S) = 2^(d*x) := clr_xor low l2
  refine ⟨?_,e⟩
  have one : word d {x} = 2^(d*x) := by simp [word]
  have : clr (word d S) = word d S ^^^ 2^(d*x) := by rw [← e,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [this,← one]
  exact (word_xor hd (singleton_subset_iff.mpr hx)).trans (by rw [sdiff_singleton_eq_erase])

theorem word_zero (hd : 0 < d) (S : Finset ℕ) : Nat.beq (word d S) 0 = decide (S = ∅) := by
  by_cases c : S = ∅
  · subst c
    simp [word]
  · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr c
    have : word d S ≠ 0 := by
      intro e
      have := word_digit hd S x
      rw [e,Nat.zero_testBit] at this
      simp [hx] at this
    have : Nat.beq (word d S) 0 = false := by
      rw [← Bool.not_eq_true]
      exact fun h => this (Nat.eq_of_beq_eq_true h)
    simp [this,c]

/-! ### Turning around -/

/-- S moved by x modulo N. -/
def spin (N x : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun i => (i+x) % N

theorem spin_sub {N : ℕ} (hN : 0 < N) (x : ℕ) (S : Finset ℕ) : spin N x S ⊆ range N := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mod_lt _ hN)

theorem one_mod (n : ℕ) : 2^n ≡ 1 [MOD 2^n-1] :=
  ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl).symm

theorem word_spin (hd : 2 ≤ d) {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : S ⊆ range N) (x : ℕ) :
    Nat.mod (Nat.mul (word d S) (2^(d*x))) (2^(d*N)-1) = word d (spin N x S) := by
  have inj : Set.InjOn (fun i => (i+x) % N) S := by
    intro i hi j hj e
    have a := mem_range.mp (hS hi)
    have b := mem_range.mp (hS hj)
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' x (show i+x ≡ j+x [MOD N] from e)) a b
  have small : word d (spin N x S) < 2^(d*N)-1 := by
    have lt := word_lt (d := d) (by omega) (a := N) (spin N x S) fun i hi => mem_range.mp (spin_sub hN x S hi)
    have ne : word d (spin N x S) ≠ 2^(d*N)-1 := by
      intro e
      have := congrArg (fun y => y.testBit 1) e
      simp only [word_bit (show 0 < d by omega),Nat.testBit_two_pow_sub_one] at this
      have h1 : ¬d ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
      have h2 : 1 < d*N := lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left d hN)
      simp [h1,h2] at this
    omega
  change (word d S * 2^(d*x)) % (2^(d*N)-1) = _
  rw [← Nat.mod_eq_of_lt small]
  unfold word spin
  rw [sum_image inj,sum_mul,sum_nat_mod,sum_nat_mod (s := S) (f := fun i => 2^(d*((i+x) % N)))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have e : 2^(d*i) * 2^(d*x) = (2^(d*N))^((i+x)/N) * 2^(d*((i+x) % N)) := by
    rw [← pow_add,← pow_mul,← pow_add]
    congr 1
    calc d*i+d*x = d*(i+x) := by ring
      _ = d*(N*((i+x)/N) + (i+x) % N) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  rw [e]
  have := ((one_mod (d*N)).pow ((i+x)/N)).mul_right (2^(d*((i+x) % N)))
  rwa [one_pow,one_mul] at this

/-! ### Counting -/

theorem word_mod (S : Finset ℕ) : word d S ≡ S.card [MOD 2^d-1] := by
  unfold word Nat.ModEq
  rw [card_eq_sum_ones,sum_nat_mod,sum_nat_mod (s := S) (f := fun _ => 1)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have := (one_mod d).pow i
  rwa [one_pow,← pow_mul] at this

theorem count1 (S : Finset ℕ) (small : S.card < 2^d-1) : Nat.mod (word d S) (2^d-1) = S.card :=
  Eq.trans (show word d S % (2^d-1) = S.card % (2^d-1) from word_mod S) (Nat.mod_eq_of_lt small)

theorem count2 (S T : Finset ℕ) (small : S.card + T.card < 2^d-1) :
    Nat.mod (Nat.add (word d S) (word d T)) (2^d-1) = S.card + T.card :=
  Eq.trans (show (word d S + word d T) % (2^d-1) = (S.card + T.card) % (2^d-1) from (word_mod S).add (word_mod T)) (Nat.mod_eq_of_lt small)

/-! ### Making words -/

/-- The word of all j < N with c j. -/
noncomputable def mk (d : ℕ) (c : ℕ → Bool) (N : ℕ) : ℕ :=
  Nat.rec 0 (fun j a => Bool.rec a (Nat.add a (2^(d*j))) (c j)) N

theorem mk_word (d : ℕ) (c : ℕ → Bool) (N : ℕ) : mk d c N = word d ((range N).filter fun j => c j = true) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have e : mk d c (N+1) = if c N = true then mk d c N + 2^(d*N) else mk d c N := by
      change (Bool.rec _ _ (c N) : ℕ) = _
      cases c N <;> rfl
    rw [e,range_add_one,filter_insert]
    split_ifs with h
    · have : word d (insert N ((range N).filter fun j => c j = true)) = 2^(d*N) + word d ((range N).filter fun j => c j = true) :=
        sum_insert (by simp)
      rw [this,ih,add_comm]
    · exact ih

end Copies.Wheel

#print axioms Copies.Wheel.word_spin
#print axioms Copies.Wheel.mk_word
