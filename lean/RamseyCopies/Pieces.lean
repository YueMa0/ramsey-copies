/- A long search is cut into pieces along its first chosen bit.  Every piece is checked in a module of its own, and the
   pieces together give the statement about `run` that the rest of the proof uses. -/
import RamseyCopies.SearchOk

namespace Copies.Search
open Finset

/-- As `loop`, but it also stops when X has no bit in common with `low`. -/
def loopTo (p low : ℕ) (g : ℕ → ℕ → Bool) (t : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ f X Y =>
      Bool.rec
        (Bool.rec
          ((fun X' => Bool.rec false (f X' (clr Y))
            (Nat.rec (g 0 X') (fun r _ => g (Nat.succ r) X') (Nat.mod (Nat.xor X X') p) : Bool)) (clr X))
          true (Nat.beq (Nat.land X low) 0))
        true (Nat.beq Y 0)) t

/-- X without its bits below a. -/
def cut (a X : ℕ) : ℕ := (X >>> a) <<< a

/-- One step of the search of `run`: the bit with 2^i = r is chosen and X' holds the bits above i. -/
def next (q sq p k r X' : ℕ) : Bool :=
  srch p (fun r => shiftOf (2*(q+1)) (dlog p r p 0 1)) (fun r => maskOf (2*(q+1)) (nbr q sq) (dlog p r p 0 1)) k
    (Nat.land (Nat.lor X' (Nat.shiftRight X' (shiftOf (2*(q+1)) (dlog p r p 0 1))))
      (maskOf (2*(q+1)) (nbr q sq) (dlog p r p 0 1)))

/-- The part of the search `run q sq p (k+1) X` whose first bit lies in [a,b), for at most t-1 first bits. -/
def piece (q sq p k X a b t : ℕ) : Bool :=
  loopTo p (2^b-1) (next q sq p k) t (cut a X) (clrs k (cut a X))

/-- The part of the search whose first bit is at least a. -/
def Rest (q sq p k X a t : ℕ) : Prop := loop p (next q sq p k) t (cut a X) (clrs k (cut a X)) = true

/-! ### The loop -/

theorem loop_iff (p : ℕ) (g : ℕ → ℕ → Bool) (t X Y : ℕ) : loop p g (t+1) X Y = true ↔
    Y = 0 ∨ g ((X ^^^ clr X) % p) (clr X) = true ∧ loop p g t (clr X) (clr Y) = true := by
  refine ⟨loop_succ p g t X Y,fun h => ?_⟩
  have e : ∀ r, (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) r : Bool) = g r (clr X) :=
    fun r => by cases r <;> rfl
  change (Bool.rec (Bool.rec false (loop p g t (clr X) (clr Y))
    (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) (Nat.mod (Nat.xor X (clr X)) p) : Bool))
    true (Nat.beq Y 0) : Bool) = true
  rw [e]
  rcases h with z|⟨a,b⟩
  · rw [z]
    rfl
  · cases c : Nat.beq Y 0
    · change (Bool.rec false (loop p g t (clr X) (clr Y)) (g ((X ^^^ clr X) % p) (clr X)) : Bool) = true
      rw [a]
      exact b
    · rfl

theorem loopTo_succ (p low : ℕ) (g : ℕ → ℕ → Bool) (t X Y : ℕ) (h : loopTo p low g (t+1) X Y = true) :
    Y = 0 ∨ X &&& low = 0 ∨ g ((X ^^^ clr X) % p) (clr X) = true ∧ loopTo p low g t (clr X) (clr Y) = true := by
  have e : ∀ r, (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) r : Bool) = g r (clr X) :=
    fun r => by cases r <;> rfl
  change (Bool.rec (Bool.rec (Bool.rec false (loopTo p low g t (clr X) (clr Y))
    (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) (Nat.mod (Nat.xor X (clr X)) p) : Bool))
    true (Nat.beq (X &&& low) 0)) true (Nat.beq Y 0) : Bool) = true at h
  rw [e] at h
  cases b : Nat.beq Y 0
  · right
    rw [b] at h
    cases d : Nat.beq (X &&& low) 0
    · right
      rw [d] at h
      change (Bool.rec false (loopTo p low g t (clr X) (clr Y)) (g ((X ^^^ clr X) % p) (clr X)) : Bool) = true at h
      cases c : g ((X ^^^ clr X) % p) (clr X)
      · rw [c] at h
        cases h
      · rw [c] at h
        exact ⟨rfl,h⟩
    · left
      exact Nat.eq_of_beq_eq_true d
  · left
    exact Nat.eq_of_beq_eq_true b

theorem loop_more {p : ℕ} {g : ℕ → ℕ → Bool} (m t : ℕ) : ∀ X Y, loop p g t X Y = true → loop p g (t+m) X Y = true := by
  induction t with
  | zero => intro X Y h; cases h
  | succ t ih =>
    intro X Y h
    rw [Nat.add_right_comm]
    exact (loop_iff ..).mpr (((loop_iff ..).mp h).imp_right fun ⟨a,b⟩ => ⟨a,ih _ _ b⟩)

/-! ### Cutting -/

theorem cut_bit (a X j : ℕ) : (cut a X).testBit j = (decide (a ≤ j) && X.testBit j) := by
  unfold cut
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : a ≤ j
  · simp [h,Nat.add_sub_cancel' h]
  · simp [h]

theorem cut_zero (X : ℕ) : cut 0 X = X := rfl

theorem cut_cut {a b : ℕ} (h : a ≤ b) (X : ℕ) : cut b (cut a X) = cut b X := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cut_bit,cut_bit,cut_bit]
  by_cases c : b ≤ j
  · simp [c,h.trans c]
  · simp [c]

/-- Nothing is lost when no bit of X lies below a. -/
theorem cut_self {a X : ℕ} (h : X &&& (2^a-1) = 0) : cut a X = X := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cut_bit]
  by_cases c : a ≤ j
  · simp [c]
  · have := Nat.testBit_and X (2^a-1) j
    rw [h,Nat.testBit_two_pow_sub_one] at this
    simp only [Nat.zero_testBit,show j < a by omega,decide_true,Bool.and_true] at this
    simp [c,← this]

/-- When X has a bit below a, its lowest bit is below a. -/
theorem cut_clr {a X : ℕ} (h : X &&& (2^a-1) ≠ 0) : cut a (clr X) = cut a X := by
  obtain ⟨i,hi,_⟩ := lowest h
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at hi
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cut_bit,cut_bit]
  by_cases c : a ≤ j
  · have : (clr X).testBit j = X.testBit j := by
      cases d : X.testBit j
      · by_contra e
        rw [clr_sub (by simpa using e)] at d
        cases d
      · exact (testBit_clr d).mpr ⟨i,by omega,hi.1⟩
    rw [this]
  · simp [c]

/-! ### Gluing -/

theorem loopTo_loop {p a k s : ℕ} {g : ℕ → ℕ → Bool} (t : ℕ) : ∀ X, loopTo p (2^a-1) g t X (clrs k X) = true →
    loop p g s (cut a X) (clrs k (cut a X)) = true → loop p g (t+s) X (clrs k X) = true := by
  induction t with
  | zero => intro X h; cases h
  | succ t ih =>
    intro X h r
    rw [Nat.add_right_comm]
    rcases loopTo_succ p _ g t X _ h with z|z|⟨b,c⟩
    · exact (loop_iff ..).mpr (Or.inl z)
    · rw [cut_self z] at r
      have := loop_more (t+1) s X _ r
      rwa [show s+(t+1) = t+s+1 by omega] at this
    · by_cases z : X &&& (2^a-1) = 0
      · rw [cut_self z] at r
        have := loop_more (t+1) s X _ r
        rwa [show s+(t+1) = t+s+1 by omega] at this
      refine (loop_iff ..).mpr (Or.inr ⟨b,?_⟩)
      rw [clrs_clr] at c ⊢
      exact ih _ c (by rwa [cut_clr z])

variable {q sq p k X a b s t : ℕ}

/-- A piece and the rest behind it. -/
theorem Rest.glue (h : piece q sq p k X a b t = true) (r : Rest q sq p k X b s) (ab : a ≤ b) :
    Rest q sq p k X a (t+s) :=
  loopTo_loop t (cut a X) h (by rw [cut_cut ab]; exact r)

/-- Behind the last bit nothing is left. -/
theorem Rest.last (h : cut a X = 0) : Rest q sq p k X a 1 := by
  have z : ∀ k, clrs k 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  unfold Rest
  rw [h,z]
  exact (loop_iff ..).mpr (Or.inl rfl)

/-- All pieces together are the search. -/
theorem Rest.run (r : Rest q sq p k X 0 s) (le : s ≤ p) : run q sq p (k+1) X = true := by
  have := loop_more (p-s) s _ _ r
  rw [Nat.add_sub_cancel' le] at this
  exact this

end Copies.Search

#print axioms Copies.Search.Rest.run
