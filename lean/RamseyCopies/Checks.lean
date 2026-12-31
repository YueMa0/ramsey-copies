/- The long checks of Rings.lean and Turns.lean as loops with the arithmetic of the kernel only, without type classes. -/
import RamseyCopies.Turns

namespace Copies.Rings
open Spaced

/-- p i for all i < n. -/
def every (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i x => Bool.rec false x (p i)) n

theorem every_ok {n : ℕ} {p : ℕ → Bool} (h : every n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i l; omega
  | succ n ih =>
    have h : (Bool.rec false (every n p) (p n) : Bool) = true := h
    cases c : p n with
    | false =>
      rw [c] at h
      exact Bool.noConfusion h
    | true =>
      rw [c] at h
      intro i l
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact ih h i l
      · exact c

/-- The digit that `hit` looks at. -/
def digit (s k r : ℕ) (B : ℕ → ℕ) (t u : ℕ) : ℕ :=
  Nat.land 1 (Nat.shiftRight (B (Nat.mod t k))
    (Nat.mul s (Nat.add (Nat.mod u k) (Nat.mul k (Nat.mod (Nat.sub (Nat.add (Nat.div u k) r) (Nat.div t k)) r)))))

theorem hit_digit (s k r : ℕ) (B : ℕ → ℕ) (t u : ℕ) : hit s k r B t u = (digit s k r B t u != 0) := rfl

variable {s k r l : ℕ} {B π c cl : ℕ → ℕ}

theorem rows_ok (room : Room s (k*r)) (hk : 0 < k) (hr : 0 < r) (small : every k (fun o => Nat.ble (Nat.succ (B o)) (2^(s*(k*r)))) = true)
    (sym : every k (fun o => every (k*r) fun u => Nat.beq (digit s k r B o u) (digit s k r B u o)) = true) : Rows s k r B where
  room := room
  kpos := hk
  rpos := hr
  small o ho := Nat.le_of_ble_eq_true (every_ok small o ho)
  sym o ho u hu := by rw [hit_digit,hit_digit,Nat.eq_of_beq_eq_true (every_ok (every_ok sym o ho) u hu)]

theorem turn_hit (h : every k (fun o => every (k*r) fun u =>
      Nat.beq (digit s k r B (turn k r l π c o) (turn k r l π c u)) (digit s k r B o u)) = true) :
    ∀ o < k, ∀ u < k*r, hit s k r B (turn k r l π c o) (turn k r l π c u) = hit s k r B o u :=
  fun o ho u hu => by rw [hit_digit,hit_digit,Nat.eq_of_beq_eq_true (every_ok (every_ok h o ho) u hu)]

end Copies.Rings

#print axioms Copies.Rings.rows_ok
#print axioms Copies.Rings.turn_hit
