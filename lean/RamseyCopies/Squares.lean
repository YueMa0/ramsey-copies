/- The number whose bits are the nonzero squares mod q. -/
import RamseyCopies.Double

namespace Copies.Double

/-- The bits (j+1)² mod q, j < n. -/
def squares (q n : ℕ) : ℕ := Nat.rec 0 (fun j x => Nat.lor x (Nat.pow 2 (Nat.mod (Nat.mul (Nat.succ j) (Nat.succ j)) q))) n

theorem squares_bit (q n i : ℕ) : (squares q n).testBit i = true ↔ ∃ j < n, (j+1)*(j+1) % q = i := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    have e : squares q (n+1) = squares q n ||| 2^((n+1)*(n+1) % q) := rfl
    rw [e,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨j,l,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,l,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · exact Or.inl ⟨j,l,h⟩
      · exact Or.inr h

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem squares_spec {q sq : ℕ} [NeZero q] (e : squares q (q-1) = sq) (z : sq.testBit 0 = false) (i : Fin q) :
    qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin q, j*j = i := by
  change sq.testBit i.val = true ↔ _
  rw [← e,squares_bit]
  constructor
  · rintro ⟨j,l,h⟩
    refine ⟨?_,⟨j+1,by omega⟩,Fin.ext h⟩
    rintro rfl
    have : (squares q (q-1)).testBit 0 = true := (squares_bit q (q-1) 0).mpr ⟨j,l,h⟩
    rw [e,z] at this
    exact Bool.noConfusion this
  · rintro ⟨ne,j,h⟩
    have pos : j.val ≠ 0 := by
      intro c
      apply ne
      rw [← h]
      apply Fin.ext
      change j.val*j.val % q = _
      rw [c,Fin.val_zero]
      simp
    refine ⟨j.val-1,by omega,?_⟩
    rw [show j.val-1+1 = j.val by omega,← h]
    rfl

end Copies.Double

#print axioms Copies.Double.squares_spec
