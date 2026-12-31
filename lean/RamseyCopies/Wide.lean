/- The conditions of `Small` from a table of logarithms with digits of any width b: for primes above 1024 the exponents need more than
   ten bits. -/
import RamseyCopies.Setup

namespace Copies.Double
open Finset Search

variable {q sq p g : ℕ} [NeZero q] {nu : Fin q}

/-- The digit x of L in base 2^b: the exponent k with g^k = x. -/
def logAt (b L : ℕ) (x : Fin q) : ℕ := (L >>> (b*x.val)) % 2^b

/-- `Logs` with digits of b bits. -/
structure LogsAt (b q sq p g L : ℕ) [NeZero q] (nu : Fin q) : Prop where
  small : sq < 2^q
  even : 2 ∣ q-1
  two : 2 < q
  zero : sq.testBit 0 = false
  per : g^(q-1) % q = 1
  pow : ∀ k < q-1, g^k % q ≠ 0 ∧ sq.testBit (g^k % q) = (k % 2 == 0)
  log : ∀ x : Fin q, x ≠ 0 → logAt b L x < q-1 ∧ g^(logAt b L x) % q = x.val
  minus : qr sq (-Fin.ofNat q 1) = true ∧ -Fin.ofNat q 1 ≠ 0
  non : nu ≠ 0 ∧ qr sq nu = false
  inv : ∀ t : Fin q, qr sq t = true → qr sq (-turn t) = true ∧ -turn t * t = Fin.ofNat q 1
  turn1 : ∀ x : Fin q, x ≠ 0 → turn x ≠ 0 ∧ turn (turn x) = x ∧ qr sq (turn x) = qr sq x
  turn3 : ∀ x : Fin q, x ≠ 0 → turn x * x = -Fin.ofNat q 1
  odd : Nat.Coprime 2 p
  dist : noOne p (3*(2*(q+1))) = true
  large : 3*(2*(q+1)) ≤ p

theorem small_of_logs_at {b L : ℕ} (h : LogsAt b q sq p g L nu) : Small q sq p g nu where
  small := h.small
  even := h.even
  two := h.two
  zero := h.zero
  per := h.per
  pow := h.pow
  onto x hx := ⟨_,(h.log x hx).1,(h.log x hx).2⟩
  minus := h.minus
  non := h.non
  inv t ht := ⟨_,(h.inv t ht).1,(h.inv t ht).2⟩
  turn1 := h.turn1
  turn3 := h.turn3
  odd := h.odd
  dist d a b := noOne_ok h.dist d (Nat.le_of_lt a) b
  large := h.large

end Copies.Double

#print axioms Copies.Double.small_of_logs_at
