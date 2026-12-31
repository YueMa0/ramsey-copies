/- The conditions of `Small` for larger primes, from a table of logarithms: every condition is a single loop. -/
import RamseyCopies.Root
import RamseyCopies.Moves

namespace Copies.Double
open Finset Search

variable {q sq p g : ℕ} [NeZero q] {nu : Fin q}

/-- The digit x of L in base 1024: the exponent k with g^k = x. -/
def logOf (L : ℕ) (x : Fin q) : ℕ := (L >>> (10*x.val)) % 1024

/-- No power 2^d with 0 < d ≤ n is 1 modulo p. -/
noncomputable def noOne (p n : ℕ) : Bool := Nat.rec true (fun j rest => Bool.rec rest false (Nat.beq (2^(j+1) % p) 1)) n

theorem noOne_ok : ∀ {n : ℕ}, noOne p n = true → ∀ d ≤ n, 0 < d → 2^d % p ≠ 1 := by
  intro n
  induction n with
  | zero => intro _ d a b; omega
  | succ n ih =>
    intro h d a b e
    have step : (Bool.rec (noOne p n) false (Nat.beq (2^(n+1) % p) 1) : Bool) = true := h
    generalize v : Nat.beq (2^(n+1) % p) 1 = u at step
    cases u
    · by_cases l : d = n+1
      · subst l
        rw [e] at v
        cases v
      · exact ih step d (by omega) b e
    · cases step

/-- What is computed for q; the nonzero squares are the bits of `sq`, the powers of g are all nonzero residues. -/
structure Logs (q sq p g L : ℕ) [NeZero q] (nu : Fin q) : Prop where
  small : sq < 2^q
  even : 2 ∣ q-1
  two : 2 < q
  zero : sq.testBit 0 = false
  per : g^(q-1) % q = 1
  pow : ∀ k < q-1, g^k % q ≠ 0 ∧ sq.testBit (g^k % q) = (k % 2 == 0)
  log : ∀ x : Fin q, x ≠ 0 → logOf L x < q-1 ∧ g^(logOf L x) % q = x.val
  minus : qr sq (-Fin.ofNat q 1) = true ∧ -Fin.ofNat q 1 ≠ 0
  non : nu ≠ 0 ∧ qr sq nu = false
  inv : ∀ t : Fin q, qr sq t = true → qr sq (-turn t) = true ∧ -turn t * t = Fin.ofNat q 1
  turn1 : ∀ x : Fin q, x ≠ 0 → turn x ≠ 0 ∧ turn (turn x) = x ∧ qr sq (turn x) = qr sq x
  turn3 : ∀ x : Fin q, x ≠ 0 → turn x * x = -Fin.ofNat q 1
  odd : Nat.Coprime 2 p
  dist : noOne p (3*(2*(q+1))) = true
  large : 3*(2*(q+1)) ≤ p

theorem small_of_logs {L : ℕ} (h : Logs q sq p g L nu) : Small q sq p g nu where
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

/-- The bits of `sq` are the nonzero squares. -/
theorem sq_bits (h : Small q sq p g nu) (i : Fin q) : qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin q, j*j = i := by
  constructor
  · intro hi
    have n : i ≠ 0 := by
      rintro rfl
      have := h.zero
      change sq.testBit (0 : Fin q).val = true at hi
      rw [Fin.val_zero] at hi
      rw [hi] at this
      cases this
    obtain ⟨k,hk,e⟩ := h.onto i n
    have even := (h.pow k hk).2
    rw [e] at even
    change sq.testBit i.val = true at hi
    rw [hi] at even
    have : k % 2 = 0 := by simpa using even.symm
    refine ⟨n,Fin.ofNat q (g^(k/2)),?_⟩
    apply Fin.ext
    rw [Fin.val_mul,Fin.val_ofNat,← Nat.mul_mod,← pow_add,show k/2 + k/2 = k by omega,e]
  · rintro ⟨n,j,rfl⟩
    have hj : j ≠ 0 := by
      rintro rfl
      exact n (by simp)
    have := (mul_ok h hj hj).2
    simpa using this

end Copies.Double

#print axioms Copies.Double.small_of_logs
#print axioms Copies.Double.sq_bits
