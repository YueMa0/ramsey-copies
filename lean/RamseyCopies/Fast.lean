/- The checks of the labels in Added.lean with the arithmetic of the kernel only, without type classes; this takes much less memory. -/
import RamseyCopies.Added
import RamseyCopies.Checks

namespace Copies.Rings
open Finset Spaced Colour

/-- `has`: is a a label of the slot t? -/
def label (k r : ℕ) (P : ℕ → ℕ) (a t : ℕ) : Bool :=
  Nat.beq 1 (Nat.land 1 (Nat.shiftRight (P (Nat.mod t k))
    (Bool.rec (motive := fun _ => ℕ) a (Nat.mod (Nat.sub (Nat.add a r) (Nat.div t k)) r) (Nat.ble (Nat.succ a) r))))

theorem beq_bit (x i : ℕ) : Nat.beq 1 (Nat.land 1 (Nat.shiftRight x i)) = x.testBit i := by
  have h : x.testBit i = (Nat.land 1 (Nat.shiftRight x i) != 0) := rfl
  have e : Nat.land 1 (Nat.shiftRight x i) = (x >>> i) % 2 := Nat.one_and_eq_mod_two (x >>> i)
  rw [h,e]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with c|c <;> rw [c] <;> rfl

theorem label_has (k r : ℕ) (P : ℕ → ℕ) (a t : ℕ) : label k r P a t = has k r P a t := by
  unfold label has
  rw [beq_bit]
  have e : Nat.ble (Nat.succ a) r = Nat.blt a r := rfl
  rw [e]
  cases Nat.blt a r <;> rfl

/-- `names`, `owners`, `anyof` and `pick` with `label`. -/
def names1 (m k r d : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := gather 5 (fun a => label k r P a (Nat.div n d)) m
def owners1 (s k r N : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := gather s (fun t => label k r P (Nat.div n 31) t) N
def anyof1 (s k r N : ℕ) (P : ℕ → ℕ) (L j : ℕ) : ℕ :=
  Nat.rec 0 (fun a x => Bool.rec (motive := fun _ => ℕ) x (Nat.lor x (owners1 s k r N P (Nat.mul a 31)))
    (Nat.beq 1 (Nat.land 1 (Nat.shiftRight L (Nat.mul 5 a))))) j
def pick1 (s m k r N : ℕ) (P : ℕ → ℕ) (L O : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.rec 0 (fun n _ => owners1 s k r N P n) (Nat.mod (Nat.gcd O (2^(5*m))) 961)) (anyof1 s k r N P L m) (Nat.beq O 0)

theorem names1_eq (m k r d : ℕ) (P : ℕ → ℕ) : names1 m k r d P = names m k r d P := by
  funext n
  unfold names1 names
  congr 1
  funext a
  exact label_has k r P a _

theorem owners1_eq (s k r N : ℕ) (P : ℕ → ℕ) : owners1 s k r N P = owners s k r N P := by
  funext n
  unfold owners1 owners
  congr 1
  funext t
  exact label_has k r P _ t

theorem anyof1_eq (s k r N : ℕ) (P : ℕ → ℕ) (L j : ℕ) : anyof1 s k r N P L j = anyof s k r N P L j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e1 : anyof1 s k r N P L (j+1) = Bool.rec (motive := fun _ => ℕ) (anyof1 s k r N P L j) (Nat.lor (anyof1 s k r N P L j) (owners1 s k r N P (Nat.mul j 31)))
      (Nat.beq 1 (Nat.land 1 (Nat.shiftRight L (Nat.mul 5 j)))) := rfl
    have e2 : anyof s k r N P L (j+1) = cond (Nat.testBit L (Nat.mul 5 j)) (Nat.lor (anyof s k r N P L j) (owners s k r N P (Nat.mul j 31))) (anyof s k r N P L j) := rfl
    rw [e1,e2,beq_bit,ih,owners1_eq]
    cases Nat.testBit L (Nat.mul 5 j) <;> rfl

theorem pick1_eq (s m k r N : ℕ) (P : ℕ → ℕ) : pick1 s m k r N P = pick s m k r N P := by
  funext L O
  unfold pick1 pick
  rw [anyof1_eq,owners1_eq]

variable {s k r m : ℕ} {B P : ℕ → ℕ}

/-- `hall` from the fast searches. -/
theorem hall1 (R : Rows s k r B) (few : m < 31) (rm : r ≤ m) {f : ℕ}
    (blue : ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = false) K → K.card ≤ f+1)
    (ok : ∀ o < k, hunt (2^(s*(k*r))) ((2^s-1)*(2^s-1)) (k*r) (f+1) (corow s k (k*r) (2^s-1) B) (names1 m k r (2^s-1) P)
      (pick1 s m k r (k*r) P) f 1 (next s k r B false o) (names1 m k r (2^s-1) P (o*(2^s-1))) (names1 m k r (2^s-1) P (o*(2^s-1))) = true)
    (K : Finset ℕ) (sub : ∀ t ∈ K, t < k*r) (cq : Clique (fun t u => hit s k r B t u = false) K) : K.card ≤ (K.biUnion (labs m k r P)).card :=
  hall R few rm blue (fun o ho => by have h := ok o ho; rwa [names1_eq,pick1_eq] at h) K.card K rfl sub cq

/-- `star_ok` with the fast labels, for all labels together. -/
theorem star1 (R : Rows s k r B) {d u : ℕ}
    (ok : every m (fun a => col (2^(s*(k*r))) ((2^s-1)*(2^s-1)) (2^s-1) (k*r) (row s k (k*r) (2^s-1) B) (corow s k (k*r) (2^s-1) B) u (d+1)
      (owners1 s k r (k*r) P (a*31))) = true) (a : ℕ) (ha : a < m) (K : Finset ℕ) (sub : ∀ t ∈ K, t < k*r ∧ a ∈ labs m k r P t)
    (cq : Clique (fun t u => hit s k r B t u = true) K) : K.card ≤ d :=
  star_ok R (by have h := every_ok ok a ha; rwa [owners1_eq] at h) K sub cq

/-- `two_ok` with the fast labels. -/
theorem two1 (hs : 0 < 2^s-1) (few : m < 31) {N : ℕ} (ok : every N (fun t => Nat.ble (Nat.mod (names1 m k r (2^s-1) P (t*(2^s-1))) 31) 2) = true) :
    ∀ t < N, (labs m k r P t).card ≤ 2 :=
  two_ok hs few fun t ht => by have h := every_ok ok t ht; rwa [names1_eq] at h

end Copies.Rings

#print axioms Copies.Rings.hall1
#print axioms Copies.Rings.star1
#print axioms Copies.Rings.two1
