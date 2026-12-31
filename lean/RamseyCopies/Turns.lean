/- A second symmetry of a graph with a cyclic symmetry: it permutes the orbits and multiplies the places by l. -/
import RamseyCopies.Rings

namespace Copies.Rings
open Finset Spaced Colour

/-- The place i of the orbit o goes to the place l*i + c o of the orbit π o. -/
def turn (k r l : ℕ) (π c : ℕ → ℕ) (t : ℕ) : ℕ := π (t % k) + k*((l*(t/k) + c (t % k)) % r)

/-- What is checked for a turn; `cl o` is the first orbit of the class of o. -/
structure Turning (s k r l : ℕ) (B π c cl : ℕ → ℕ) : Prop where
  lt : ∀ o < k, π o < k
  inj : ∀ o < k, ∀ u < k, π o = π u → o = u
  unit : Nat.gcd r l = 1
  hit : ∀ o < k, ∀ u < k*r, Rings.hit s k r B (turn k r l π c o) (turn k r l π c u) = Rings.hit s k r B o u
  cls : ∀ o < k, cl (π o) = cl o
  low : ∀ o < k, cl o ≤ o
  reach : ∀ o < k, o = cl o ∨ π o = cl o ∨ π (π o) = cl o

variable {s k r l : ℕ} {B π c cl : ℕ → ℕ}

theorem turn_sh (hk : 0 < k) (h : ∀ o < k, π o < k) (i u : ℕ) :
    turn k r l π c (sh k r i u) = sh k r (l*i) (turn k r l π c u) := by
  have lo := h (u % k) (Nat.mod_lt _ hk)
  have e : (l*((u/k + i) % r) + c (u % k)) % r = ((l*(u/k) + c (u % k)) % r + l*i) % r := by
    have a : l*((u/k + i) % r) + c (u % k) ≡ l*(u/k + i) + c (u % k) [MOD r] := ((Nat.mod_modEq _ r).mul_left l).add_right _
    have b : (l*(u/k) + c (u % k)) % r + l*i ≡ l*(u/k) + c (u % k) + l*i [MOD r] := (Nat.mod_modEq _ r).add_right _
    refine a.trans (Nat.ModEq.trans ?_ b.symm)
    rw [show l*(u/k + i) + c (u % k) = l*(u/k) + c (u % k) + l*i by rw [Nat.mul_add]; omega]
  unfold turn
  rw [sh_mod hk,sh_div hk,e]
  unfold sh
  rw [slot_mod lo,slot_div lo]

theorem turn_ok (R : Rows s k r B) (h : Turning s k r l B π c cl) : Turn s k r B (turn k r l π c) cl where
  lt t _ := slot_lt (h.lt _ (Nat.mod_lt _ R.kpos)) (Nat.mod_lt _ R.rpos)
  inj t ht u hu e := by
    have a := congrArg (· % k) e
    have b := congrArg (· / k) e
    have lt := h.lt (t % k) (Nat.mod_lt _ R.kpos)
    have lu := h.lt (u % k) (Nat.mod_lt _ R.kpos)
    simp only [turn,slot_mod lt,slot_mod lu,slot_div lt,slot_div lu] at a b
    have a := h.inj _ (Nat.mod_lt _ R.kpos) _ (Nat.mod_lt _ R.kpos) a
    rw [a] at b
    have b : l*(t/k) ≡ l*(u/k) [MOD r] := Nat.ModEq.add_right_cancel' _ b
    have b : t/k ≡ u/k [MOD r] := Nat.ModEq.cancel_left_of_coprime h.unit b
    unfold Nat.ModEq at b
    rw [Nat.mod_eq_of_lt (place_lt ht),Nat.mod_eq_of_lt (place_lt hu)] at b
    rw [← Nat.mod_add_div t k,← Nat.mod_add_div u k,a,b]
  hit t ht u hu := by
    have lo : t % k < k := Nat.mod_lt _ R.kpos
    have lo' : t % k < k*r := lt_of_le_of_lt (Nat.mod_le t k) ht
    have lt : turn k r l π c (t % k) < k*r := slot_lt (h.lt _ (Nat.mod_lt _ R.kpos)) (Nat.mod_lt _ R.rpos)
    have e1 := sh_back ht
    have e2 := sh_undo R.kpos hu (place_lt ht).le
    rw [← e1,← e2,turn_sh R.kpos h.lt,turn_sh R.kpos h.lt,hit_sh R.kpos R.rpos lt,hit_sh R.kpos R.rpos lo']
    exact h.hit _ lo _ (sh_lt R.kpos R.rpos _ _)
  cls t _ := by
    have lo : t % k < k := Nat.mod_lt _ R.kpos
    unfold turn
    rw [slot_mod (h.lt _ lo)]
    exact h.cls _ lo
  low o ho := h.low o ho
  reach t _ := by
    have lo : t % k < k := Nat.mod_lt _ R.kpos
    unfold turn
    rw [slot_mod (h.lt _ lo),slot_mod (h.lt _ (h.lt _ lo))]
    exact h.reach _ lo

end Copies.Rings

#print axioms Copies.Rings.turn_ok
