/- q = 397: the base graph has 796 points, clique number 10, no induced disjoint union of cliques with 15 points, and excess 9.
   Copies of it give R(15, m+10) ≥ 796 m + 1 for m ≥ 11. -/
import RamseyCopies.Q397.Numbers

namespace Copies.Q397
open Copies.Double RamseyIncrement

/-- The explicit graph: m ≥ 11 copies of the base graph, 796 m points, have no red K_15 and no blue K_(m+10). -/
theorem graph (m : ℕ) (hm : 11 ≤ m) : IsRamseyFree (copies (base 397 sq) m) 15 (m+10) := by
  have := copies_free (G := base 397 sq) cluster14 F20 e9 m
  rwa [show max 20 (m+9) + 1 = m+10 by omega] at this

/-- R(15, m+10) ≥ 796 m + 1 for m ≥ 11. -/
theorem family (m : ℕ) (hm : 11 ≤ m) : 796*m + 1 ≤ ramseyNumber 15 (m+10) := by
  have := ramsey_of_bounds (G := base 397 sq) cluster14 F20 e9 m
  rw [show max 20 (m+9) + 1 = m+10 by omega,card_W] at this
  have t : m * (2*(397+1)) + 1 ≤ ramseyNumber 15 (m+10) := this
  omega

/-- R(15,21) ≥ 8757. -/
theorem bound21 : 8757 ≤ ramseyNumber 15 21 := family 11 (by decide)

end Copies.Q397

#print axioms Copies.Q397.sq_spec
#print axioms Copies.Q397.numbers
#print axioms Copies.Q397.graph
#print axioms Copies.Q397.family
#print axioms Copies.Q397.bound21
