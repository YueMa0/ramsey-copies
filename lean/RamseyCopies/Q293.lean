/- q = 293: the base graph has 588 points, clique number 9, no induced disjoint union of cliques with 15 points, and excess 8.
   Copies of it give R(15, m+9) ≥ 588 m + 1 for m ≥ 10. -/
import RamseyCopies.Q293.Numbers

namespace Copies.Q293
open Copies.Double RamseyIncrement

/-- The explicit graph: m ≥ 10 copies of the base graph, 588 m points, have no red K_15 and no blue K_(m+9). -/
theorem graph (m : ℕ) (hm : 10 ≤ m) : IsRamseyFree (copies (base 293 sq) m) 15 (m+9) := by
  have := copies_free (G := base 293 sq) cluster14 F18 e8 m
  rwa [show max 18 (m+8) + 1 = m+9 by omega] at this

/-- R(15, m+9) ≥ 588 m + 1 for m ≥ 10. -/
theorem family (m : ℕ) (hm : 10 ≤ m) : 588*m + 1 ≤ ramseyNumber 15 (m+9) := by
  have := ramsey_of_bounds (G := base 293 sq) cluster14 F18 e8 m
  rw [show max 18 (m+8) + 1 = m+9 by omega,card_W] at this
  have t : m * (2*(293+1)) + 1 ≤ ramseyNumber 15 (m+9) := this
  omega

/-- R(15,19) ≥ 5881. -/
theorem bound19 : 5881 ≤ ramseyNumber 15 19 := family 10 (by decide)

end Copies.Q293

#print axioms Copies.Q293.sq_spec
#print axioms Copies.Q293.numbers
#print axioms Copies.Q293.graph
#print axioms Copies.Q293.family
#print axioms Copies.Q293.bound19
