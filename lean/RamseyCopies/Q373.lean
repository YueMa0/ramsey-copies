/- q = 373: the base graph has 748 points, clique number 9, no induced disjoint union of cliques with 16 points, and excess 9.
   Copies of it give R(16, m+10) ≥ 748 m + 1 for m ≥ 9. -/
import RamseyCopies.Q373.Numbers

namespace Copies.Q373
open Copies.Double RamseyIncrement

/-- The explicit graph: m ≥ 9 copies of the base graph, 748 m points, have no red K_16 and no blue K_(m+10). -/
theorem graph (m : ℕ) (hm : 9 ≤ m) : IsRamseyFree (copies (base 373 sq) m) 16 (m+10) := by
  have := copies_free (G := base 373 sq) cluster15 F18 e9 m
  rwa [show max 18 (m+9) + 1 = m+10 by omega] at this

/-- R(16, m+10) ≥ 748 m + 1 for m ≥ 9. -/
theorem family (m : ℕ) (hm : 9 ≤ m) : 748*m + 1 ≤ ramseyNumber 16 (m+10) := by
  have := ramsey_of_bounds (G := base 373 sq) cluster15 F18 e9 m
  rw [show max 18 (m+9) + 1 = m+10 by omega,card_W] at this
  have t : m * (2*(373+1)) + 1 ≤ ramseyNumber 16 (m+10) := this
  omega

/-- R(16,19) ≥ 6733. -/
theorem bound19 : 6733 ≤ ramseyNumber 16 19 := family 9 (by decide)

end Copies.Q373

#print axioms Copies.Q373.sq_spec
#print axioms Copies.Q373.numbers
#print axioms Copies.Q373.graph
#print axioms Copies.Q373.family
#print axioms Copies.Q373.bound19
