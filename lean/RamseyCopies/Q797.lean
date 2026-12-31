/- q = 797: the base graph has 1596 points, clique number at most 10, no induced disjoint union of cliques with more than 18 points, and
   excess at most 11.  m copies give R(19, m+12) ≥ 1596 m + 1 for m ≥ 9.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q797.Numbers
import RamseyCopies.Far

namespace Copies.Q797
open Copies.Double RamseyIncrement

/-- F ≤ 20: complete multipartite induced subgraphs. -/
theorem F20 (S : Finset (W 797)) (mu : Multi (base 797 sq) S) : S.card ≤ 20 := multi_le facts w10 c18 mu

/-- The explicit graph with m copies: no red K_19 and no blue K_(m+12). -/
theorem graph (m : ℕ) (hm : 9 ≤ m) : IsRamseyFree (copies (base 797 sq) m) 19 (m+12) := by
  have := copies_free (G := base 797 sq) c18 F20 e11 m
  rwa [show max 20 (m+11) + 1 = m+12 by omega] at this

/-- It has 1596 m points. -/
theorem points (m : ℕ) : Fintype.card (Fin m × W 797) = 1596*m := by
  rw [Fintype.card_prod,card_W,Fintype.card_fin,Nat.mul_comm]

/-- R(19, m+12) ≥ 1596 m + 1 for m ≥ 9. -/
theorem family (m : ℕ) (hm : 9 ≤ m) : 1596*m + 1 ≤ ramseyNumber 19 (m+12) := by
  have := ramseyNumber_lower_bound ⟨_,(graph m hm).overFin rfl⟩
  rwa [points] at this

/-- R(19,24) ≥ 19153: 12 copies. -/
theorem bound : 19153 ≤ ramseyNumber 19 24 := family 12 (by decide)

end Copies.Q797

#print axioms Copies.Q797.graph
#print axioms Copies.Q797.points
#print axioms Copies.Q797.family
#print axioms Copies.Q797.bound
