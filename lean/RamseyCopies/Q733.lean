/- q = 733: the base graph has 1468 points, clique number at most 12, no induced disjoint union of cliques with more than 16 points, and
   excess at most 11.  m copies give R(17, m+12) ≥ 1468 m + 1 for m ≥ 13.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q733.Numbers
import RamseyCopies.Far

namespace Copies.Q733
open Copies.Double RamseyIncrement

/-- F ≤ 24: complete multipartite induced subgraphs. -/
theorem F24 (S : Finset (W 733)) (mu : Multi (base 733 sq) S) : S.card ≤ 24 := multi_le facts w12 c16 mu

/-- The explicit graph with m copies: no red K_17 and no blue K_(m+12). -/
theorem graph (m : ℕ) (hm : 13 ≤ m) : IsRamseyFree (copies (base 733 sq) m) 17 (m+12) := by
  have := copies_free (G := base 733 sq) c16 F24 e11 m
  rwa [show max 24 (m+11) + 1 = m+12 by omega] at this

/-- It has 1468 m points. -/
theorem points (m : ℕ) : Fintype.card (Fin m × W 733) = 1468*m := by
  rw [Fintype.card_prod,card_W,Fintype.card_fin,Nat.mul_comm]

/-- R(17, m+12) ≥ 1468 m + 1 for m ≥ 13. -/
theorem family (m : ℕ) (hm : 13 ≤ m) : 1468*m + 1 ≤ ramseyNumber 17 (m+12) := by
  have := ramseyNumber_lower_bound ⟨_,(graph m hm).overFin rfl⟩
  rwa [points] at this

end Copies.Q733

#print axioms Copies.Q733.graph
#print axioms Copies.Q733.points
#print axioms Copies.Q733.family
