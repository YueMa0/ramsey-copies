/- q = 953: the base graph has 1908 points, clique number at most 12, no induced disjoint union of cliques with more than 18 points, and
   excess at most 12.  m copies give R(19, m+13) ≥ 1908 m + 1 for m ≥ 12.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q953.Numbers
import RamseyCopies.Far

namespace Copies.Q953
open Copies.Double RamseyIncrement

/-- F ≤ 24: complete multipartite induced subgraphs. -/
theorem F24 (S : Finset (W 953)) (mu : Multi (base 953 sq) S) : S.card ≤ 24 := multi_le facts w12 c18 mu

/-- The explicit graph with m copies: no red K_19 and no blue K_(m+13). -/
theorem graph (m : ℕ) (hm : 12 ≤ m) : IsRamseyFree (copies (base 953 sq) m) 19 (m+13) := by
  have := copies_free (G := base 953 sq) c18 F24 e12 m
  rwa [show max 24 (m+12) + 1 = m+13 by omega] at this

/-- It has 1908 m points. -/
theorem points (m : ℕ) : Fintype.card (Fin m × W 953) = 1908*m := by
  rw [Fintype.card_prod,card_W,Fintype.card_fin,Nat.mul_comm]

/-- R(19, m+13) ≥ 1908 m + 1 for m ≥ 12. -/
theorem family (m : ℕ) (hm : 12 ≤ m) : 1908*m + 1 ≤ ramseyNumber 19 (m+13) := by
  have := ramseyNumber_lower_bound ⟨_,(graph m hm).overFin rfl⟩
  rwa [points] at this

end Copies.Q953

#print axioms Copies.Q953.graph
#print axioms Copies.Q953.points
#print axioms Copies.Q953.family
