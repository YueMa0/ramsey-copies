/- q = 1361: the base graph has 2724 points, clique number at most 13, no induced disjoint union of cliques with more than 18 points, and
   excess at most 12.  m copies give R(19, m+13) ≥ 2724 m + 1 for m ≥ 14.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q1361.Numbers
import RamseyCopies.Far

namespace Copies.Q1361
open Copies.Double RamseyIncrement

/-- F ≤ 26: complete multipartite induced subgraphs. -/
theorem F26 (S : Finset (W 1361)) (mu : Multi (base 1361 sq) S) : S.card ≤ 26 := multi_le facts w13 c18 mu

/-- The explicit graph with m copies: no red K_19 and no blue K_(m+13). -/
theorem graph (m : ℕ) (hm : 14 ≤ m) : IsRamseyFree (copies (base 1361 sq) m) 19 (m+13) := by
  have := copies_free (G := base 1361 sq) c18 F26 e12 m
  rwa [show max 26 (m+12) + 1 = m+13 by omega] at this

/-- It has 2724 m points. -/
theorem points (m : ℕ) : Fintype.card (Fin m × W 1361) = 2724*m := by
  rw [Fintype.card_prod,card_W,Fintype.card_fin,Nat.mul_comm]

/-- R(19, m+13) ≥ 2724 m + 1 for m ≥ 14. -/
theorem family (m : ℕ) (hm : 14 ≤ m) : 2724*m + 1 ≤ ramseyNumber 19 (m+13) := by
  have := ramseyNumber_lower_bound ⟨_,(graph m hm).overFin rfl⟩
  rwa [points] at this

end Copies.Q1361

#print axioms Copies.Q1361.graph
#print axioms Copies.Q1361.points
#print axioms Copies.Q1361.family
