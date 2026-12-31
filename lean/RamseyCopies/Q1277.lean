/- q = 1277: the base graph has 2556 points, clique number at most 12, no induced disjoint union of cliques with more than 19 points, and
   excess at most 13.  m copies give R(20, m+14) ≥ 2556 m + 1 for m ≥ 11.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q1277.Numbers
import RamseyCopies.Far
import RamseyCopies.Few

namespace Copies.Q1277
open Copies.Double RamseyIncrement

/-- F ≤ 24: complete multipartite induced subgraphs. -/
theorem F24 (S : Finset (W 1277)) (mu : Multi (base 1277 sq) S) : S.card ≤ 24 := multi_le facts w12 c19 mu

/-- The explicit graph with m copies: no red K_20 and no blue K_(m+14). -/
theorem graph (m : ℕ) (hm : 11 ≤ m) : IsRamseyFree (copies (base 1277 sq) m) 20 (m+14) := by
  have := copies_free (G := base 1277 sq) c19 F24 e13 m
  rwa [show max 24 (m+13) + 1 = m+14 by omega] at this

/-- It has 2556 m points. -/
theorem points (m : ℕ) : Fintype.card (Fin m × W 1277) = 2556*m := by
  rw [Fintype.card_prod,card_W,Fintype.card_fin,Nat.mul_comm]

/-- R(20, m+14) ≥ 2556 m + 1 for m ≥ 11. -/
theorem family (m : ℕ) (hm : 11 ≤ m) : 2556*m + 1 ≤ ramseyNumber 20 (m+14) := by
  have := ramseyNumber_lower_bound ⟨_,(graph m hm).overFin rfl⟩
  rwa [points] at this

/-- R(20,25) ≥ 28117: 11 copies. -/
theorem bound20_25 : 28117 ≤ ramseyNumber 20 25 := family 11 (by decide)

/-- The labels of the 19 new points for m = 12 copies: the point v belongs to the copy v mod 12. -/
def tag (v : Fin 19) : Finset (Fin 12) := {⟨v.val % 12,Nat.mod_lt _ (by decide)⟩}

/-- The explicit graph with 12 copies and 19 pairwise joined new points. -/
theorem graph26 : IsRamseyFree (added (base 1277 sq) tag (⊤ : SimpleGraph (Fin 19))) 20 26 :=
  few_free (antipodal facts) w12 c19 F24 e13 tag (by decide) (by decide) (by decide) (by decide)

/-- It has 30691 points. -/
theorem points26 : Fintype.card ((Fin 12 × W 1277) ⊕ Fin 19) = 30691 := by rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(20,26) ≥ 30692. -/
theorem bound20_26 : 30692 ≤ ramseyNumber 20 26 := by
  have := ramseyNumber_lower_bound ⟨_,graph26.overFin rfl⟩
  rwa [points26] at this

end Copies.Q1277

#print axioms Copies.Q1277.graph
#print axioms Copies.Q1277.points
#print axioms Copies.Q1277.family
#print axioms Copies.Q1277.graph26
#print axioms Copies.Q1277.points26
#print axioms Copies.Q1277.bound20_25
#print axioms Copies.Q1277.bound20_26
