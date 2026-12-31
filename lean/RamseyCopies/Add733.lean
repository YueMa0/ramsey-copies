/- q = 733: copies of the base graph with 1468 points and new points.  A new point is joined to all points of one or two copies.
   With N new points this gives R(17, m+12) ≥ 1468 m + N + 1, and then R(18,s) ≥ R(17,s) + 2s - 2 (Xu, Shao, Radziszowski; the proof in
   RamseyIncrement.XSR is by M. Tatarevic). -/
import RamseyCopies.Q733
import RamseyCopies.Few
import RamseyCopies.Ring065
import RamseyCopies.Ring112
import RamseyCopies.Ring150
import RamseyCopies.Ring224
import RamseyCopies.Plain
import RamseyIncrement.XSR

namespace Copies.Q733
open Copies.Double Copies.Rings RamseyIncrement

/-! ### Red cliques with 17 points -/

/-- R(17,25) ≥ 19085: 13 copies. -/
theorem bound17_25 : 19085 ≤ ramseyNumber 17 25 := family 13 (by decide)

/-- The labels of the 16 new points for m = 14 copies: the point v belongs to the copy v mod 14. -/
def tag (v : Fin 16) : Finset (Fin 14) := {⟨v.val % 14,Nat.mod_lt _ (by decide)⟩}

/-- The explicit graph with 14 copies and 16 pairwise joined new points. -/
theorem graph26 : IsRamseyFree (added (base 733 sq) tag (⊤ : SimpleGraph (Fin 16))) 17 26 :=
  few_free (antipodal facts) w12 c16 F24 e11 tag (by decide) (by decide) (by decide) (by decide)

/-- It has 20568 points. -/
theorem points26 : Fintype.card ((Fin 14 × W 733) ⊕ Fin 16) = 20568 := by rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(17,26) ≥ 20569. -/
theorem bound17_26 : 20569 ≤ ramseyNumber 17 26 := by
  have := ramseyNumber_lower_bound ⟨_,graph26.overFin rfl⟩
  rwa [points26] at this

variable {s k r m f : ℕ} {B P : ℕ → ℕ}

/-- The explicit graph with M copies and the k r new points of a graph with the conditions `New`. -/
theorem ring_graph (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 13 ≤ M) :
    IsRamseyFree (added (base 733 sq) (tags M m k r P) (ring s k r B)) 17 (M+12) := by
  have := rings_free (antipodal facts) w12 c16 F24 e11 h (by decide) (by decide) mM
  rwa [show max (24+f) (M+11) + 1 = M+12 by omega] at this

/-- It has 1468 M + k r points. -/
theorem ring_points (M : ℕ) : Fintype.card ((Fin M × W 733) ⊕ Fin (k*r)) = 1468*M + k*r := by
  rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(17, M+12) ≥ 1468 M + k r + 1. -/
theorem ring_bound (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 13 ≤ M) :
    1468*M + k*r + 1 ≤ ramseyNumber 17 (M+12) := by
  have := ramseyNumber_lower_bound ⟨_,(ring_graph h M mM hf).overFin rfl⟩
  rwa [ring_points] at this

/-- R(17,27) ≥ 22086: 15 copies and 65 new points. -/
theorem bound17_27 : 22086 ≤ ramseyNumber 17 27 := ring_bound Ring065.conditions 15 (by decide) (by decide)
/-- R(17,28) ≥ 23601: 16 copies and 112 new points. -/
theorem bound17_28 : 23601 ≤ ramseyNumber 17 28 := ring_bound Ring112.conditions 16 (by decide) (by decide)
/-- R(17,29) ≥ 25107: 17 copies and 150 new points. -/
theorem bound17_29 : 25107 ≤ ramseyNumber 17 29 := ring_bound Ring150.conditions 17 (by decide) (by decide)
/-- R(17,30) ≥ 26649: 18 copies and 224 new points. -/
theorem bound17_30 : 26649 ≤ ramseyNumber 17 30 := ring_bound Ring224.conditions 18 (by decide) (by decide)

/-! ### Red cliques with 18 points -/

/-- R(18,s) ≥ R(17,s) + 2s - 2. -/
theorem next_row {s b : ℕ} (h : b ≤ ramseyNumber 17 s) (hs : 5 ≤ s) : b + 2*s - 2 ≤ ramseyNumber 18 s := by
  have : ramseyNumber 17 s + 2*s - 2 ≤ ramseyNumber 18 s := xsr_ramsey_increment_left (by decide) hs
  omega

theorem bound18_25 : 19133 ≤ ramseyNumber 18 25 := next_row bound17_25 (by decide)
theorem bound18_26 : 20619 ≤ ramseyNumber 18 26 := next_row bound17_26 (by decide)

end Copies.Q733

#print axioms Copies.Q733.graph26
#print axioms Copies.Q733.points26
#print axioms Copies.Q733.ring_graph
#print axioms Copies.Q733.ring_points
#print axioms Copies.Q733.next_row
#print axioms Copies.Q733.bound17_25
#print axioms Copies.Q733.bound17_26
#print axioms Copies.Q733.bound17_27
#print axioms Copies.Q733.bound17_28
#print axioms Copies.Q733.bound17_29
#print axioms Copies.Q733.bound17_30
#print axioms Copies.Q733.bound18_25
#print axioms Copies.Q733.bound18_26
