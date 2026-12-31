/- q = 953: copies of the base graph with 1908 points and new points.  A new point is joined to all points of one or two copies.
   With N new points this gives R(19, m+13) ≥ 1908 m + N + 1, and then R(20,s) ≥ R(19,s) + 2s - 2 (Xu, Shao, Radziszowski; the proof in
   RamseyIncrement.XSR is by M. Tatarevic). -/
import RamseyCopies.Q953
import RamseyCopies.Few
import RamseyCopies.Ring065
import RamseyCopies.Ring112
import RamseyCopies.Ring150
import RamseyCopies.Plain
import RamseyIncrement.XSR

namespace Copies.Q953
open Copies.Double Copies.Rings RamseyIncrement

/-! ### Red cliques with 19 points -/

/-- R(19,25) ≥ 22897: 12 copies. -/
theorem bound19_25 : 22897 ≤ ramseyNumber 19 25 := family 12 (by decide)

/-- The labels of the 18 new points for m = 13 copies: the point v belongs to the copy v mod 13. -/
def tag (v : Fin 18) : Finset (Fin 13) := {⟨v.val % 13,Nat.mod_lt _ (by decide)⟩}

/-- The explicit graph with 13 copies and 18 pairwise joined new points. -/
theorem graph26 : IsRamseyFree (added (base 953 sq) tag (⊤ : SimpleGraph (Fin 18))) 19 26 :=
  few_free (antipodal facts) w12 c18 F24 e12 tag (by decide) (by decide) (by decide) (by decide)

/-- It has 24822 points. -/
theorem points26 : Fintype.card ((Fin 13 × W 953) ⊕ Fin 18) = 24822 := by rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(19,26) ≥ 24823. -/
theorem bound19_26 : 24823 ≤ ramseyNumber 19 26 := by
  have := ramseyNumber_lower_bound ⟨_,graph26.overFin rfl⟩
  rwa [points26] at this

variable {s k r m f : ℕ} {B P : ℕ → ℕ}

/-- The explicit graph with M copies and the k r new points of a graph with the conditions `New`. -/
theorem ring_graph (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 12 ≤ M) :
    IsRamseyFree (added (base 953 sq) (tags M m k r P) (ring s k r B)) 19 (M+13) := by
  have := rings_free (antipodal facts) w12 c18 F24 e12 h (by decide) (by decide) mM
  rwa [show max (24+f) (M+12) + 1 = M+13 by omega] at this

/-- It has 1908 M + k r points. -/
theorem ring_points (M : ℕ) : Fintype.card ((Fin M × W 953) ⊕ Fin (k*r)) = 1908*M + k*r := by
  rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(19, M+13) ≥ 1908 M + k r + 1. -/
theorem ring_bound (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 12 ≤ M) :
    1908*M + k*r + 1 ≤ ramseyNumber 19 (M+13) := by
  have := ramseyNumber_lower_bound ⟨_,(ring_graph h M mM hf).overFin rfl⟩
  rwa [ring_points] at this

/-- R(19,27) ≥ 26778: 14 copies and 65 new points. -/
theorem bound19_27 : 26778 ≤ ramseyNumber 19 27 := ring_bound Ring065.conditions 14 (by decide) (by decide)
/-- R(19,28) ≥ 28733: 15 copies and 112 new points. -/
theorem bound19_28 : 28733 ≤ ramseyNumber 19 28 := ring_bound Ring112.conditions 15 (by decide) (by decide)
/-- R(19,29) ≥ 30679: 16 copies and 150 new points. -/
theorem bound19_29 : 30679 ≤ ramseyNumber 19 29 := ring_bound Ring150.conditions 16 (by decide) (by decide)

/-! ### Red cliques with 20 points -/

/-- R(20,s) ≥ R(19,s) + 2s - 2. -/
theorem next_row {s b : ℕ} (h : b ≤ ramseyNumber 19 s) (hs : 5 ≤ s) : b + 2*s - 2 ≤ ramseyNumber 20 s := by
  have : ramseyNumber 19 s + 2*s - 2 ≤ ramseyNumber 20 s := xsr_ramsey_increment_left (by decide) hs
  omega

theorem bound20_25 : 22945 ≤ ramseyNumber 20 25 := next_row bound19_25 (by decide)
theorem bound20_26 : 24873 ≤ ramseyNumber 20 26 := next_row bound19_26 (by decide)

end Copies.Q953

#print axioms Copies.Q953.graph26
#print axioms Copies.Q953.points26
#print axioms Copies.Q953.ring_graph
#print axioms Copies.Q953.ring_points
#print axioms Copies.Q953.next_row
#print axioms Copies.Q953.bound19_25
#print axioms Copies.Q953.bound19_26
#print axioms Copies.Q953.bound19_27
#print axioms Copies.Q953.bound19_28
#print axioms Copies.Q953.bound19_29
#print axioms Copies.Q953.bound20_25
#print axioms Copies.Q953.bound20_26
