/- q = 397: copies of the base graph with 796 points and new points.  A new point is joined to all points of one or two copies.
   With N new points this gives R(15, m+10) ≥ 796 m + N + 1. -/
import RamseyCopies.Q397.Numbers
import RamseyCopies.Far
import RamseyCopies.Few
import RamseyCopies.Ring065
import RamseyCopies.Ring112
import RamseyCopies.Ring150
import RamseyCopies.Ring224

namespace Copies.Q397
open Copies.Double Copies.Rings RamseyIncrement

/-- The labels of the 14 new points for m = 12 copies: the point v belongs to the copy v mod 12. -/
def tag (v : Fin 14) : Finset (Fin 12) := {⟨v.val % 12,Nat.mod_lt _ (by decide)⟩}

/-- The explicit graph with 12 copies and 14 pairwise joined new points. -/
theorem graph22 : IsRamseyFree (added (base 397 sq) tag (⊤ : SimpleGraph (Fin 14))) 15 22 :=
  few_free (antipodal facts) w10 cluster14 F20 e9 tag (by decide) (by decide) (by decide) (by decide)

/-- R(15,22) ≥ 9567. -/
theorem bound22 : 9567 ≤ ramseyNumber 15 22 := by
  have := ramsey_few (antipodal facts) w10 cluster14 F20 e9 tag (by decide) (by decide) (by decide) (by decide)
  rw [card_W] at this
  exact this

variable {s k r m f : ℕ} {B P : ℕ → ℕ}

/-- The explicit graph with M copies and the k r new points of a graph with the conditions `New`. -/
theorem ring_graph (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 11 ≤ M) :
    IsRamseyFree (added (base 397 sq) (tags M m k r P) (ring s k r B)) 15 (M+10) := by
  have := rings_free (antipodal facts) w10 cluster14 F20 e9 h (by decide) (by decide) mM
  rwa [show max (20+f) (M+9) + 1 = M+10 by omega] at this

/-- R(15, M+10) ≥ 796 M + k r + 1. -/
theorem ring_bound (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 11 ≤ M) :
    796*M + k*r + 1 ≤ ramseyNumber 15 (M+10) := by
  have := ramsey_rings (antipodal facts) w10 cluster14 F20 e9 h (by decide) (by decide) mM
  rw [show max (20+f) (M+9) + 1 = M+10 by omega,card_W] at this
  have t : M * (2*(397+1)) + k*r + 1 ≤ ramseyNumber 15 (M+10) := this
  omega

/-- R(15,23) ≥ 10414: 13 copies and 65 new points. -/
theorem bound23 : 10414 ≤ ramseyNumber 15 23 := ring_bound Ring065.conditions 13 (by decide) (by decide)
/-- R(15,24) ≥ 11257: 14 copies and 112 new points. -/
theorem bound24 : 11257 ≤ ramseyNumber 15 24 := ring_bound Ring112.conditions 14 (by decide) (by decide)
/-- R(15,25) ≥ 12091: 15 copies and 150 new points. -/
theorem bound25 : 12091 ≤ ramseyNumber 15 25 := ring_bound Ring150.conditions 15 (by decide) (by decide)
/-- R(15,26) ≥ 12961: 16 copies and 224 new points. -/
theorem bound26 : 12961 ≤ ramseyNumber 15 26 := ring_bound Ring224.conditions 16 (by decide) (by decide)

end Copies.Q397

#print axioms Copies.Q397.graph22
#print axioms Copies.Q397.bound22
#print axioms Copies.Q397.ring_graph
#print axioms Copies.Q397.bound23
#print axioms Copies.Q397.bound24
#print axioms Copies.Q397.bound25
#print axioms Copies.Q397.bound26
