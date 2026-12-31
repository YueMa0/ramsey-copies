/- q = 1361: copies of the base graph with 2724 points and new points.  A new point is joined to all points of one or two copies.
   With N new points this gives R(19, m+13) ≥ 2724 m + N + 1, and then R(k+1,s) ≥ R(k,s) + 2s - 2 (Xu, Shao, Radziszowski; the proof in
   RamseyIncrement.XSR is by M. Tatarevic). -/
import RamseyCopies.Q1361
import RamseyCopies.Few
import RamseyCopies.Ring065
import RamseyCopies.Ring112
import RamseyCopies.Ring150
import RamseyCopies.Ring224
import RamseyIncrement.XSR

namespace Copies.Q1361
open Copies.Double Copies.Rings RamseyIncrement

/-! ### Red cliques with 19 points -/

/-- R(19,27) ≥ 38137: 14 copies. -/
theorem bound19_27 : 38137 ≤ ramseyNumber 19 27 := family 14 (by decide)

/-- The labels of the 18 new points for m = 15 copies: the point v belongs to the copy v mod 15. -/
def tag (v : Fin 18) : Finset (Fin 15) := {⟨v.val % 15,Nat.mod_lt _ (by decide)⟩}

/-- The explicit graph with 15 copies and 18 pairwise joined new points. -/
theorem graph28 : IsRamseyFree (added (base 1361 sq) tag (⊤ : SimpleGraph (Fin 18))) 19 28 :=
  few_free (antipodal facts) w13 c18 F26 e12 tag (by decide) (by decide) (by decide) (by decide)

/-- It has 40878 points. -/
theorem points28 : Fintype.card ((Fin 15 × W 1361) ⊕ Fin 18) = 40878 := by rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(19,28) ≥ 40879. -/
theorem bound19_28 : 40879 ≤ ramseyNumber 19 28 := by
  have := ramseyNumber_lower_bound ⟨_,graph28.overFin rfl⟩
  rwa [points28] at this

variable {s k r m f : ℕ} {B P : ℕ → ℕ}

/-- The explicit graph with M copies and the k r new points of a graph with the conditions `New`. -/
theorem ring_graph (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 14 ≤ M) :
    IsRamseyFree (added (base 1361 sq) (tags M m k r P) (ring s k r B)) 19 (M+13) := by
  have := rings_free (antipodal facts) w13 c18 F26 e12 h (by decide) (by decide) mM
  rwa [show max (26+f) (M+12) + 1 = M+13 by omega] at this

/-- It has 2724 M + k r points. -/
theorem ring_points (M : ℕ) : Fintype.card ((Fin M × W 1361) ⊕ Fin (k*r)) = 2724*M + k*r := by
  rw [Fintype.card_sum,points,Fintype.card_fin]

/-- R(19, M+13) ≥ 2724 M + k r + 1. -/
theorem ring_bound (h : New s k r m 4 14 f B P) (M : ℕ) (mM : m ≤ M) (hf : f + 14 ≤ M) :
    2724*M + k*r + 1 ≤ ramseyNumber 19 (M+13) := by
  have := ramseyNumber_lower_bound ⟨_,(ring_graph h M mM hf).overFin rfl⟩
  rwa [ring_points] at this

/-- R(19,29) ≥ 43650: 16 copies and 65 new points. -/
theorem bound19_29 : 43650 ≤ ramseyNumber 19 29 := ring_bound Ring065.conditions 16 (by decide) (by decide)
/-- R(19,30) ≥ 46421: 17 copies and 112 new points. -/
theorem bound19_30 : 46421 ≤ ramseyNumber 19 30 := ring_bound Ring112.conditions 17 (by decide) (by decide)
/-- R(19,31) ≥ 49183: 18 copies and 150 new points. -/
theorem bound19_31 : 49183 ≤ ramseyNumber 19 31 := ring_bound Ring150.conditions 18 (by decide) (by decide)
/-- R(19,32) ≥ 51981: 19 copies and 224 new points. -/
theorem bound19_32 : 51981 ≤ ramseyNumber 19 32 := ring_bound Ring224.conditions 19 (by decide) (by decide)
/-- R(19,33) ≥ 54705: 20 copies and 224 new points. -/
theorem bound19_33 : 54705 ≤ ramseyNumber 19 33 := ring_bound Ring224.conditions 20 (by decide) (by decide)

/-! ### Red cliques with 20 and 21 points -/

/-- R(20,s) ≥ R(19,s) + 2s - 2. -/
theorem next_row {s b : ℕ} (h : b ≤ ramseyNumber 19 s) (hs : 5 ≤ s) : b + 2*s - 2 ≤ ramseyNumber 20 s := by
  have : ramseyNumber 19 s + 2*s - 2 ≤ ramseyNumber 20 s := xsr_ramsey_increment_left (by decide) hs
  omega

/-- R(20,27) ≥ 38189. -/
theorem bound20_27 : 38189 ≤ ramseyNumber 20 27 := next_row bound19_27 (by decide)
/-- R(20,28) ≥ 40933. -/
theorem bound20_28 : 40933 ≤ ramseyNumber 20 28 := next_row bound19_28 (by decide)
/-- R(20,29) ≥ 43706. -/
theorem bound20_29 : 43706 ≤ ramseyNumber 20 29 := next_row bound19_29 (by decide)
/-- R(20,30) ≥ 46479. -/
theorem bound20_30 : 46479 ≤ ramseyNumber 20 30 := next_row bound19_30 (by decide)
/-- R(21,27) ≥ 38241. -/
theorem bound21_27 : 38241 ≤ ramseyNumber 21 27 := by
  have : ramseyNumber 20 27 + 2*27 - 2 ≤ ramseyNumber 21 27 := xsr_ramsey_increment_left (by decide) (by decide)
  have := bound20_27
  omega

end Copies.Q1361

#print axioms Copies.Q1361.graph28
#print axioms Copies.Q1361.points28
#print axioms Copies.Q1361.ring_graph
#print axioms Copies.Q1361.ring_points
#print axioms Copies.Q1361.next_row
#print axioms Copies.Q1361.bound19_27
#print axioms Copies.Q1361.bound19_28
#print axioms Copies.Q1361.bound19_29
#print axioms Copies.Q1361.bound19_30
#print axioms Copies.Q1361.bound19_31
#print axioms Copies.Q1361.bound19_32
#print axioms Copies.Q1361.bound19_33
#print axioms Copies.Q1361.bound20_27
#print axioms Copies.Q1361.bound20_28
#print axioms Copies.Q1361.bound20_29
#print axioms Copies.Q1361.bound20_30
#print axioms Copies.Q1361.bound21_27
