/- q = 241 with new points (lemma A): 9, 10 and 11 copies of the base graph with 12, 50 and 88 points more give
   R(13,18) ≥ 4369, R(13,19) ≥ 4891 and R(13,20) ≥ 5413.
   All computations are done by the Lean kernel (`decide +kernel`), no native code.  The search for a red clique with 13 of the 88
   new points is cut into the parts Add/P1 … Add/P9. -/
import RamseyCopies.Clique
import RamseyCopies.Far
import RamseyCopies.Q241
import RamseyCopies.AddData
import RamseyCopies.Add.P1
import RamseyCopies.Add.P2
import RamseyCopies.Add.P3
import RamseyCopies.Add.P4
import RamseyCopies.Add.P5
import RamseyCopies.Add.P6
import RamseyCopies.Add.P7
import RamseyCopies.Add.P8
import RamseyCopies.Add.P9

namespace Copies.New
open Copies.Double Copies.Search Copies.Bits RamseyIncrement

set_option maxRecDepth 20000

/-- The conditions of lemma A for the 12 new points on 9 copies. -/
theorem good9 : Good 9 12 12 4 1 13 R241_9 S241_9 where
  log := by decide +kernel
  size := by decide +kernel
  star := by decide +kernel
  red := by decide +kernel
  blue := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

/-- The conditions of lemma A for the 50 new points on 10 copies. -/
theorem good10 : Good 10 50 12 4 2 53 R241_10 S241_10 where
  log := by decide +kernel
  size := by decide +kernel
  star := by decide +kernel
  red := by decide +kernel
  blue := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

/-- No red clique with 13 of the 88 new points. -/
theorem red88 : noClique 101 (row 88 R241_11) 13 (2^88-1) = true := by
  have r : Left 101 (row 88 R241_11) 12 (2^88-1) 88 1 := Left.last (by decide +kernel)
  have r := Left.glue part9 r (by decide)
  have r := Left.glue part8 r (by decide)
  have r := Left.glue part7 r (by decide)
  have r := Left.glue part6 r (by decide)
  have r := Left.glue part5 r (by decide)
  have r := Left.glue part4 r (by decide)
  have r := Left.glue part3 r (by decide)
  have r := Left.glue part2 r (by decide)
  have r := Left.glue part1 r (by decide)
  exact r.all (by decide)

/-- The conditions of lemma A for the 88 new points on 11 copies. -/
theorem good11 : Good 11 88 12 4 3 101 R241_11 S241_11 where
  log := by decide +kernel
  size := by decide +kernel
  star := by decide +kernel
  red := red88
  blue := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

/-- The explicit graph on 4368 points: no red K_13 and no blue K_18. -/
theorem graph9 : IsRamseyFree (added (base 241 Q241.sq) (labels 9 S241_9) (graphOf 12 R241_9)) 13 18 :=
  good9.free (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)
/-- The explicit graph on 4890 points: no red K_13 and no blue K_19. -/
theorem graph10 : IsRamseyFree (added (base 241 Q241.sq) (labels 10 S241_10) (graphOf 50 R241_10)) 13 19 :=
  good10.free (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)
/-- The explicit graph on 5412 points: no red K_13 and no blue K_20. -/
theorem graph11 : IsRamseyFree (added (base 241 Q241.sq) (labels 11 S241_11) (graphOf 88 R241_11)) 13 20 :=
  good11.free (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)

theorem points9 : Fintype.card ((Fin 9 × W 241) ⊕ Fin 12) = 4368 := by
  rw [Fintype.card_sum,Fintype.card_prod,card_W,Fintype.card_fin,Fintype.card_fin]
theorem points10 : Fintype.card ((Fin 10 × W 241) ⊕ Fin 50) = 4890 := by
  rw [Fintype.card_sum,Fintype.card_prod,card_W,Fintype.card_fin,Fintype.card_fin]
theorem points11 : Fintype.card ((Fin 11 × W 241) ⊕ Fin 88) = 5412 := by
  rw [Fintype.card_sum,Fintype.card_prod,card_W,Fintype.card_fin,Fintype.card_fin]

/-- R(13,18) ≥ 4369. -/
theorem bound13_18 : 4369 ≤ ramseyNumber 13 18 := by
  have := good9.ramsey (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)
  rwa [card_W] at this
/-- R(13,19) ≥ 4891. -/
theorem bound13_19 : 4891 ≤ ramseyNumber 13 19 := by
  have := good10.ramsey (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)
  rwa [card_W] at this
/-- R(13,20) ≥ 5413. -/
theorem bound13_20 : 5413 ≤ ramseyNumber 13 20 := by
  have := good11.ramsey (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16 Q241.e8 (by decide) (by decide)
  rwa [card_W] at this

end Copies.New

#print axioms Copies.New.good9
#print axioms Copies.New.good10
#print axioms Copies.New.good11
#print axioms Copies.New.graph9
#print axioms Copies.New.graph10
#print axioms Copies.New.graph11
#print axioms Copies.New.points9
#print axioms Copies.New.points10
#print axioms Copies.New.points11
#print axioms Copies.New.bound13_18
#print axioms Copies.New.bound13_19
#print axioms Copies.New.bound13_20
