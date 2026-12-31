/- q = 157 with 11 new points (lemma A): ten copies of the base graph and 11 points give R(12,18) ≥ 3172.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Clique
import RamseyCopies.Far
import RamseyCopies.Q157
import RamseyCopies.AddData

namespace Copies.New
open Copies.Double Copies.Search Copies.Bits RamseyIncrement

set_option maxRecDepth 20000 in
/-- The conditions of lemma A for the 11 new points. -/
theorem good157 : Good 10 11 11 3 1 13 R157_10 S157_10 where
  log := by decide +kernel
  size := by decide +kernel
  star := by decide +kernel
  red := by decide +kernel
  blue := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

/-- The explicit graph on 3171 points: no red K_12 and no blue K_18. -/
theorem graph157 : IsRamseyFree (added (base 157 Q157.sq) (labels 10 S157_10) (graphOf 11 R157_10)) 12 18 :=
  good157.free (antipodal Q157.facts) Q157.w8 Q157.c11 (fun _ mu => multi_le Q157.facts Q157.w8 Q157.c11 mu) Q157.e7 (by decide) (by decide)

theorem points157 : Fintype.card ((Fin 10 × W 157) ⊕ Fin 11) = 3171 := by
  rw [Fintype.card_sum,Fintype.card_prod,card_W,Fintype.card_fin,Fintype.card_fin]

/-- R(12,18) ≥ 3172. -/
theorem bound12_18 : 3172 ≤ ramseyNumber 12 18 := by
  have := good157.ramsey (antipodal Q157.facts) Q157.w8 Q157.c11 (fun _ mu => multi_le Q157.facts Q157.w8 Q157.c11 mu) Q157.e7
    (by decide) (by decide)
  rwa [card_W] at this

end Copies.New

#print axioms Copies.New.good157
#print axioms Copies.New.graph157
#print axioms Copies.New.points157
#print axioms Copies.New.bound12_18
