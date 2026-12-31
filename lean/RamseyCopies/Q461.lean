/- q = 461: the base graph has 924 points, clique number at most 12, no induced disjoint union of cliques with more than 15 points, and
   e(P) ≤ 10.  Part of the antipodal pairs between two copies is red (lemma B): the points are divided into classes without 4 pairwise
   adjacent points.  15 copies without 384 points give R(16,26) ≥ 13477.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q461.Numbers
import RamseyCopies.Q461.Flips
import RamseyCopies.Flip
import RamseyCopies.Plain

namespace Copies.Q461
open Copies.Double RamseyIncrement

set_option maxRecDepth 20000

theorem table : FlipTable 461 sq 2789 15 S C 384 3 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

/-- The explicit graph with 15 copies: no red K_16 and no blue K_26. -/
theorem graph : IsRamseyFree (shifted (antipodal facts) (flipOf 15 S) table.odd) 16 26 := table.graph facts w12 c15 e10

/-- It has 13476 points. -/
theorem points : Fintype.card {p : Fin 15 × W 461 // p.1 ≠ 0 ∨ flipOf 15 S p.2 ≠ 0} = 13476 := Nat.add_right_cancel table.points

/-- R(16,26) ≥ 13477. -/
theorem bound : 13477 ≤ ramseyNumber 16 26 := table.bound facts w12 c15 e10


end Copies.Q461

#print axioms Copies.Q461.table
#print axioms Copies.Q461.graph
#print axioms Copies.Q461.points
#print axioms Copies.Q461.bound
