/- q = 433: the base graph has 868 points, clique number at most 12, no induced disjoint union of cliques with more than 14 points, and
   e(P) ≤ 10.  Part of the antipodal pairs between two copies is red (lemma B): the points are divided into classes without 3 pairwise
   adjacent points.  24 copies without 330 points give R(15,35) ≥ 20503.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q433.Numbers
import RamseyCopies.Q433.Flips
import RamseyCopies.Flip
import RamseyCopies.Plain

namespace Copies.Q433
open Copies.Double RamseyIncrement

set_option maxRecDepth 20000

theorem table : FlipTable 433 sq 2621 24 S C 330 2 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

/-- The explicit graph with 24 copies: no red K_15 and no blue K_35. -/
theorem graph : IsRamseyFree (shifted (antipodal facts) (flipOf 24 S) table.odd) 15 35 := table.graph facts w12 c14 e10

/-- It has 20502 points. -/
theorem points : Fintype.card {p : Fin 24 × W 433 // p.1 ≠ 0 ∨ flipOf 24 S p.2 ≠ 0} = 20502 := Nat.add_right_cancel table.points

/-- R(15,35) ≥ 20503. -/
theorem bound : 20503 ≤ ramseyNumber 15 35 := table.bound facts w12 c14 e10


end Copies.Q433

#print axioms Copies.Q433.table
#print axioms Copies.Q433.graph
#print axioms Copies.Q433.points
#print axioms Copies.Q433.bound
