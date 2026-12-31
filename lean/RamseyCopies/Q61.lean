/- q = 61: the base graph has 124 points, clique number 6 and no induced disjoint union of cliques with 9 points.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Root
import RamseyCopies.S61

namespace Copies.Q61
open Copies.Double Copies.Search RamseyIncrement

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec : ∀ i : Fin 61, qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 61, j*j = i := by decide +kernel

set_option maxRecDepth 20000 in
theorem small : Small 61 sq 373 2 2 where
  small := by decide +kernel
  even := by decide +kernel
  two := by decide +kernel
  zero := by decide +kernel
  per := by decide +kernel
  pow := by decide +kernel
  onto := by decide +kernel
  minus := by decide +kernel
  non := by decide +kernel
  inv := by decide +kernel
  turn1 := by decide +kernel
  turn3 := by decide +kernel
  odd := by decide +kernel
  dist := by decide +kernel
  large := by decide +kernel

theorem facts : Facts 61 sq 373 2 := facts_of_small small

/-- Every clique has at most 6 points. -/
theorem w6 : CliqueLe 61 sq 6 := clique_le facts (by decide) searchK
/-- c ≤ 8 -/
theorem c8 : ClusterLe 61 sq 8 := cluster_le facts (by decide) w6 (by decide) searchC
/-- e ≤ 5 -/
theorem e5 (x : W 61) (H : Finset (W 61)) (nb : ∀ y ∈ H, (base 61 sq).Adj x y) (mu : Multi (base 61 sq) H) :
    H.card ≤ parts (base 61 sq) H + 5 :=
  excess_le facts w6 c8 (by decide) (by decide) x H nb mu

/-- The three base numbers: c ≤ 8, F ≤ 12, e ≤ 5. -/
theorem numbers : clusterNumber (base 61 sq) ≤ 8 ∧ multiNumber (base 61 sq) ≤ 12 ∧ excess (base 61 sq) ≤ 5 :=
  three_numbers facts w6 c8 e5

end Copies.Q61

#print axioms Copies.Q61.numbers
#print axioms Copies.Q61.sq_spec
