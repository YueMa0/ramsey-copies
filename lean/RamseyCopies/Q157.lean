/- q = 157: the base graph has 316 points, clique number 8, no induced disjoint union of cliques with 12 points, and excess 7.
   Nine copies give R(12,17) ≥ 2845.  All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Root
import RamseyCopies.S157

namespace Copies.Q157
open Copies.Double Copies.Search RamseyIncrement

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec : ∀ i : Fin 157, qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 157, j*j = i := by decide +kernel

set_option maxRecDepth 20000 in
theorem small : Small 157 sq 1019 5 2 where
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

theorem facts : Facts 157 sq 1019 2 := facts_of_small small

/-- Every clique has at most 8 points. -/
theorem w8 : CliqueLe 157 sq 8 := clique_le facts (by decide) searchK
/-- c ≤ 11 -/
theorem c11 : ClusterLe 157 sq 11 := cluster_le facts (by decide) w8 (by decide) searchC
/-- e ≤ 7 -/
theorem e7 (x : W 157) (H : Finset (W 157)) (nb : ∀ y ∈ H, (base 157 sq).Adj x y) (mu : Multi (base 157 sq) H) :
    H.card ≤ parts (base 157 sq) H + 7 :=
  excess_two facts (factsE_of_small small) w8 c11 (by decide) (by decide) searchE x H nb mu

/-- The three base numbers: c ≤ 11, F ≤ 16, e ≤ 7. -/
theorem numbers : clusterNumber (base 157 sq) ≤ 11 ∧ multiNumber (base 157 sq) ≤ 16 ∧ excess (base 157 sq) ≤ 7 :=
  three_numbers facts w8 c11 e7

/-- The explicit graph: 9 copies of the base graph, 2844 points, no red K_12 and no blue K_17. -/
theorem graph : IsRamseyFree (copies (base 157 sq) 9) 12 17 :=
  copies_free (G := base 157 sq) c11 (fun _ mu => multi_le facts w8 c11 mu) e7 9

/-- R(12, m+8) ≥ 316 m + 1 for m ≥ 9. -/
theorem family (m : ℕ) (hm : 9 ≤ m) : 316*m + 1 ≤ ramseyNumber 12 (m+8) := by
  have := ramsey_with facts w8 c11 e7 m
  rw [show max (max (2*8) 11) (m+7) + 1 = m+8 by omega] at this
  have t : m * (2*(157+1)) + 1 ≤ ramseyNumber 12 (m+8) := this
  omega

/-- R(12,17) ≥ 2845. -/
theorem bound17 : 2845 ≤ ramseyNumber 12 17 := family 9 (by decide)

end Copies.Q157

#print axioms Copies.Q157.graph
#print axioms Copies.Q157.bound17
#print axioms Copies.Q157.family
#print axioms Copies.Q157.numbers
#print axioms Copies.Q157.sq_spec
