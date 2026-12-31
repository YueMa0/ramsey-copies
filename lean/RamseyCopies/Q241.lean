/- q = 241: the base graph has 484 points, clique number 8, no induced disjoint union of cliques with 13 points, and excess 8.
   Copies of it give R(13, m+9) ≥ 484 m + 1 for m ≥ 8.  All computations are done by the Lean kernel (`decide +kernel`), no native
   code.  The long search for c is cut into the pieces Q241/C01 … Q241/C14. -/
import RamseyCopies.Root
import RamseyCopies.Q241.K1
import RamseyCopies.Q241.K2
import RamseyCopies.Q241.E
import RamseyCopies.Q241.C01
import RamseyCopies.Q241.C02
import RamseyCopies.Q241.C03
import RamseyCopies.Q241.C04
import RamseyCopies.Q241.C05
import RamseyCopies.Q241.C06
import RamseyCopies.Q241.C07
import RamseyCopies.Q241.C08
import RamseyCopies.Q241.C09
import RamseyCopies.Q241.C10
import RamseyCopies.Q241.C11
import RamseyCopies.Q241.C12
import RamseyCopies.Q241.C13
import RamseyCopies.Q241.C14

namespace Copies.Q241
open Copies.Double Copies.Search RamseyIncrement

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec : ∀ i : Fin 241, qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 241, j*j = i := by decide +kernel

/-! ### The searches -/

/-- No 7 more points in a clique with ∞ and 0. -/
theorem searchK : run 241 sq 1453 7 (startK 241 sq) = true :=
  Rest.run (k := 6) (Rest.glue pieceK1 (Rest.glue pieceK2 (Rest.last (by decide +kernel)) (by decide)) (by decide)) (by decide)

/-- No 10 more points in a disjoint union of cliques with ∞, 0 in one clique and (1,true) in another. -/
theorem searchC : run 241 sq 1453 10 (start 241 sq) = true := by
  have r : Rest 241 sq 1453 9 (start 241 sq) 1452 1 := Rest.last (by decide +kernel)
  have r := Rest.glue pieceC14 r (by decide)
  have r := Rest.glue pieceC13 r (by decide)
  have r := Rest.glue pieceC12 r (by decide)
  have r := Rest.glue pieceC11 r (by decide)
  have r := Rest.glue pieceC10 r (by decide)
  have r := Rest.glue pieceC09 r (by decide)
  have r := Rest.glue pieceC08 r (by decide)
  have r := Rest.glue pieceC07 r (by decide)
  have r := Rest.glue pieceC06 r (by decide)
  have r := Rest.glue pieceC05 r (by decide)
  have r := Rest.glue pieceC04 r (by decide)
  have r := Rest.glue pieceC03 r (by decide)
  have r := Rest.glue pieceC02 r (by decide)
  have r := Rest.glue pieceC01 r (by decide)
  exact r.run (by decide)

/-! ### The base graph -/

set_option maxRecDepth 20000 in
theorem small : Small 241 sq 1453 7 7 where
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

theorem facts : Facts 241 sq 1453 7 := facts_of_small small

/-- Every clique has at most 8 points. -/
theorem w8 : CliqueLe 241 sq 8 := clique_le facts (by decide) searchK
/-- c ≤ 12 -/
theorem c12 : ClusterLe 241 sq 12 := cluster_le facts (by decide) w8 (by decide) searchC
/-- F ≤ 16 -/
theorem F16 (S : Finset (W 241)) (mu : Multi (base 241 sq) S) : S.card ≤ 16 := multi_le facts w8 c12 mu
/-- e ≤ 8 -/
theorem e8 (x : W 241) (H : Finset (W 241)) (nb : ∀ y ∈ H, (base 241 sq).Adj x y) (mu : Multi (base 241 sq) H) :
    H.card ≤ parts (base 241 sq) H + 8 :=
  excess_two facts (factsE_of_small small) w8 c12 (by decide) (by decide) searchE x H nb mu

/-- The three base numbers: c ≤ 12, F ≤ 16, e ≤ 8. -/
theorem numbers : clusterNumber (base 241 sq) ≤ 12 ∧ multiNumber (base 241 sq) ≤ 16 ∧ excess (base 241 sq) ≤ 8 :=
  numbers_le c12 F16 e8

/-- The explicit graph: m ≥ 8 copies of the base graph, 484 m points, have no red K_13 and no blue K_(m+9). -/
theorem graph (m : ℕ) (hm : 8 ≤ m) : IsRamseyFree (copies (base 241 sq) m) 13 (m+9) := by
  have := copies_free (G := base 241 sq) c12 F16 e8 m
  rwa [show max 16 (m+8) + 1 = m+9 by omega] at this

/-- R(13, m+9) ≥ 484 m + 1 for m ≥ 8. -/
theorem family (m : ℕ) (hm : 8 ≤ m) : 484*m + 1 ≤ ramseyNumber 13 (m+9) := by
  have := ramsey_of_bounds (G := base 241 sq) c12 F16 e8 m
  rw [show max 16 (m+8) + 1 = m+9 by omega,card_W] at this
  have t : m * (2*(241+1)) + 1 ≤ ramseyNumber 13 (m+9) := this
  omega

/-- R(13,17) ≥ 3873. -/
theorem bound17 : 3873 ≤ ramseyNumber 13 17 := family 8 (by decide)

end Copies.Q241

#print axioms Copies.Q241.numbers
#print axioms Copies.Q241.graph
#print axioms Copies.Q241.family
#print axioms Copies.Q241.bound17
#print axioms Copies.Q241.sq_spec
