/- q = 293: the numbers of the base graph with 588 points.  Clique number at most 9, at most 14 points in an induced disjoint union of
   cliques, at most 18 points in an induced complete multipartite graph, excess at most 8. -/
import RamseyCopies.Q293.Facts
import RamseyCopies.Q293.K
import RamseyCopies.Q293.C
import RamseyCopies.Q293.X
import RamseyCopies.Squares
namespace Copies.Q293
open Copies.Double Copies.Circle Copies.Spaced

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec (i : Fin 293) : qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 293, j*j = i :=
  squares_spec (by decide +kernel) (by decide +kernel) i

theorem w9 : CliqueLe 293 sq 9 :=
  clique_fast facts powers (by decide) (tight_of (k := 6) (n := 66) powers.par (by decide +kernel)
    (partK))

theorem cluster14 : ClusterLe 293 sq 14 :=
  cluster_fast facts powers (by decide) w9 (by decide) (tight_of (k := 11) (n := 206) powers.par (by decide +kernel)
    (partC))

theorem F18 (S : Finset (W 293)) (mu : Multi (base 293 sq) S) : S.card ≤ 18 := multi_le facts w9 cluster14 mu

theorem long : Long 9 146 b (cells 9 146 (Double.startX 9 146 b nb)) 2 6 :=
  long_of (i := 1) (k := 6) (n := 72) powers.par (by decide +kernel)
    (partX)

theorem e8 (x : W 293) (H : Finset (W 293)) (nb : ∀ y ∈ H, (base 293 sq).Adj x y) (mu : Multi (base 293 sq) H) :
    H.card ≤ parts (base 293 sq) H + 8 :=
  excess_fast facts powers w9 cluster14 (by decide) (by decide) (by decide) long x H nb mu

/-- The three numbers of the copy lemma. -/
theorem numbers : clusterNumber (base 293 sq) ≤ 14 ∧ multiNumber (base 293 sq) ≤ 18 ∧ excess (base 293 sq) ≤ 8 :=
  numbers_le cluster14 F18 e8

end Copies.Q293

#print axioms Copies.Q293.cluster14
#print axioms Copies.Q293.e8
