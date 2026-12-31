/- q = 397: the numbers of the base graph with 796 points.  Clique number at most 10, at most 14 points in an induced disjoint union of
   cliques, at most 20 points in an induced complete multipartite graph, excess at most 9. -/
import RamseyCopies.Q397.Facts
import RamseyCopies.Q397.K
import RamseyCopies.Q397.C01
import RamseyCopies.Q397.C02
import RamseyCopies.Q397.C03
import RamseyCopies.Q397.C04
import RamseyCopies.Q397.C05
import RamseyCopies.Q397.C06
import RamseyCopies.Q397.C07
import RamseyCopies.Q397.C08
import RamseyCopies.Q397.X
import RamseyCopies.Squares
namespace Copies.Q397
open Copies.Double Copies.Circle Copies.Spaced

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec (i : Fin 397) : qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 397, j*j = i :=
  squares_spec (by decide +kernel) (by decide +kernel) i

theorem w10 : CliqueLe 397 sq 10 :=
  clique_fast facts powers (by decide) (tight_of (k := 7) (n := 91) powers.par (by decide +kernel)
    (partK))

theorem cluster14 : ClusterLe 397 sq 14 :=
  cluster_fast facts powers (by decide) w10 (by decide) (tight_of (k := 11) (n := 284) powers.par (by decide +kernel)
    (piece_add (a := 0) (m := 11) (n := 273) partC01 (piece_add (a := 11) (m := 12) (n := 261) partC02 (piece_add (a := 23) (m := 14) (n := 247) partC03 (piece_add (a := 37) (m := 17) (n := 230) partC04 (piece_add (a := 54) (m := 22) (n := 208) partC05 (piece_add (a := 76) (m := 30) (n := 178) partC06 (piece_add (a := 106) (m := 56) (n := 122) partC07 partC08))))))))

theorem F20 (S : Finset (W 397)) (mu : Multi (base 397 sq) S) : S.card ≤ 20 := multi_le facts w10 cluster14 mu

theorem long : Long 10 198 b (cells 10 198 (Double.startX 10 198 b nb)) 3 6 :=
  long_of (i := 2) (k := 6) (n := 98) powers.par (by decide +kernel)
    (partX)

theorem e9 (x : W 397) (H : Finset (W 397)) (nb : ∀ y ∈ H, (base 397 sq).Adj x y) (mu : Multi (base 397 sq) H) :
    H.card ≤ parts (base 397 sq) H + 9 :=
  excess_fast facts powers w10 cluster14 (by decide) (by decide) (by decide) long x H nb mu

/-- The three numbers of the copy lemma. -/
theorem numbers : clusterNumber (base 397 sq) ≤ 14 ∧ multiNumber (base 397 sq) ≤ 20 ∧ excess (base 397 sq) ≤ 9 :=
  numbers_le cluster14 F20 e9

end Copies.Q397

#print axioms Copies.Q397.cluster14
#print axioms Copies.Q397.e9
