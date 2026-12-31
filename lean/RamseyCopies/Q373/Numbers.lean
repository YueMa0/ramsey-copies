/- q = 373: the numbers of the base graph with 748 points.  Clique number at most 9, at most 15 points in an induced disjoint union of
   cliques, at most 18 points in an induced complete multipartite graph, excess at most 9. -/
import RamseyCopies.Q373.Facts
import RamseyCopies.Q373.K
import RamseyCopies.Q373.C01
import RamseyCopies.Q373.C02
import RamseyCopies.Q373.C03
import RamseyCopies.Q373.C04
import RamseyCopies.Q373.X
import RamseyCopies.Squares
namespace Copies.Q373
open Copies.Double Copies.Circle Copies.Spaced

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
theorem sq_spec (i : Fin 373) : qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 373, j*j = i :=
  squares_spec (by decide +kernel) (by decide +kernel) i

theorem w9 : CliqueLe 373 sq 9 :=
  clique_fast facts powers (by decide) (tight_of (k := 6) (n := 86) powers.par (by decide +kernel)
    (partK))

theorem cluster15 : ClusterLe 373 sq 15 :=
  cluster_fast facts powers (by decide) w9 (by decide) (tight_of (k := 12) (n := 265) powers.par (by decide +kernel)
    (piece_add (a := 0) (m := 26) (n := 239) partC01 (piece_add (a := 26) (m := 40) (n := 199) partC02 (piece_add (a := 66) (m := 77) (n := 122) partC03 partC04))))

theorem F18 (S : Finset (W 373)) (mu : Multi (base 373 sq) S) : S.card ≤ 18 := multi_le facts w9 cluster15 mu

theorem long : Long 10 186 b (cells 10 186 (Double.startX 10 186 b nb)) 2 7 :=
  long_of (i := 1) (k := 7) (n := 92) powers.par (by decide +kernel)
    (partX)

theorem e9 (x : W 373) (H : Finset (W 373)) (nb : ∀ y ∈ H, (base 373 sq).Adj x y) (mu : Multi (base 373 sq) H) :
    H.card ≤ parts (base 373 sq) H + 9 :=
  excess_fast facts powers w9 cluster15 (by decide) (by decide) (by decide) long x H nb mu

/-- The three numbers of the copy lemma. -/
theorem numbers : clusterNumber (base 373 sq) ≤ 15 ∧ multiNumber (base 373 sq) ≤ 18 ∧ excess (base 373 sq) ≤ 9 :=
  numbers_le cluster15 F18 e9

end Copies.Q373

#print axioms Copies.Q373.cluster15
#print axioms Copies.Q373.e9
