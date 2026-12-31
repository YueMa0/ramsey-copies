import RamseyCopies.Q241.Sq

namespace Copies.Q241
open Copies.Search
set_option maxRecDepth 20000

/-- Piece 14 of 14 of the search for a disjoint union of cliques with ∞, 0 in one clique, (1,true) in another and 10 more points: the first bit lies in [1242,1452). -/
theorem pieceC14 : piece 241 sq 1453 9 (start 241 sq) 1242 1452 100 = true := by decide +kernel

end Copies.Q241
