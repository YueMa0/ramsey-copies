import RamseyCopies.Q241.Sq

namespace Copies.Q241
open Copies.Search
set_option maxRecDepth 20000

/-- Piece 8 of 14 of the search for a disjoint union of cliques with ∞, 0 in one clique, (1,true) in another and 10 more points: the first bit lies in [145,182). -/
theorem pieceC08 : piece 241 sq 1453 9 (start 241 sq) 145 182 100 = true := by decide +kernel

end Copies.Q241
