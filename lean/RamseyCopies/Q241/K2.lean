import RamseyCopies.Q241.Sq

namespace Copies.Q241
open Copies.Search
set_option maxRecDepth 20000

/-- Piece 2 of 2 of the search for a clique with ∞, 0 and 7 more points: the first bit lies in [29,1452). -/
theorem pieceK2 : piece 241 sq 1453 6 (startK 241 sq) 29 1452 100 = true := by decide +kernel

end Copies.Q241
