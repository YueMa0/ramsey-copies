import RamseyCopies.Q241.Sq

namespace Copies.Q241
open Copies.Search
set_option maxRecDepth 20000

/-- Piece 1 of 2 of the search for a clique with ∞, 0 and 7 more points: the first bit lies in [0,29). -/
theorem pieceK1 : piece 241 sq 1453 6 (startK 241 sq) 0 29 100 = true := by decide +kernel

end Copies.Q241
