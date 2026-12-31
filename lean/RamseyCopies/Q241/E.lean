import RamseyCopies.Q241.Sq

namespace Copies.Q241
open Copies.Search
set_option maxRecDepth 20000

/-- No 9 more points in two cliques, the first with ∞ and 0, joined neither to each other nor to (1,true). -/
theorem searchE : run 241 sq 1453 9 (startE 241 sq) = true := by decide +kernel

end Copies.Q241
