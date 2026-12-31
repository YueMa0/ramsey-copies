/- q = 157: the three searches, checked by the Lean kernel. -/
import RamseyCopies.Search

namespace Copies.Q157
open Copies.Search

/-- Bit i is 1 exactly when i is a nonzero square modulo 157. -/
def sq : ℕ := 0x161fb414d76af63826461899071bd5baca0b7e1a

set_option maxRecDepth 20000
/-- No 7 more points in a clique with ∞ and 0. -/
theorem searchK : run 157 sq 1019 7 (startK 157 sq) = true := by decide +kernel
/-- No 9 more points in a disjoint union of cliques with ∞, 0 in one clique and (1,true) in another. -/
theorem searchC : run 157 sq 1019 9 (start 157 sq) = true := by decide +kernel
/-- No 8 more points in two cliques, the first with ∞ and 0, joined neither to each other nor to (1,true). -/
theorem searchE : run 157 sq 1019 8 (startE 157 sq) = true := by decide +kernel

end Copies.Q157
