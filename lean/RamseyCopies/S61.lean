/- q = 61: the two searches, checked by the Lean kernel. -/
import RamseyCopies.Search

namespace Copies.Q61
open Copies.Search

/-- Bit i is 1 exactly when i is a nonzero square modulo 61. -/
def sq : ℕ := 0x1713e6940a59f23a

set_option maxRecDepth 20000
/-- No 5 more points in a clique with ∞ and 0. -/
theorem searchK : run 61 sq 373 5 (startK 61 sq) = true := by decide +kernel
/-- No 6 more points in a disjoint union of cliques with ∞, 0 in one clique and (1,true) in another. -/
theorem searchC : run 61 sq 373 6 (start 61 sq) = true := by decide +kernel

end Copies.Q61
