/- q = 373: no clique with 10 points, part 1 of 1. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem k0 : piece 10 186 b nb 6 0 86 startK = true := by decide +kernel

theorem partK : piece 10 186 b nb 6 0 86 startK = true :=
  k0

end Copies.Q373
