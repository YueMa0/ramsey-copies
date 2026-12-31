/- q = 293: no clique with 10 points, part 1 of 1. -/
import RamseyCopies.S293

namespace Copies.Q293
open Copies.Circle

theorem k0 : piece 9 146 b nb 6 0 66 startK = true := by decide +kernel

theorem partK : piece 9 146 b nb 6 0 66 startK = true :=
  k0

end Copies.Q293
