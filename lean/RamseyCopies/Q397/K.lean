/- q = 397: no clique with 11 points, part 1 of 1. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem k0 : piece 10 198 b nb 7 0 29 startK = true := by decide +kernel
theorem k29 : piece 10 198 b nb 7 29 62 startK = true := by decide +kernel

theorem partK : piece 10 198 b nb 7 0 91 startK = true :=
  piece_add (a := 0) (m := 29) (n := 62) k0 k29

end Copies.Q397
