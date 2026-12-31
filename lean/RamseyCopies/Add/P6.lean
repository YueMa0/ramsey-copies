import RamseyCopies.Clique
import RamseyCopies.AddData

namespace Copies.New
open Copies.Bits
set_option maxRecDepth 20000

/-- Part 6 of 9 of the search for a red clique with 13 of the 88 new points: the first point lies in [8,12). -/
theorem part6 : chunk 101 (row 88 R241_11) 12 (2^88-1) 8 12 5 = true := by decide +kernel

end Copies.New
