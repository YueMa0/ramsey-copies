/- The graph on 65 new points: no 15 pairwise joined points, part 1 of 1. -/
import RamseyCopies.Ring065.Data

namespace Copies.Ring065

theorem red001 : redPart 13 0 2 (redTop 0) = true := by decide +kernel
theorem red002 : redPart 13 2 4 (redTop 0) = true := by decide +kernel
theorem red003 : redPart 13 6 65 (redTop 0) = true := by decide +kernel
theorem red004 : red 14 (redTop 1) = true := by decide +kernel
theorem red005 : red 14 (redTop 2) = true := by decide +kernel
theorem red006 : red 14 (redTop 3) = true := by decide +kernel
theorem red007 : red 14 (redTop 4) = true := by decide +kernel

end Copies.Ring065
