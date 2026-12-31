/- The graph on 112 new points: no 15 pairwise joined points, part 1 of 1. -/
import RamseyCopies.Ring112.Data

namespace Copies.Ring112

theorem red001 : redPart 13 0 1 (redTop 0) = true := by decide +kernel
theorem red002 : redPart 13 1 2 (redTop 0) = true := by decide +kernel
theorem red003 : redPart 13 3 2 (redTop 0) = true := by decide +kernel
theorem red004 : redPart 13 5 3 (redTop 0) = true := by decide +kernel
theorem red005 : redPart 13 8 3 (redTop 0) = true := by decide +kernel
theorem red006 : redPart 13 11 5 (redTop 0) = true := by decide +kernel
theorem red007 : redPart 13 16 112 (redTop 0) = true := by decide +kernel
theorem red008 : redPart 13 0 8 (redTop 1) = true := by decide +kernel
theorem red009 : redPart 13 8 112 (redTop 1) = true := by decide +kernel
theorem red010 : red 14 (redTop 2) = true := by decide +kernel
theorem red011 : red 14 (redTop 3) = true := by decide +kernel
theorem red012 : red 14 (redTop 4) = true := by decide +kernel
theorem red013 : red 14 (redTop 5) = true := by decide +kernel
theorem red014 : red 14 (redTop 6) = true := by decide +kernel
theorem red015 : red 14 (redTop 7) = true := by decide +kernel

end Copies.Ring112
