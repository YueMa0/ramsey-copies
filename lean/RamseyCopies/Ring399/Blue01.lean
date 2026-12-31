/- The graph on 399 new points: no 9 pairwise unjoined points, part 1 of 1. -/
import RamseyCopies.Ring399.Data

namespace Copies.Ring399

theorem blue001 : bluePart 7 0 16 (blueTop 0) = true := by decide +kernel
theorem blue002 : bluePart 7 16 42 (blueTop 0) = true := by decide +kernel
theorem blue003 : bluePart 7 58 399 (blueTop 0) = true := by decide +kernel
theorem blue004 : blue 8 (blueTop 3) = true := by decide +kernel
theorem blue005 : blue 8 (blueTop 6) = true := by decide +kernel
theorem blue006 : blue 8 (blueTop 9) = true := by decide +kernel
theorem blue007 : blue 8 (blueTop 12) = true := by decide +kernel
theorem blue008 : blue 8 (blueTop 15) = true := by decide +kernel
theorem blue009 : blue 8 (blueTop 18) = true := by decide +kernel

end Copies.Ring399
