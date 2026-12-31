/- The graph on 513 new points: no 10 pairwise unjoined points, part 1 of 1. -/
import RamseyCopies.Ring513.Data

namespace Copies.Ring513

theorem blue001 : bluePart 8 0 8 (blueTop 0) = true := by decide +kernel
theorem blue002 : bluePart 8 8 7 (blueTop 0) = true := by decide +kernel
theorem blue003 : bluePart 8 15 8 (blueTop 0) = true := by decide +kernel
theorem blue004 : bluePart 8 23 15 (blueTop 0) = true := by decide +kernel
theorem blue005 : bluePart 8 38 19 (blueTop 0) = true := by decide +kernel
theorem blue006 : bluePart 8 57 38 (blueTop 0) = true := by decide +kernel
theorem blue007 : bluePart 8 95 513 (blueTop 0) = true := by decide +kernel
theorem blue008 : bluePart 8 0 13 (blueTop 3) = true := by decide +kernel
theorem blue009 : bluePart 8 13 19 (blueTop 3) = true := by decide +kernel
theorem blue010 : bluePart 8 32 42 (blueTop 3) = true := by decide +kernel
theorem blue011 : bluePart 8 74 513 (blueTop 3) = true := by decide +kernel
theorem blue012 : blue 9 (blueTop 6) = true := by decide +kernel
theorem blue013 : blue 9 (blueTop 9) = true := by decide +kernel
theorem blue014 : blue 9 (blueTop 12) = true := by decide +kernel
theorem blue015 : blue 9 (blueTop 15) = true := by decide +kernel
theorem blue016 : blue 9 (blueTop 18) = true := by decide +kernel
theorem blue017 : blue 9 (blueTop 21) = true := by decide +kernel
theorem blue018 : blue 9 (blueTop 22) = true := by decide +kernel
theorem blue019 : blue 9 (blueTop 23) = true := by decide +kernel
theorem blue020 : blue 9 (blueTop 26) = true := by decide +kernel

end Copies.Ring513
