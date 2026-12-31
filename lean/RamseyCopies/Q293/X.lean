/- q = 293: no complete multipartite set with excess 9 in a neighbourhood, part 1 of 1. -/
import RamseyCopies.S293

namespace Copies.Q293
open Copies.Circle

theorem x0 : xpiece 9 146 b nb 1 6 0 1 startX = true := by decide +kernel
theorem x1 : xpiece 9 146 b nb 1 6 1 2 startX = true := by decide +kernel
theorem x3 : xpiece 9 146 b nb 1 6 3 2 startX = true := by decide +kernel
theorem x5 : xpiece 9 146 b nb 1 6 5 2 startX = true := by decide +kernel
theorem x7 : xpiece 9 146 b nb 1 6 7 2 startX = true := by decide +kernel
theorem x9 : xpiece 9 146 b nb 1 6 9 2 startX = true := by decide +kernel
theorem x11 : xpiece 9 146 b nb 1 6 11 3 startX = true := by decide +kernel
theorem x14 : xpiece 9 146 b nb 1 6 14 2 startX = true := by decide +kernel
theorem x16 : xpiece 9 146 b nb 1 6 16 2 startX = true := by decide +kernel
theorem x18 : xpiece 9 146 b nb 1 6 18 3 startX = true := by decide +kernel
theorem x21 : xpiece 9 146 b nb 1 6 21 3 startX = true := by decide +kernel
theorem x24 : xpiece 9 146 b nb 1 6 24 3 startX = true := by decide +kernel
theorem x27 : xpiece 9 146 b nb 1 6 27 4 startX = true := by decide +kernel
theorem x31 : xpiece 9 146 b nb 1 6 31 5 startX = true := by decide +kernel
theorem x36 : xpiece 9 146 b nb 1 6 36 6 startX = true := by decide +kernel
theorem x42 : xpiece 9 146 b nb 1 6 42 10 startX = true := by decide +kernel
theorem x52 : xpiece 9 146 b nb 1 6 52 20 startX = true := by decide +kernel

theorem partX : xpiece 9 146 b nb 1 6 0 72 startX = true :=
  xpiece_add (a := 0) (m := 1) (n := 71) x0 (xpiece_add (a := 1) (m := 2) (n := 69) x1 (xpiece_add (a := 3) (m := 2) (n := 67) x3 (xpiece_add (a := 5) (m := 2) (n := 65) x5 (xpiece_add (a := 7) (m := 2) (n := 63) x7 (xpiece_add (a := 9) (m := 2) (n := 61) x9 (xpiece_add (a := 11) (m := 3) (n := 58) x11 (xpiece_add (a := 14) (m := 2) (n := 56) x14 (xpiece_add (a := 16) (m := 2) (n := 54) x16 (xpiece_add (a := 18) (m := 3) (n := 51) x18 (xpiece_add (a := 21) (m := 3) (n := 48) x21 (xpiece_add (a := 24) (m := 3) (n := 45) x24 (xpiece_add (a := 27) (m := 4) (n := 41) x27 (xpiece_add (a := 31) (m := 5) (n := 36) x31 (xpiece_add (a := 36) (m := 6) (n := 30) x36 (xpiece_add (a := 42) (m := 10) (n := 20) x42 x52)))))))))))))))

end Copies.Q293
