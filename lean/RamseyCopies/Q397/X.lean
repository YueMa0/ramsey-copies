/- q = 397: no complete multipartite set with excess 10 in a neighbourhood, part 1 of 1. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem x0_0 : xpiece 10 198 b nb 1 6 0 20 (into 10 198 b nb 0 startX) = true := by decide +kernel
theorem x0_20 : xpiece 10 198 b nb 1 6 20 30 (into 10 198 b nb 0 startX) = true := by decide +kernel
theorem x0 : xpiece 10 198 b nb 2 6 0 1 startX = true :=
  xpiece_cut (n := 50) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 30) x0_0 x0_20)
theorem x1_0 : xpiece 10 198 b nb 1 6 0 20 (into 10 198 b nb 1 startX) = true := by decide +kernel
theorem x1_20 : xpiece 10 198 b nb 1 6 20 28 (into 10 198 b nb 1 startX) = true := by decide +kernel
theorem x1 : xpiece 10 198 b nb 2 6 1 1 startX = true :=
  xpiece_cut (n := 48) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 28) x1_0 x1_20)
theorem x2_0 : xpiece 10 198 b nb 1 6 0 20 (into 10 198 b nb 2 startX) = true := by decide +kernel
theorem x2_20 : xpiece 10 198 b nb 1 6 20 28 (into 10 198 b nb 2 startX) = true := by decide +kernel
theorem x2 : xpiece 10 198 b nb 2 6 2 1 startX = true :=
  xpiece_cut (n := 48) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 28) x2_0 x2_20)
theorem x3_0 : xpiece 10 198 b nb 1 6 0 22 (into 10 198 b nb 3 startX) = true := by decide +kernel
theorem x3_22 : xpiece 10 198 b nb 1 6 22 22 (into 10 198 b nb 3 startX) = true := by decide +kernel
theorem x3 : xpiece 10 198 b nb 2 6 3 1 startX = true :=
  xpiece_cut (n := 44) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 22) (n := 22) x3_0 x3_22)
theorem x4_0 : xpiece 10 198 b nb 1 6 0 25 (into 10 198 b nb 4 startX) = true := by decide +kernel
theorem x4_25 : xpiece 10 198 b nb 1 6 25 21 (into 10 198 b nb 4 startX) = true := by decide +kernel
theorem x4 : xpiece 10 198 b nb 2 6 4 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 25) (n := 21) x4_0 x4_25)
theorem x5_0 : xpiece 10 198 b nb 1 6 0 19 (into 10 198 b nb 5 startX) = true := by decide +kernel
theorem x5_19 : xpiece 10 198 b nb 1 6 19 29 (into 10 198 b nb 5 startX) = true := by decide +kernel
theorem x5 : xpiece 10 198 b nb 2 6 5 1 startX = true :=
  xpiece_cut (n := 48) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 19) (n := 29) x5_0 x5_19)
theorem x6_0 : xpiece 10 198 b nb 1 6 0 27 (into 10 198 b nb 6 startX) = true := by decide +kernel
theorem x6_27 : xpiece 10 198 b nb 1 6 27 21 (into 10 198 b nb 6 startX) = true := by decide +kernel
theorem x6 : xpiece 10 198 b nb 2 6 6 1 startX = true :=
  xpiece_cut (n := 48) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 27) (n := 21) x6_0 x6_27)
theorem x7_0 : xpiece 10 198 b nb 1 6 0 37 (into 10 198 b nb 7 startX) = true := by decide +kernel
theorem x7_37 : xpiece 10 198 b nb 1 6 37 9 (into 10 198 b nb 7 startX) = true := by decide +kernel
theorem x7 : xpiece 10 198 b nb 2 6 7 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 37) (n := 9) x7_0 x7_37)
theorem x8_0 : xpiece 10 198 b nb 1 6 0 33 (into 10 198 b nb 8 startX) = true := by decide +kernel
theorem x8_33 : xpiece 10 198 b nb 1 6 33 13 (into 10 198 b nb 8 startX) = true := by decide +kernel
theorem x8 : xpiece 10 198 b nb 2 6 8 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 33) (n := 13) x8_0 x8_33)
theorem x9_0 : xpiece 10 198 b nb 1 6 0 35 (into 10 198 b nb 9 startX) = true := by decide +kernel
theorem x9_35 : xpiece 10 198 b nb 1 6 35 7 (into 10 198 b nb 9 startX) = true := by decide +kernel
theorem x9 : xpiece 10 198 b nb 2 6 9 1 startX = true :=
  xpiece_cut (n := 42) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 35) (n := 7) x9_0 x9_35)
theorem x10_0 : xpiece 10 198 b nb 1 6 0 24 (into 10 198 b nb 10 startX) = true := by decide +kernel
theorem x10_24 : xpiece 10 198 b nb 1 6 24 20 (into 10 198 b nb 10 startX) = true := by decide +kernel
theorem x10 : xpiece 10 198 b nb 2 6 10 1 startX = true :=
  xpiece_cut (n := 44) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 24) (n := 20) x10_0 x10_24)
theorem x11_0 : xpiece 10 198 b nb 1 6 0 23 (into 10 198 b nb 11 startX) = true := by decide +kernel
theorem x11_23 : xpiece 10 198 b nb 1 6 23 21 (into 10 198 b nb 11 startX) = true := by decide +kernel
theorem x11 : xpiece 10 198 b nb 2 6 11 1 startX = true :=
  xpiece_cut (n := 44) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 23) (n := 21) x11_0 x11_23)
theorem x12_0 : xpiece 10 198 b nb 1 6 0 30 (into 10 198 b nb 12 startX) = true := by decide +kernel
theorem x12_30 : xpiece 10 198 b nb 1 6 30 12 (into 10 198 b nb 12 startX) = true := by decide +kernel
theorem x12 : xpiece 10 198 b nb 2 6 12 1 startX = true :=
  xpiece_cut (n := 42) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 30) (n := 12) x12_0 x12_30)
theorem x13 : xpiece 10 198 b nb 2 6 13 1 startX = true := by decide +kernel
theorem x14 : xpiece 10 198 b nb 2 6 14 1 startX = true := by decide +kernel
theorem x15 : xpiece 10 198 b nb 2 6 15 1 startX = true := by decide +kernel
theorem x16 : xpiece 10 198 b nb 2 6 16 1 startX = true := by decide +kernel
theorem x17 : xpiece 10 198 b nb 2 6 17 1 startX = true := by decide +kernel
theorem x18 : xpiece 10 198 b nb 2 6 18 1 startX = true := by decide +kernel
theorem x19 : xpiece 10 198 b nb 2 6 19 1 startX = true := by decide +kernel
theorem x20 : xpiece 10 198 b nb 2 6 20 1 startX = true := by decide +kernel
theorem x21 : xpiece 10 198 b nb 2 6 21 1 startX = true := by decide +kernel
theorem x22 : xpiece 10 198 b nb 2 6 22 1 startX = true := by decide +kernel
theorem x23 : xpiece 10 198 b nb 2 6 23 1 startX = true := by decide +kernel
theorem x24 : xpiece 10 198 b nb 2 6 24 1 startX = true := by decide +kernel
theorem x25 : xpiece 10 198 b nb 2 6 25 1 startX = true := by decide +kernel
theorem x26 : xpiece 10 198 b nb 2 6 26 1 startX = true := by decide +kernel
theorem x27 : xpiece 10 198 b nb 2 6 27 1 startX = true := by decide +kernel
theorem x28 : xpiece 10 198 b nb 2 6 28 1 startX = true := by decide +kernel
theorem x29 : xpiece 10 198 b nb 2 6 29 1 startX = true := by decide +kernel
theorem x30 : xpiece 10 198 b nb 2 6 30 2 startX = true := by decide +kernel
theorem x32 : xpiece 10 198 b nb 2 6 32 2 startX = true := by decide +kernel
theorem x34 : xpiece 10 198 b nb 2 6 34 2 startX = true := by decide +kernel
theorem x36 : xpiece 10 198 b nb 2 6 36 2 startX = true := by decide +kernel
theorem x38 : xpiece 10 198 b nb 2 6 38 2 startX = true := by decide +kernel
theorem x40 : xpiece 10 198 b nb 2 6 40 2 startX = true := by decide +kernel
theorem x42 : xpiece 10 198 b nb 2 6 42 3 startX = true := by decide +kernel
theorem x45 : xpiece 10 198 b nb 2 6 45 2 startX = true := by decide +kernel
theorem x47 : xpiece 10 198 b nb 2 6 47 5 startX = true := by decide +kernel
theorem x52 : xpiece 10 198 b nb 2 6 52 5 startX = true := by decide +kernel
theorem x57 : xpiece 10 198 b nb 2 6 57 8 startX = true := by decide +kernel
theorem x65 : xpiece 10 198 b nb 2 6 65 33 startX = true := by decide +kernel

theorem partX : xpiece 10 198 b nb 2 6 0 98 startX = true :=
  xpiece_add (a := 0) (m := 1) (n := 97) x0 (xpiece_add (a := 1) (m := 1) (n := 96) x1 (xpiece_add (a := 2) (m := 1) (n := 95) x2 (xpiece_add (a := 3) (m := 1) (n := 94) x3 (xpiece_add (a := 4) (m := 1) (n := 93) x4 (xpiece_add (a := 5) (m := 1) (n := 92) x5 (xpiece_add (a := 6) (m := 1) (n := 91) x6 (xpiece_add (a := 7) (m := 1) (n := 90) x7 (xpiece_add (a := 8) (m := 1) (n := 89) x8 (xpiece_add (a := 9) (m := 1) (n := 88) x9 (xpiece_add (a := 10) (m := 1) (n := 87) x10 (xpiece_add (a := 11) (m := 1) (n := 86) x11 (xpiece_add (a := 12) (m := 1) (n := 85) x12 (xpiece_add (a := 13) (m := 1) (n := 84) x13 (xpiece_add (a := 14) (m := 1) (n := 83) x14 (xpiece_add (a := 15) (m := 1) (n := 82) x15 (xpiece_add (a := 16) (m := 1) (n := 81) x16 (xpiece_add (a := 17) (m := 1) (n := 80) x17 (xpiece_add (a := 18) (m := 1) (n := 79) x18 (xpiece_add (a := 19) (m := 1) (n := 78) x19 (xpiece_add (a := 20) (m := 1) (n := 77) x20 (xpiece_add (a := 21) (m := 1) (n := 76) x21 (xpiece_add (a := 22) (m := 1) (n := 75) x22 (xpiece_add (a := 23) (m := 1) (n := 74) x23 (xpiece_add (a := 24) (m := 1) (n := 73) x24 (xpiece_add (a := 25) (m := 1) (n := 72) x25 (xpiece_add (a := 26) (m := 1) (n := 71) x26 (xpiece_add (a := 27) (m := 1) (n := 70) x27 (xpiece_add (a := 28) (m := 1) (n := 69) x28 (xpiece_add (a := 29) (m := 1) (n := 68) x29 (xpiece_add (a := 30) (m := 2) (n := 66) x30 (xpiece_add (a := 32) (m := 2) (n := 64) x32 (xpiece_add (a := 34) (m := 2) (n := 62) x34 (xpiece_add (a := 36) (m := 2) (n := 60) x36 (xpiece_add (a := 38) (m := 2) (n := 58) x38 (xpiece_add (a := 40) (m := 2) (n := 56) x40 (xpiece_add (a := 42) (m := 3) (n := 53) x42 (xpiece_add (a := 45) (m := 2) (n := 51) x45 (xpiece_add (a := 47) (m := 5) (n := 46) x47 (xpiece_add (a := 52) (m := 5) (n := 41) x52 (xpiece_add (a := 57) (m := 8) (n := 33) x57 x65))))))))))))))))))))))))))))))))))))))))

end Copies.Q397
