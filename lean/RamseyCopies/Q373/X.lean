/- q = 373: no complete multipartite set with excess 10 in a neighbourhood, part 1 of 1. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem x0_0 : xpiece 10 186 b nb 0 7 0 28 (into 10 186 b nb 0 startX) = true := by decide +kernel
theorem x0_28 : xpiece 10 186 b nb 0 7 28 18 (into 10 186 b nb 0 startX) = true := by decide +kernel
theorem x0 : xpiece 10 186 b nb 1 7 0 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 28) (n := 18) x0_0 x0_28)
theorem x1_0 : xpiece 10 186 b nb 0 7 0 18 (into 10 186 b nb 1 startX) = true := by decide +kernel
theorem x1_18 : xpiece 10 186 b nb 0 7 18 24 (into 10 186 b nb 1 startX) = true := by decide +kernel
theorem x1 : xpiece 10 186 b nb 1 7 1 1 startX = true :=
  xpiece_cut (n := 42) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 18) (n := 24) x1_0 x1_18)
theorem x2_0 : xpiece 10 186 b nb 0 7 0 20 (into 10 186 b nb 2 startX) = true := by decide +kernel
theorem x2_20 : xpiece 10 186 b nb 0 7 20 22 (into 10 186 b nb 2 startX) = true := by decide +kernel
theorem x2 : xpiece 10 186 b nb 1 7 2 1 startX = true :=
  xpiece_cut (n := 42) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 22) x2_0 x2_20)
theorem x3_0 : xpiece 10 186 b nb 0 7 0 24 (into 10 186 b nb 3 startX) = true := by decide +kernel
theorem x3_24 : xpiece 10 186 b nb 0 7 24 22 (into 10 186 b nb 3 startX) = true := by decide +kernel
theorem x3 : xpiece 10 186 b nb 1 7 3 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 24) (n := 22) x3_0 x3_24)
theorem x4_0 : xpiece 10 186 b nb 0 7 0 18 (into 10 186 b nb 4 startX) = true := by decide +kernel
theorem x4_18 : xpiece 10 186 b nb 0 7 18 23 (into 10 186 b nb 4 startX) = true := by decide +kernel
theorem x4 : xpiece 10 186 b nb 1 7 4 1 startX = true :=
  xpiece_cut (n := 41) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 18) (n := 23) x4_0 x4_18)
theorem x5_0 : xpiece 10 186 b nb 0 7 0 24 (into 10 186 b nb 5 startX) = true := by decide +kernel
theorem x5_24 : xpiece 10 186 b nb 0 7 24 22 (into 10 186 b nb 5 startX) = true := by decide +kernel
theorem x5 : xpiece 10 186 b nb 1 7 5 1 startX = true :=
  xpiece_cut (n := 46) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 24) (n := 22) x5_0 x5_24)
theorem x6_0 : xpiece 10 186 b nb 0 7 0 32 (into 10 186 b nb 6 startX) = true := by decide +kernel
theorem x6_32 : xpiece 10 186 b nb 0 7 32 12 (into 10 186 b nb 6 startX) = true := by decide +kernel
theorem x6 : xpiece 10 186 b nb 1 7 6 1 startX = true :=
  xpiece_cut (n := 44) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 32) (n := 12) x6_0 x6_32)
theorem x7_0 : xpiece 10 186 b nb 0 7 0 18 (into 10 186 b nb 7 startX) = true := by decide +kernel
theorem x7_18 : xpiece 10 186 b nb 0 7 18 22 (into 10 186 b nb 7 startX) = true := by decide +kernel
theorem x7 : xpiece 10 186 b nb 1 7 7 1 startX = true :=
  xpiece_cut (n := 40) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 18) (n := 22) x7_0 x7_18)
theorem x8_0 : xpiece 10 186 b nb 0 7 0 17 (into 10 186 b nb 8 startX) = true := by decide +kernel
theorem x8_17 : xpiece 10 186 b nb 0 7 17 23 (into 10 186 b nb 8 startX) = true := by decide +kernel
theorem x8 : xpiece 10 186 b nb 1 7 8 1 startX = true :=
  xpiece_cut (n := 40) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 17) (n := 23) x8_0 x8_17)
theorem x9_0 : xpiece 10 186 b nb 0 7 0 20 (into 10 186 b nb 9 startX) = true := by decide +kernel
theorem x9_20 : xpiece 10 186 b nb 0 7 20 18 (into 10 186 b nb 9 startX) = true := by decide +kernel
theorem x9 : xpiece 10 186 b nb 1 7 9 1 startX = true :=
  xpiece_cut (n := 38) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 18) x9_0 x9_20)
theorem x10 : xpiece 10 186 b nb 1 7 10 1 startX = true := by decide +kernel
theorem x11_0 : xpiece 10 186 b nb 0 7 0 31 (into 10 186 b nb 11 startX) = true := by decide +kernel
theorem x11_31 : xpiece 10 186 b nb 0 7 31 13 (into 10 186 b nb 11 startX) = true := by decide +kernel
theorem x11 : xpiece 10 186 b nb 1 7 11 1 startX = true :=
  xpiece_cut (n := 44) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 31) (n := 13) x11_0 x11_31)
theorem x12_0 : xpiece 10 186 b nb 0 7 0 28 (into 10 186 b nb 12 startX) = true := by decide +kernel
theorem x12_28 : xpiece 10 186 b nb 0 7 28 13 (into 10 186 b nb 12 startX) = true := by decide +kernel
theorem x12 : xpiece 10 186 b nb 1 7 12 1 startX = true :=
  xpiece_cut (n := 41) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 28) (n := 13) x12_0 x12_28)
theorem x13_0 : xpiece 10 186 b nb 0 7 0 20 (into 10 186 b nb 13 startX) = true := by decide +kernel
theorem x13_20 : xpiece 10 186 b nb 0 7 20 16 (into 10 186 b nb 13 startX) = true := by decide +kernel
theorem x13 : xpiece 10 186 b nb 1 7 13 1 startX = true :=
  xpiece_cut (n := 36) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 20) (n := 16) x13_0 x13_20)
theorem x14_0 : xpiece 10 186 b nb 0 7 0 25 (into 10 186 b nb 14 startX) = true := by decide +kernel
theorem x14_25 : xpiece 10 186 b nb 0 7 25 15 (into 10 186 b nb 14 startX) = true := by decide +kernel
theorem x14 : xpiece 10 186 b nb 1 7 14 1 startX = true :=
  xpiece_cut (n := 40) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 25) (n := 15) x14_0 x14_25)
theorem x15_0 : xpiece 10 186 b nb 0 7 0 27 (into 10 186 b nb 15 startX) = true := by decide +kernel
theorem x15_27 : xpiece 10 186 b nb 0 7 27 5 (into 10 186 b nb 15 startX) = true := by decide +kernel
theorem x15 : xpiece 10 186 b nb 1 7 15 1 startX = true :=
  xpiece_cut (n := 32) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 27) (n := 5) x15_0 x15_27)
theorem x16_0 : xpiece 10 186 b nb 0 7 0 19 (into 10 186 b nb 16 startX) = true := by decide +kernel
theorem x16_19 : xpiece 10 186 b nb 0 7 19 18 (into 10 186 b nb 16 startX) = true := by decide +kernel
theorem x16 : xpiece 10 186 b nb 1 7 16 1 startX = true :=
  xpiece_cut (n := 37) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 19) (n := 18) x16_0 x16_19)
theorem x17_0 : xpiece 10 186 b nb 0 7 0 23 (into 10 186 b nb 17 startX) = true := by decide +kernel
theorem x17_23 : xpiece 10 186 b nb 0 7 23 12 (into 10 186 b nb 17 startX) = true := by decide +kernel
theorem x17 : xpiece 10 186 b nb 1 7 17 1 startX = true :=
  xpiece_cut (n := 35) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 23) (n := 12) x17_0 x17_23)
theorem x18 : xpiece 10 186 b nb 1 7 18 1 startX = true := by decide +kernel
theorem x19_0 : xpiece 10 186 b nb 0 7 0 31 (into 10 186 b nb 19 startX) = true := by decide +kernel
theorem x19_31 : xpiece 10 186 b nb 0 7 31 3 (into 10 186 b nb 19 startX) = true := by decide +kernel
theorem x19 : xpiece 10 186 b nb 1 7 19 1 startX = true :=
  xpiece_cut (n := 34) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 31) (n := 3) x19_0 x19_31)
theorem x20_0 : xpiece 10 186 b nb 0 7 0 24 (into 10 186 b nb 20 startX) = true := by decide +kernel
theorem x20_24 : xpiece 10 186 b nb 0 7 24 12 (into 10 186 b nb 20 startX) = true := by decide +kernel
theorem x20 : xpiece 10 186 b nb 1 7 20 1 startX = true :=
  xpiece_cut (n := 36) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 24) (n := 12) x20_0 x20_24)
theorem x21 : xpiece 10 186 b nb 1 7 21 1 startX = true := by decide +kernel
theorem x22_0 : xpiece 10 186 b nb 0 7 0 26 (into 10 186 b nb 22 startX) = true := by decide +kernel
theorem x22_26 : xpiece 10 186 b nb 0 7 26 7 (into 10 186 b nb 22 startX) = true := by decide +kernel
theorem x22 : xpiece 10 186 b nb 1 7 22 1 startX = true :=
  xpiece_cut (n := 33) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 26) (n := 7) x22_0 x22_26)
theorem x23 : xpiece 10 186 b nb 1 7 23 1 startX = true := by decide +kernel
theorem x24 : xpiece 10 186 b nb 1 7 24 1 startX = true := by decide +kernel
theorem x25_0 : xpiece 10 186 b nb 0 7 0 36 (into 10 186 b nb 25 startX) = true := by decide +kernel
theorem x25_36 : xpiece 10 186 b nb 0 7 36 2 (into 10 186 b nb 25 startX) = true := by decide +kernel
theorem x25 : xpiece 10 186 b nb 1 7 25 1 startX = true :=
  xpiece_cut (n := 38) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 36) (n := 2) x25_0 x25_36)
theorem x26 : xpiece 10 186 b nb 1 7 26 1 startX = true := by decide +kernel
theorem x27 : xpiece 10 186 b nb 1 7 27 1 startX = true := by decide +kernel
theorem x28 : xpiece 10 186 b nb 1 7 28 1 startX = true := by decide +kernel
theorem x29 : xpiece 10 186 b nb 1 7 29 1 startX = true := by decide +kernel
theorem x30 : xpiece 10 186 b nb 1 7 30 1 startX = true := by decide +kernel
theorem x31 : xpiece 10 186 b nb 1 7 31 1 startX = true := by decide +kernel
theorem x32 : xpiece 10 186 b nb 1 7 32 1 startX = true := by decide +kernel
theorem x33 : xpiece 10 186 b nb 1 7 33 1 startX = true := by decide +kernel
theorem x34 : xpiece 10 186 b nb 1 7 34 1 startX = true := by decide +kernel
theorem x35_0 : xpiece 10 186 b nb 0 7 0 26 (into 10 186 b nb 35 startX) = true := by decide +kernel
theorem x35_26 : xpiece 10 186 b nb 0 7 26 4 (into 10 186 b nb 35 startX) = true := by decide +kernel
theorem x35 : xpiece 10 186 b nb 1 7 35 1 startX = true :=
  xpiece_cut (n := 30) (by decide +kernel) (by decide +kernel) (xpiece_add (a := 0) (m := 26) (n := 4) x35_0 x35_26)
theorem x36 : xpiece 10 186 b nb 1 7 36 1 startX = true := by decide +kernel
theorem x37 : xpiece 10 186 b nb 1 7 37 1 startX = true := by decide +kernel
theorem x38 : xpiece 10 186 b nb 1 7 38 1 startX = true := by decide +kernel
theorem x39 : xpiece 10 186 b nb 1 7 39 1 startX = true := by decide +kernel
theorem x40 : xpiece 10 186 b nb 1 7 40 1 startX = true := by decide +kernel
theorem x41 : xpiece 10 186 b nb 1 7 41 1 startX = true := by decide +kernel
theorem x42 : xpiece 10 186 b nb 1 7 42 1 startX = true := by decide +kernel
theorem x43 : xpiece 10 186 b nb 1 7 43 1 startX = true := by decide +kernel
theorem x44 : xpiece 10 186 b nb 1 7 44 2 startX = true := by decide +kernel
theorem x46 : xpiece 10 186 b nb 1 7 46 1 startX = true := by decide +kernel
theorem x47 : xpiece 10 186 b nb 1 7 47 1 startX = true := by decide +kernel
theorem x48 : xpiece 10 186 b nb 1 7 48 1 startX = true := by decide +kernel
theorem x49 : xpiece 10 186 b nb 1 7 49 2 startX = true := by decide +kernel
theorem x51 : xpiece 10 186 b nb 1 7 51 2 startX = true := by decide +kernel
theorem x53 : xpiece 10 186 b nb 1 7 53 3 startX = true := by decide +kernel
theorem x56 : xpiece 10 186 b nb 1 7 56 3 startX = true := by decide +kernel
theorem x59 : xpiece 10 186 b nb 1 7 59 3 startX = true := by decide +kernel
theorem x62 : xpiece 10 186 b nb 1 7 62 3 startX = true := by decide +kernel
theorem x65 : xpiece 10 186 b nb 1 7 65 5 startX = true := by decide +kernel
theorem x70 : xpiece 10 186 b nb 1 7 70 6 startX = true := by decide +kernel
theorem x76 : xpiece 10 186 b nb 1 7 76 16 startX = true := by decide +kernel

theorem partX : xpiece 10 186 b nb 1 7 0 92 startX = true :=
  xpiece_add (a := 0) (m := 1) (n := 91) x0 (xpiece_add (a := 1) (m := 1) (n := 90) x1 (xpiece_add (a := 2) (m := 1) (n := 89) x2 (xpiece_add (a := 3) (m := 1) (n := 88) x3 (xpiece_add (a := 4) (m := 1) (n := 87) x4 (xpiece_add (a := 5) (m := 1) (n := 86) x5 (xpiece_add (a := 6) (m := 1) (n := 85) x6 (xpiece_add (a := 7) (m := 1) (n := 84) x7 (xpiece_add (a := 8) (m := 1) (n := 83) x8 (xpiece_add (a := 9) (m := 1) (n := 82) x9 (xpiece_add (a := 10) (m := 1) (n := 81) x10 (xpiece_add (a := 11) (m := 1) (n := 80) x11 (xpiece_add (a := 12) (m := 1) (n := 79) x12 (xpiece_add (a := 13) (m := 1) (n := 78) x13 (xpiece_add (a := 14) (m := 1) (n := 77) x14 (xpiece_add (a := 15) (m := 1) (n := 76) x15 (xpiece_add (a := 16) (m := 1) (n := 75) x16 (xpiece_add (a := 17) (m := 1) (n := 74) x17 (xpiece_add (a := 18) (m := 1) (n := 73) x18 (xpiece_add (a := 19) (m := 1) (n := 72) x19 (xpiece_add (a := 20) (m := 1) (n := 71) x20 (xpiece_add (a := 21) (m := 1) (n := 70) x21 (xpiece_add (a := 22) (m := 1) (n := 69) x22 (xpiece_add (a := 23) (m := 1) (n := 68) x23 (xpiece_add (a := 24) (m := 1) (n := 67) x24 (xpiece_add (a := 25) (m := 1) (n := 66) x25 (xpiece_add (a := 26) (m := 1) (n := 65) x26 (xpiece_add (a := 27) (m := 1) (n := 64) x27 (xpiece_add (a := 28) (m := 1) (n := 63) x28 (xpiece_add (a := 29) (m := 1) (n := 62) x29 (xpiece_add (a := 30) (m := 1) (n := 61) x30 (xpiece_add (a := 31) (m := 1) (n := 60) x31 (xpiece_add (a := 32) (m := 1) (n := 59) x32 (xpiece_add (a := 33) (m := 1) (n := 58) x33 (xpiece_add (a := 34) (m := 1) (n := 57) x34 (xpiece_add (a := 35) (m := 1) (n := 56) x35 (xpiece_add (a := 36) (m := 1) (n := 55) x36 (xpiece_add (a := 37) (m := 1) (n := 54) x37 (xpiece_add (a := 38) (m := 1) (n := 53) x38 (xpiece_add (a := 39) (m := 1) (n := 52) x39 (xpiece_add (a := 40) (m := 1) (n := 51) x40 (xpiece_add (a := 41) (m := 1) (n := 50) x41 (xpiece_add (a := 42) (m := 1) (n := 49) x42 (xpiece_add (a := 43) (m := 1) (n := 48) x43 (xpiece_add (a := 44) (m := 2) (n := 46) x44 (xpiece_add (a := 46) (m := 1) (n := 45) x46 (xpiece_add (a := 47) (m := 1) (n := 44) x47 (xpiece_add (a := 48) (m := 1) (n := 43) x48 (xpiece_add (a := 49) (m := 2) (n := 41) x49 (xpiece_add (a := 51) (m := 2) (n := 39) x51 (xpiece_add (a := 53) (m := 3) (n := 36) x53 (xpiece_add (a := 56) (m := 3) (n := 33) x56 (xpiece_add (a := 59) (m := 3) (n := 30) x59 (xpiece_add (a := 62) (m := 3) (n := 27) x62 (xpiece_add (a := 65) (m := 5) (n := 22) x65 (xpiece_add (a := 70) (m := 6) (n := 16) x70 x76)))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Copies.Q373
