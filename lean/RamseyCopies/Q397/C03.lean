/- q = 397: no induced disjoint union of cliques with 15 points, part 3 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c23_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23_9 : piece 10 198 b nb 10 9 10 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23_19 : piece 10 198 b nb 10 19 14 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23_33 : piece 10 198 b nb 10 33 16 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23_49 : piece 10 198 b nb 10 49 41 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23_90 : piece 10 198 b nb 10 90 37 (into 10 198 b nb 23 startC) = true := by decide +kernel
theorem c23 : piece 10 198 b nb 11 23 1 startC = true :=
  piece_cut (n := 127) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 118) c23_0 (piece_add (a := 9) (m := 10) (n := 108) c23_9 (piece_add (a := 19) (m := 14) (n := 94) c23_19 (piece_add (a := 33) (m := 16) (n := 78) c23_33 (piece_add (a := 49) (m := 41) (n := 37) c23_49 c23_90)))))
theorem c24_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 24 startC) = true := by decide +kernel
theorem c24_12 : piece 10 198 b nb 10 12 15 (into 10 198 b nb 24 startC) = true := by decide +kernel
theorem c24_27 : piece 10 198 b nb 10 27 25 (into 10 198 b nb 24 startC) = true := by decide +kernel
theorem c24_52 : piece 10 198 b nb 10 52 46 (into 10 198 b nb 24 startC) = true := by decide +kernel
theorem c24_98 : piece 10 198 b nb 10 98 25 (into 10 198 b nb 24 startC) = true := by decide +kernel
theorem c24 : piece 10 198 b nb 11 24 1 startC = true :=
  piece_cut (n := 123) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 111) c24_0 (piece_add (a := 12) (m := 15) (n := 96) c24_12 (piece_add (a := 27) (m := 25) (n := 71) c24_27 (piece_add (a := 52) (m := 46) (n := 25) c24_52 c24_98))))
theorem c25_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25_8 : piece 10 198 b nb 10 8 11 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25_19 : piece 10 198 b nb 10 19 13 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25_32 : piece 10 198 b nb 10 32 22 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25_54 : piece 10 198 b nb 10 54 61 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25_115 : piece 10 198 b nb 10 115 11 (into 10 198 b nb 25 startC) = true := by decide +kernel
theorem c25 : piece 10 198 b nb 11 25 1 startC = true :=
  piece_cut (n := 126) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 118) c25_0 (piece_add (a := 8) (m := 11) (n := 107) c25_8 (piece_add (a := 19) (m := 13) (n := 94) c25_19 (piece_add (a := 32) (m := 22) (n := 72) c25_32 (piece_add (a := 54) (m := 61) (n := 11) c25_54 c25_115)))))
theorem c26_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26_8 : piece 10 198 b nb 10 8 11 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26_19 : piece 10 198 b nb 10 19 14 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26_33 : piece 10 198 b nb 10 33 17 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26_50 : piece 10 198 b nb 10 50 39 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26_89 : piece 10 198 b nb 10 89 36 (into 10 198 b nb 26 startC) = true := by decide +kernel
theorem c26 : piece 10 198 b nb 11 26 1 startC = true :=
  piece_cut (n := 125) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 117) c26_0 (piece_add (a := 8) (m := 11) (n := 106) c26_8 (piece_add (a := 19) (m := 14) (n := 92) c26_19 (piece_add (a := 33) (m := 17) (n := 75) c26_33 (piece_add (a := 50) (m := 39) (n := 36) c26_50 c26_89)))))
theorem c27_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27_9 : piece 10 198 b nb 10 9 11 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27_20 : piece 10 198 b nb 10 20 14 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27_34 : piece 10 198 b nb 10 34 20 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27_54 : piece 10 198 b nb 10 54 38 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27_92 : piece 10 198 b nb 10 92 26 (into 10 198 b nb 27 startC) = true := by decide +kernel
theorem c27 : piece 10 198 b nb 11 27 1 startC = true :=
  piece_cut (n := 118) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 109) c27_0 (piece_add (a := 9) (m := 11) (n := 98) c27_9 (piece_add (a := 20) (m := 14) (n := 84) c27_20 (piece_add (a := 34) (m := 20) (n := 64) c27_34 (piece_add (a := 54) (m := 38) (n := 26) c27_54 c27_92)))))
theorem c28_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 28 startC) = true := by decide +kernel
theorem c28_11 : piece 10 198 b nb 10 11 12 (into 10 198 b nb 28 startC) = true := by decide +kernel
theorem c28_23 : piece 10 198 b nb 10 23 18 (into 10 198 b nb 28 startC) = true := by decide +kernel
theorem c28_41 : piece 10 198 b nb 10 41 28 (into 10 198 b nb 28 startC) = true := by decide +kernel
theorem c28_69 : piece 10 198 b nb 10 69 51 (into 10 198 b nb 28 startC) = true := by decide +kernel
theorem c28 : piece 10 198 b nb 11 28 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 109) c28_0 (piece_add (a := 11) (m := 12) (n := 97) c28_11 (piece_add (a := 23) (m := 18) (n := 79) c28_23 (piece_add (a := 41) (m := 28) (n := 51) c28_41 c28_69))))
theorem c29_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 29 startC) = true := by decide +kernel
theorem c29_9 : piece 10 198 b nb 10 9 11 (into 10 198 b nb 29 startC) = true := by decide +kernel
theorem c29_20 : piece 10 198 b nb 10 20 16 (into 10 198 b nb 29 startC) = true := by decide +kernel
theorem c29_36 : piece 10 198 b nb 10 36 25 (into 10 198 b nb 29 startC) = true := by decide +kernel
theorem c29_61 : piece 10 198 b nb 10 61 60 (into 10 198 b nb 29 startC) = true := by decide +kernel
theorem c29 : piece 10 198 b nb 11 29 1 startC = true :=
  piece_cut (n := 121) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 112) c29_0 (piece_add (a := 9) (m := 11) (n := 101) c29_9 (piece_add (a := 20) (m := 16) (n := 85) c29_20 (piece_add (a := 36) (m := 25) (n := 60) c29_36 c29_61))))
theorem c30_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 30 startC) = true := by decide +kernel
theorem c30_9 : piece 10 198 b nb 10 9 12 (into 10 198 b nb 30 startC) = true := by decide +kernel
theorem c30_21 : piece 10 198 b nb 10 21 17 (into 10 198 b nb 30 startC) = true := by decide +kernel
theorem c30_38 : piece 10 198 b nb 10 38 30 (into 10 198 b nb 30 startC) = true := by decide +kernel
theorem c30_68 : piece 10 198 b nb 10 68 52 (into 10 198 b nb 30 startC) = true := by decide +kernel
theorem c30 : piece 10 198 b nb 11 30 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 111) c30_0 (piece_add (a := 9) (m := 12) (n := 99) c30_9 (piece_add (a := 21) (m := 17) (n := 82) c30_21 (piece_add (a := 38) (m := 30) (n := 52) c30_38 c30_68))))
theorem c31_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 31 startC) = true := by decide +kernel
theorem c31_11 : piece 10 198 b nb 10 11 15 (into 10 198 b nb 31 startC) = true := by decide +kernel
theorem c31_26 : piece 10 198 b nb 10 26 19 (into 10 198 b nb 31 startC) = true := by decide +kernel
theorem c31_45 : piece 10 198 b nb 10 45 40 (into 10 198 b nb 31 startC) = true := by decide +kernel
theorem c31_85 : piece 10 198 b nb 10 85 34 (into 10 198 b nb 31 startC) = true := by decide +kernel
theorem c31 : piece 10 198 b nb 11 31 1 startC = true :=
  piece_cut (n := 119) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 108) c31_0 (piece_add (a := 11) (m := 15) (n := 93) c31_11 (piece_add (a := 26) (m := 19) (n := 74) c31_26 (piece_add (a := 45) (m := 40) (n := 34) c31_45 c31_85))))
theorem c32_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 32 startC) = true := by decide +kernel
theorem c32_11 : piece 10 198 b nb 10 11 13 (into 10 198 b nb 32 startC) = true := by decide +kernel
theorem c32_24 : piece 10 198 b nb 10 24 16 (into 10 198 b nb 32 startC) = true := by decide +kernel
theorem c32_40 : piece 10 198 b nb 10 40 30 (into 10 198 b nb 32 startC) = true := by decide +kernel
theorem c32_70 : piece 10 198 b nb 10 70 43 (into 10 198 b nb 32 startC) = true := by decide +kernel
theorem c32 : piece 10 198 b nb 11 32 1 startC = true :=
  piece_cut (n := 113) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 102) c32_0 (piece_add (a := 11) (m := 13) (n := 89) c32_11 (piece_add (a := 24) (m := 16) (n := 73) c32_24 (piece_add (a := 40) (m := 30) (n := 43) c32_40 c32_70))))
theorem c33_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 33 startC) = true := by decide +kernel
theorem c33_10 : piece 10 198 b nb 10 10 13 (into 10 198 b nb 33 startC) = true := by decide +kernel
theorem c33_23 : piece 10 198 b nb 10 23 18 (into 10 198 b nb 33 startC) = true := by decide +kernel
theorem c33_41 : piece 10 198 b nb 10 41 32 (into 10 198 b nb 33 startC) = true := by decide +kernel
theorem c33_73 : piece 10 198 b nb 10 73 50 (into 10 198 b nb 33 startC) = true := by decide +kernel
theorem c33 : piece 10 198 b nb 11 33 1 startC = true :=
  piece_cut (n := 123) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 113) c33_0 (piece_add (a := 10) (m := 13) (n := 100) c33_10 (piece_add (a := 23) (m := 18) (n := 82) c33_23 (piece_add (a := 41) (m := 32) (n := 50) c33_41 c33_73))))
theorem c34_0 : piece 10 198 b nb 10 0 13 (into 10 198 b nb 34 startC) = true := by decide +kernel
theorem c34_13 : piece 10 198 b nb 10 13 17 (into 10 198 b nb 34 startC) = true := by decide +kernel
theorem c34_30 : piece 10 198 b nb 10 30 30 (into 10 198 b nb 34 startC) = true := by decide +kernel
theorem c34_60 : piece 10 198 b nb 10 60 59 (into 10 198 b nb 34 startC) = true := by decide +kernel
theorem c34 : piece 10 198 b nb 11 34 1 startC = true :=
  piece_cut (n := 119) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 13) (n := 106) c34_0 (piece_add (a := 13) (m := 17) (n := 89) c34_13 (piece_add (a := 30) (m := 30) (n := 59) c34_30 c34_60)))
theorem c35_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 35 startC) = true := by decide +kernel
theorem c35_11 : piece 10 198 b nb 10 11 15 (into 10 198 b nb 35 startC) = true := by decide +kernel
theorem c35_26 : piece 10 198 b nb 10 26 24 (into 10 198 b nb 35 startC) = true := by decide +kernel
theorem c35_50 : piece 10 198 b nb 10 50 69 (into 10 198 b nb 35 startC) = true := by decide +kernel
theorem c35 : piece 10 198 b nb 11 35 1 startC = true :=
  piece_cut (n := 119) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 108) c35_0 (piece_add (a := 11) (m := 15) (n := 93) c35_11 (piece_add (a := 26) (m := 24) (n := 69) c35_26 c35_50)))
theorem c36_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 36 startC) = true := by decide +kernel
theorem c36_9 : piece 10 198 b nb 10 9 11 (into 10 198 b nb 36 startC) = true := by decide +kernel
theorem c36_20 : piece 10 198 b nb 10 20 17 (into 10 198 b nb 36 startC) = true := by decide +kernel
theorem c36_37 : piece 10 198 b nb 10 37 25 (into 10 198 b nb 36 startC) = true := by decide +kernel
theorem c36_62 : piece 10 198 b nb 10 62 57 (into 10 198 b nb 36 startC) = true := by decide +kernel
theorem c36 : piece 10 198 b nb 11 36 1 startC = true :=
  piece_cut (n := 119) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 110) c36_0 (piece_add (a := 9) (m := 11) (n := 99) c36_9 (piece_add (a := 20) (m := 17) (n := 82) c36_20 (piece_add (a := 37) (m := 25) (n := 57) c36_37 c36_62))))

theorem partC03 : piece 10 198 b nb 11 23 14 startC = true :=
  piece_add (a := 23) (m := 1) (n := 13) c23 (piece_add (a := 24) (m := 1) (n := 12) c24 (piece_add (a := 25) (m := 1) (n := 11) c25 (piece_add (a := 26) (m := 1) (n := 10) c26 (piece_add (a := 27) (m := 1) (n := 9) c27 (piece_add (a := 28) (m := 1) (n := 8) c28 (piece_add (a := 29) (m := 1) (n := 7) c29 (piece_add (a := 30) (m := 1) (n := 6) c30 (piece_add (a := 31) (m := 1) (n := 5) c31 (piece_add (a := 32) (m := 1) (n := 4) c32 (piece_add (a := 33) (m := 1) (n := 3) c33 (piece_add (a := 34) (m := 1) (n := 2) c34 (piece_add (a := 35) (m := 1) (n := 1) c35 c36))))))))))))

end Copies.Q397
