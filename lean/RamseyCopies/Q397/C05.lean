/- q = 397: no induced disjoint union of cliques with 15 points, part 5 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c54_0 : piece 10 198 b nb 10 0 13 (into 10 198 b nb 54 startC) = true := by decide +kernel
theorem c54_13 : piece 10 198 b nb 10 13 19 (into 10 198 b nb 54 startC) = true := by decide +kernel
theorem c54_32 : piece 10 198 b nb 10 32 44 (into 10 198 b nb 54 startC) = true := by decide +kernel
theorem c54_76 : piece 10 198 b nb 10 76 37 (into 10 198 b nb 54 startC) = true := by decide +kernel
theorem c54 : piece 10 198 b nb 11 54 1 startC = true :=
  piece_cut (n := 113) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 13) (n := 100) c54_0 (piece_add (a := 13) (m := 19) (n := 81) c54_13 (piece_add (a := 32) (m := 44) (n := 37) c54_32 c54_76)))
theorem c55_0 : piece 10 198 b nb 10 0 14 (into 10 198 b nb 55 startC) = true := by decide +kernel
theorem c55_14 : piece 10 198 b nb 10 14 18 (into 10 198 b nb 55 startC) = true := by decide +kernel
theorem c55_32 : piece 10 198 b nb 10 32 34 (into 10 198 b nb 55 startC) = true := by decide +kernel
theorem c55_66 : piece 10 198 b nb 10 66 39 (into 10 198 b nb 55 startC) = true := by decide +kernel
theorem c55 : piece 10 198 b nb 11 55 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 14) (n := 91) c55_0 (piece_add (a := 14) (m := 18) (n := 73) c55_14 (piece_add (a := 32) (m := 34) (n := 39) c55_32 c55_66)))
theorem c56_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 56 startC) = true := by decide +kernel
theorem c56_16 : piece 10 198 b nb 10 16 21 (into 10 198 b nb 56 startC) = true := by decide +kernel
theorem c56_37 : piece 10 198 b nb 10 37 69 (into 10 198 b nb 56 startC) = true := by decide +kernel
theorem c56 : piece 10 198 b nb 11 56 1 startC = true :=
  piece_cut (n := 106) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 90) c56_0 (piece_add (a := 16) (m := 21) (n := 69) c56_16 c56_37))
theorem c57_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 57 startC) = true := by decide +kernel
theorem c57_12 : piece 10 198 b nb 10 12 13 (into 10 198 b nb 57 startC) = true := by decide +kernel
theorem c57_25 : piece 10 198 b nb 10 25 26 (into 10 198 b nb 57 startC) = true := by decide +kernel
theorem c57_51 : piece 10 198 b nb 10 51 54 (into 10 198 b nb 57 startC) = true := by decide +kernel
theorem c57 : piece 10 198 b nb 11 57 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 93) c57_0 (piece_add (a := 12) (m := 13) (n := 80) c57_12 (piece_add (a := 25) (m := 26) (n := 54) c57_25 c57_51)))
theorem c58_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 58 startC) = true := by decide +kernel
theorem c58_12 : piece 10 198 b nb 10 12 13 (into 10 198 b nb 58 startC) = true := by decide +kernel
theorem c58_25 : piece 10 198 b nb 10 25 24 (into 10 198 b nb 58 startC) = true := by decide +kernel
theorem c58_49 : piece 10 198 b nb 10 49 56 (into 10 198 b nb 58 startC) = true := by decide +kernel
theorem c58 : piece 10 198 b nb 11 58 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 93) c58_0 (piece_add (a := 12) (m := 13) (n := 80) c58_12 (piece_add (a := 25) (m := 24) (n := 56) c58_25 c58_49)))
theorem c59_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 59 startC) = true := by decide +kernel
theorem c59_15 : piece 10 198 b nb 10 15 20 (into 10 198 b nb 59 startC) = true := by decide +kernel
theorem c59_35 : piece 10 198 b nb 10 35 35 (into 10 198 b nb 59 startC) = true := by decide +kernel
theorem c59_70 : piece 10 198 b nb 10 70 35 (into 10 198 b nb 59 startC) = true := by decide +kernel
theorem c59 : piece 10 198 b nb 11 59 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 90) c59_0 (piece_add (a := 15) (m := 20) (n := 70) c59_15 (piece_add (a := 35) (m := 35) (n := 35) c59_35 c59_70)))
theorem c60_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 60 startC) = true := by decide +kernel
theorem c60_15 : piece 10 198 b nb 10 15 17 (into 10 198 b nb 60 startC) = true := by decide +kernel
theorem c60_32 : piece 10 198 b nb 10 32 46 (into 10 198 b nb 60 startC) = true := by decide +kernel
theorem c60_78 : piece 10 198 b nb 10 78 30 (into 10 198 b nb 60 startC) = true := by decide +kernel
theorem c60 : piece 10 198 b nb 11 60 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 93) c60_0 (piece_add (a := 15) (m := 17) (n := 76) c60_15 (piece_add (a := 32) (m := 46) (n := 30) c60_32 c60_78)))
theorem c61_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 61 startC) = true := by decide +kernel
theorem c61_15 : piece 10 198 b nb 10 15 24 (into 10 198 b nb 61 startC) = true := by decide +kernel
theorem c61_39 : piece 10 198 b nb 10 39 48 (into 10 198 b nb 61 startC) = true := by decide +kernel
theorem c61_87 : piece 10 198 b nb 10 87 14 (into 10 198 b nb 61 startC) = true := by decide +kernel
theorem c61 : piece 10 198 b nb 11 61 1 startC = true :=
  piece_cut (n := 101) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 86) c61_0 (piece_add (a := 15) (m := 24) (n := 62) c61_15 (piece_add (a := 39) (m := 48) (n := 14) c61_39 c61_87)))
theorem c62_0 : piece 10 198 b nb 10 0 19 (into 10 198 b nb 62 startC) = true := by decide +kernel
theorem c62_19 : piece 10 198 b nb 10 19 29 (into 10 198 b nb 62 startC) = true := by decide +kernel
theorem c62_48 : piece 10 198 b nb 10 48 59 (into 10 198 b nb 62 startC) = true := by decide +kernel
theorem c62 : piece 10 198 b nb 11 62 1 startC = true :=
  piece_cut (n := 107) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 88) c62_0 (piece_add (a := 19) (m := 29) (n := 59) c62_19 c62_48))
theorem c63_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 63 startC) = true := by decide +kernel
theorem c63_16 : piece 10 198 b nb 10 16 25 (into 10 198 b nb 63 startC) = true := by decide +kernel
theorem c63_41 : piece 10 198 b nb 10 41 66 (into 10 198 b nb 63 startC) = true := by decide +kernel
theorem c63 : piece 10 198 b nb 11 63 1 startC = true :=
  piece_cut (n := 107) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 91) c63_0 (piece_add (a := 16) (m := 25) (n := 66) c63_16 c63_41))
theorem c64_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 64 startC) = true := by decide +kernel
theorem c64_17 : piece 10 198 b nb 10 17 28 (into 10 198 b nb 64 startC) = true := by decide +kernel
theorem c64_45 : piece 10 198 b nb 10 45 56 (into 10 198 b nb 64 startC) = true := by decide +kernel
theorem c64 : piece 10 198 b nb 11 64 1 startC = true :=
  piece_cut (n := 101) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 84) c64_0 (piece_add (a := 17) (m := 28) (n := 56) c64_17 c64_45))
theorem c65_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 65 startC) = true := by decide +kernel
theorem c65_12 : piece 10 198 b nb 10 12 15 (into 10 198 b nb 65 startC) = true := by decide +kernel
theorem c65_27 : piece 10 198 b nb 10 27 27 (into 10 198 b nb 65 startC) = true := by decide +kernel
theorem c65_54 : piece 10 198 b nb 10 54 51 (into 10 198 b nb 65 startC) = true := by decide +kernel
theorem c65 : piece 10 198 b nb 11 65 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 93) c65_0 (piece_add (a := 12) (m := 15) (n := 78) c65_12 (piece_add (a := 27) (m := 27) (n := 51) c65_27 c65_54)))
theorem c66_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 66 startC) = true := by decide +kernel
theorem c66_17 : piece 10 198 b nb 10 17 23 (into 10 198 b nb 66 startC) = true := by decide +kernel
theorem c66_40 : piece 10 198 b nb 10 40 65 (into 10 198 b nb 66 startC) = true := by decide +kernel
theorem c66 : piece 10 198 b nb 11 66 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 88) c66_0 (piece_add (a := 17) (m := 23) (n := 65) c66_17 c66_40))
theorem c67_0 : piece 10 198 b nb 10 0 19 (into 10 198 b nb 67 startC) = true := by decide +kernel
theorem c67_19 : piece 10 198 b nb 10 19 30 (into 10 198 b nb 67 startC) = true := by decide +kernel
theorem c67_49 : piece 10 198 b nb 10 49 51 (into 10 198 b nb 67 startC) = true := by decide +kernel
theorem c67 : piece 10 198 b nb 11 67 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 81) c67_0 (piece_add (a := 19) (m := 30) (n := 51) c67_19 c67_49))
theorem c68_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 68 startC) = true := by decide +kernel
theorem c68_17 : piece 10 198 b nb 10 17 28 (into 10 198 b nb 68 startC) = true := by decide +kernel
theorem c68_45 : piece 10 198 b nb 10 45 54 (into 10 198 b nb 68 startC) = true := by decide +kernel
theorem c68 : piece 10 198 b nb 11 68 1 startC = true :=
  piece_cut (n := 99) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 82) c68_0 (piece_add (a := 17) (m := 28) (n := 54) c68_17 c68_45))
theorem c69_0 : piece 10 198 b nb 10 0 14 (into 10 198 b nb 69 startC) = true := by decide +kernel
theorem c69_14 : piece 10 198 b nb 10 14 22 (into 10 198 b nb 69 startC) = true := by decide +kernel
theorem c69_36 : piece 10 198 b nb 10 36 35 (into 10 198 b nb 69 startC) = true := by decide +kernel
theorem c69_71 : piece 10 198 b nb 10 71 29 (into 10 198 b nb 69 startC) = true := by decide +kernel
theorem c69 : piece 10 198 b nb 11 69 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 14) (n := 86) c69_0 (piece_add (a := 14) (m := 22) (n := 64) c69_14 (piece_add (a := 36) (m := 35) (n := 29) c69_36 c69_71)))
theorem c70_0 : piece 10 198 b nb 10 0 14 (into 10 198 b nb 70 startC) = true := by decide +kernel
theorem c70_14 : piece 10 198 b nb 10 14 18 (into 10 198 b nb 70 startC) = true := by decide +kernel
theorem c70_32 : piece 10 198 b nb 10 32 31 (into 10 198 b nb 70 startC) = true := by decide +kernel
theorem c70_63 : piece 10 198 b nb 10 63 39 (into 10 198 b nb 70 startC) = true := by decide +kernel
theorem c70 : piece 10 198 b nb 11 70 1 startC = true :=
  piece_cut (n := 102) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 14) (n := 88) c70_0 (piece_add (a := 14) (m := 18) (n := 70) c70_14 (piece_add (a := 32) (m := 31) (n := 39) c70_32 c70_63)))
theorem c71_0 : piece 10 198 b nb 10 0 21 (into 10 198 b nb 71 startC) = true := by decide +kernel
theorem c71_21 : piece 10 198 b nb 10 21 33 (into 10 198 b nb 71 startC) = true := by decide +kernel
theorem c71_54 : piece 10 198 b nb 10 54 43 (into 10 198 b nb 71 startC) = true := by decide +kernel
theorem c71 : piece 10 198 b nb 11 71 1 startC = true :=
  piece_cut (n := 97) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 76) c71_0 (piece_add (a := 21) (m := 33) (n := 43) c71_21 c71_54))
theorem c72_0 : piece 10 198 b nb 10 0 18 (into 10 198 b nb 72 startC) = true := by decide +kernel
theorem c72_18 : piece 10 198 b nb 10 18 40 (into 10 198 b nb 72 startC) = true := by decide +kernel
theorem c72_58 : piece 10 198 b nb 10 58 40 (into 10 198 b nb 72 startC) = true := by decide +kernel
theorem c72 : piece 10 198 b nb 11 72 1 startC = true :=
  piece_cut (n := 98) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 18) (n := 80) c72_0 (piece_add (a := 18) (m := 40) (n := 40) c72_18 c72_58))
theorem c73_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 73 startC) = true := by decide +kernel
theorem c73_16 : piece 10 198 b nb 10 16 35 (into 10 198 b nb 73 startC) = true := by decide +kernel
theorem c73_51 : piece 10 198 b nb 10 51 50 (into 10 198 b nb 73 startC) = true := by decide +kernel
theorem c73 : piece 10 198 b nb 11 73 1 startC = true :=
  piece_cut (n := 101) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 85) c73_0 (piece_add (a := 16) (m := 35) (n := 50) c73_16 c73_51))
theorem c74_0 : piece 10 198 b nb 10 0 20 (into 10 198 b nb 74 startC) = true := by decide +kernel
theorem c74_20 : piece 10 198 b nb 10 20 39 (into 10 198 b nb 74 startC) = true := by decide +kernel
theorem c74_59 : piece 10 198 b nb 10 59 38 (into 10 198 b nb 74 startC) = true := by decide +kernel
theorem c74 : piece 10 198 b nb 11 74 1 startC = true :=
  piece_cut (n := 97) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 20) (n := 77) c74_0 (piece_add (a := 20) (m := 39) (n := 38) c74_20 c74_59))
theorem c75_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 75 startC) = true := by decide +kernel
theorem c75_16 : piece 10 198 b nb 10 16 29 (into 10 198 b nb 75 startC) = true := by decide +kernel
theorem c75_45 : piece 10 198 b nb 10 45 52 (into 10 198 b nb 75 startC) = true := by decide +kernel
theorem c75 : piece 10 198 b nb 11 75 1 startC = true :=
  piece_cut (n := 97) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 81) c75_0 (piece_add (a := 16) (m := 29) (n := 52) c75_16 c75_45))

theorem partC05 : piece 10 198 b nb 11 54 22 startC = true :=
  piece_add (a := 54) (m := 1) (n := 21) c54 (piece_add (a := 55) (m := 1) (n := 20) c55 (piece_add (a := 56) (m := 1) (n := 19) c56 (piece_add (a := 57) (m := 1) (n := 18) c57 (piece_add (a := 58) (m := 1) (n := 17) c58 (piece_add (a := 59) (m := 1) (n := 16) c59 (piece_add (a := 60) (m := 1) (n := 15) c60 (piece_add (a := 61) (m := 1) (n := 14) c61 (piece_add (a := 62) (m := 1) (n := 13) c62 (piece_add (a := 63) (m := 1) (n := 12) c63 (piece_add (a := 64) (m := 1) (n := 11) c64 (piece_add (a := 65) (m := 1) (n := 10) c65 (piece_add (a := 66) (m := 1) (n := 9) c66 (piece_add (a := 67) (m := 1) (n := 8) c67 (piece_add (a := 68) (m := 1) (n := 7) c68 (piece_add (a := 69) (m := 1) (n := 6) c69 (piece_add (a := 70) (m := 1) (n := 5) c70 (piece_add (a := 71) (m := 1) (n := 4) c71 (piece_add (a := 72) (m := 1) (n := 3) c72 (piece_add (a := 73) (m := 1) (n := 2) c73 (piece_add (a := 74) (m := 1) (n := 1) c74 c75))))))))))))))))))))

end Copies.Q397
