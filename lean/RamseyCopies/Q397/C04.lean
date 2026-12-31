/- q = 397: no induced disjoint union of cliques with 15 points, part 4 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c37_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 37 startC) = true := by decide +kernel
theorem c37_12 : piece 10 198 b nb 10 12 19 (into 10 198 b nb 37 startC) = true := by decide +kernel
theorem c37_31 : piece 10 198 b nb 10 31 28 (into 10 198 b nb 37 startC) = true := by decide +kernel
theorem c37_59 : piece 10 198 b nb 10 59 57 (into 10 198 b nb 37 startC) = true := by decide +kernel
theorem c37 : piece 10 198 b nb 11 37 1 startC = true :=
  piece_cut (n := 116) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 104) c37_0 (piece_add (a := 12) (m := 19) (n := 85) c37_12 (piece_add (a := 31) (m := 28) (n := 57) c37_31 c37_59)))
theorem c38_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 38 startC) = true := by decide +kernel
theorem c38_10 : piece 10 198 b nb 10 10 14 (into 10 198 b nb 38 startC) = true := by decide +kernel
theorem c38_24 : piece 10 198 b nb 10 24 16 (into 10 198 b nb 38 startC) = true := by decide +kernel
theorem c38_40 : piece 10 198 b nb 10 40 32 (into 10 198 b nb 38 startC) = true := by decide +kernel
theorem c38_72 : piece 10 198 b nb 10 72 45 (into 10 198 b nb 38 startC) = true := by decide +kernel
theorem c38 : piece 10 198 b nb 11 38 1 startC = true :=
  piece_cut (n := 117) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 107) c38_0 (piece_add (a := 10) (m := 14) (n := 93) c38_10 (piece_add (a := 24) (m := 16) (n := 77) c38_24 (piece_add (a := 40) (m := 32) (n := 45) c38_40 c38_72))))
theorem c39_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 39 startC) = true := by decide +kernel
theorem c39_10 : piece 10 198 b nb 10 10 12 (into 10 198 b nb 39 startC) = true := by decide +kernel
theorem c39_22 : piece 10 198 b nb 10 22 17 (into 10 198 b nb 39 startC) = true := by decide +kernel
theorem c39_39 : piece 10 198 b nb 10 39 27 (into 10 198 b nb 39 startC) = true := by decide +kernel
theorem c39_66 : piece 10 198 b nb 10 66 49 (into 10 198 b nb 39 startC) = true := by decide +kernel
theorem c39 : piece 10 198 b nb 11 39 1 startC = true :=
  piece_cut (n := 115) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 105) c39_0 (piece_add (a := 10) (m := 12) (n := 93) c39_10 (piece_add (a := 22) (m := 17) (n := 76) c39_22 (piece_add (a := 39) (m := 27) (n := 49) c39_39 c39_66))))
theorem c40_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 40 startC) = true := by decide +kernel
theorem c40_10 : piece 10 198 b nb 10 10 14 (into 10 198 b nb 40 startC) = true := by decide +kernel
theorem c40_24 : piece 10 198 b nb 10 24 18 (into 10 198 b nb 40 startC) = true := by decide +kernel
theorem c40_42 : piece 10 198 b nb 10 42 30 (into 10 198 b nb 40 startC) = true := by decide +kernel
theorem c40_72 : piece 10 198 b nb 10 72 41 (into 10 198 b nb 40 startC) = true := by decide +kernel
theorem c40 : piece 10 198 b nb 11 40 1 startC = true :=
  piece_cut (n := 113) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 103) c40_0 (piece_add (a := 10) (m := 14) (n := 89) c40_10 (piece_add (a := 24) (m := 18) (n := 71) c40_24 (piece_add (a := 42) (m := 30) (n := 41) c40_42 c40_72))))
theorem c41_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 41 startC) = true := by decide +kernel
theorem c41_12 : piece 10 198 b nb 10 12 16 (into 10 198 b nb 41 startC) = true := by decide +kernel
theorem c41_28 : piece 10 198 b nb 10 28 23 (into 10 198 b nb 41 startC) = true := by decide +kernel
theorem c41_51 : piece 10 198 b nb 10 51 67 (into 10 198 b nb 41 startC) = true := by decide +kernel
theorem c41 : piece 10 198 b nb 11 41 1 startC = true :=
  piece_cut (n := 118) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 106) c41_0 (piece_add (a := 12) (m := 16) (n := 90) c41_12 (piece_add (a := 28) (m := 23) (n := 67) c41_28 c41_51)))
theorem c42_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 42 startC) = true := by decide +kernel
theorem c42_11 : piece 10 198 b nb 10 11 16 (into 10 198 b nb 42 startC) = true := by decide +kernel
theorem c42_27 : piece 10 198 b nb 10 27 19 (into 10 198 b nb 42 startC) = true := by decide +kernel
theorem c42_46 : piece 10 198 b nb 10 46 39 (into 10 198 b nb 42 startC) = true := by decide +kernel
theorem c42_85 : piece 10 198 b nb 10 85 30 (into 10 198 b nb 42 startC) = true := by decide +kernel
theorem c42 : piece 10 198 b nb 11 42 1 startC = true :=
  piece_cut (n := 115) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 104) c42_0 (piece_add (a := 11) (m := 16) (n := 88) c42_11 (piece_add (a := 27) (m := 19) (n := 69) c42_27 (piece_add (a := 46) (m := 39) (n := 30) c42_46 c42_85))))
theorem c43_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 43 startC) = true := by decide +kernel
theorem c43_15 : piece 10 198 b nb 10 15 22 (into 10 198 b nb 43 startC) = true := by decide +kernel
theorem c43_37 : piece 10 198 b nb 10 37 55 (into 10 198 b nb 43 startC) = true := by decide +kernel
theorem c43_92 : piece 10 198 b nb 10 92 19 (into 10 198 b nb 43 startC) = true := by decide +kernel
theorem c43 : piece 10 198 b nb 11 43 1 startC = true :=
  piece_cut (n := 111) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 96) c43_0 (piece_add (a := 15) (m := 22) (n := 74) c43_15 (piece_add (a := 37) (m := 55) (n := 19) c43_37 c43_92)))
theorem c44_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 44 startC) = true := by decide +kernel
theorem c44_10 : piece 10 198 b nb 10 10 12 (into 10 198 b nb 44 startC) = true := by decide +kernel
theorem c44_22 : piece 10 198 b nb 10 22 13 (into 10 198 b nb 44 startC) = true := by decide +kernel
theorem c44_35 : piece 10 198 b nb 10 35 33 (into 10 198 b nb 44 startC) = true := by decide +kernel
theorem c44_68 : piece 10 198 b nb 10 68 43 (into 10 198 b nb 44 startC) = true := by decide +kernel
theorem c44 : piece 10 198 b nb 11 44 1 startC = true :=
  piece_cut (n := 111) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 101) c44_0 (piece_add (a := 10) (m := 12) (n := 89) c44_10 (piece_add (a := 22) (m := 13) (n := 76) c44_22 (piece_add (a := 35) (m := 33) (n := 43) c44_35 c44_68))))
theorem c45_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 45 startC) = true := by decide +kernel
theorem c45_12 : piece 10 198 b nb 10 12 15 (into 10 198 b nb 45 startC) = true := by decide +kernel
theorem c45_27 : piece 10 198 b nb 10 27 21 (into 10 198 b nb 45 startC) = true := by decide +kernel
theorem c45_48 : piece 10 198 b nb 10 48 67 (into 10 198 b nb 45 startC) = true := by decide +kernel
theorem c45 : piece 10 198 b nb 11 45 1 startC = true :=
  piece_cut (n := 115) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 103) c45_0 (piece_add (a := 12) (m := 15) (n := 88) c45_12 (piece_add (a := 27) (m := 21) (n := 67) c45_27 c45_48)))
theorem c46_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 46 startC) = true := by decide +kernel
theorem c46_10 : piece 10 198 b nb 10 10 13 (into 10 198 b nb 46 startC) = true := by decide +kernel
theorem c46_23 : piece 10 198 b nb 10 23 17 (into 10 198 b nb 46 startC) = true := by decide +kernel
theorem c46_40 : piece 10 198 b nb 10 40 39 (into 10 198 b nb 46 startC) = true := by decide +kernel
theorem c46_79 : piece 10 198 b nb 10 79 38 (into 10 198 b nb 46 startC) = true := by decide +kernel
theorem c46 : piece 10 198 b nb 11 46 1 startC = true :=
  piece_cut (n := 117) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 107) c46_0 (piece_add (a := 10) (m := 13) (n := 94) c46_10 (piece_add (a := 23) (m := 17) (n := 77) c46_23 (piece_add (a := 40) (m := 39) (n := 38) c46_40 c46_79))))
theorem c47_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 47 startC) = true := by decide +kernel
theorem c47_12 : piece 10 198 b nb 10 12 17 (into 10 198 b nb 47 startC) = true := by decide +kernel
theorem c47_29 : piece 10 198 b nb 10 29 30 (into 10 198 b nb 47 startC) = true := by decide +kernel
theorem c47_59 : piece 10 198 b nb 10 59 58 (into 10 198 b nb 47 startC) = true := by decide +kernel
theorem c47 : piece 10 198 b nb 11 47 1 startC = true :=
  piece_cut (n := 117) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 105) c47_0 (piece_add (a := 12) (m := 17) (n := 88) c47_12 (piece_add (a := 29) (m := 30) (n := 58) c47_29 c47_59)))
theorem c48_0 : piece 10 198 b nb 10 0 11 (into 10 198 b nb 48 startC) = true := by decide +kernel
theorem c48_11 : piece 10 198 b nb 10 11 13 (into 10 198 b nb 48 startC) = true := by decide +kernel
theorem c48_24 : piece 10 198 b nb 10 24 16 (into 10 198 b nb 48 startC) = true := by decide +kernel
theorem c48_40 : piece 10 198 b nb 10 40 32 (into 10 198 b nb 48 startC) = true := by decide +kernel
theorem c48_72 : piece 10 198 b nb 10 72 38 (into 10 198 b nb 48 startC) = true := by decide +kernel
theorem c48 : piece 10 198 b nb 11 48 1 startC = true :=
  piece_cut (n := 110) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 11) (n := 99) c48_0 (piece_add (a := 11) (m := 13) (n := 86) c48_11 (piece_add (a := 24) (m := 16) (n := 70) c48_24 (piece_add (a := 40) (m := 32) (n := 38) c48_40 c48_72))))
theorem c49_0 : piece 10 198 b nb 10 0 12 (into 10 198 b nb 49 startC) = true := by decide +kernel
theorem c49_12 : piece 10 198 b nb 10 12 15 (into 10 198 b nb 49 startC) = true := by decide +kernel
theorem c49_27 : piece 10 198 b nb 10 27 18 (into 10 198 b nb 49 startC) = true := by decide +kernel
theorem c49_45 : piece 10 198 b nb 10 45 36 (into 10 198 b nb 49 startC) = true := by decide +kernel
theorem c49_81 : piece 10 198 b nb 10 81 29 (into 10 198 b nb 49 startC) = true := by decide +kernel
theorem c49 : piece 10 198 b nb 11 49 1 startC = true :=
  piece_cut (n := 110) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 12) (n := 98) c49_0 (piece_add (a := 12) (m := 15) (n := 83) c49_12 (piece_add (a := 27) (m := 18) (n := 65) c49_27 (piece_add (a := 45) (m := 36) (n := 29) c49_45 c49_81))))
theorem c50_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 50 startC) = true := by decide +kernel
theorem c50_17 : piece 10 198 b nb 10 17 26 (into 10 198 b nb 50 startC) = true := by decide +kernel
theorem c50_43 : piece 10 198 b nb 10 43 66 (into 10 198 b nb 50 startC) = true := by decide +kernel
theorem c50 : piece 10 198 b nb 11 50 1 startC = true :=
  piece_cut (n := 109) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 92) c50_0 (piece_add (a := 17) (m := 26) (n := 66) c50_17 c50_43))
theorem c51_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 51 startC) = true := by decide +kernel
theorem c51_16 : piece 10 198 b nb 10 16 25 (into 10 198 b nb 51 startC) = true := by decide +kernel
theorem c51_41 : piece 10 198 b nb 10 41 64 (into 10 198 b nb 51 startC) = true := by decide +kernel
theorem c51 : piece 10 198 b nb 11 51 1 startC = true :=
  piece_cut (n := 105) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 89) c51_0 (piece_add (a := 16) (m := 25) (n := 64) c51_16 c51_41))
theorem c52_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 52 startC) = true := by decide +kernel
theorem c52_16 : piece 10 198 b nb 10 16 22 (into 10 198 b nb 52 startC) = true := by decide +kernel
theorem c52_38 : piece 10 198 b nb 10 38 53 (into 10 198 b nb 52 startC) = true := by decide +kernel
theorem c52_91 : piece 10 198 b nb 10 91 16 (into 10 198 b nb 52 startC) = true := by decide +kernel
theorem c52 : piece 10 198 b nb 11 52 1 startC = true :=
  piece_cut (n := 107) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 91) c52_0 (piece_add (a := 16) (m := 22) (n := 69) c52_16 (piece_add (a := 38) (m := 53) (n := 16) c52_38 c52_91)))
theorem c53_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 53 startC) = true := by decide +kernel
theorem c53_15 : piece 10 198 b nb 10 15 18 (into 10 198 b nb 53 startC) = true := by decide +kernel
theorem c53_33 : piece 10 198 b nb 10 33 25 (into 10 198 b nb 53 startC) = true := by decide +kernel
theorem c53_58 : piece 10 198 b nb 10 58 49 (into 10 198 b nb 53 startC) = true := by decide +kernel
theorem c53 : piece 10 198 b nb 11 53 1 startC = true :=
  piece_cut (n := 107) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 92) c53_0 (piece_add (a := 15) (m := 18) (n := 74) c53_15 (piece_add (a := 33) (m := 25) (n := 49) c53_33 c53_58)))

theorem partC04 : piece 10 198 b nb 11 37 17 startC = true :=
  piece_add (a := 37) (m := 1) (n := 16) c37 (piece_add (a := 38) (m := 1) (n := 15) c38 (piece_add (a := 39) (m := 1) (n := 14) c39 (piece_add (a := 40) (m := 1) (n := 13) c40 (piece_add (a := 41) (m := 1) (n := 12) c41 (piece_add (a := 42) (m := 1) (n := 11) c42 (piece_add (a := 43) (m := 1) (n := 10) c43 (piece_add (a := 44) (m := 1) (n := 9) c44 (piece_add (a := 45) (m := 1) (n := 8) c45 (piece_add (a := 46) (m := 1) (n := 7) c46 (piece_add (a := 47) (m := 1) (n := 6) c47 (piece_add (a := 48) (m := 1) (n := 5) c48 (piece_add (a := 49) (m := 1) (n := 4) c49 (piece_add (a := 50) (m := 1) (n := 3) c50 (piece_add (a := 51) (m := 1) (n := 2) c51 (piece_add (a := 52) (m := 1) (n := 1) c52 c53)))))))))))))))

end Copies.Q397
