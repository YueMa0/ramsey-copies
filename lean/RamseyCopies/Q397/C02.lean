/- q = 397: no induced disjoint union of cliques with 15 points, part 2 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c11_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_7 : piece 10 198 b nb 10 7 8 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_15 : piece 10 198 b nb 10 15 9 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_24 : piece 10 198 b nb 10 24 11 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_35 : piece 10 198 b nb 10 35 16 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_51 : piece 10 198 b nb 10 51 23 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11_74 : piece 10 198 b nb 10 74 57 (into 10 198 b nb 11 startC) = true := by decide +kernel
theorem c11 : piece 10 198 b nb 11 11 1 startC = true :=
  piece_cut (n := 131) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 124) c11_0 (piece_add (a := 7) (m := 8) (n := 116) c11_7 (piece_add (a := 15) (m := 9) (n := 107) c11_15 (piece_add (a := 24) (m := 11) (n := 96) c11_24 (piece_add (a := 35) (m := 16) (n := 80) c11_35 (piece_add (a := 51) (m := 23) (n := 57) c11_51 c11_74))))))
theorem c12_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12_8 : piece 10 198 b nb 10 8 10 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12_18 : piece 10 198 b nb 10 18 13 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12_31 : piece 10 198 b nb 10 31 15 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12_46 : piece 10 198 b nb 10 46 25 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12_71 : piece 10 198 b nb 10 71 58 (into 10 198 b nb 12 startC) = true := by decide +kernel
theorem c12 : piece 10 198 b nb 11 12 1 startC = true :=
  piece_cut (n := 129) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 121) c12_0 (piece_add (a := 8) (m := 10) (n := 111) c12_8 (piece_add (a := 18) (m := 13) (n := 98) c12_18 (piece_add (a := 31) (m := 15) (n := 83) c12_31 (piece_add (a := 46) (m := 25) (n := 58) c12_46 c12_71)))))
theorem c13_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_8 : piece 10 198 b nb 10 8 7 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_15 : piece 10 198 b nb 10 15 10 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_25 : piece 10 198 b nb 10 25 14 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_39 : piece 10 198 b nb 10 39 16 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_55 : piece 10 198 b nb 10 55 32 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13_87 : piece 10 198 b nb 10 87 39 (into 10 198 b nb 13 startC) = true := by decide +kernel
theorem c13 : piece 10 198 b nb 11 13 1 startC = true :=
  piece_cut (n := 126) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 118) c13_0 (piece_add (a := 8) (m := 7) (n := 111) c13_8 (piece_add (a := 15) (m := 10) (n := 101) c13_15 (piece_add (a := 25) (m := 14) (n := 87) c13_25 (piece_add (a := 39) (m := 16) (n := 71) c13_39 (piece_add (a := 55) (m := 32) (n := 39) c13_55 c13_87))))))
theorem c14_0 : piece 10 198 b nb 10 0 10 (into 10 198 b nb 14 startC) = true := by decide +kernel
theorem c14_10 : piece 10 198 b nb 10 10 16 (into 10 198 b nb 14 startC) = true := by decide +kernel
theorem c14_26 : piece 10 198 b nb 10 26 24 (into 10 198 b nb 14 startC) = true := by decide +kernel
theorem c14_50 : piece 10 198 b nb 10 50 47 (into 10 198 b nb 14 startC) = true := by decide +kernel
theorem c14_97 : piece 10 198 b nb 10 97 34 (into 10 198 b nb 14 startC) = true := by decide +kernel
theorem c14 : piece 10 198 b nb 11 14 1 startC = true :=
  piece_cut (n := 131) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 10) (n := 121) c14_0 (piece_add (a := 10) (m := 16) (n := 105) c14_10 (piece_add (a := 26) (m := 24) (n := 81) c14_26 (piece_add (a := 50) (m := 47) (n := 34) c14_50 c14_97))))
theorem c15_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15_8 : piece 10 198 b nb 10 8 11 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15_19 : piece 10 198 b nb 10 19 14 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15_33 : piece 10 198 b nb 10 33 17 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15_50 : piece 10 198 b nb 10 50 44 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15_94 : piece 10 198 b nb 10 94 36 (into 10 198 b nb 15 startC) = true := by decide +kernel
theorem c15 : piece 10 198 b nb 11 15 1 startC = true :=
  piece_cut (n := 130) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 122) c15_0 (piece_add (a := 8) (m := 11) (n := 111) c15_8 (piece_add (a := 19) (m := 14) (n := 97) c15_19 (piece_add (a := 33) (m := 17) (n := 80) c15_33 (piece_add (a := 50) (m := 44) (n := 36) c15_50 c15_94)))))
theorem c16_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16_8 : piece 10 198 b nb 10 8 10 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16_18 : piece 10 198 b nb 10 18 16 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16_34 : piece 10 198 b nb 10 34 25 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16_59 : piece 10 198 b nb 10 59 44 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16_103 : piece 10 198 b nb 10 103 27 (into 10 198 b nb 16 startC) = true := by decide +kernel
theorem c16 : piece 10 198 b nb 11 16 1 startC = true :=
  piece_cut (n := 130) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 122) c16_0 (piece_add (a := 8) (m := 10) (n := 112) c16_8 (piece_add (a := 18) (m := 16) (n := 96) c16_18 (piece_add (a := 34) (m := 25) (n := 71) c16_34 (piece_add (a := 59) (m := 44) (n := 27) c16_59 c16_103)))))
theorem c17_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_7 : piece 10 198 b nb 10 7 9 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_16 : piece 10 198 b nb 10 16 10 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_26 : piece 10 198 b nb 10 26 12 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_38 : piece 10 198 b nb 10 38 17 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_55 : piece 10 198 b nb 10 55 33 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17_88 : piece 10 198 b nb 10 88 39 (into 10 198 b nb 17 startC) = true := by decide +kernel
theorem c17 : piece 10 198 b nb 11 17 1 startC = true :=
  piece_cut (n := 127) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 120) c17_0 (piece_add (a := 7) (m := 9) (n := 111) c17_7 (piece_add (a := 16) (m := 10) (n := 101) c17_16 (piece_add (a := 26) (m := 12) (n := 89) c17_26 (piece_add (a := 38) (m := 17) (n := 72) c17_38 (piece_add (a := 55) (m := 33) (n := 39) c17_55 c17_88))))))
theorem c18_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18_9 : piece 10 198 b nb 10 9 8 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18_17 : piece 10 198 b nb 10 17 12 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18_29 : piece 10 198 b nb 10 29 16 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18_45 : piece 10 198 b nb 10 45 25 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18_70 : piece 10 198 b nb 10 70 53 (into 10 198 b nb 18 startC) = true := by decide +kernel
theorem c18 : piece 10 198 b nb 11 18 1 startC = true :=
  piece_cut (n := 123) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 114) c18_0 (piece_add (a := 9) (m := 8) (n := 106) c18_9 (piece_add (a := 17) (m := 12) (n := 94) c18_17 (piece_add (a := 29) (m := 16) (n := 78) c18_29 (piece_add (a := 45) (m := 25) (n := 53) c18_45 c18_70)))))
theorem c19_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19_8 : piece 10 198 b nb 10 8 11 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19_19 : piece 10 198 b nb 10 19 12 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19_31 : piece 10 198 b nb 10 31 20 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19_51 : piece 10 198 b nb 10 51 37 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19_88 : piece 10 198 b nb 10 88 43 (into 10 198 b nb 19 startC) = true := by decide +kernel
theorem c19 : piece 10 198 b nb 11 19 1 startC = true :=
  piece_cut (n := 131) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 123) c19_0 (piece_add (a := 8) (m := 11) (n := 112) c19_8 (piece_add (a := 19) (m := 12) (n := 100) c19_19 (piece_add (a := 31) (m := 20) (n := 80) c19_31 (piece_add (a := 51) (m := 37) (n := 43) c19_51 c19_88)))))
theorem c20_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_8 : piece 10 198 b nb 10 8 9 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_17 : piece 10 198 b nb 10 17 10 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_27 : piece 10 198 b nb 10 27 12 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_39 : piece 10 198 b nb 10 39 17 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_56 : piece 10 198 b nb 10 56 33 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20_89 : piece 10 198 b nb 10 89 36 (into 10 198 b nb 20 startC) = true := by decide +kernel
theorem c20 : piece 10 198 b nb 11 20 1 startC = true :=
  piece_cut (n := 125) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 117) c20_0 (piece_add (a := 8) (m := 9) (n := 108) c20_8 (piece_add (a := 17) (m := 10) (n := 98) c20_17 (piece_add (a := 27) (m := 12) (n := 86) c20_27 (piece_add (a := 39) (m := 17) (n := 69) c20_39 (piece_add (a := 56) (m := 33) (n := 36) c20_56 c20_89))))))
theorem c21_0 : piece 10 198 b nb 10 0 8 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21_8 : piece 10 198 b nb 10 8 9 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21_17 : piece 10 198 b nb 10 17 14 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21_31 : piece 10 198 b nb 10 31 15 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21_46 : piece 10 198 b nb 10 46 26 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21_72 : piece 10 198 b nb 10 72 50 (into 10 198 b nb 21 startC) = true := by decide +kernel
theorem c21 : piece 10 198 b nb 11 21 1 startC = true :=
  piece_cut (n := 122) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 8) (n := 114) c21_0 (piece_add (a := 8) (m := 9) (n := 105) c21_8 (piece_add (a := 17) (m := 14) (n := 91) c21_17 (piece_add (a := 31) (m := 15) (n := 76) c21_31 (piece_add (a := 46) (m := 26) (n := 50) c21_46 c21_72)))))
theorem c22_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 22 startC) = true := by decide +kernel
theorem c22_9 : piece 10 198 b nb 10 9 11 (into 10 198 b nb 22 startC) = true := by decide +kernel
theorem c22_20 : piece 10 198 b nb 10 20 15 (into 10 198 b nb 22 startC) = true := by decide +kernel
theorem c22_35 : piece 10 198 b nb 10 35 22 (into 10 198 b nb 22 startC) = true := by decide +kernel
theorem c22_57 : piece 10 198 b nb 10 57 68 (into 10 198 b nb 22 startC) = true := by decide +kernel
theorem c22 : piece 10 198 b nb 11 22 1 startC = true :=
  piece_cut (n := 125) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 116) c22_0 (piece_add (a := 9) (m := 11) (n := 105) c22_9 (piece_add (a := 20) (m := 15) (n := 90) c22_20 (piece_add (a := 35) (m := 22) (n := 68) c22_35 c22_57))))

theorem partC02 : piece 10 198 b nb 11 11 12 startC = true :=
  piece_add (a := 11) (m := 1) (n := 11) c11 (piece_add (a := 12) (m := 1) (n := 10) c12 (piece_add (a := 13) (m := 1) (n := 9) c13 (piece_add (a := 14) (m := 1) (n := 8) c14 (piece_add (a := 15) (m := 1) (n := 7) c15 (piece_add (a := 16) (m := 1) (n := 6) c16 (piece_add (a := 17) (m := 1) (n := 5) c17 (piece_add (a := 18) (m := 1) (n := 4) c18 (piece_add (a := 19) (m := 1) (n := 3) c19 (piece_add (a := 20) (m := 1) (n := 2) c20 (piece_add (a := 21) (m := 1) (n := 1) c21 c22))))))))))

end Copies.Q397
