/- q = 373: no induced disjoint union of cliques with 16 points, part 1 of 4. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem c0_0 : piece 10 186 b nb 11 0 20 (into 10 186 b nb 0 startC) = true := by decide +kernel
theorem c0_20 : piece 10 186 b nb 11 20 34 (into 10 186 b nb 0 startC) = true := by decide +kernel
theorem c0_54 : piece 10 186 b nb 11 54 72 (into 10 186 b nb 0 startC) = true := by decide +kernel
theorem c0 : piece 10 186 b nb 12 0 1 startC = true :=
  piece_cut (n := 126) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 20) (n := 106) c0_0 (piece_add (a := 20) (m := 34) (n := 72) c0_20 c0_54))
theorem c1_0 : piece 10 186 b nb 11 0 19 (into 10 186 b nb 1 startC) = true := by decide +kernel
theorem c1_19 : piece 10 186 b nb 11 19 30 (into 10 186 b nb 1 startC) = true := by decide +kernel
theorem c1_49 : piece 10 186 b nb 11 49 73 (into 10 186 b nb 1 startC) = true := by decide +kernel
theorem c1 : piece 10 186 b nb 12 1 1 startC = true :=
  piece_cut (n := 122) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 103) c1_0 (piece_add (a := 19) (m := 30) (n := 73) c1_19 c1_49))
theorem c2_0 : piece 10 186 b nb 11 0 18 (into 10 186 b nb 2 startC) = true := by decide +kernel
theorem c2_18 : piece 10 186 b nb 11 18 27 (into 10 186 b nb 2 startC) = true := by decide +kernel
theorem c2_45 : piece 10 186 b nb 11 45 50 (into 10 186 b nb 2 startC) = true := by decide +kernel
theorem c2_95 : piece 10 186 b nb 11 95 27 (into 10 186 b nb 2 startC) = true := by decide +kernel
theorem c2 : piece 10 186 b nb 12 2 1 startC = true :=
  piece_cut (n := 122) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 18) (n := 104) c2_0 (piece_add (a := 18) (m := 27) (n := 77) c2_18 (piece_add (a := 45) (m := 50) (n := 27) c2_45 c2_95)))
theorem c3_0 : piece 10 186 b nb 11 0 24 (into 10 186 b nb 3 startC) = true := by decide +kernel
theorem c3_24 : piece 10 186 b nb 11 24 39 (into 10 186 b nb 3 startC) = true := by decide +kernel
theorem c3_63 : piece 10 186 b nb 11 63 63 (into 10 186 b nb 3 startC) = true := by decide +kernel
theorem c3 : piece 10 186 b nb 12 3 1 startC = true :=
  piece_cut (n := 126) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 102) c3_0 (piece_add (a := 24) (m := 39) (n := 63) c3_24 c3_63))
theorem c4_0 : piece 10 186 b nb 11 0 20 (into 10 186 b nb 4 startC) = true := by decide +kernel
theorem c4_20 : piece 10 186 b nb 11 20 32 (into 10 186 b nb 4 startC) = true := by decide +kernel
theorem c4_52 : piece 10 186 b nb 11 52 69 (into 10 186 b nb 4 startC) = true := by decide +kernel
theorem c4 : piece 10 186 b nb 12 4 1 startC = true :=
  piece_cut (n := 121) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 20) (n := 101) c4_0 (piece_add (a := 20) (m := 32) (n := 69) c4_20 c4_52))
theorem c5_0 : piece 10 186 b nb 11 0 22 (into 10 186 b nb 5 startC) = true := by decide +kernel
theorem c5_22 : piece 10 186 b nb 11 22 39 (into 10 186 b nb 5 startC) = true := by decide +kernel
theorem c5_61 : piece 10 186 b nb 11 61 65 (into 10 186 b nb 5 startC) = true := by decide +kernel
theorem c5 : piece 10 186 b nb 12 5 1 startC = true :=
  piece_cut (n := 126) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 22) (n := 104) c5_0 (piece_add (a := 22) (m := 39) (n := 65) c5_22 c5_61))
theorem c6_0 : piece 10 186 b nb 11 0 26 (into 10 186 b nb 6 startC) = true := by decide +kernel
theorem c6_26 : piece 10 186 b nb 11 26 67 (into 10 186 b nb 6 startC) = true := by decide +kernel
theorem c6_93 : piece 10 186 b nb 11 93 31 (into 10 186 b nb 6 startC) = true := by decide +kernel
theorem c6 : piece 10 186 b nb 12 6 1 startC = true :=
  piece_cut (n := 124) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 98) c6_0 (piece_add (a := 26) (m := 67) (n := 31) c6_26 c6_93))
theorem c7_0 : piece 10 186 b nb 11 0 19 (into 10 186 b nb 7 startC) = true := by decide +kernel
theorem c7_19 : piece 10 186 b nb 11 19 27 (into 10 186 b nb 7 startC) = true := by decide +kernel
theorem c7_46 : piece 10 186 b nb 11 46 74 (into 10 186 b nb 7 startC) = true := by decide +kernel
theorem c7 : piece 10 186 b nb 12 7 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 101) c7_0 (piece_add (a := 19) (m := 27) (n := 74) c7_19 c7_46))
theorem c8_0 : piece 10 186 b nb 11 0 19 (into 10 186 b nb 8 startC) = true := by decide +kernel
theorem c8_19 : piece 10 186 b nb 11 19 39 (into 10 186 b nb 8 startC) = true := by decide +kernel
theorem c8_58 : piece 10 186 b nb 11 58 62 (into 10 186 b nb 8 startC) = true := by decide +kernel
theorem c8 : piece 10 186 b nb 12 8 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 101) c8_0 (piece_add (a := 19) (m := 39) (n := 62) c8_19 c8_58))
theorem c9_0 : piece 10 186 b nb 11 0 21 (into 10 186 b nb 9 startC) = true := by decide +kernel
theorem c9_21 : piece 10 186 b nb 11 21 28 (into 10 186 b nb 9 startC) = true := by decide +kernel
theorem c9_49 : piece 10 186 b nb 11 49 69 (into 10 186 b nb 9 startC) = true := by decide +kernel
theorem c9 : piece 10 186 b nb 12 9 1 startC = true :=
  piece_cut (n := 118) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 97) c9_0 (piece_add (a := 21) (m := 28) (n := 69) c9_21 c9_49))
theorem c10_0 : piece 10 186 b nb 11 0 23 (into 10 186 b nb 10 startC) = true := by decide +kernel
theorem c10_23 : piece 10 186 b nb 11 23 40 (into 10 186 b nb 10 startC) = true := by decide +kernel
theorem c10_63 : piece 10 186 b nb 11 63 57 (into 10 186 b nb 10 startC) = true := by decide +kernel
theorem c10 : piece 10 186 b nb 12 10 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 23) (n := 97) c10_0 (piece_add (a := 23) (m := 40) (n := 57) c10_23 c10_63))
theorem c11_0 : piece 10 186 b nb 11 0 29 (into 10 186 b nb 11 startC) = true := by decide +kernel
theorem c11_29 : piece 10 186 b nb 11 29 73 (into 10 186 b nb 11 startC) = true := by decide +kernel
theorem c11_102 : piece 10 186 b nb 11 102 22 (into 10 186 b nb 11 startC) = true := by decide +kernel
theorem c11 : piece 10 186 b nb 12 11 1 startC = true :=
  piece_cut (n := 124) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 29) (n := 95) c11_0 (piece_add (a := 29) (m := 73) (n := 22) c11_29 c11_102))
theorem c12_0 : piece 10 186 b nb 11 0 26 (into 10 186 b nb 12 startC) = true := by decide +kernel
theorem c12_26 : piece 10 186 b nb 11 26 62 (into 10 186 b nb 12 startC) = true := by decide +kernel
theorem c12_88 : piece 10 186 b nb 11 88 33 (into 10 186 b nb 12 startC) = true := by decide +kernel
theorem c12 : piece 10 186 b nb 12 12 1 startC = true :=
  piece_cut (n := 121) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 95) c12_0 (piece_add (a := 26) (m := 62) (n := 33) c12_26 c12_88))
theorem c13_0 : piece 10 186 b nb 11 0 19 (into 10 186 b nb 13 startC) = true := by decide +kernel
theorem c13_19 : piece 10 186 b nb 11 19 22 (into 10 186 b nb 13 startC) = true := by decide +kernel
theorem c13_41 : piece 10 186 b nb 11 41 40 (into 10 186 b nb 13 startC) = true := by decide +kernel
theorem c13_81 : piece 10 186 b nb 11 81 35 (into 10 186 b nb 13 startC) = true := by decide +kernel
theorem c13 : piece 10 186 b nb 12 13 1 startC = true :=
  piece_cut (n := 116) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 97) c13_0 (piece_add (a := 19) (m := 22) (n := 75) c13_19 (piece_add (a := 41) (m := 40) (n := 35) c13_41 c13_81)))
theorem c14_0 : piece 10 186 b nb 11 0 26 (into 10 186 b nb 14 startC) = true := by decide +kernel
theorem c14_26 : piece 10 186 b nb 11 26 47 (into 10 186 b nb 14 startC) = true := by decide +kernel
theorem c14_73 : piece 10 186 b nb 11 73 47 (into 10 186 b nb 14 startC) = true := by decide +kernel
theorem c14 : piece 10 186 b nb 12 14 1 startC = true :=
  piece_cut (n := 120) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 94) c14_0 (piece_add (a := 26) (m := 47) (n := 47) c14_26 c14_73))
theorem c15_0 : piece 10 186 b nb 11 0 25 (into 10 186 b nb 15 startC) = true := by decide +kernel
theorem c15_25 : piece 10 186 b nb 11 25 49 (into 10 186 b nb 15 startC) = true := by decide +kernel
theorem c15_74 : piece 10 186 b nb 11 74 38 (into 10 186 b nb 15 startC) = true := by decide +kernel
theorem c15 : piece 10 186 b nb 12 15 1 startC = true :=
  piece_cut (n := 112) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 25) (n := 87) c15_0 (piece_add (a := 25) (m := 49) (n := 38) c15_25 c15_74))
theorem c16_0 : piece 10 186 b nb 11 0 22 (into 10 186 b nb 16 startC) = true := by decide +kernel
theorem c16_22 : piece 10 186 b nb 11 22 33 (into 10 186 b nb 16 startC) = true := by decide +kernel
theorem c16_55 : piece 10 186 b nb 11 55 62 (into 10 186 b nb 16 startC) = true := by decide +kernel
theorem c16 : piece 10 186 b nb 12 16 1 startC = true :=
  piece_cut (n := 117) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 22) (n := 95) c16_0 (piece_add (a := 22) (m := 33) (n := 62) c16_22 c16_55))
theorem c17_0 : piece 10 186 b nb 11 0 21 (into 10 186 b nb 17 startC) = true := by decide +kernel
theorem c17_21 : piece 10 186 b nb 11 21 33 (into 10 186 b nb 17 startC) = true := by decide +kernel
theorem c17_54 : piece 10 186 b nb 11 54 61 (into 10 186 b nb 17 startC) = true := by decide +kernel
theorem c17 : piece 10 186 b nb 12 17 1 startC = true :=
  piece_cut (n := 115) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 94) c17_0 (piece_add (a := 21) (m := 33) (n := 61) c17_21 c17_54))
theorem c18_0 : piece 10 186 b nb 11 0 29 (into 10 186 b nb 18 startC) = true := by decide +kernel
theorem c18_29 : piece 10 186 b nb 11 29 74 (into 10 186 b nb 18 startC) = true := by decide +kernel
theorem c18_103 : piece 10 186 b nb 11 103 14 (into 10 186 b nb 18 startC) = true := by decide +kernel
theorem c18 : piece 10 186 b nb 12 18 1 startC = true :=
  piece_cut (n := 117) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 29) (n := 88) c18_0 (piece_add (a := 29) (m := 74) (n := 14) c18_29 c18_103))
theorem c19_0 : piece 10 186 b nb 11 0 27 (into 10 186 b nb 19 startC) = true := by decide +kernel
theorem c19_27 : piece 10 186 b nb 11 27 58 (into 10 186 b nb 19 startC) = true := by decide +kernel
theorem c19_85 : piece 10 186 b nb 11 85 29 (into 10 186 b nb 19 startC) = true := by decide +kernel
theorem c19 : piece 10 186 b nb 12 19 1 startC = true :=
  piece_cut (n := 114) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 27) (n := 87) c19_0 (piece_add (a := 27) (m := 58) (n := 29) c19_27 c19_85))
theorem c20_0 : piece 10 186 b nb 11 0 21 (into 10 186 b nb 20 startC) = true := by decide +kernel
theorem c20_21 : piece 10 186 b nb 11 21 27 (into 10 186 b nb 20 startC) = true := by decide +kernel
theorem c20_48 : piece 10 186 b nb 11 48 68 (into 10 186 b nb 20 startC) = true := by decide +kernel
theorem c20 : piece 10 186 b nb 12 20 1 startC = true :=
  piece_cut (n := 116) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 95) c20_0 (piece_add (a := 21) (m := 27) (n := 68) c20_21 c20_48))
theorem c21_0 : piece 10 186 b nb 11 0 30 (into 10 186 b nb 21 startC) = true := by decide +kernel
theorem c21_30 : piece 10 186 b nb 11 30 88 (into 10 186 b nb 21 startC) = true := by decide +kernel
theorem c21 : piece 10 186 b nb 12 21 1 startC = true :=
  piece_cut (n := 118) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 30) (n := 88) c21_0 c21_30)
theorem c22_0 : piece 10 186 b nb 11 0 23 (into 10 186 b nb 22 startC) = true := by decide +kernel
theorem c22_23 : piece 10 186 b nb 11 23 28 (into 10 186 b nb 22 startC) = true := by decide +kernel
theorem c22_51 : piece 10 186 b nb 11 51 62 (into 10 186 b nb 22 startC) = true := by decide +kernel
theorem c22 : piece 10 186 b nb 12 22 1 startC = true :=
  piece_cut (n := 113) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 23) (n := 90) c22_0 (piece_add (a := 23) (m := 28) (n := 62) c22_23 c22_51))
theorem c23_0 : piece 10 186 b nb 11 0 42 (into 10 186 b nb 23 startC) = true := by decide +kernel
theorem c23_42 : piece 10 186 b nb 11 42 70 (into 10 186 b nb 23 startC) = true := by decide +kernel
theorem c23 : piece 10 186 b nb 12 23 1 startC = true :=
  piece_cut (n := 112) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 70) c23_0 c23_42)
theorem c24_0 : piece 10 186 b nb 11 0 34 (into 10 186 b nb 24 startC) = true := by decide +kernel
theorem c24_34 : piece 10 186 b nb 11 34 80 (into 10 186 b nb 24 startC) = true := by decide +kernel
theorem c24 : piece 10 186 b nb 12 24 1 startC = true :=
  piece_cut (n := 114) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 34) (n := 80) c24_0 c24_34)
theorem c25_0 : piece 10 186 b nb 11 0 27 (into 10 186 b nb 25 startC) = true := by decide +kernel
theorem c25_27 : piece 10 186 b nb 11 27 61 (into 10 186 b nb 25 startC) = true := by decide +kernel
theorem c25_88 : piece 10 186 b nb 11 88 30 (into 10 186 b nb 25 startC) = true := by decide +kernel
theorem c25 : piece 10 186 b nb 12 25 1 startC = true :=
  piece_cut (n := 118) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 27) (n := 91) c25_0 (piece_add (a := 27) (m := 61) (n := 30) c25_27 c25_88))

theorem partC01 : piece 10 186 b nb 12 0 26 startC = true :=
  piece_add (a := 0) (m := 1) (n := 25) c0 (piece_add (a := 1) (m := 1) (n := 24) c1 (piece_add (a := 2) (m := 1) (n := 23) c2 (piece_add (a := 3) (m := 1) (n := 22) c3 (piece_add (a := 4) (m := 1) (n := 21) c4 (piece_add (a := 5) (m := 1) (n := 20) c5 (piece_add (a := 6) (m := 1) (n := 19) c6 (piece_add (a := 7) (m := 1) (n := 18) c7 (piece_add (a := 8) (m := 1) (n := 17) c8 (piece_add (a := 9) (m := 1) (n := 16) c9 (piece_add (a := 10) (m := 1) (n := 15) c10 (piece_add (a := 11) (m := 1) (n := 14) c11 (piece_add (a := 12) (m := 1) (n := 13) c12 (piece_add (a := 13) (m := 1) (n := 12) c13 (piece_add (a := 14) (m := 1) (n := 11) c14 (piece_add (a := 15) (m := 1) (n := 10) c15 (piece_add (a := 16) (m := 1) (n := 9) c16 (piece_add (a := 17) (m := 1) (n := 8) c17 (piece_add (a := 18) (m := 1) (n := 7) c18 (piece_add (a := 19) (m := 1) (n := 6) c19 (piece_add (a := 20) (m := 1) (n := 5) c20 (piece_add (a := 21) (m := 1) (n := 4) c21 (piece_add (a := 22) (m := 1) (n := 3) c22 (piece_add (a := 23) (m := 1) (n := 2) c23 (piece_add (a := 24) (m := 1) (n := 1) c24 c25))))))))))))))))))))))))

end Copies.Q373
