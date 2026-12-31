/- q = 397: no induced disjoint union of cliques with 15 points, part 1 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c0_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_7 : piece 10 198 b nb 10 7 7 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_14 : piece 10 198 b nb 10 14 9 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_23 : piece 10 198 b nb 10 23 12 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_35 : piece 10 198 b nb 10 35 18 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_53 : piece 10 198 b nb 10 53 29 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0_82 : piece 10 198 b nb 10 82 55 (into 10 198 b nb 0 startC) = true := by decide +kernel
theorem c0 : piece 10 198 b nb 11 0 1 startC = true :=
  piece_cut (n := 137) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 130) c0_0 (piece_add (a := 7) (m := 7) (n := 123) c0_7 (piece_add (a := 14) (m := 9) (n := 114) c0_14 (piece_add (a := 23) (m := 12) (n := 102) c0_23 (piece_add (a := 35) (m := 18) (n := 84) c0_35 (piece_add (a := 53) (m := 29) (n := 55) c0_53 c0_82))))))
theorem c1_0 : piece 10 198 b nb 10 0 5 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_5 : piece 10 198 b nb 10 5 8 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_13 : piece 10 198 b nb 10 13 8 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_21 : piece 10 198 b nb 10 21 12 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_33 : piece 10 198 b nb 10 33 17 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_50 : piece 10 198 b nb 10 50 23 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1_73 : piece 10 198 b nb 10 73 62 (into 10 198 b nb 1 startC) = true := by decide +kernel
theorem c1 : piece 10 198 b nb 11 1 1 startC = true :=
  piece_cut (n := 135) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 5) (n := 130) c1_0 (piece_add (a := 5) (m := 8) (n := 122) c1_5 (piece_add (a := 13) (m := 8) (n := 114) c1_13 (piece_add (a := 21) (m := 12) (n := 102) c1_21 (piece_add (a := 33) (m := 17) (n := 85) c1_33 (piece_add (a := 50) (m := 23) (n := 62) c1_50 c1_73))))))
theorem c2_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_7 : piece 10 198 b nb 10 7 8 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_15 : piece 10 198 b nb 10 15 11 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_26 : piece 10 198 b nb 10 26 15 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_41 : piece 10 198 b nb 10 41 17 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_58 : piece 10 198 b nb 10 58 38 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2_96 : piece 10 198 b nb 10 96 39 (into 10 198 b nb 2 startC) = true := by decide +kernel
theorem c2 : piece 10 198 b nb 11 2 1 startC = true :=
  piece_cut (n := 135) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 128) c2_0 (piece_add (a := 7) (m := 8) (n := 120) c2_7 (piece_add (a := 15) (m := 11) (n := 109) c2_15 (piece_add (a := 26) (m := 15) (n := 94) c2_26 (piece_add (a := 41) (m := 17) (n := 77) c2_41 (piece_add (a := 58) (m := 38) (n := 39) c2_58 c2_96))))))
theorem c3_0 : piece 10 198 b nb 10 0 6 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_6 : piece 10 198 b nb 10 6 8 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_14 : piece 10 198 b nb 10 14 8 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_22 : piece 10 198 b nb 10 22 10 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_32 : piece 10 198 b nb 10 32 15 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_47 : piece 10 198 b nb 10 47 20 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_67 : piece 10 198 b nb 10 67 35 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3_102 : piece 10 198 b nb 10 102 29 (into 10 198 b nb 3 startC) = true := by decide +kernel
theorem c3 : piece 10 198 b nb 11 3 1 startC = true :=
  piece_cut (n := 131) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 6) (n := 125) c3_0 (piece_add (a := 6) (m := 8) (n := 117) c3_6 (piece_add (a := 14) (m := 8) (n := 109) c3_14 (piece_add (a := 22) (m := 10) (n := 99) c3_22 (piece_add (a := 32) (m := 15) (n := 84) c3_32 (piece_add (a := 47) (m := 20) (n := 64) c3_47 (piece_add (a := 67) (m := 35) (n := 29) c3_67 c3_102)))))))
theorem c4_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_7 : piece 10 198 b nb 10 7 7 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_14 : piece 10 198 b nb 10 14 10 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_24 : piece 10 198 b nb 10 24 10 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_34 : piece 10 198 b nb 10 34 16 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_50 : piece 10 198 b nb 10 50 23 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4_73 : piece 10 198 b nb 10 73 60 (into 10 198 b nb 4 startC) = true := by decide +kernel
theorem c4 : piece 10 198 b nb 11 4 1 startC = true :=
  piece_cut (n := 133) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 126) c4_0 (piece_add (a := 7) (m := 7) (n := 119) c4_7 (piece_add (a := 14) (m := 10) (n := 109) c4_14 (piece_add (a := 24) (m := 10) (n := 99) c4_24 (piece_add (a := 34) (m := 16) (n := 83) c4_34 (piece_add (a := 50) (m := 23) (n := 60) c4_50 c4_73))))))
theorem c5_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_7 : piece 10 198 b nb 10 7 7 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_14 : piece 10 198 b nb 10 14 12 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_26 : piece 10 198 b nb 10 26 14 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_40 : piece 10 198 b nb 10 40 19 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_59 : piece 10 198 b nb 10 59 38 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5_97 : piece 10 198 b nb 10 97 38 (into 10 198 b nb 5 startC) = true := by decide +kernel
theorem c5 : piece 10 198 b nb 11 5 1 startC = true :=
  piece_cut (n := 135) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 128) c5_0 (piece_add (a := 7) (m := 7) (n := 121) c5_7 (piece_add (a := 14) (m := 12) (n := 109) c5_14 (piece_add (a := 26) (m := 14) (n := 95) c5_26 (piece_add (a := 40) (m := 19) (n := 76) c5_40 (piece_add (a := 59) (m := 38) (n := 38) c5_59 c5_97))))))
theorem c6_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_7 : piece 10 198 b nb 10 7 8 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_15 : piece 10 198 b nb 10 15 11 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_26 : piece 10 198 b nb 10 26 14 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_40 : piece 10 198 b nb 10 40 20 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_60 : piece 10 198 b nb 10 60 43 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6_103 : piece 10 198 b nb 10 103 32 (into 10 198 b nb 6 startC) = true := by decide +kernel
theorem c6 : piece 10 198 b nb 11 6 1 startC = true :=
  piece_cut (n := 135) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 128) c6_0 (piece_add (a := 7) (m := 8) (n := 120) c6_7 (piece_add (a := 15) (m := 11) (n := 109) c6_15 (piece_add (a := 26) (m := 14) (n := 95) c6_26 (piece_add (a := 40) (m := 20) (n := 75) c6_40 (piece_add (a := 60) (m := 43) (n := 32) c6_60 c6_103))))))
theorem c7_0 : piece 10 198 b nb 10 0 9 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7_9 : piece 10 198 b nb 10 9 10 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7_19 : piece 10 198 b nb 10 19 12 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7_31 : piece 10 198 b nb 10 31 21 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7_52 : piece 10 198 b nb 10 52 37 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7_89 : piece 10 198 b nb 10 89 44 (into 10 198 b nb 7 startC) = true := by decide +kernel
theorem c7 : piece 10 198 b nb 11 7 1 startC = true :=
  piece_cut (n := 133) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 9) (n := 124) c7_0 (piece_add (a := 9) (m := 10) (n := 114) c7_9 (piece_add (a := 19) (m := 12) (n := 102) c7_19 (piece_add (a := 31) (m := 21) (n := 81) c7_31 (piece_add (a := 52) (m := 37) (n := 44) c7_52 c7_89)))))
theorem c8_0 : piece 10 198 b nb 10 0 5 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_5 : piece 10 198 b nb 10 5 9 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_14 : piece 10 198 b nb 10 14 10 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_24 : piece 10 198 b nb 10 24 14 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_38 : piece 10 198 b nb 10 38 21 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_59 : piece 10 198 b nb 10 59 47 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8_106 : piece 10 198 b nb 10 106 27 (into 10 198 b nb 8 startC) = true := by decide +kernel
theorem c8 : piece 10 198 b nb 11 8 1 startC = true :=
  piece_cut (n := 133) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 5) (n := 128) c8_0 (piece_add (a := 5) (m := 9) (n := 119) c8_5 (piece_add (a := 14) (m := 10) (n := 109) c8_14 (piece_add (a := 24) (m := 14) (n := 95) c8_24 (piece_add (a := 38) (m := 21) (n := 74) c8_38 (piece_add (a := 59) (m := 47) (n := 27) c8_59 c8_106))))))
theorem c9_0 : piece 10 198 b nb 10 0 7 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_7 : piece 10 198 b nb 10 7 7 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_14 : piece 10 198 b nb 10 14 10 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_24 : piece 10 198 b nb 10 24 13 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_37 : piece 10 198 b nb 10 37 14 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_51 : piece 10 198 b nb 10 51 25 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9_76 : piece 10 198 b nb 10 76 53 (into 10 198 b nb 9 startC) = true := by decide +kernel
theorem c9 : piece 10 198 b nb 11 9 1 startC = true :=
  piece_cut (n := 129) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 7) (n := 122) c9_0 (piece_add (a := 7) (m := 7) (n := 115) c9_7 (piece_add (a := 14) (m := 10) (n := 105) c9_14 (piece_add (a := 24) (m := 13) (n := 92) c9_24 (piece_add (a := 37) (m := 14) (n := 78) c9_37 (piece_add (a := 51) (m := 25) (n := 53) c9_51 c9_76))))))
theorem c10_0 : piece 10 198 b nb 10 0 5 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_5 : piece 10 198 b nb 10 5 7 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_12 : piece 10 198 b nb 10 12 8 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_20 : piece 10 198 b nb 10 20 12 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_32 : piece 10 198 b nb 10 32 15 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_47 : piece 10 198 b nb 10 47 16 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_63 : piece 10 198 b nb 10 63 29 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10_92 : piece 10 198 b nb 10 92 39 (into 10 198 b nb 10 startC) = true := by decide +kernel
theorem c10 : piece 10 198 b nb 11 10 1 startC = true :=
  piece_cut (n := 131) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 5) (n := 126) c10_0 (piece_add (a := 5) (m := 7) (n := 119) c10_5 (piece_add (a := 12) (m := 8) (n := 111) c10_12 (piece_add (a := 20) (m := 12) (n := 99) c10_20 (piece_add (a := 32) (m := 15) (n := 84) c10_32 (piece_add (a := 47) (m := 16) (n := 68) c10_47 (piece_add (a := 63) (m := 29) (n := 39) c10_63 c10_92)))))))

theorem partC01 : piece 10 198 b nb 11 0 11 startC = true :=
  piece_add (a := 0) (m := 1) (n := 10) c0 (piece_add (a := 1) (m := 1) (n := 9) c1 (piece_add (a := 2) (m := 1) (n := 8) c2 (piece_add (a := 3) (m := 1) (n := 7) c3 (piece_add (a := 4) (m := 1) (n := 6) c4 (piece_add (a := 5) (m := 1) (n := 5) c5 (piece_add (a := 6) (m := 1) (n := 4) c6 (piece_add (a := 7) (m := 1) (n := 3) c7 (piece_add (a := 8) (m := 1) (n := 2) c8 (piece_add (a := 9) (m := 1) (n := 1) c9 c10)))))))))

end Copies.Q397
