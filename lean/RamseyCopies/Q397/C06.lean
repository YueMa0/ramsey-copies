/- q = 397: no induced disjoint union of cliques with 15 points, part 6 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c76_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 76 startC) = true := by decide +kernel
theorem c76_17 : piece 10 198 b nb 10 17 17 (into 10 198 b nb 76 startC) = true := by decide +kernel
theorem c76_34 : piece 10 198 b nb 10 34 64 (into 10 198 b nb 76 startC) = true := by decide +kernel
theorem c76 : piece 10 198 b nb 11 76 1 startC = true :=
  piece_cut (n := 98) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 81) c76_0 (piece_add (a := 17) (m := 17) (n := 64) c76_17 c76_34))
theorem c77_0 : piece 10 198 b nb 10 0 18 (into 10 198 b nb 77 startC) = true := by decide +kernel
theorem c77_18 : piece 10 198 b nb 10 18 22 (into 10 198 b nb 77 startC) = true := by decide +kernel
theorem c77_40 : piece 10 198 b nb 10 40 55 (into 10 198 b nb 77 startC) = true := by decide +kernel
theorem c77 : piece 10 198 b nb 11 77 1 startC = true :=
  piece_cut (n := 95) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 18) (n := 77) c77_0 (piece_add (a := 18) (m := 22) (n := 55) c77_18 c77_40))
theorem c78_0 : piece 10 198 b nb 10 0 25 (into 10 198 b nb 78 startC) = true := by decide +kernel
theorem c78_25 : piece 10 198 b nb 10 25 68 (into 10 198 b nb 78 startC) = true := by decide +kernel
theorem c78 : piece 10 198 b nb 11 78 1 startC = true :=
  piece_cut (n := 93) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 25) (n := 68) c78_0 c78_25)
theorem c79_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 79 startC) = true := by decide +kernel
theorem c79_15 : piece 10 198 b nb 10 15 23 (into 10 198 b nb 79 startC) = true := by decide +kernel
theorem c79_38 : piece 10 198 b nb 10 38 59 (into 10 198 b nb 79 startC) = true := by decide +kernel
theorem c79 : piece 10 198 b nb 11 79 1 startC = true :=
  piece_cut (n := 97) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 82) c79_0 (piece_add (a := 15) (m := 23) (n := 59) c79_15 c79_38))
theorem c80_0 : piece 10 198 b nb 10 0 17 (into 10 198 b nb 80 startC) = true := by decide +kernel
theorem c80_17 : piece 10 198 b nb 10 17 23 (into 10 198 b nb 80 startC) = true := by decide +kernel
theorem c80_40 : piece 10 198 b nb 10 40 53 (into 10 198 b nb 80 startC) = true := by decide +kernel
theorem c80 : piece 10 198 b nb 11 80 1 startC = true :=
  piece_cut (n := 93) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 17) (n := 76) c80_0 (piece_add (a := 17) (m := 23) (n := 53) c80_17 c80_40))
theorem c81_0 : piece 10 198 b nb 10 0 21 (into 10 198 b nb 81 startC) = true := by decide +kernel
theorem c81_21 : piece 10 198 b nb 10 21 73 (into 10 198 b nb 81 startC) = true := by decide +kernel
theorem c81 : piece 10 198 b nb 11 81 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 73) c81_0 c81_21)
theorem c82_0 : piece 10 198 b nb 10 0 26 (into 10 198 b nb 82 startC) = true := by decide +kernel
theorem c82_26 : piece 10 198 b nb 10 26 68 (into 10 198 b nb 82 startC) = true := by decide +kernel
theorem c82 : piece 10 198 b nb 11 82 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 68) c82_0 c82_26)
theorem c83_0 : piece 10 198 b nb 10 0 25 (into 10 198 b nb 83 startC) = true := by decide +kernel
theorem c83_25 : piece 10 198 b nb 10 25 70 (into 10 198 b nb 83 startC) = true := by decide +kernel
theorem c83 : piece 10 198 b nb 11 83 1 startC = true :=
  piece_cut (n := 95) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 25) (n := 70) c83_0 c83_25)
theorem c84_0 : piece 10 198 b nb 10 0 14 (into 10 198 b nb 84 startC) = true := by decide +kernel
theorem c84_14 : piece 10 198 b nb 10 14 24 (into 10 198 b nb 84 startC) = true := by decide +kernel
theorem c84_38 : piece 10 198 b nb 10 38 56 (into 10 198 b nb 84 startC) = true := by decide +kernel
theorem c84 : piece 10 198 b nb 11 84 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 14) (n := 80) c84_0 (piece_add (a := 14) (m := 24) (n := 56) c84_14 c84_38))
theorem c85_0 : piece 10 198 b nb 10 0 22 (into 10 198 b nb 85 startC) = true := by decide +kernel
theorem c85_22 : piece 10 198 b nb 10 22 36 (into 10 198 b nb 85 startC) = true := by decide +kernel
theorem c85_58 : piece 10 198 b nb 10 58 33 (into 10 198 b nb 85 startC) = true := by decide +kernel
theorem c85 : piece 10 198 b nb 11 85 1 startC = true :=
  piece_cut (n := 91) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 22) (n := 69) c85_0 (piece_add (a := 22) (m := 36) (n := 33) c85_22 c85_58))
theorem c86_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 86 startC) = true := by decide +kernel
theorem c86_15 : piece 10 198 b nb 10 15 29 (into 10 198 b nb 86 startC) = true := by decide +kernel
theorem c86_44 : piece 10 198 b nb 10 44 45 (into 10 198 b nb 86 startC) = true := by decide +kernel
theorem c86 : piece 10 198 b nb 11 86 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 74) c86_0 (piece_add (a := 15) (m := 29) (n := 45) c86_15 c86_44))
theorem c87_0 : piece 10 198 b nb 10 0 15 (into 10 198 b nb 87 startC) = true := by decide +kernel
theorem c87_15 : piece 10 198 b nb 10 15 33 (into 10 198 b nb 87 startC) = true := by decide +kernel
theorem c87_48 : piece 10 198 b nb 10 48 41 (into 10 198 b nb 87 startC) = true := by decide +kernel
theorem c87 : piece 10 198 b nb 11 87 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 15) (n := 74) c87_0 (piece_add (a := 15) (m := 33) (n := 41) c87_15 c87_48))
theorem c88_0 : piece 10 198 b nb 10 0 16 (into 10 198 b nb 88 startC) = true := by decide +kernel
theorem c88_16 : piece 10 198 b nb 10 16 26 (into 10 198 b nb 88 startC) = true := by decide +kernel
theorem c88_42 : piece 10 198 b nb 10 42 49 (into 10 198 b nb 88 startC) = true := by decide +kernel
theorem c88 : piece 10 198 b nb 11 88 1 startC = true :=
  piece_cut (n := 91) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 16) (n := 75) c88_0 (piece_add (a := 16) (m := 26) (n := 49) c88_16 c88_42))
theorem c89_0 : piece 10 198 b nb 10 0 26 (into 10 198 b nb 89 startC) = true := by decide +kernel
theorem c89_26 : piece 10 198 b nb 10 26 65 (into 10 198 b nb 89 startC) = true := by decide +kernel
theorem c89 : piece 10 198 b nb 11 89 1 startC = true :=
  piece_cut (n := 91) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 65) c89_0 c89_26)
theorem c90_0 : piece 10 198 b nb 10 0 23 (into 10 198 b nb 90 startC) = true := by decide +kernel
theorem c90_23 : piece 10 198 b nb 10 23 68 (into 10 198 b nb 90 startC) = true := by decide +kernel
theorem c90 : piece 10 198 b nb 11 90 1 startC = true :=
  piece_cut (n := 91) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 23) (n := 68) c90_0 c90_23)
theorem c91_0 : piece 10 198 b nb 10 0 24 (into 10 198 b nb 91 startC) = true := by decide +kernel
theorem c91_24 : piece 10 198 b nb 10 24 65 (into 10 198 b nb 91 startC) = true := by decide +kernel
theorem c91 : piece 10 198 b nb 11 91 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 65) c91_0 c91_24)
theorem c92_0 : piece 10 198 b nb 10 0 25 (into 10 198 b nb 92 startC) = true := by decide +kernel
theorem c92_25 : piece 10 198 b nb 10 25 62 (into 10 198 b nb 92 startC) = true := by decide +kernel
theorem c92 : piece 10 198 b nb 11 92 1 startC = true :=
  piece_cut (n := 87) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 25) (n := 62) c92_0 c92_25)
theorem c93_0 : piece 10 198 b nb 10 0 19 (into 10 198 b nb 93 startC) = true := by decide +kernel
theorem c93_19 : piece 10 198 b nb 10 19 37 (into 10 198 b nb 93 startC) = true := by decide +kernel
theorem c93_56 : piece 10 198 b nb 10 56 33 (into 10 198 b nb 93 startC) = true := by decide +kernel
theorem c93 : piece 10 198 b nb 11 93 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 70) c93_0 (piece_add (a := 19) (m := 37) (n := 33) c93_19 c93_56))
theorem c94_0 : piece 10 198 b nb 10 0 14 (into 10 198 b nb 94 startC) = true := by decide +kernel
theorem c94_14 : piece 10 198 b nb 10 14 34 (into 10 198 b nb 94 startC) = true := by decide +kernel
theorem c94_48 : piece 10 198 b nb 10 48 41 (into 10 198 b nb 94 startC) = true := by decide +kernel
theorem c94 : piece 10 198 b nb 11 94 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 14) (n := 75) c94_0 (piece_add (a := 14) (m := 34) (n := 41) c94_14 c94_48))
theorem c95_0 : piece 10 198 b nb 10 0 24 (into 10 198 b nb 95 startC) = true := by decide +kernel
theorem c95_24 : piece 10 198 b nb 10 24 63 (into 10 198 b nb 95 startC) = true := by decide +kernel
theorem c95 : piece 10 198 b nb 11 95 1 startC = true :=
  piece_cut (n := 87) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 63) c95_0 c95_24)
theorem c96_0 : piece 10 198 b nb 10 0 19 (into 10 198 b nb 96 startC) = true := by decide +kernel
theorem c96_19 : piece 10 198 b nb 10 19 50 (into 10 198 b nb 96 startC) = true := by decide +kernel
theorem c96_69 : piece 10 198 b nb 10 69 18 (into 10 198 b nb 96 startC) = true := by decide +kernel
theorem c96 : piece 10 198 b nb 11 96 1 startC = true :=
  piece_cut (n := 87) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 68) c96_0 (piece_add (a := 19) (m := 50) (n := 18) c96_19 c96_69))
theorem c97_0 : piece 10 198 b nb 10 0 27 (into 10 198 b nb 97 startC) = true := by decide +kernel
theorem c97_27 : piece 10 198 b nb 10 27 60 (into 10 198 b nb 97 startC) = true := by decide +kernel
theorem c97 : piece 10 198 b nb 11 97 1 startC = true :=
  piece_cut (n := 87) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 27) (n := 60) c97_0 c97_27)
theorem c98_0 : piece 10 198 b nb 10 0 20 (into 10 198 b nb 98 startC) = true := by decide +kernel
theorem c98_20 : piece 10 198 b nb 10 20 38 (into 10 198 b nb 98 startC) = true := by decide +kernel
theorem c98_58 : piece 10 198 b nb 10 58 34 (into 10 198 b nb 98 startC) = true := by decide +kernel
theorem c98 : piece 10 198 b nb 11 98 1 startC = true :=
  piece_cut (n := 92) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 20) (n := 72) c98_0 (piece_add (a := 20) (m := 38) (n := 34) c98_20 c98_58))
theorem c99_0 : piece 10 198 b nb 10 0 29 (into 10 198 b nb 99 startC) = true := by decide +kernel
theorem c99_29 : piece 10 198 b nb 10 29 59 (into 10 198 b nb 99 startC) = true := by decide +kernel
theorem c99 : piece 10 198 b nb 11 99 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 29) (n := 59) c99_0 c99_29)
theorem c100_0 : piece 10 198 b nb 10 0 30 (into 10 198 b nb 100 startC) = true := by decide +kernel
theorem c100_30 : piece 10 198 b nb 10 30 58 (into 10 198 b nb 100 startC) = true := by decide +kernel
theorem c100 : piece 10 198 b nb 11 100 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 30) (n := 58) c100_0 c100_30)
theorem c101_0 : piece 10 198 b nb 10 0 45 (into 10 198 b nb 101 startC) = true := by decide +kernel
theorem c101_45 : piece 10 198 b nb 10 45 37 (into 10 198 b nb 101 startC) = true := by decide +kernel
theorem c101 : piece 10 198 b nb 11 101 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 45) (n := 37) c101_0 c101_45)
theorem c102_0 : piece 10 198 b nb 10 0 24 (into 10 198 b nb 102 startC) = true := by decide +kernel
theorem c102_24 : piece 10 198 b nb 10 24 62 (into 10 198 b nb 102 startC) = true := by decide +kernel
theorem c102 : piece 10 198 b nb 11 102 1 startC = true :=
  piece_cut (n := 86) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 62) c102_0 c102_24)
theorem c103_0 : piece 10 198 b nb 10 0 28 (into 10 198 b nb 103 startC) = true := by decide +kernel
theorem c103_28 : piece 10 198 b nb 10 28 60 (into 10 198 b nb 103 startC) = true := by decide +kernel
theorem c103 : piece 10 198 b nb 11 103 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 28) (n := 60) c103_0 c103_28)
theorem c104_0 : piece 10 198 b nb 10 0 19 (into 10 198 b nb 104 startC) = true := by decide +kernel
theorem c104_19 : piece 10 198 b nb 10 19 33 (into 10 198 b nb 104 startC) = true := by decide +kernel
theorem c104_52 : piece 10 198 b nb 10 52 38 (into 10 198 b nb 104 startC) = true := by decide +kernel
theorem c104 : piece 10 198 b nb 11 104 1 startC = true :=
  piece_cut (n := 90) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 19) (n := 71) c104_0 (piece_add (a := 19) (m := 33) (n := 38) c104_19 c104_52))
theorem c105_0 : piece 10 198 b nb 10 0 25 (into 10 198 b nb 105 startC) = true := by decide +kernel
theorem c105_25 : piece 10 198 b nb 10 25 63 (into 10 198 b nb 105 startC) = true := by decide +kernel
theorem c105 : piece 10 198 b nb 11 105 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 25) (n := 63) c105_0 c105_25)

theorem partC06 : piece 10 198 b nb 11 76 30 startC = true :=
  piece_add (a := 76) (m := 1) (n := 29) c76 (piece_add (a := 77) (m := 1) (n := 28) c77 (piece_add (a := 78) (m := 1) (n := 27) c78 (piece_add (a := 79) (m := 1) (n := 26) c79 (piece_add (a := 80) (m := 1) (n := 25) c80 (piece_add (a := 81) (m := 1) (n := 24) c81 (piece_add (a := 82) (m := 1) (n := 23) c82 (piece_add (a := 83) (m := 1) (n := 22) c83 (piece_add (a := 84) (m := 1) (n := 21) c84 (piece_add (a := 85) (m := 1) (n := 20) c85 (piece_add (a := 86) (m := 1) (n := 19) c86 (piece_add (a := 87) (m := 1) (n := 18) c87 (piece_add (a := 88) (m := 1) (n := 17) c88 (piece_add (a := 89) (m := 1) (n := 16) c89 (piece_add (a := 90) (m := 1) (n := 15) c90 (piece_add (a := 91) (m := 1) (n := 14) c91 (piece_add (a := 92) (m := 1) (n := 13) c92 (piece_add (a := 93) (m := 1) (n := 12) c93 (piece_add (a := 94) (m := 1) (n := 11) c94 (piece_add (a := 95) (m := 1) (n := 10) c95 (piece_add (a := 96) (m := 1) (n := 9) c96 (piece_add (a := 97) (m := 1) (n := 8) c97 (piece_add (a := 98) (m := 1) (n := 7) c98 (piece_add (a := 99) (m := 1) (n := 6) c99 (piece_add (a := 100) (m := 1) (n := 5) c100 (piece_add (a := 101) (m := 1) (n := 4) c101 (piece_add (a := 102) (m := 1) (n := 3) c102 (piece_add (a := 103) (m := 1) (n := 2) c103 (piece_add (a := 104) (m := 1) (n := 1) c104 c105))))))))))))))))))))))))))))

end Copies.Q397
