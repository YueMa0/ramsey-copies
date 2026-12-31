/- q = 373: no induced disjoint union of cliques with 16 points, part 3 of 4. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem c66_0 : piece 10 186 b nb 11 0 75 (into 10 186 b nb 66 startC) = true := by decide +kernel
theorem c66_75 : piece 10 186 b nb 11 75 13 (into 10 186 b nb 66 startC) = true := by decide +kernel
theorem c66 : piece 10 186 b nb 12 66 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 75) (n := 13) c66_0 c66_75)
theorem c67_0 : piece 10 186 b nb 11 0 51 (into 10 186 b nb 67 startC) = true := by decide +kernel
theorem c67_51 : piece 10 186 b nb 11 51 41 (into 10 186 b nb 67 startC) = true := by decide +kernel
theorem c67 : piece 10 186 b nb 12 67 1 startC = true :=
  piece_cut (n := 92) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 51) (n := 41) c67_0 c67_51)
theorem c68 : piece 10 186 b nb 12 68 1 startC = true := by decide +kernel
theorem c69_0 : piece 10 186 b nb 11 0 47 (into 10 186 b nb 69 startC) = true := by decide +kernel
theorem c69_47 : piece 10 186 b nb 11 47 42 (into 10 186 b nb 69 startC) = true := by decide +kernel
theorem c69 : piece 10 186 b nb 12 69 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 42) c69_0 c69_47)
theorem c70 : piece 10 186 b nb 12 70 1 startC = true := by decide +kernel
theorem c71_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 71 startC) = true := by decide +kernel
theorem c71_48 : piece 10 186 b nb 11 48 38 (into 10 186 b nb 71 startC) = true := by decide +kernel
theorem c71 : piece 10 186 b nb 12 71 1 startC = true :=
  piece_cut (n := 86) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 38) c71_0 c71_48)
theorem c72_0 : piece 10 186 b nb 11 0 56 (into 10 186 b nb 72 startC) = true := by decide +kernel
theorem c72_56 : piece 10 186 b nb 11 56 34 (into 10 186 b nb 72 startC) = true := by decide +kernel
theorem c72 : piece 10 186 b nb 12 72 1 startC = true :=
  piece_cut (n := 90) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 56) (n := 34) c72_0 c72_56)
theorem c73_0 : piece 10 186 b nb 11 0 62 (into 10 186 b nb 73 startC) = true := by decide +kernel
theorem c73_62 : piece 10 186 b nb 11 62 27 (into 10 186 b nb 73 startC) = true := by decide +kernel
theorem c73 : piece 10 186 b nb 12 73 1 startC = true :=
  piece_cut (n := 89) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 62) (n := 27) c73_0 c73_62)
theorem c74_0 : piece 10 186 b nb 11 0 51 (into 10 186 b nb 74 startC) = true := by decide +kernel
theorem c74_51 : piece 10 186 b nb 11 51 36 (into 10 186 b nb 74 startC) = true := by decide +kernel
theorem c74 : piece 10 186 b nb 12 74 1 startC = true :=
  piece_cut (n := 87) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 51) (n := 36) c74_0 c74_51)
theorem c75_0 : piece 10 186 b nb 11 0 51 (into 10 186 b nb 75 startC) = true := by decide +kernel
theorem c75_51 : piece 10 186 b nb 11 51 34 (into 10 186 b nb 75 startC) = true := by decide +kernel
theorem c75 : piece 10 186 b nb 12 75 1 startC = true :=
  piece_cut (n := 85) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 51) (n := 34) c75_0 c75_51)
theorem c76_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 76 startC) = true := by decide +kernel
theorem c76_38 : piece 10 186 b nb 11 38 52 (into 10 186 b nb 76 startC) = true := by decide +kernel
theorem c76 : piece 10 186 b nb 12 76 1 startC = true :=
  piece_cut (n := 90) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 52) c76_0 c76_38)
theorem c77_0 : piece 10 186 b nb 11 0 61 (into 10 186 b nb 77 startC) = true := by decide +kernel
theorem c77_61 : piece 10 186 b nb 11 61 23 (into 10 186 b nb 77 startC) = true := by decide +kernel
theorem c77 : piece 10 186 b nb 12 77 1 startC = true :=
  piece_cut (n := 84) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 61) (n := 23) c77_0 c77_61)
theorem c78_0 : piece 10 186 b nb 11 0 36 (into 10 186 b nb 78 startC) = true := by decide +kernel
theorem c78_36 : piece 10 186 b nb 11 36 48 (into 10 186 b nb 78 startC) = true := by decide +kernel
theorem c78 : piece 10 186 b nb 12 78 1 startC = true :=
  piece_cut (n := 84) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 36) (n := 48) c78_0 c78_36)
theorem c79 : piece 10 186 b nb 12 79 1 startC = true := by decide +kernel
theorem c80 : piece 10 186 b nb 12 80 1 startC = true := by decide +kernel
theorem c81_0 : piece 10 186 b nb 11 0 61 (into 10 186 b nb 81 startC) = true := by decide +kernel
theorem c81_61 : piece 10 186 b nb 11 61 25 (into 10 186 b nb 81 startC) = true := by decide +kernel
theorem c81 : piece 10 186 b nb 12 81 1 startC = true :=
  piece_cut (n := 86) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 61) (n := 25) c81_0 c81_61)
theorem c82_0 : piece 10 186 b nb 11 0 47 (into 10 186 b nb 82 startC) = true := by decide +kernel
theorem c82_47 : piece 10 186 b nb 11 47 37 (into 10 186 b nb 82 startC) = true := by decide +kernel
theorem c82 : piece 10 186 b nb 12 82 1 startC = true :=
  piece_cut (n := 84) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 37) c82_0 c82_47)
theorem c83_0 : piece 10 186 b nb 11 0 50 (into 10 186 b nb 83 startC) = true := by decide +kernel
theorem c83_50 : piece 10 186 b nb 11 50 32 (into 10 186 b nb 83 startC) = true := by decide +kernel
theorem c83 : piece 10 186 b nb 12 83 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 50) (n := 32) c83_0 c83_50)
theorem c84_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 84 startC) = true := by decide +kernel
theorem c84_48 : piece 10 186 b nb 11 48 34 (into 10 186 b nb 84 startC) = true := by decide +kernel
theorem c84 : piece 10 186 b nb 12 84 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 34) c84_0 c84_48)
theorem c85 : piece 10 186 b nb 12 85 1 startC = true := by decide +kernel
theorem c86 : piece 10 186 b nb 12 86 1 startC = true := by decide +kernel
theorem c87_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 87 startC) = true := by decide +kernel
theorem c87_48 : piece 10 186 b nb 11 48 33 (into 10 186 b nb 87 startC) = true := by decide +kernel
theorem c87 : piece 10 186 b nb 12 87 1 startC = true :=
  piece_cut (n := 81) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 33) c87_0 c87_48)
theorem c88 : piece 10 186 b nb 12 88 1 startC = true := by decide +kernel
theorem c89_0 : piece 10 186 b nb 11 0 47 (into 10 186 b nb 89 startC) = true := by decide +kernel
theorem c89_47 : piece 10 186 b nb 11 47 33 (into 10 186 b nb 89 startC) = true := by decide +kernel
theorem c89 : piece 10 186 b nb 12 89 1 startC = true :=
  piece_cut (n := 80) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 33) c89_0 c89_47)
theorem c90_0 : piece 10 186 b nb 11 0 54 (into 10 186 b nb 90 startC) = true := by decide +kernel
theorem c90_54 : piece 10 186 b nb 11 54 26 (into 10 186 b nb 90 startC) = true := by decide +kernel
theorem c90 : piece 10 186 b nb 12 90 1 startC = true :=
  piece_cut (n := 80) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 54) (n := 26) c90_0 c90_54)
theorem c91 : piece 10 186 b nb 12 91 1 startC = true := by decide +kernel
theorem c92_0 : piece 10 186 b nb 11 0 57 (into 10 186 b nb 92 startC) = true := by decide +kernel
theorem c92_57 : piece 10 186 b nb 11 57 26 (into 10 186 b nb 92 startC) = true := by decide +kernel
theorem c92 : piece 10 186 b nb 12 92 1 startC = true :=
  piece_cut (n := 83) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 57) (n := 26) c92_0 c92_57)
theorem c93 : piece 10 186 b nb 12 93 1 startC = true := by decide +kernel
theorem c94 : piece 10 186 b nb 12 94 1 startC = true := by decide +kernel
theorem c95_0 : piece 10 186 b nb 11 0 59 (into 10 186 b nb 95 startC) = true := by decide +kernel
theorem c95_59 : piece 10 186 b nb 11 59 24 (into 10 186 b nb 95 startC) = true := by decide +kernel
theorem c95 : piece 10 186 b nb 12 95 1 startC = true :=
  piece_cut (n := 83) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 59) (n := 24) c95_0 c95_59)
theorem c96 : piece 10 186 b nb 12 96 1 startC = true := by decide +kernel
theorem c97_0 : piece 10 186 b nb 11 0 56 (into 10 186 b nb 97 startC) = true := by decide +kernel
theorem c97_56 : piece 10 186 b nb 11 56 27 (into 10 186 b nb 97 startC) = true := by decide +kernel
theorem c97 : piece 10 186 b nb 12 97 1 startC = true :=
  piece_cut (n := 83) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 56) (n := 27) c97_0 c97_56)
theorem c98_0 : piece 10 186 b nb 11 0 46 (into 10 186 b nb 98 startC) = true := by decide +kernel
theorem c98_46 : piece 10 186 b nb 11 46 37 (into 10 186 b nb 98 startC) = true := by decide +kernel
theorem c98 : piece 10 186 b nb 12 98 1 startC = true :=
  piece_cut (n := 83) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 46) (n := 37) c98_0 c98_46)
theorem c99 : piece 10 186 b nb 12 99 1 startC = true := by decide +kernel
theorem c100 : piece 10 186 b nb 12 100 1 startC = true := by decide +kernel
theorem c101 : piece 10 186 b nb 12 101 1 startC = true := by decide +kernel
theorem c102 : piece 10 186 b nb 12 102 1 startC = true := by decide +kernel
theorem c103_0 : piece 10 186 b nb 11 0 46 (into 10 186 b nb 103 startC) = true := by decide +kernel
theorem c103_46 : piece 10 186 b nb 11 46 37 (into 10 186 b nb 103 startC) = true := by decide +kernel
theorem c103 : piece 10 186 b nb 12 103 1 startC = true :=
  piece_cut (n := 83) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 46) (n := 37) c103_0 c103_46)
theorem c104 : piece 10 186 b nb 12 104 1 startC = true := by decide +kernel
theorem c105 : piece 10 186 b nb 12 105 1 startC = true := by decide +kernel
theorem c106 : piece 10 186 b nb 12 106 1 startC = true := by decide +kernel
theorem c107 : piece 10 186 b nb 12 107 2 startC = true := by decide +kernel
theorem c109 : piece 10 186 b nb 12 109 1 startC = true := by decide +kernel
theorem c110 : piece 10 186 b nb 12 110 1 startC = true := by decide +kernel
theorem c111 : piece 10 186 b nb 12 111 1 startC = true := by decide +kernel
theorem c112 : piece 10 186 b nb 12 112 1 startC = true := by decide +kernel
theorem c113_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 113 startC) = true := by decide +kernel
theorem c113_48 : piece 10 186 b nb 11 48 29 (into 10 186 b nb 113 startC) = true := by decide +kernel
theorem c113 : piece 10 186 b nb 12 113 1 startC = true :=
  piece_cut (n := 77) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 29) c113_0 c113_48)
theorem c114 : piece 10 186 b nb 12 114 1 startC = true := by decide +kernel
theorem c115 : piece 10 186 b nb 12 115 1 startC = true := by decide +kernel
theorem c116 : piece 10 186 b nb 12 116 1 startC = true := by decide +kernel
theorem c117 : piece 10 186 b nb 12 117 1 startC = true := by decide +kernel
theorem c118_0 : piece 10 186 b nb 11 0 49 (into 10 186 b nb 118 startC) = true := by decide +kernel
theorem c118_49 : piece 10 186 b nb 11 49 21 (into 10 186 b nb 118 startC) = true := by decide +kernel
theorem c118 : piece 10 186 b nb 12 118 1 startC = true :=
  piece_cut (n := 70) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 49) (n := 21) c118_0 c118_49)
theorem c119 : piece 10 186 b nb 12 119 1 startC = true := by decide +kernel
theorem c120 : piece 10 186 b nb 12 120 1 startC = true := by decide +kernel
theorem c121 : piece 10 186 b nb 12 121 1 startC = true := by decide +kernel
theorem c122 : piece 10 186 b nb 12 122 1 startC = true := by decide +kernel
theorem c123 : piece 10 186 b nb 12 123 1 startC = true := by decide +kernel
theorem c124 : piece 10 186 b nb 12 124 1 startC = true := by decide +kernel
theorem c125 : piece 10 186 b nb 12 125 1 startC = true := by decide +kernel
theorem c126 : piece 10 186 b nb 12 126 1 startC = true := by decide +kernel
theorem c127 : piece 10 186 b nb 12 127 1 startC = true := by decide +kernel
theorem c128 : piece 10 186 b nb 12 128 1 startC = true := by decide +kernel
theorem c129 : piece 10 186 b nb 12 129 1 startC = true := by decide +kernel
theorem c130 : piece 10 186 b nb 12 130 1 startC = true := by decide +kernel
theorem c131 : piece 10 186 b nb 12 131 2 startC = true := by decide +kernel
theorem c133 : piece 10 186 b nb 12 133 2 startC = true := by decide +kernel
theorem c135 : piece 10 186 b nb 12 135 2 startC = true := by decide +kernel
theorem c137 : piece 10 186 b nb 12 137 2 startC = true := by decide +kernel
theorem c139 : piece 10 186 b nb 12 139 2 startC = true := by decide +kernel
theorem c141 : piece 10 186 b nb 12 141 2 startC = true := by decide +kernel

theorem partC03 : piece 10 186 b nb 12 66 77 startC = true :=
  piece_add (a := 66) (m := 1) (n := 76) c66 (piece_add (a := 67) (m := 1) (n := 75) c67 (piece_add (a := 68) (m := 1) (n := 74) c68 (piece_add (a := 69) (m := 1) (n := 73) c69 (piece_add (a := 70) (m := 1) (n := 72) c70 (piece_add (a := 71) (m := 1) (n := 71) c71 (piece_add (a := 72) (m := 1) (n := 70) c72 (piece_add (a := 73) (m := 1) (n := 69) c73 (piece_add (a := 74) (m := 1) (n := 68) c74 (piece_add (a := 75) (m := 1) (n := 67) c75 (piece_add (a := 76) (m := 1) (n := 66) c76 (piece_add (a := 77) (m := 1) (n := 65) c77 (piece_add (a := 78) (m := 1) (n := 64) c78 (piece_add (a := 79) (m := 1) (n := 63) c79 (piece_add (a := 80) (m := 1) (n := 62) c80 (piece_add (a := 81) (m := 1) (n := 61) c81 (piece_add (a := 82) (m := 1) (n := 60) c82 (piece_add (a := 83) (m := 1) (n := 59) c83 (piece_add (a := 84) (m := 1) (n := 58) c84 (piece_add (a := 85) (m := 1) (n := 57) c85 (piece_add (a := 86) (m := 1) (n := 56) c86 (piece_add (a := 87) (m := 1) (n := 55) c87 (piece_add (a := 88) (m := 1) (n := 54) c88 (piece_add (a := 89) (m := 1) (n := 53) c89 (piece_add (a := 90) (m := 1) (n := 52) c90 (piece_add (a := 91) (m := 1) (n := 51) c91 (piece_add (a := 92) (m := 1) (n := 50) c92 (piece_add (a := 93) (m := 1) (n := 49) c93 (piece_add (a := 94) (m := 1) (n := 48) c94 (piece_add (a := 95) (m := 1) (n := 47) c95 (piece_add (a := 96) (m := 1) (n := 46) c96 (piece_add (a := 97) (m := 1) (n := 45) c97 (piece_add (a := 98) (m := 1) (n := 44) c98 (piece_add (a := 99) (m := 1) (n := 43) c99 (piece_add (a := 100) (m := 1) (n := 42) c100 (piece_add (a := 101) (m := 1) (n := 41) c101 (piece_add (a := 102) (m := 1) (n := 40) c102 (piece_add (a := 103) (m := 1) (n := 39) c103 (piece_add (a := 104) (m := 1) (n := 38) c104 (piece_add (a := 105) (m := 1) (n := 37) c105 (piece_add (a := 106) (m := 1) (n := 36) c106 (piece_add (a := 107) (m := 2) (n := 34) c107 (piece_add (a := 109) (m := 1) (n := 33) c109 (piece_add (a := 110) (m := 1) (n := 32) c110 (piece_add (a := 111) (m := 1) (n := 31) c111 (piece_add (a := 112) (m := 1) (n := 30) c112 (piece_add (a := 113) (m := 1) (n := 29) c113 (piece_add (a := 114) (m := 1) (n := 28) c114 (piece_add (a := 115) (m := 1) (n := 27) c115 (piece_add (a := 116) (m := 1) (n := 26) c116 (piece_add (a := 117) (m := 1) (n := 25) c117 (piece_add (a := 118) (m := 1) (n := 24) c118 (piece_add (a := 119) (m := 1) (n := 23) c119 (piece_add (a := 120) (m := 1) (n := 22) c120 (piece_add (a := 121) (m := 1) (n := 21) c121 (piece_add (a := 122) (m := 1) (n := 20) c122 (piece_add (a := 123) (m := 1) (n := 19) c123 (piece_add (a := 124) (m := 1) (n := 18) c124 (piece_add (a := 125) (m := 1) (n := 17) c125 (piece_add (a := 126) (m := 1) (n := 16) c126 (piece_add (a := 127) (m := 1) (n := 15) c127 (piece_add (a := 128) (m := 1) (n := 14) c128 (piece_add (a := 129) (m := 1) (n := 13) c129 (piece_add (a := 130) (m := 1) (n := 12) c130 (piece_add (a := 131) (m := 2) (n := 10) c131 (piece_add (a := 133) (m := 2) (n := 8) c133 (piece_add (a := 135) (m := 2) (n := 6) c135 (piece_add (a := 137) (m := 2) (n := 4) c137 (piece_add (a := 139) (m := 2) (n := 2) c139 c141))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Copies.Q373
