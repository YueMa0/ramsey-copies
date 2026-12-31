/- q = 397: no induced disjoint union of cliques with 15 points, part 7 of 8. -/
import RamseyCopies.S397

namespace Copies.Q397
open Copies.Circle

theorem c106_0 : piece 10 198 b nb 10 0 24 (into 10 198 b nb 106 startC) = true := by decide +kernel
theorem c106_24 : piece 10 198 b nb 10 24 64 (into 10 198 b nb 106 startC) = true := by decide +kernel
theorem c106 : piece 10 198 b nb 11 106 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 64) c106_0 c106_24)
theorem c107_0 : piece 10 198 b nb 10 0 49 (into 10 198 b nb 107 startC) = true := by decide +kernel
theorem c107_49 : piece 10 198 b nb 10 49 31 (into 10 198 b nb 107 startC) = true := by decide +kernel
theorem c107 : piece 10 198 b nb 11 107 1 startC = true :=
  piece_cut (n := 80) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 49) (n := 31) c107_0 c107_49)
theorem c108_0 : piece 10 198 b nb 10 0 44 (into 10 198 b nb 108 startC) = true := by decide +kernel
theorem c108_44 : piece 10 198 b nb 10 44 38 (into 10 198 b nb 108 startC) = true := by decide +kernel
theorem c108 : piece 10 198 b nb 11 108 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 44) (n := 38) c108_0 c108_44)
theorem c109_0 : piece 10 198 b nb 10 0 48 (into 10 198 b nb 109 startC) = true := by decide +kernel
theorem c109_48 : piece 10 198 b nb 10 48 34 (into 10 198 b nb 109 startC) = true := by decide +kernel
theorem c109 : piece 10 198 b nb 11 109 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 34) c109_0 c109_48)
theorem c110_0 : piece 10 198 b nb 10 0 49 (into 10 198 b nb 110 startC) = true := by decide +kernel
theorem c110_49 : piece 10 198 b nb 10 49 31 (into 10 198 b nb 110 startC) = true := by decide +kernel
theorem c110 : piece 10 198 b nb 11 110 1 startC = true :=
  piece_cut (n := 80) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 49) (n := 31) c110_0 c110_49)
theorem c111_0 : piece 10 198 b nb 10 0 47 (into 10 198 b nb 111 startC) = true := by decide +kernel
theorem c111_47 : piece 10 198 b nb 10 47 30 (into 10 198 b nb 111 startC) = true := by decide +kernel
theorem c111 : piece 10 198 b nb 11 111 1 startC = true :=
  piece_cut (n := 77) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 30) c111_0 c111_47)
theorem c112_0 : piece 10 198 b nb 10 0 21 (into 10 198 b nb 112 startC) = true := by decide +kernel
theorem c112_21 : piece 10 198 b nb 10 21 31 (into 10 198 b nb 112 startC) = true := by decide +kernel
theorem c112_52 : piece 10 198 b nb 10 52 36 (into 10 198 b nb 112 startC) = true := by decide +kernel
theorem c112 : piece 10 198 b nb 11 112 1 startC = true :=
  piece_cut (n := 88) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 21) (n := 67) c112_0 (piece_add (a := 21) (m := 31) (n := 36) c112_21 c112_52))
theorem c113_0 : piece 10 198 b nb 10 0 24 (into 10 198 b nb 113 startC) = true := by decide +kernel
theorem c113_24 : piece 10 198 b nb 10 24 61 (into 10 198 b nb 113 startC) = true := by decide +kernel
theorem c113 : piece 10 198 b nb 11 113 1 startC = true :=
  piece_cut (n := 85) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 61) c113_0 c113_24)
theorem c114_0 : piece 10 198 b nb 10 0 29 (into 10 198 b nb 114 startC) = true := by decide +kernel
theorem c114_29 : piece 10 198 b nb 10 29 56 (into 10 198 b nb 114 startC) = true := by decide +kernel
theorem c114 : piece 10 198 b nb 11 114 1 startC = true :=
  piece_cut (n := 85) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 29) (n := 56) c114_0 c114_29)
theorem c115_0 : piece 10 198 b nb 10 0 47 (into 10 198 b nb 115 startC) = true := by decide +kernel
theorem c115_47 : piece 10 198 b nb 10 47 31 (into 10 198 b nb 115 startC) = true := by decide +kernel
theorem c115 : piece 10 198 b nb 11 115 1 startC = true :=
  piece_cut (n := 78) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 31) c115_0 c115_47)
theorem c116 : piece 10 198 b nb 11 116 1 startC = true := by decide +kernel
theorem c117_0 : piece 10 198 b nb 10 0 27 (into 10 198 b nb 117 startC) = true := by decide +kernel
theorem c117_27 : piece 10 198 b nb 10 27 59 (into 10 198 b nb 117 startC) = true := by decide +kernel
theorem c117 : piece 10 198 b nb 11 117 1 startC = true :=
  piece_cut (n := 86) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 27) (n := 59) c117_0 c117_27)
theorem c118_0 : piece 10 198 b nb 10 0 43 (into 10 198 b nb 118 startC) = true := by decide +kernel
theorem c118_43 : piece 10 198 b nb 10 43 33 (into 10 198 b nb 118 startC) = true := by decide +kernel
theorem c118 : piece 10 198 b nb 11 118 1 startC = true :=
  piece_cut (n := 76) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 43) (n := 33) c118_0 c118_43)
theorem c119_0 : piece 10 198 b nb 10 0 39 (into 10 198 b nb 119 startC) = true := by decide +kernel
theorem c119_39 : piece 10 198 b nb 10 39 34 (into 10 198 b nb 119 startC) = true := by decide +kernel
theorem c119 : piece 10 198 b nb 11 119 1 startC = true :=
  piece_cut (n := 73) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 39) (n := 34) c119_0 c119_39)
theorem c120_0 : piece 10 198 b nb 10 0 39 (into 10 198 b nb 120 startC) = true := by decide +kernel
theorem c120_39 : piece 10 198 b nb 10 39 39 (into 10 198 b nb 120 startC) = true := by decide +kernel
theorem c120 : piece 10 198 b nb 11 120 1 startC = true :=
  piece_cut (n := 78) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 39) (n := 39) c120_0 c120_39)
theorem c121_0 : piece 10 198 b nb 10 0 26 (into 10 198 b nb 121 startC) = true := by decide +kernel
theorem c121_26 : piece 10 198 b nb 10 26 56 (into 10 198 b nb 121 startC) = true := by decide +kernel
theorem c121 : piece 10 198 b nb 11 121 1 startC = true :=
  piece_cut (n := 82) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 56) c121_0 c121_26)
theorem c122_0 : piece 10 198 b nb 10 0 36 (into 10 198 b nb 122 startC) = true := by decide +kernel
theorem c122_36 : piece 10 198 b nb 10 36 42 (into 10 198 b nb 122 startC) = true := by decide +kernel
theorem c122 : piece 10 198 b nb 11 122 1 startC = true :=
  piece_cut (n := 78) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 36) (n := 42) c122_0 c122_36)
theorem c123_0 : piece 10 198 b nb 10 0 34 (into 10 198 b nb 123 startC) = true := by decide +kernel
theorem c123_34 : piece 10 198 b nb 10 34 47 (into 10 198 b nb 123 startC) = true := by decide +kernel
theorem c123 : piece 10 198 b nb 11 123 1 startC = true :=
  piece_cut (n := 81) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 34) (n := 47) c123_0 c123_34)
theorem c124_0 : piece 10 198 b nb 10 0 38 (into 10 198 b nb 124 startC) = true := by decide +kernel
theorem c124_38 : piece 10 198 b nb 10 38 40 (into 10 198 b nb 124 startC) = true := by decide +kernel
theorem c124 : piece 10 198 b nb 11 124 1 startC = true :=
  piece_cut (n := 78) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 40) c124_0 c124_38)
theorem c125 : piece 10 198 b nb 11 125 1 startC = true := by decide +kernel
theorem c126 : piece 10 198 b nb 11 126 1 startC = true := by decide +kernel
theorem c127 : piece 10 198 b nb 11 127 1 startC = true := by decide +kernel
theorem c128 : piece 10 198 b nb 11 128 1 startC = true := by decide +kernel
theorem c129_0 : piece 10 198 b nb 10 0 34 (into 10 198 b nb 129 startC) = true := by decide +kernel
theorem c129_34 : piece 10 198 b nb 10 34 40 (into 10 198 b nb 129 startC) = true := by decide +kernel
theorem c129 : piece 10 198 b nb 11 129 1 startC = true :=
  piece_cut (n := 74) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 34) (n := 40) c129_0 c129_34)
theorem c130 : piece 10 198 b nb 11 130 1 startC = true := by decide +kernel
theorem c131_0 : piece 10 198 b nb 10 0 38 (into 10 198 b nb 131 startC) = true := by decide +kernel
theorem c131_38 : piece 10 198 b nb 10 38 40 (into 10 198 b nb 131 startC) = true := by decide +kernel
theorem c131 : piece 10 198 b nb 11 131 1 startC = true :=
  piece_cut (n := 78) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 40) c131_0 c131_38)
theorem c132_0 : piece 10 198 b nb 10 0 33 (into 10 198 b nb 132 startC) = true := by decide +kernel
theorem c132_33 : piece 10 198 b nb 10 33 43 (into 10 198 b nb 132 startC) = true := by decide +kernel
theorem c132 : piece 10 198 b nb 11 132 1 startC = true :=
  piece_cut (n := 76) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 33) (n := 43) c132_0 c132_33)
theorem c133_0 : piece 10 198 b nb 10 0 26 (into 10 198 b nb 133 startC) = true := by decide +kernel
theorem c133_26 : piece 10 198 b nb 10 26 50 (into 10 198 b nb 133 startC) = true := by decide +kernel
theorem c133 : piece 10 198 b nb 11 133 1 startC = true :=
  piece_cut (n := 76) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 50) c133_0 c133_26)
theorem c134 : piece 10 198 b nb 11 134 1 startC = true := by decide +kernel
theorem c135_0 : piece 10 198 b nb 10 0 42 (into 10 198 b nb 135 startC) = true := by decide +kernel
theorem c135_42 : piece 10 198 b nb 10 42 29 (into 10 198 b nb 135 startC) = true := by decide +kernel
theorem c135 : piece 10 198 b nb 11 135 1 startC = true :=
  piece_cut (n := 71) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 29) c135_0 c135_42)
theorem c136_0 : piece 10 198 b nb 10 0 41 (into 10 198 b nb 136 startC) = true := by decide +kernel
theorem c136_41 : piece 10 198 b nb 10 41 29 (into 10 198 b nb 136 startC) = true := by decide +kernel
theorem c136 : piece 10 198 b nb 11 136 1 startC = true :=
  piece_cut (n := 70) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 41) (n := 29) c136_0 c136_41)
theorem c137 : piece 10 198 b nb 11 137 1 startC = true := by decide +kernel
theorem c138 : piece 10 198 b nb 11 138 1 startC = true := by decide +kernel
theorem c139_0 : piece 10 198 b nb 10 0 37 (into 10 198 b nb 139 startC) = true := by decide +kernel
theorem c139_37 : piece 10 198 b nb 10 37 36 (into 10 198 b nb 139 startC) = true := by decide +kernel
theorem c139 : piece 10 198 b nb 11 139 1 startC = true :=
  piece_cut (n := 73) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 37) (n := 36) c139_0 c139_37)
theorem c140 : piece 10 198 b nb 11 140 1 startC = true := by decide +kernel
theorem c141 : piece 10 198 b nb 11 141 1 startC = true := by decide +kernel
theorem c142 : piece 10 198 b nb 11 142 1 startC = true := by decide +kernel
theorem c143 : piece 10 198 b nb 11 143 1 startC = true := by decide +kernel
theorem c144 : piece 10 198 b nb 11 144 1 startC = true := by decide +kernel
theorem c145_0 : piece 10 198 b nb 10 0 30 (into 10 198 b nb 145 startC) = true := by decide +kernel
theorem c145_30 : piece 10 198 b nb 10 30 44 (into 10 198 b nb 145 startC) = true := by decide +kernel
theorem c145 : piece 10 198 b nb 11 145 1 startC = true :=
  piece_cut (n := 74) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 30) (n := 44) c145_0 c145_30)
theorem c146 : piece 10 198 b nb 11 146 1 startC = true := by decide +kernel
theorem c147 : piece 10 198 b nb 11 147 1 startC = true := by decide +kernel
theorem c148_0 : piece 10 198 b nb 10 0 28 (into 10 198 b nb 148 startC) = true := by decide +kernel
theorem c148_28 : piece 10 198 b nb 10 28 38 (into 10 198 b nb 148 startC) = true := by decide +kernel
theorem c148 : piece 10 198 b nb 11 148 1 startC = true :=
  piece_cut (n := 66) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 28) (n := 38) c148_0 c148_28)
theorem c149 : piece 10 198 b nb 11 149 1 startC = true := by decide +kernel
theorem c150 : piece 10 198 b nb 11 150 1 startC = true := by decide +kernel
theorem c151 : piece 10 198 b nb 11 151 1 startC = true := by decide +kernel
theorem c152_0 : piece 10 198 b nb 10 0 37 (into 10 198 b nb 152 startC) = true := by decide +kernel
theorem c152_37 : piece 10 198 b nb 10 37 31 (into 10 198 b nb 152 startC) = true := by decide +kernel
theorem c152 : piece 10 198 b nb 11 152 1 startC = true :=
  piece_cut (n := 68) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 37) (n := 31) c152_0 c152_37)
theorem c153 : piece 10 198 b nb 11 153 1 startC = true := by decide +kernel
theorem c154_0 : piece 10 198 b nb 10 0 37 (into 10 198 b nb 154 startC) = true := by decide +kernel
theorem c154_37 : piece 10 198 b nb 10 37 24 (into 10 198 b nb 154 startC) = true := by decide +kernel
theorem c154 : piece 10 198 b nb 11 154 1 startC = true :=
  piece_cut (n := 61) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 37) (n := 24) c154_0 c154_37)
theorem c155 : piece 10 198 b nb 11 155 1 startC = true := by decide +kernel
theorem c156 : piece 10 198 b nb 11 156 1 startC = true := by decide +kernel
theorem c157 : piece 10 198 b nb 11 157 1 startC = true := by decide +kernel
theorem c158_0 : piece 10 198 b nb 10 0 38 (into 10 198 b nb 158 startC) = true := by decide +kernel
theorem c158_38 : piece 10 198 b nb 10 38 25 (into 10 198 b nb 158 startC) = true := by decide +kernel
theorem c158 : piece 10 198 b nb 11 158 1 startC = true :=
  piece_cut (n := 63) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 25) c158_0 c158_38)
theorem c159 : piece 10 198 b nb 11 159 1 startC = true := by decide +kernel
theorem c160_0 : piece 10 198 b nb 10 0 36 (into 10 198 b nb 160 startC) = true := by decide +kernel
theorem c160_36 : piece 10 198 b nb 10 36 28 (into 10 198 b nb 160 startC) = true := by decide +kernel
theorem c160 : piece 10 198 b nb 11 160 1 startC = true :=
  piece_cut (n := 64) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 36) (n := 28) c160_0 c160_36)
theorem c161_0 : piece 10 198 b nb 10 0 31 (into 10 198 b nb 161 startC) = true := by decide +kernel
theorem c161_31 : piece 10 198 b nb 10 31 33 (into 10 198 b nb 161 startC) = true := by decide +kernel
theorem c161 : piece 10 198 b nb 11 161 1 startC = true :=
  piece_cut (n := 64) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 31) (n := 33) c161_0 c161_31)

theorem partC07 : piece 10 198 b nb 11 106 56 startC = true :=
  piece_add (a := 106) (m := 1) (n := 55) c106 (piece_add (a := 107) (m := 1) (n := 54) c107 (piece_add (a := 108) (m := 1) (n := 53) c108 (piece_add (a := 109) (m := 1) (n := 52) c109 (piece_add (a := 110) (m := 1) (n := 51) c110 (piece_add (a := 111) (m := 1) (n := 50) c111 (piece_add (a := 112) (m := 1) (n := 49) c112 (piece_add (a := 113) (m := 1) (n := 48) c113 (piece_add (a := 114) (m := 1) (n := 47) c114 (piece_add (a := 115) (m := 1) (n := 46) c115 (piece_add (a := 116) (m := 1) (n := 45) c116 (piece_add (a := 117) (m := 1) (n := 44) c117 (piece_add (a := 118) (m := 1) (n := 43) c118 (piece_add (a := 119) (m := 1) (n := 42) c119 (piece_add (a := 120) (m := 1) (n := 41) c120 (piece_add (a := 121) (m := 1) (n := 40) c121 (piece_add (a := 122) (m := 1) (n := 39) c122 (piece_add (a := 123) (m := 1) (n := 38) c123 (piece_add (a := 124) (m := 1) (n := 37) c124 (piece_add (a := 125) (m := 1) (n := 36) c125 (piece_add (a := 126) (m := 1) (n := 35) c126 (piece_add (a := 127) (m := 1) (n := 34) c127 (piece_add (a := 128) (m := 1) (n := 33) c128 (piece_add (a := 129) (m := 1) (n := 32) c129 (piece_add (a := 130) (m := 1) (n := 31) c130 (piece_add (a := 131) (m := 1) (n := 30) c131 (piece_add (a := 132) (m := 1) (n := 29) c132 (piece_add (a := 133) (m := 1) (n := 28) c133 (piece_add (a := 134) (m := 1) (n := 27) c134 (piece_add (a := 135) (m := 1) (n := 26) c135 (piece_add (a := 136) (m := 1) (n := 25) c136 (piece_add (a := 137) (m := 1) (n := 24) c137 (piece_add (a := 138) (m := 1) (n := 23) c138 (piece_add (a := 139) (m := 1) (n := 22) c139 (piece_add (a := 140) (m := 1) (n := 21) c140 (piece_add (a := 141) (m := 1) (n := 20) c141 (piece_add (a := 142) (m := 1) (n := 19) c142 (piece_add (a := 143) (m := 1) (n := 18) c143 (piece_add (a := 144) (m := 1) (n := 17) c144 (piece_add (a := 145) (m := 1) (n := 16) c145 (piece_add (a := 146) (m := 1) (n := 15) c146 (piece_add (a := 147) (m := 1) (n := 14) c147 (piece_add (a := 148) (m := 1) (n := 13) c148 (piece_add (a := 149) (m := 1) (n := 12) c149 (piece_add (a := 150) (m := 1) (n := 11) c150 (piece_add (a := 151) (m := 1) (n := 10) c151 (piece_add (a := 152) (m := 1) (n := 9) c152 (piece_add (a := 153) (m := 1) (n := 8) c153 (piece_add (a := 154) (m := 1) (n := 7) c154 (piece_add (a := 155) (m := 1) (n := 6) c155 (piece_add (a := 156) (m := 1) (n := 5) c156 (piece_add (a := 157) (m := 1) (n := 4) c157 (piece_add (a := 158) (m := 1) (n := 3) c158 (piece_add (a := 159) (m := 1) (n := 2) c159 (piece_add (a := 160) (m := 1) (n := 1) c160 c161))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Copies.Q397
