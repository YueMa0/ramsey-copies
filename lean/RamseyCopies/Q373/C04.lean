/- q = 373: no induced disjoint union of cliques with 16 points, part 4 of 4. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem c143 : piece 10 186 b nb 12 143 2 startC = true := by decide +kernel
theorem c145 : piece 10 186 b nb 12 145 1 startC = true := by decide +kernel
theorem c146 : piece 10 186 b nb 12 146 1 startC = true := by decide +kernel
theorem c147 : piece 10 186 b nb 12 147 2 startC = true := by decide +kernel
theorem c149 : piece 10 186 b nb 12 149 1 startC = true := by decide +kernel
theorem c150 : piece 10 186 b nb 12 150 1 startC = true := by decide +kernel
theorem c151 : piece 10 186 b nb 12 151 2 startC = true := by decide +kernel
theorem c153 : piece 10 186 b nb 12 153 2 startC = true := by decide +kernel
theorem c155 : piece 10 186 b nb 12 155 2 startC = true := by decide +kernel
theorem c157 : piece 10 186 b nb 12 157 2 startC = true := by decide +kernel
theorem c159 : piece 10 186 b nb 12 159 2 startC = true := by decide +kernel
theorem c161 : piece 10 186 b nb 12 161 3 startC = true := by decide +kernel
theorem c164 : piece 10 186 b nb 12 164 4 startC = true := by decide +kernel
theorem c168 : piece 10 186 b nb 12 168 4 startC = true := by decide +kernel
theorem c172 : piece 10 186 b nb 12 172 3 startC = true := by decide +kernel
theorem c175 : piece 10 186 b nb 12 175 3 startC = true := by decide +kernel
theorem c178 : piece 10 186 b nb 12 178 4 startC = true := by decide +kernel
theorem c182 : piece 10 186 b nb 12 182 2 startC = true := by decide +kernel
theorem c184_0 : piece 10 186 b nb 11 0 45 (into 10 186 b nb 184 startC) = true := by decide +kernel
theorem c184_45 : piece 10 186 b nb 11 45 36 (into 10 186 b nb 184 startC) = true := by decide +kernel
theorem c184 : piece 10 186 b nb 12 184 1 startC = true :=
  piece_cut (n := 81) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 45) (n := 36) c184_0 c184_45)
theorem c185 : piece 10 186 b nb 12 185 1 startC = true := by decide +kernel
theorem c186 : piece 10 186 b nb 12 186 1 startC = true := by decide +kernel
theorem c187 : piece 10 186 b nb 12 187 1 startC = true := by decide +kernel
theorem c188 : piece 10 186 b nb 12 188 1 startC = true := by decide +kernel
theorem c189 : piece 10 186 b nb 12 189 1 startC = true := by decide +kernel
theorem c190 : piece 10 186 b nb 12 190 1 startC = true := by decide +kernel
theorem c191 : piece 10 186 b nb 12 191 1 startC = true := by decide +kernel
theorem c192 : piece 10 186 b nb 12 192 1 startC = true := by decide +kernel
theorem c193 : piece 10 186 b nb 12 193 1 startC = true := by decide +kernel
theorem c194 : piece 10 186 b nb 12 194 1 startC = true := by decide +kernel
theorem c195 : piece 10 186 b nb 12 195 3 startC = true := by decide +kernel
theorem c198 : piece 10 186 b nb 12 198 2 startC = true := by decide +kernel
theorem c200 : piece 10 186 b nb 12 200 3 startC = true := by decide +kernel
theorem c203 : piece 10 186 b nb 12 203 3 startC = true := by decide +kernel
theorem c206 : piece 10 186 b nb 12 206 5 startC = true := by decide +kernel
theorem c211 : piece 10 186 b nb 12 211 10 startC = true := by decide +kernel
theorem c221 : piece 10 186 b nb 12 221 44 startC = true := by decide +kernel

theorem partC04 : piece 10 186 b nb 12 143 122 startC = true :=
  piece_add (a := 143) (m := 2) (n := 120) c143 (piece_add (a := 145) (m := 1) (n := 119) c145 (piece_add (a := 146) (m := 1) (n := 118) c146 (piece_add (a := 147) (m := 2) (n := 116) c147 (piece_add (a := 149) (m := 1) (n := 115) c149 (piece_add (a := 150) (m := 1) (n := 114) c150 (piece_add (a := 151) (m := 2) (n := 112) c151 (piece_add (a := 153) (m := 2) (n := 110) c153 (piece_add (a := 155) (m := 2) (n := 108) c155 (piece_add (a := 157) (m := 2) (n := 106) c157 (piece_add (a := 159) (m := 2) (n := 104) c159 (piece_add (a := 161) (m := 3) (n := 101) c161 (piece_add (a := 164) (m := 4) (n := 97) c164 (piece_add (a := 168) (m := 4) (n := 93) c168 (piece_add (a := 172) (m := 3) (n := 90) c172 (piece_add (a := 175) (m := 3) (n := 87) c175 (piece_add (a := 178) (m := 4) (n := 83) c178 (piece_add (a := 182) (m := 2) (n := 81) c182 (piece_add (a := 184) (m := 1) (n := 80) c184 (piece_add (a := 185) (m := 1) (n := 79) c185 (piece_add (a := 186) (m := 1) (n := 78) c186 (piece_add (a := 187) (m := 1) (n := 77) c187 (piece_add (a := 188) (m := 1) (n := 76) c188 (piece_add (a := 189) (m := 1) (n := 75) c189 (piece_add (a := 190) (m := 1) (n := 74) c190 (piece_add (a := 191) (m := 1) (n := 73) c191 (piece_add (a := 192) (m := 1) (n := 72) c192 (piece_add (a := 193) (m := 1) (n := 71) c193 (piece_add (a := 194) (m := 1) (n := 70) c194 (piece_add (a := 195) (m := 3) (n := 67) c195 (piece_add (a := 198) (m := 2) (n := 65) c198 (piece_add (a := 200) (m := 3) (n := 62) c200 (piece_add (a := 203) (m := 3) (n := 59) c203 (piece_add (a := 206) (m := 5) (n := 54) c206 (piece_add (a := 211) (m := 10) (n := 44) c211 c221))))))))))))))))))))))))))))))))))

end Copies.Q373
