/- q = 293: no induced disjoint union of cliques with 15 points, part 1 of 1. -/
import RamseyCopies.S293

namespace Copies.Q293
open Copies.Circle

theorem c0 : piece 9 146 b nb 11 0 1 startC = true := by decide +kernel
theorem c1 : piece 9 146 b nb 11 1 1 startC = true := by decide +kernel
theorem c2 : piece 9 146 b nb 11 2 1 startC = true := by decide +kernel
theorem c3_0 : piece 9 146 b nb 10 0 64 (into 9 146 b nb 3 startC) = true := by decide +kernel
theorem c3_64 : piece 9 146 b nb 10 64 27 (into 9 146 b nb 3 startC) = true := by decide +kernel
theorem c3 : piece 9 146 b nb 11 3 1 startC = true :=
  piece_cut (n := 91) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 64) (n := 27) c3_0 c3_64)
theorem c4 : piece 9 146 b nb 11 4 1 startC = true := by decide +kernel
theorem c5 : piece 9 146 b nb 11 5 1 startC = true := by decide +kernel
theorem c6 : piece 9 146 b nb 11 6 1 startC = true := by decide +kernel
theorem c7 : piece 9 146 b nb 11 7 1 startC = true := by decide +kernel
theorem c8 : piece 9 146 b nb 11 8 1 startC = true := by decide +kernel
theorem c9 : piece 9 146 b nb 11 9 1 startC = true := by decide +kernel
theorem c10 : piece 9 146 b nb 11 10 1 startC = true := by decide +kernel
theorem c11 : piece 9 146 b nb 11 11 1 startC = true := by decide +kernel
theorem c12 : piece 9 146 b nb 11 12 1 startC = true := by decide +kernel
theorem c13 : piece 9 146 b nb 11 13 1 startC = true := by decide +kernel
theorem c14 : piece 9 146 b nb 11 14 1 startC = true := by decide +kernel
theorem c15 : piece 9 146 b nb 11 15 1 startC = true := by decide +kernel
theorem c16 : piece 9 146 b nb 11 16 1 startC = true := by decide +kernel
theorem c17 : piece 9 146 b nb 11 17 1 startC = true := by decide +kernel
theorem c18 : piece 9 146 b nb 11 18 1 startC = true := by decide +kernel
theorem c19 : piece 9 146 b nb 11 19 1 startC = true := by decide +kernel
theorem c20 : piece 9 146 b nb 11 20 1 startC = true := by decide +kernel
theorem c21 : piece 9 146 b nb 11 21 1 startC = true := by decide +kernel
theorem c22 : piece 9 146 b nb 11 22 1 startC = true := by decide +kernel
theorem c23 : piece 9 146 b nb 11 23 1 startC = true := by decide +kernel
theorem c24 : piece 9 146 b nb 11 24 1 startC = true := by decide +kernel
theorem c25 : piece 9 146 b nb 11 25 1 startC = true := by decide +kernel
theorem c26 : piece 9 146 b nb 11 26 1 startC = true := by decide +kernel
theorem c27 : piece 9 146 b nb 11 27 1 startC = true := by decide +kernel
theorem c28 : piece 9 146 b nb 11 28 1 startC = true := by decide +kernel
theorem c29 : piece 9 146 b nb 11 29 1 startC = true := by decide +kernel
theorem c30 : piece 9 146 b nb 11 30 1 startC = true := by decide +kernel
theorem c31 : piece 9 146 b nb 11 31 1 startC = true := by decide +kernel
theorem c32 : piece 9 146 b nb 11 32 1 startC = true := by decide +kernel
theorem c33 : piece 9 146 b nb 11 33 1 startC = true := by decide +kernel
theorem c34 : piece 9 146 b nb 11 34 1 startC = true := by decide +kernel
theorem c35 : piece 9 146 b nb 11 35 1 startC = true := by decide +kernel
theorem c36 : piece 9 146 b nb 11 36 1 startC = true := by decide +kernel
theorem c37 : piece 9 146 b nb 11 37 1 startC = true := by decide +kernel
theorem c38 : piece 9 146 b nb 11 38 2 startC = true := by decide +kernel
theorem c40 : piece 9 146 b nb 11 40 1 startC = true := by decide +kernel
theorem c41 : piece 9 146 b nb 11 41 1 startC = true := by decide +kernel
theorem c42 : piece 9 146 b nb 11 42 2 startC = true := by decide +kernel
theorem c44 : piece 9 146 b nb 11 44 2 startC = true := by decide +kernel
theorem c46 : piece 9 146 b nb 11 46 2 startC = true := by decide +kernel
theorem c48 : piece 9 146 b nb 11 48 2 startC = true := by decide +kernel
theorem c50 : piece 9 146 b nb 11 50 2 startC = true := by decide +kernel
theorem c52 : piece 9 146 b nb 11 52 2 startC = true := by decide +kernel
theorem c54 : piece 9 146 b nb 11 54 2 startC = true := by decide +kernel
theorem c56 : piece 9 146 b nb 11 56 2 startC = true := by decide +kernel
theorem c58 : piece 9 146 b nb 11 58 2 startC = true := by decide +kernel
theorem c60 : piece 9 146 b nb 11 60 2 startC = true := by decide +kernel
theorem c62 : piece 9 146 b nb 11 62 3 startC = true := by decide +kernel
theorem c65 : piece 9 146 b nb 11 65 3 startC = true := by decide +kernel
theorem c68 : piece 9 146 b nb 11 68 2 startC = true := by decide +kernel
theorem c70 : piece 9 146 b nb 11 70 3 startC = true := by decide +kernel
theorem c73 : piece 9 146 b nb 11 73 3 startC = true := by decide +kernel
theorem c76 : piece 9 146 b nb 11 76 3 startC = true := by decide +kernel
theorem c79 : piece 9 146 b nb 11 79 3 startC = true := by decide +kernel
theorem c82 : piece 9 146 b nb 11 82 4 startC = true := by decide +kernel
theorem c86 : piece 9 146 b nb 11 86 4 startC = true := by decide +kernel
theorem c90 : piece 9 146 b nb 11 90 4 startC = true := by decide +kernel
theorem c94 : piece 9 146 b nb 11 94 5 startC = true := by decide +kernel
theorem c99 : piece 9 146 b nb 11 99 5 startC = true := by decide +kernel
theorem c104 : piece 9 146 b nb 11 104 6 startC = true := by decide +kernel
theorem c110 : piece 9 146 b nb 11 110 7 startC = true := by decide +kernel
theorem c117 : piece 9 146 b nb 11 117 8 startC = true := by decide +kernel
theorem c125 : piece 9 146 b nb 11 125 11 startC = true := by decide +kernel
theorem c136 : piece 9 146 b nb 11 136 9 startC = true := by decide +kernel
theorem c145 : piece 9 146 b nb 11 145 6 startC = true := by decide +kernel
theorem c151 : piece 9 146 b nb 11 151 9 startC = true := by decide +kernel
theorem c160 : piece 9 146 b nb 11 160 46 startC = true := by decide +kernel

theorem partC : piece 9 146 b nb 11 0 206 startC = true :=
  piece_add (a := 0) (m := 1) (n := 205) c0 (piece_add (a := 1) (m := 1) (n := 204) c1 (piece_add (a := 2) (m := 1) (n := 203) c2 (piece_add (a := 3) (m := 1) (n := 202) c3 (piece_add (a := 4) (m := 1) (n := 201) c4 (piece_add (a := 5) (m := 1) (n := 200) c5 (piece_add (a := 6) (m := 1) (n := 199) c6 (piece_add (a := 7) (m := 1) (n := 198) c7 (piece_add (a := 8) (m := 1) (n := 197) c8 (piece_add (a := 9) (m := 1) (n := 196) c9 (piece_add (a := 10) (m := 1) (n := 195) c10 (piece_add (a := 11) (m := 1) (n := 194) c11 (piece_add (a := 12) (m := 1) (n := 193) c12 (piece_add (a := 13) (m := 1) (n := 192) c13 (piece_add (a := 14) (m := 1) (n := 191) c14 (piece_add (a := 15) (m := 1) (n := 190) c15 (piece_add (a := 16) (m := 1) (n := 189) c16 (piece_add (a := 17) (m := 1) (n := 188) c17 (piece_add (a := 18) (m := 1) (n := 187) c18 (piece_add (a := 19) (m := 1) (n := 186) c19 (piece_add (a := 20) (m := 1) (n := 185) c20 (piece_add (a := 21) (m := 1) (n := 184) c21 (piece_add (a := 22) (m := 1) (n := 183) c22 (piece_add (a := 23) (m := 1) (n := 182) c23 (piece_add (a := 24) (m := 1) (n := 181) c24 (piece_add (a := 25) (m := 1) (n := 180) c25 (piece_add (a := 26) (m := 1) (n := 179) c26 (piece_add (a := 27) (m := 1) (n := 178) c27 (piece_add (a := 28) (m := 1) (n := 177) c28 (piece_add (a := 29) (m := 1) (n := 176) c29 (piece_add (a := 30) (m := 1) (n := 175) c30 (piece_add (a := 31) (m := 1) (n := 174) c31 (piece_add (a := 32) (m := 1) (n := 173) c32 (piece_add (a := 33) (m := 1) (n := 172) c33 (piece_add (a := 34) (m := 1) (n := 171) c34 (piece_add (a := 35) (m := 1) (n := 170) c35 (piece_add (a := 36) (m := 1) (n := 169) c36 (piece_add (a := 37) (m := 1) (n := 168) c37 (piece_add (a := 38) (m := 2) (n := 166) c38 (piece_add (a := 40) (m := 1) (n := 165) c40 (piece_add (a := 41) (m := 1) (n := 164) c41 (piece_add (a := 42) (m := 2) (n := 162) c42 (piece_add (a := 44) (m := 2) (n := 160) c44 (piece_add (a := 46) (m := 2) (n := 158) c46 (piece_add (a := 48) (m := 2) (n := 156) c48 (piece_add (a := 50) (m := 2) (n := 154) c50 (piece_add (a := 52) (m := 2) (n := 152) c52 (piece_add (a := 54) (m := 2) (n := 150) c54 (piece_add (a := 56) (m := 2) (n := 148) c56 (piece_add (a := 58) (m := 2) (n := 146) c58 (piece_add (a := 60) (m := 2) (n := 144) c60 (piece_add (a := 62) (m := 3) (n := 141) c62 (piece_add (a := 65) (m := 3) (n := 138) c65 (piece_add (a := 68) (m := 2) (n := 136) c68 (piece_add (a := 70) (m := 3) (n := 133) c70 (piece_add (a := 73) (m := 3) (n := 130) c73 (piece_add (a := 76) (m := 3) (n := 127) c76 (piece_add (a := 79) (m := 3) (n := 124) c79 (piece_add (a := 82) (m := 4) (n := 120) c82 (piece_add (a := 86) (m := 4) (n := 116) c86 (piece_add (a := 90) (m := 4) (n := 112) c90 (piece_add (a := 94) (m := 5) (n := 107) c94 (piece_add (a := 99) (m := 5) (n := 102) c99 (piece_add (a := 104) (m := 6) (n := 96) c104 (piece_add (a := 110) (m := 7) (n := 89) c110 (piece_add (a := 117) (m := 8) (n := 81) c117 (piece_add (a := 125) (m := 11) (n := 70) c125 (piece_add (a := 136) (m := 9) (n := 61) c136 (piece_add (a := 145) (m := 6) (n := 55) c145 (piece_add (a := 151) (m := 9) (n := 46) c151 c160)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Copies.Q293
