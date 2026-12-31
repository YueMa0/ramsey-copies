/- q = 373: no induced disjoint union of cliques with 16 points, part 2 of 4. -/
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Circle

theorem c26_0 : piece 10 186 b nb 11 0 31 (into 10 186 b nb 26 startC) = true := by decide +kernel
theorem c26_31 : piece 10 186 b nb 11 31 82 (into 10 186 b nb 26 startC) = true := by decide +kernel
theorem c26 : piece 10 186 b nb 12 26 1 startC = true :=
  piece_cut (n := 113) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 31) (n := 82) c26_0 c26_31)
theorem c27_0 : piece 10 186 b nb 11 0 26 (into 10 186 b nb 27 startC) = true := by decide +kernel
theorem c27_26 : piece 10 186 b nb 11 26 51 (into 10 186 b nb 27 startC) = true := by decide +kernel
theorem c27_77 : piece 10 186 b nb 11 77 31 (into 10 186 b nb 27 startC) = true := by decide +kernel
theorem c27 : piece 10 186 b nb 12 27 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 26) (n := 82) c27_0 (piece_add (a := 26) (m := 51) (n := 31) c27_26 c27_77))
theorem c28_0 : piece 10 186 b nb 11 0 32 (into 10 186 b nb 28 startC) = true := by decide +kernel
theorem c28_32 : piece 10 186 b nb 11 32 80 (into 10 186 b nb 28 startC) = true := by decide +kernel
theorem c28 : piece 10 186 b nb 12 28 1 startC = true :=
  piece_cut (n := 112) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 32) (n := 80) c28_0 c28_32)
theorem c29_0 : piece 10 186 b nb 11 0 35 (into 10 186 b nb 29 startC) = true := by decide +kernel
theorem c29_35 : piece 10 186 b nb 11 35 73 (into 10 186 b nb 29 startC) = true := by decide +kernel
theorem c29 : piece 10 186 b nb 12 29 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 35) (n := 73) c29_0 c29_35)
theorem c30_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 30 startC) = true := by decide +kernel
theorem c30_38 : piece 10 186 b nb 11 38 69 (into 10 186 b nb 30 startC) = true := by decide +kernel
theorem c30 : piece 10 186 b nb 12 30 1 startC = true :=
  piece_cut (n := 107) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 69) c30_0 c30_38)
theorem c31_0 : piece 10 186 b nb 11 0 31 (into 10 186 b nb 31 startC) = true := by decide +kernel
theorem c31_31 : piece 10 186 b nb 11 31 77 (into 10 186 b nb 31 startC) = true := by decide +kernel
theorem c31 : piece 10 186 b nb 12 31 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 31) (n := 77) c31_0 c31_31)
theorem c32_0 : piece 10 186 b nb 11 0 31 (into 10 186 b nb 32 startC) = true := by decide +kernel
theorem c32_31 : piece 10 186 b nb 11 31 78 (into 10 186 b nb 32 startC) = true := by decide +kernel
theorem c32 : piece 10 186 b nb 12 32 1 startC = true :=
  piece_cut (n := 109) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 31) (n := 78) c32_0 c32_31)
theorem c33_0 : piece 10 186 b nb 11 0 42 (into 10 186 b nb 33 startC) = true := by decide +kernel
theorem c33_42 : piece 10 186 b nb 11 42 66 (into 10 186 b nb 33 startC) = true := by decide +kernel
theorem c33 : piece 10 186 b nb 12 33 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 66) c33_0 c33_42)
theorem c34_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 34 startC) = true := by decide +kernel
theorem c34_38 : piece 10 186 b nb 11 38 70 (into 10 186 b nb 34 startC) = true := by decide +kernel
theorem c34 : piece 10 186 b nb 12 34 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 70) c34_0 c34_38)
theorem c35_0 : piece 10 186 b nb 11 0 24 (into 10 186 b nb 35 startC) = true := by decide +kernel
theorem c35_24 : piece 10 186 b nb 11 24 49 (into 10 186 b nb 35 startC) = true := by decide +kernel
theorem c35_73 : piece 10 186 b nb 11 73 37 (into 10 186 b nb 35 startC) = true := by decide +kernel
theorem c35 : piece 10 186 b nb 12 35 1 startC = true :=
  piece_cut (n := 110) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 24) (n := 86) c35_0 (piece_add (a := 24) (m := 49) (n := 37) c35_24 c35_73))
theorem c36_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 36 startC) = true := by decide +kernel
theorem c36_38 : piece 10 186 b nb 11 38 70 (into 10 186 b nb 36 startC) = true := by decide +kernel
theorem c36 : piece 10 186 b nb 12 36 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 70) c36_0 c36_38)
theorem c37_0 : piece 10 186 b nb 11 0 41 (into 10 186 b nb 37 startC) = true := by decide +kernel
theorem c37_41 : piece 10 186 b nb 11 41 69 (into 10 186 b nb 37 startC) = true := by decide +kernel
theorem c37 : piece 10 186 b nb 12 37 1 startC = true :=
  piece_cut (n := 110) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 41) (n := 69) c37_0 c37_41)
theorem c38_0 : piece 10 186 b nb 11 0 40 (into 10 186 b nb 38 startC) = true := by decide +kernel
theorem c38_40 : piece 10 186 b nb 11 40 66 (into 10 186 b nb 38 startC) = true := by decide +kernel
theorem c38 : piece 10 186 b nb 12 38 1 startC = true :=
  piece_cut (n := 106) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 40) (n := 66) c38_0 c38_40)
theorem c39_0 : piece 10 186 b nb 11 0 47 (into 10 186 b nb 39 startC) = true := by decide +kernel
theorem c39_47 : piece 10 186 b nb 11 47 59 (into 10 186 b nb 39 startC) = true := by decide +kernel
theorem c39 : piece 10 186 b nb 12 39 1 startC = true :=
  piece_cut (n := 106) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 59) c39_0 c39_47)
theorem c40_0 : piece 10 186 b nb 11 0 28 (into 10 186 b nb 40 startC) = true := by decide +kernel
theorem c40_28 : piece 10 186 b nb 11 28 64 (into 10 186 b nb 40 startC) = true := by decide +kernel
theorem c40_92 : piece 10 186 b nb 11 92 16 (into 10 186 b nb 40 startC) = true := by decide +kernel
theorem c40 : piece 10 186 b nb 12 40 1 startC = true :=
  piece_cut (n := 108) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 28) (n := 80) c40_0 (piece_add (a := 28) (m := 64) (n := 16) c40_28 c40_92))
theorem c41_0 : piece 10 186 b nb 11 0 35 (into 10 186 b nb 41 startC) = true := by decide +kernel
theorem c41_35 : piece 10 186 b nb 11 35 69 (into 10 186 b nb 41 startC) = true := by decide +kernel
theorem c41 : piece 10 186 b nb 12 41 1 startC = true :=
  piece_cut (n := 104) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 35) (n := 69) c41_0 c41_35)
theorem c42_0 : piece 10 186 b nb 11 0 43 (into 10 186 b nb 42 startC) = true := by decide +kernel
theorem c42_43 : piece 10 186 b nb 11 43 60 (into 10 186 b nb 42 startC) = true := by decide +kernel
theorem c42 : piece 10 186 b nb 12 42 1 startC = true :=
  piece_cut (n := 103) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 43) (n := 60) c42_0 c42_43)
theorem c43_0 : piece 10 186 b nb 11 0 28 (into 10 186 b nb 43 startC) = true := by decide +kernel
theorem c43_28 : piece 10 186 b nb 11 28 73 (into 10 186 b nb 43 startC) = true := by decide +kernel
theorem c43 : piece 10 186 b nb 12 43 1 startC = true :=
  piece_cut (n := 101) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 28) (n := 73) c43_0 c43_28)
theorem c44_0 : piece 10 186 b nb 11 0 39 (into 10 186 b nb 44 startC) = true := by decide +kernel
theorem c44_39 : piece 10 186 b nb 11 39 61 (into 10 186 b nb 44 startC) = true := by decide +kernel
theorem c44 : piece 10 186 b nb 12 44 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 39) (n := 61) c44_0 c44_39)
theorem c45_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 45 startC) = true := by decide +kernel
theorem c45_38 : piece 10 186 b nb 11 38 64 (into 10 186 b nb 45 startC) = true := by decide +kernel
theorem c45 : piece 10 186 b nb 12 45 1 startC = true :=
  piece_cut (n := 102) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 64) c45_0 c45_38)
theorem c46_0 : piece 10 186 b nb 11 0 36 (into 10 186 b nb 46 startC) = true := by decide +kernel
theorem c46_36 : piece 10 186 b nb 11 36 66 (into 10 186 b nb 46 startC) = true := by decide +kernel
theorem c46 : piece 10 186 b nb 12 46 1 startC = true :=
  piece_cut (n := 102) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 36) (n := 66) c46_0 c46_36)
theorem c47_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 47 startC) = true := by decide +kernel
theorem c47_38 : piece 10 186 b nb 11 38 68 (into 10 186 b nb 47 startC) = true := by decide +kernel
theorem c47 : piece 10 186 b nb 12 47 1 startC = true :=
  piece_cut (n := 106) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 68) c47_0 c47_38)
theorem c48_0 : piece 10 186 b nb 11 0 36 (into 10 186 b nb 48 startC) = true := by decide +kernel
theorem c48_36 : piece 10 186 b nb 11 36 65 (into 10 186 b nb 48 startC) = true := by decide +kernel
theorem c48 : piece 10 186 b nb 12 48 1 startC = true :=
  piece_cut (n := 101) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 36) (n := 65) c48_0 c48_36)
theorem c49_0 : piece 10 186 b nb 11 0 42 (into 10 186 b nb 49 startC) = true := by decide +kernel
theorem c49_42 : piece 10 186 b nb 11 42 61 (into 10 186 b nb 49 startC) = true := by decide +kernel
theorem c49 : piece 10 186 b nb 12 49 1 startC = true :=
  piece_cut (n := 103) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 61) c49_0 c49_42)
theorem c50_0 : piece 10 186 b nb 11 0 46 (into 10 186 b nb 50 startC) = true := by decide +kernel
theorem c50_46 : piece 10 186 b nb 11 46 54 (into 10 186 b nb 50 startC) = true := by decide +kernel
theorem c50 : piece 10 186 b nb 12 50 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 46) (n := 54) c50_0 c50_46)
theorem c51_0 : piece 10 186 b nb 11 0 42 (into 10 186 b nb 51 startC) = true := by decide +kernel
theorem c51_42 : piece 10 186 b nb 11 42 52 (into 10 186 b nb 51 startC) = true := by decide +kernel
theorem c51 : piece 10 186 b nb 12 51 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 52) c51_0 c51_42)
theorem c52_0 : piece 10 186 b nb 11 0 40 (into 10 186 b nb 52 startC) = true := by decide +kernel
theorem c52_40 : piece 10 186 b nb 11 40 60 (into 10 186 b nb 52 startC) = true := by decide +kernel
theorem c52 : piece 10 186 b nb 12 52 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 40) (n := 60) c52_0 c52_40)
theorem c53_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 53 startC) = true := by decide +kernel
theorem c53_48 : piece 10 186 b nb 11 48 52 (into 10 186 b nb 53 startC) = true := by decide +kernel
theorem c53 : piece 10 186 b nb 12 53 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 52) c53_0 c53_48)
theorem c54 : piece 10 186 b nb 12 54 1 startC = true := by decide +kernel
theorem c55_0 : piece 10 186 b nb 11 0 51 (into 10 186 b nb 55 startC) = true := by decide +kernel
theorem c55_51 : piece 10 186 b nb 11 51 47 (into 10 186 b nb 55 startC) = true := by decide +kernel
theorem c55 : piece 10 186 b nb 12 55 1 startC = true :=
  piece_cut (n := 98) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 51) (n := 47) c55_0 c55_51)
theorem c56_0 : piece 10 186 b nb 11 0 42 (into 10 186 b nb 56 startC) = true := by decide +kernel
theorem c56_42 : piece 10 186 b nb 11 42 50 (into 10 186 b nb 56 startC) = true := by decide +kernel
theorem c56 : piece 10 186 b nb 12 56 1 startC = true :=
  piece_cut (n := 92) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 42) (n := 50) c56_0 c56_42)
theorem c57_0 : piece 10 186 b nb 11 0 48 (into 10 186 b nb 57 startC) = true := by decide +kernel
theorem c57_48 : piece 10 186 b nb 11 48 50 (into 10 186 b nb 57 startC) = true := by decide +kernel
theorem c57 : piece 10 186 b nb 12 57 1 startC = true :=
  piece_cut (n := 98) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 48) (n := 50) c57_0 c57_48)
theorem c58_0 : piece 10 186 b nb 11 0 65 (into 10 186 b nb 58 startC) = true := by decide +kernel
theorem c58_65 : piece 10 186 b nb 11 65 35 (into 10 186 b nb 58 startC) = true := by decide +kernel
theorem c58 : piece 10 186 b nb 12 58 1 startC = true :=
  piece_cut (n := 100) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 65) (n := 35) c58_0 c58_65)
theorem c59_0 : piece 10 186 b nb 11 0 47 (into 10 186 b nb 59 startC) = true := by decide +kernel
theorem c59_47 : piece 10 186 b nb 11 47 50 (into 10 186 b nb 59 startC) = true := by decide +kernel
theorem c59 : piece 10 186 b nb 12 59 1 startC = true :=
  piece_cut (n := 97) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 47) (n := 50) c59_0 c59_47)
theorem c60_0 : piece 10 186 b nb 11 0 43 (into 10 186 b nb 60 startC) = true := by decide +kernel
theorem c60_43 : piece 10 186 b nb 11 43 53 (into 10 186 b nb 60 startC) = true := by decide +kernel
theorem c60 : piece 10 186 b nb 12 60 1 startC = true :=
  piece_cut (n := 96) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 43) (n := 53) c60_0 c60_43)
theorem c61_0 : piece 10 186 b nb 11 0 46 (into 10 186 b nb 61 startC) = true := by decide +kernel
theorem c61_46 : piece 10 186 b nb 11 46 53 (into 10 186 b nb 61 startC) = true := by decide +kernel
theorem c61 : piece 10 186 b nb 12 61 1 startC = true :=
  piece_cut (n := 99) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 46) (n := 53) c61_0 c61_46)
theorem c62_0 : piece 10 186 b nb 11 0 39 (into 10 186 b nb 62 startC) = true := by decide +kernel
theorem c62_39 : piece 10 186 b nb 11 39 57 (into 10 186 b nb 62 startC) = true := by decide +kernel
theorem c62 : piece 10 186 b nb 12 62 1 startC = true :=
  piece_cut (n := 96) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 39) (n := 57) c62_0 c62_39)
theorem c63_0 : piece 10 186 b nb 11 0 64 (into 10 186 b nb 63 startC) = true := by decide +kernel
theorem c63_64 : piece 10 186 b nb 11 64 30 (into 10 186 b nb 63 startC) = true := by decide +kernel
theorem c63 : piece 10 186 b nb 12 63 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 64) (n := 30) c63_0 c63_64)
theorem c64_0 : piece 10 186 b nb 11 0 38 (into 10 186 b nb 64 startC) = true := by decide +kernel
theorem c64_38 : piece 10 186 b nb 11 38 56 (into 10 186 b nb 64 startC) = true := by decide +kernel
theorem c64 : piece 10 186 b nb 12 64 1 startC = true :=
  piece_cut (n := 94) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 38) (n := 56) c64_0 c64_38)
theorem c65_0 : piece 10 186 b nb 11 0 55 (into 10 186 b nb 65 startC) = true := by decide +kernel
theorem c65_55 : piece 10 186 b nb 11 55 38 (into 10 186 b nb 65 startC) = true := by decide +kernel
theorem c65 : piece 10 186 b nb 12 65 1 startC = true :=
  piece_cut (n := 93) (by decide +kernel) (by decide +kernel) (piece_add (a := 0) (m := 55) (n := 38) c65_0 c65_55)

theorem partC02 : piece 10 186 b nb 12 26 40 startC = true :=
  piece_add (a := 26) (m := 1) (n := 39) c26 (piece_add (a := 27) (m := 1) (n := 38) c27 (piece_add (a := 28) (m := 1) (n := 37) c28 (piece_add (a := 29) (m := 1) (n := 36) c29 (piece_add (a := 30) (m := 1) (n := 35) c30 (piece_add (a := 31) (m := 1) (n := 34) c31 (piece_add (a := 32) (m := 1) (n := 33) c32 (piece_add (a := 33) (m := 1) (n := 32) c33 (piece_add (a := 34) (m := 1) (n := 31) c34 (piece_add (a := 35) (m := 1) (n := 30) c35 (piece_add (a := 36) (m := 1) (n := 29) c36 (piece_add (a := 37) (m := 1) (n := 28) c37 (piece_add (a := 38) (m := 1) (n := 27) c38 (piece_add (a := 39) (m := 1) (n := 26) c39 (piece_add (a := 40) (m := 1) (n := 25) c40 (piece_add (a := 41) (m := 1) (n := 24) c41 (piece_add (a := 42) (m := 1) (n := 23) c42 (piece_add (a := 43) (m := 1) (n := 22) c43 (piece_add (a := 44) (m := 1) (n := 21) c44 (piece_add (a := 45) (m := 1) (n := 20) c45 (piece_add (a := 46) (m := 1) (n := 19) c46 (piece_add (a := 47) (m := 1) (n := 18) c47 (piece_add (a := 48) (m := 1) (n := 17) c48 (piece_add (a := 49) (m := 1) (n := 16) c49 (piece_add (a := 50) (m := 1) (n := 15) c50 (piece_add (a := 51) (m := 1) (n := 14) c51 (piece_add (a := 52) (m := 1) (n := 13) c52 (piece_add (a := 53) (m := 1) (n := 12) c53 (piece_add (a := 54) (m := 1) (n := 11) c54 (piece_add (a := 55) (m := 1) (n := 10) c55 (piece_add (a := 56) (m := 1) (n := 9) c56 (piece_add (a := 57) (m := 1) (n := 8) c57 (piece_add (a := 58) (m := 1) (n := 7) c58 (piece_add (a := 59) (m := 1) (n := 6) c59 (piece_add (a := 60) (m := 1) (n := 5) c60 (piece_add (a := 61) (m := 1) (n := 4) c61 (piece_add (a := 62) (m := 1) (n := 3) c62 (piece_add (a := 63) (m := 1) (n := 2) c63 (piece_add (a := 64) (m := 1) (n := 1) c64 c65))))))))))))))))))))))))))))))))))))))

end Copies.Q373
