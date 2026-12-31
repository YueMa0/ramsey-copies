/- q = 733: pieces of the searches, part 15 of 20, 1078536 choices. -/
import RamseyCopies.Q733.Data

namespace Copies.Q733
open Copies.Wheel

theorem tri_11_1 : (triangle 19).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem second_11_1 : (second 19 []).cut 10 366 12 [] 0 64 = true := by decide +kernel
theorem second_11_2 : (second 19 []).cut 10 366 12 [] 64 221 = true := by decide +kernel
theorem second_11_3 : (second 19 []).cut 10 366 12 [] 285 81 = true := by decide +kernel
theorem second_11_4 : (second 19 []).stop 10 366 13 [] = true := by decide +kernel
theorem tri_12_1 : (triangle 2).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem second_12_1 : (second 2 []).cut 10 366 12 [] 0 139 = true := by decide +kernel
theorem second_12_2 : (second 2 []).cut 10 366 12 [] 139 163 = true := by decide +kernel
theorem second_12_3 : (second 2 []).cut 10 366 12 [] 302 64 = true := by decide +kernel
theorem second_12_4 : (second 2 []).stop 10 366 13 [] = true := by decide +kernel
theorem tri_13_1 : (triangle 47).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem second_13_1 : (second 47 []).cut 10 366 12 [] 0 168 = true := by decide +kernel
theorem second_13_2 : (second 47 []).cut 10 366 12 [] 168 198 = true := by decide +kernel
theorem second_13_3 : (second 47 []).stop 10 366 13 [] = true := by decide +kernel
theorem tri_14_1 : (triangle 66).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_14_2 : (triangle 66).stop 10 366 13 [] = true := by decide +kernel
theorem tri_15_1 : (triangle 32).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_15_2 : (triangle 32).stop 10 366 13 [] = true := by decide +kernel
theorem tri_16_1 : (triangle 76).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_16_2 : (triangle 76).stop 10 366 13 [] = true := by decide +kernel
theorem tri_17_1 : (triangle 42).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_17_2 : (triangle 42).stop 10 366 13 [] = true := by decide +kernel
theorem tri_18_1 : (triangle 108).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_18_2 : (triangle 108).stop 10 366 13 [] = true := by decide +kernel
theorem tri_19_1 : (triangle 6).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_19_2 : (triangle 6).stop 10 366 13 [] = true := by decide +kernel
theorem tri_20_1 : (triangle 61).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_20_2 : (triangle 61).stop 10 366 13 [] = true := by decide +kernel
theorem tri_21_1 : (triangle 56).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_21_2 : (triangle 56).stop 10 366 13 [] = true := by decide +kernel
theorem tri_22_1 : (triangle 11).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_22_2 : (triangle 11).stop 10 366 13 [] = true := by decide +kernel
theorem tri_23_1 : (triangle 23).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_23_2 : (triangle 23).stop 10 366 13 [] = true := by decide +kernel
theorem tri_24_1 : (triangle 113).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_24_2 : (triangle 113).stop 10 366 13 [] = true := by decide +kernel
theorem tri_25_1 : (triangle 12).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_25_2 : (triangle 12).stop 10 366 13 [] = true := by decide +kernel
theorem tri_26_1 : (triangle 7).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_26_2 : (triangle 7).stop 10 366 13 [] = true := by decide +kernel
theorem tri_27_1 : (triangle 38).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_27_2 : (triangle 38).stop 10 366 13 [] = true := by decide +kernel
theorem tri_28_1 : (triangle 1).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_28_2 : (triangle 1).stop 10 366 13 [] = true := by decide +kernel
theorem tri_29_1 : (triangle 121).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_29_2 : (triangle 121).stop 10 366 13 [] = true := by decide +kernel
theorem tri_30_1 : (triangle 124).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem tri_30_2 : (triangle 124).stop 10 366 13 [] = true := by decide +kernel
theorem two_0_1 : (two 67).cut 10 366 10 [] 0 19 = true := by decide +kernel
theorem two_0_2 : (two 67).cut 10 366 10 [] 19 36 = true := by decide +kernel
theorem two_0_3 : (two 67).cut 10 366 10 [] 55 88 = true := by decide +kernel
theorem two_0_4 : (two 67).cut 10 366 10 [] 143 223 = true := by decide +kernel
theorem two_0_5 : (two 67).stop 10 366 11 [] = true := by decide +kernel
theorem two_1_1 : (two 17).cut 10 366 10 [] 0 10 = true := by decide +kernel
theorem two_1_2 : (two 17).cut 10 366 10 [] 10 22 = true := by decide +kernel
theorem two_1_3 : (two 17).cut 10 366 10 [] 32 72 = true := by decide +kernel
theorem two_1_4 : (two 17).cut 10 366 10 [] 104 262 = true := by decide +kernel
theorem two_1_5 : (two 17).stop 10 366 11 [] = true := by decide +kernel
theorem two_2_1 : (two 15).cut 10 366 10 [] 0 56 = true := by decide +kernel
theorem two_2_2 : (two 15).cut 10 366 10 [] 56 310 = true := by decide +kernel
theorem two_2_3 : (two 15).stop 10 366 11 [] = true := by decide +kernel
theorem two_3_1 : (two 114).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_3_2 : (two 114).stop 10 366 11 [] = true := by decide +kernel
theorem two_4_1 : (two 4).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_4_2 : (two 4).stop 10 366 11 [] = true := by decide +kernel
theorem two_5_1 : (two 30).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_5_2 : (two 30).stop 10 366 11 [] = true := by decide +kernel
theorem two_6_1 : (two 120).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_6_2 : (two 120).stop 10 366 11 [] = true := by decide +kernel
theorem two_7_1 : (two 58).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_7_2 : (two 58).stop 10 366 11 [] = true := by decide +kernel
theorem two_8_1 : (two 10).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_8_2 : (two 10).stop 10 366 11 [] = true := by decide +kernel
theorem two_9_1 : (two 13).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_9_2 : (two 13).stop 10 366 11 [] = true := by decide +kernel
theorem two_10_1 : (two 5).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_10_2 : (two 5).stop 10 366 11 [] = true := by decide +kernel
theorem two_11_1 : (two 19).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_11_2 : (two 19).stop 10 366 11 [] = true := by decide +kernel
theorem two_12_1 : (two 2).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_12_2 : (two 2).stop 10 366 11 [] = true := by decide +kernel
theorem two_13_1 : (two 47).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_13_2 : (two 47).stop 10 366 11 [] = true := by decide +kernel
theorem two_14_1 : (two 66).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_14_2 : (two 66).stop 10 366 11 [] = true := by decide +kernel
theorem two_15_1 : (two 32).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_15_2 : (two 32).stop 10 366 11 [] = true := by decide +kernel
theorem two_16_1 : (two 76).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_16_2 : (two 76).stop 10 366 11 [] = true := by decide +kernel
theorem two_17_1 : (two 42).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_17_2 : (two 42).stop 10 366 11 [] = true := by decide +kernel
theorem two_18_1 : (two 108).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_18_2 : (two 108).stop 10 366 11 [] = true := by decide +kernel
theorem two_19_1 : (two 6).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_19_2 : (two 6).stop 10 366 11 [] = true := by decide +kernel
theorem two_20_1 : (two 61).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_20_2 : (two 61).stop 10 366 11 [] = true := by decide +kernel
theorem two_21_1 : (two 56).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_21_2 : (two 56).stop 10 366 11 [] = true := by decide +kernel
theorem two_22_1 : (two 11).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_22_2 : (two 11).stop 10 366 11 [] = true := by decide +kernel
theorem two_23_1 : (two 23).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_23_2 : (two 23).stop 10 366 11 [] = true := by decide +kernel
theorem two_24_1 : (two 113).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_24_2 : (two 113).stop 10 366 11 [] = true := by decide +kernel
theorem two_25_1 : (two 12).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_25_2 : (two 12).stop 10 366 11 [] = true := by decide +kernel
theorem two_26_1 : (two 7).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_26_2 : (two 7).stop 10 366 11 [] = true := by decide +kernel
theorem two_27_1 : (two 38).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_27_2 : (two 38).stop 10 366 11 [] = true := by decide +kernel
theorem two_28_1 : (two 1).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_28_2 : (two 1).stop 10 366 11 [] = true := by decide +kernel
theorem two_29_1 : (two 121).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_29_2 : (two 121).stop 10 366 11 [] = true := by decide +kernel
theorem two_30_1 : (two 124).cut 10 366 10 [] 0 366 = true := by decide +kernel
theorem two_30_2 : (two 124).stop 10 366 11 [] = true := by decide +kernel
theorem three_0_1 : (three 67).cut 10 366 11 [] 0 6 = true := by decide +kernel
theorem three_0_2 : (three 67).cut 10 366 11 [] 6 3 = true := by decide +kernel
theorem three_0_3 : (three 67).cut 10 366 11 [] 9 3 = true := by decide +kernel
theorem three_0_4 : (three 67).cut 10 366 11 [] 12 1 = true := by decide +kernel
theorem three_0_5 : (three 67).cut 10 366 11 [] 13 6 = true := by decide +kernel
theorem three_0_6 : (three 67).cut 10 366 11 [] 19 4 = true := by decide +kernel
theorem three_0_7 : (three 67).cut 10 366 11 [] 23 2 = true := by decide +kernel
theorem three_0_8 : (three 67).cut 10 366 11 [] 25 13 = true := by decide +kernel
theorem three_0_9 : (three 67).cut 10 366 11 [] 38 6 = true := by decide +kernel
theorem three_0_10 : (three 67).cut 10 366 11 [] 44 3 = true := by decide +kernel
theorem three_0_11 : (three 67).cut 10 366 11 [] 47 1 = true := by decide +kernel
theorem three_0_12 : (three 67).cut 10 366 11 [] 48 7 = true := by decide +kernel
theorem three_0_13 : (three 67).cut 10 366 11 [] 55 3 = true := by decide +kernel
theorem three_0_14 : (three 67).cut 10 366 11 [] 58 4 = true := by decide +kernel
theorem three_0_15 : (three 67).cut 10 366 11 [] 62 9 = true := by decide +kernel
theorem three_0_16 : (three 67).cut 10 366 11 [] 71 5 = true := by decide +kernel
theorem three_0_17 : (three 67).cut 10 366 11 [] 76 11 = true := by decide +kernel
theorem three_0_18 : (three 67).cut 10 366 11 [] 87 22 = true := by decide +kernel

end Copies.Q733
