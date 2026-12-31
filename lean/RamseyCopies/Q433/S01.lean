/- q = 433: pieces of the searches, part 1 of 1, 770198 choices. -/
import RamseyCopies.Q433.Data

namespace Copies.Q433
open Copies.Wheel

theorem tri_0_1 : (triangle 78).cut 9 216 10 [] 0 19 = true := by decide +kernel
theorem tri_0_2 : (triangle 78).cut 9 216 10 [] 19 22 = true := by decide +kernel
theorem tri_0_3 : (triangle 78).cut 9 216 10 [] 41 28 = true := by decide +kernel
theorem tri_0_4 : (triangle 78).cut 9 216 10 [] 69 34 = true := by decide +kernel
theorem tri_0_5 : (triangle 78).cut 9 216 10 [] 103 45 = true := by decide +kernel
theorem tri_0_6 : (triangle 78).cut 9 216 10 [] 148 66 = true := by decide +kernel
theorem tri_0_7 : (triangle 78).cut 9 216 10 [] 214 2 = true := by decide +kernel
theorem second_0_1 : (second 78 []).cut 9 216 10 [] 0 75 = true := by decide +kernel
theorem second_0_2 : (second 78 []).cut 9 216 10 [] 75 141 = true := by decide +kernel
theorem second_0_3 : (second 78 []).stop 9 216 11 [] = true := by decide +kernel
theorem tri_1_1 : (triangle 72).cut 9 216 10 [] 0 70 = true := by decide +kernel
theorem tri_1_2 : (triangle 72).cut 9 216 10 [] 70 94 = true := by decide +kernel
theorem tri_1_3 : (triangle 72).cut 9 216 10 [] 164 52 = true := by decide +kernel
theorem second_1_1 : (second 72 []).cut 9 216 10 [] 0 129 = true := by decide +kernel
theorem second_1_2 : (second 72 []).cut 9 216 10 [] 129 87 = true := by decide +kernel
theorem second_1_3 : (second 72 []).stop 9 216 11 [] = true := by decide +kernel
theorem tri_2_1 : (triangle 36).cut 9 216 10 [] 0 172 = true := by decide +kernel
theorem tri_2_2 : (triangle 36).cut 9 216 10 [] 172 44 = true := by decide +kernel
theorem tri_2_3 : (triangle 36).stop 9 216 11 [] = true := by decide +kernel
theorem tri_3_1 : (triangle 1).cut 9 216 10 [] 0 177 = true := by decide +kernel
theorem tri_3_2 : (triangle 1).cut 9 216 10 [] 177 39 = true := by decide +kernel
theorem tri_3_3 : (triangle 1).stop 9 216 11 [] = true := by decide +kernel
theorem tri_4_1 : (triangle 33).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_4_2 : (triangle 33).stop 9 216 11 [] = true := by decide +kernel
theorem tri_5_1 : (triangle 3).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_5_2 : (triangle 3).stop 9 216 11 [] = true := by decide +kernel
theorem tri_6_1 : (triangle 16).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_6_2 : (triangle 16).stop 9 216 11 [] = true := by decide +kernel
theorem tri_7_1 : (triangle 40).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_7_2 : (triangle 40).stop 9 216 11 [] = true := by decide +kernel
theorem tri_8_1 : (triangle 25).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_8_2 : (triangle 25).stop 9 216 11 [] = true := by decide +kernel
theorem tri_9_1 : (triangle 49).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_9_2 : (triangle 49).stop 9 216 11 [] = true := by decide +kernel
theorem tri_10_1 : (triangle 26).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_10_2 : (triangle 26).stop 9 216 11 [] = true := by decide +kernel
theorem tri_11_1 : (triangle 9).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_11_2 : (triangle 9).stop 9 216 11 [] = true := by decide +kernel
theorem tri_12_1 : (triangle 46).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_12_2 : (triangle 46).stop 9 216 11 [] = true := by decide +kernel
theorem tri_13_1 : (triangle 2).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_13_2 : (triangle 2).stop 9 216 11 [] = true := by decide +kernel
theorem tri_14_1 : (triangle 19).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_14_2 : (triangle 19).stop 9 216 11 [] = true := by decide +kernel
theorem tri_15_1 : (triangle 12).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_15_2 : (triangle 12).stop 9 216 11 [] = true := by decide +kernel
theorem tri_16_1 : (triangle 8).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_16_2 : (triangle 8).stop 9 216 11 [] = true := by decide +kernel
theorem tri_17_1 : (triangle 15).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_17_2 : (triangle 15).stop 9 216 11 [] = true := by decide +kernel
theorem tri_18_1 : (triangle 39).cut 9 216 10 [] 0 216 = true := by decide +kernel
theorem tri_18_2 : (triangle 39).stop 9 216 11 [] = true := by decide +kernel
theorem two_0_1 : (two 78).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_0_2 : (two 78).stop 9 216 10 [] = true := by decide +kernel
theorem two_1_1 : (two 72).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_1_2 : (two 72).stop 9 216 10 [] = true := by decide +kernel
theorem two_2_1 : (two 36).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_2_2 : (two 36).stop 9 216 10 [] = true := by decide +kernel
theorem two_3_1 : (two 1).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_3_2 : (two 1).stop 9 216 10 [] = true := by decide +kernel
theorem two_4_1 : (two 33).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_4_2 : (two 33).stop 9 216 10 [] = true := by decide +kernel
theorem two_5_1 : (two 3).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_5_2 : (two 3).stop 9 216 10 [] = true := by decide +kernel
theorem two_6_1 : (two 16).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_6_2 : (two 16).stop 9 216 10 [] = true := by decide +kernel
theorem two_7_1 : (two 40).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_7_2 : (two 40).stop 9 216 10 [] = true := by decide +kernel
theorem two_8_1 : (two 25).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_8_2 : (two 25).stop 9 216 10 [] = true := by decide +kernel
theorem two_9_1 : (two 49).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_9_2 : (two 49).stop 9 216 10 [] = true := by decide +kernel
theorem two_10_1 : (two 26).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_10_2 : (two 26).stop 9 216 10 [] = true := by decide +kernel
theorem two_11_1 : (two 9).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_11_2 : (two 9).stop 9 216 10 [] = true := by decide +kernel
theorem two_12_1 : (two 46).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_12_2 : (two 46).stop 9 216 10 [] = true := by decide +kernel
theorem two_13_1 : (two 2).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_13_2 : (two 2).stop 9 216 10 [] = true := by decide +kernel
theorem two_14_1 : (two 19).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_14_2 : (two 19).stop 9 216 10 [] = true := by decide +kernel
theorem two_15_1 : (two 12).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_15_2 : (two 12).stop 9 216 10 [] = true := by decide +kernel
theorem two_16_1 : (two 8).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_16_2 : (two 8).stop 9 216 10 [] = true := by decide +kernel
theorem two_17_1 : (two 15).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_17_2 : (two 15).stop 9 216 10 [] = true := by decide +kernel
theorem two_18_1 : (two 39).cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem two_18_2 : (two 39).stop 9 216 10 [] = true := by decide +kernel
theorem clique_0_1 : clique.cut 9 216 9 [] 0 216 = true := by decide +kernel
theorem clique_0_2 : clique.stop 9 216 10 [] = true := by decide +kernel
theorem pair_0_1 : pair 103 0 216 = true := by decide +kernel
theorem pair_1_1 : pair 44 0 216 = true := by decide +kernel
theorem pair_2_1 : pair 45 0 216 = true := by decide +kernel
theorem pair_3_1 : pair 108 0 216 = true := by decide +kernel
theorem pair_4_1 : pair 19 0 216 = true := by decide +kernel
theorem pair_5_1 : pair 17 0 216 = true := by decide +kernel
theorem pair_6_1 : pair 39 0 216 = true := by decide +kernel
theorem pair_7_1 : pair 2 0 216 = true := by decide +kernel
theorem pair_8_1 : pair 68 0 216 = true := by decide +kernel
theorem pair_9_1 : pair 47 0 216 = true := by decide +kernel
theorem pair_10_1 : pair 59 0 216 = true := by decide +kernel
theorem pair_11_1 : pair 12 0 216 = true := by decide +kernel
theorem pair_12_1 : pair 15 0 216 = true := by decide +kernel
theorem pair_13_1 : pair 57 0 216 = true := by decide +kernel
theorem pair_14_1 : pair 36 0 216 = true := by decide +kernel
theorem pair_15_1 : pair 37 0 216 = true := by decide +kernel
theorem pair_16_1 : pair 87 0 216 = true := by decide +kernel
theorem pair_17_1 : pair 79 0 216 = true := by decide +kernel
theorem pair_18_1 : pair 49 0 216 = true := by decide +kernel
theorem pair_19_1 : pair 43 0 216 = true := by decide +kernel
theorem pair_20_1 : pair 66 0 216 = true := by decide +kernel
theorem pair_21_1 : pair 3 0 216 = true := by decide +kernel
theorem pair_22_1 : pair 94 0 216 = true := by decide +kernel
theorem pair_23_1 : pair 8 0 216 = true := by decide +kernel
theorem pair_24_1 : pair 72 0 216 = true := by decide +kernel
theorem pair_25_1 : pair 70 0 216 = true := by decide +kernel
theorem pair_26_1 : pair 9 0 216 = true := by decide +kernel
theorem pair_27_1 : pair 26 0 216 = true := by decide +kernel
theorem pair_28_1 : pair 62 0 216 = true := by decide +kernel
theorem pair_29_1 : pair 78 0 216 = true := by decide +kernel
theorem pair_30_1 : pair 52 0 216 = true := by decide +kernel
theorem pair_31_1 : pair 33 0 216 = true := by decide +kernel
theorem pair_32_1 : pair 69 0 216 = true := by decide +kernel
theorem pair_33_1 : pair 46 0 216 = true := by decide +kernel
theorem pair_34_1 : pair 92 0 216 = true := by decide +kernel
theorem pair_35_1 : pair 107 0 216 = true := by decide +kernel
theorem pair_36_1 : pair 61 0 216 = true := by decide +kernel
theorem pair_37_1 : pair 97 0 216 = true := by decide +kernel
theorem pair_38_1 : pair 48 0 216 = true := by decide +kernel
theorem pair_39_1 : pair 81 0 216 = true := by decide +kernel
theorem pair_40_1 : pair 80 0 216 = true := by decide +kernel
theorem pair_41_1 : pair 98 0 216 = true := by decide +kernel
theorem pair_42_1 : pair 55 0 216 = true := by decide +kernel
theorem pair_43_1 : pair 75 0 216 = true := by decide +kernel
theorem pair_44_1 : pair 67 0 216 = true := by decide +kernel
theorem pair_45_1 : pair 82 0 216 = true := by decide +kernel
theorem pair_46_1 : pair 100 0 216 = true := by decide +kernel
theorem pair_47_1 : pair 25 0 216 = true := by decide +kernel
theorem pair_48_1 : pair 32 0 216 = true := by decide +kernel
theorem pair_49_1 : pair 16 0 216 = true := by decide +kernel
theorem pair_50_1 : pair 7 0 216 = true := by decide +kernel
theorem pair_51_1 : pair 40 0 216 = true := by decide +kernel
theorem pair_52_1 : pair 1 0 216 = true := by decide +kernel
theorem pair_53_1 : pair 41 0 216 = true := by decide +kernel

end Copies.Q433
