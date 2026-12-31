/- q = 461: pieces of the searches, part 1 of 1, 908576 choices. -/
import RamseyCopies.Q461.Data

namespace Copies.Q461
open Copies.Wheel

theorem tri_0_1 : (triangle 17).cut 9 230 11 [] 0 24 = true := by decide +kernel
theorem tri_0_2 : (triangle 17).cut 9 230 11 [] 24 16 = true := by decide +kernel
theorem tri_0_3 : (triangle 17).cut 9 230 11 [] 40 18 = true := by decide +kernel
theorem tri_0_4 : (triangle 17).cut 9 230 11 [] 58 29 = true := by decide +kernel
theorem tri_0_5 : (triangle 17).cut 9 230 11 [] 87 73 = true := by decide +kernel
theorem tri_0_6 : (triangle 17).cut 9 230 11 [] 160 37 = true := by decide +kernel
theorem tri_0_7 : (triangle 17).cut 9 230 11 [] 197 33 = true := by decide +kernel
theorem second_0_1 : (second 17 []).cut 9 230 11 [] 0 63 = true := by decide +kernel
theorem second_0_2 : (second 17 []).cut 9 230 11 [] 63 167 = true := by decide +kernel
theorem second_0_3 : (second 17 []).stop 9 230 12 [] = true := by decide +kernel
theorem tri_1_1 : (triangle 13).cut 9 230 11 [] 0 51 = true := by decide +kernel
theorem tri_1_2 : (triangle 13).cut 9 230 11 [] 51 121 = true := by decide +kernel
theorem tri_1_3 : (triangle 13).cut 9 230 11 [] 172 58 = true := by decide +kernel
theorem second_1_1 : (second 13 []).cut 9 230 11 [] 0 92 = true := by decide +kernel
theorem second_1_2 : (second 13 []).cut 9 230 11 [] 92 138 = true := by decide +kernel
theorem second_1_3 : (second 13 []).stop 9 230 12 [] = true := by decide +kernel
theorem tri_2_1 : (triangle 7).cut 9 230 11 [] 0 168 = true := by decide +kernel
theorem tri_2_2 : (triangle 7).cut 9 230 11 [] 168 62 = true := by decide +kernel
theorem tri_2_3 : (triangle 7).stop 9 230 12 [] = true := by decide +kernel
theorem tri_3_1 : (triangle 62).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_3_2 : (triangle 62).stop 9 230 12 [] = true := by decide +kernel
theorem tri_4_1 : (triangle 8).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_4_2 : (triangle 8).stop 9 230 12 [] = true := by decide +kernel
theorem tri_5_1 : (triangle 23).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_5_2 : (triangle 23).stop 9 230 12 [] = true := by decide +kernel
theorem tri_6_1 : (triangle 21).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_6_2 : (triangle 21).stop 9 230 12 [] = true := by decide +kernel
theorem tri_7_1 : (triangle 47).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_7_2 : (triangle 47).stop 9 230 12 [] = true := by decide +kernel
theorem tri_8_1 : (triangle 9).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_8_2 : (triangle 9).stop 9 230 12 [] = true := by decide +kernel
theorem tri_9_1 : (triangle 6).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_9_2 : (triangle 6).stop 9 230 12 [] = true := by decide +kernel
theorem tri_10_1 : (triangle 18).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_10_2 : (triangle 18).stop 9 230 12 [] = true := by decide +kernel
theorem tri_11_1 : (triangle 45).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_11_2 : (triangle 45).stop 9 230 12 [] = true := by decide +kernel
theorem tri_12_1 : (triangle 87).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_12_2 : (triangle 87).stop 9 230 12 [] = true := by decide +kernel
theorem tri_13_1 : (triangle 32).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_13_2 : (triangle 32).stop 9 230 12 [] = true := by decide +kernel
theorem tri_14_1 : (triangle 51).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_14_2 : (triangle 51).stop 9 230 12 [] = true := by decide +kernel
theorem tri_15_1 : (triangle 31).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_15_2 : (triangle 31).stop 9 230 12 [] = true := by decide +kernel
theorem tri_16_1 : (triangle 19).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_16_2 : (triangle 19).stop 9 230 12 [] = true := by decide +kernel
theorem tri_17_1 : (triangle 11).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_17_2 : (triangle 11).stop 9 230 12 [] = true := by decide +kernel
theorem tri_18_1 : (triangle 25).cut 9 230 11 [] 0 230 = true := by decide +kernel
theorem tri_18_2 : (triangle 25).stop 9 230 12 [] = true := by decide +kernel
theorem two_0_1 : (two 17).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_0_2 : (two 17).stop 9 230 10 [] = true := by decide +kernel
theorem two_1_1 : (two 13).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_1_2 : (two 13).stop 9 230 10 [] = true := by decide +kernel
theorem two_2_1 : (two 7).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_2_2 : (two 7).stop 9 230 10 [] = true := by decide +kernel
theorem two_3_1 : (two 62).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_3_2 : (two 62).stop 9 230 10 [] = true := by decide +kernel
theorem two_4_1 : (two 8).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_4_2 : (two 8).stop 9 230 10 [] = true := by decide +kernel
theorem two_5_1 : (two 23).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_5_2 : (two 23).stop 9 230 10 [] = true := by decide +kernel
theorem two_6_1 : (two 21).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_6_2 : (two 21).stop 9 230 10 [] = true := by decide +kernel
theorem two_7_1 : (two 47).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_7_2 : (two 47).stop 9 230 10 [] = true := by decide +kernel
theorem two_8_1 : (two 9).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_8_2 : (two 9).stop 9 230 10 [] = true := by decide +kernel
theorem two_9_1 : (two 6).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_9_2 : (two 6).stop 9 230 10 [] = true := by decide +kernel
theorem two_10_1 : (two 18).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_10_2 : (two 18).stop 9 230 10 [] = true := by decide +kernel
theorem two_11_1 : (two 45).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_11_2 : (two 45).stop 9 230 10 [] = true := by decide +kernel
theorem two_12_1 : (two 87).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_12_2 : (two 87).stop 9 230 10 [] = true := by decide +kernel
theorem two_13_1 : (two 32).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_13_2 : (two 32).stop 9 230 10 [] = true := by decide +kernel
theorem two_14_1 : (two 51).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_14_2 : (two 51).stop 9 230 10 [] = true := by decide +kernel
theorem two_15_1 : (two 31).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_15_2 : (two 31).stop 9 230 10 [] = true := by decide +kernel
theorem two_16_1 : (two 19).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_16_2 : (two 19).stop 9 230 10 [] = true := by decide +kernel
theorem two_17_1 : (two 11).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_17_2 : (two 11).stop 9 230 10 [] = true := by decide +kernel
theorem two_18_1 : (two 25).cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem two_18_2 : (two 25).stop 9 230 10 [] = true := by decide +kernel
theorem three_0_1 : (three 17).cut 9 230 10 [] 0 184 = true := by decide +kernel
theorem three_0_2 : (three 17).cut 9 230 10 [] 184 46 = true := by decide +kernel
theorem three_0_3 : (three 17).stop 9 230 11 [] = true := by decide +kernel
theorem three_1_1 : (three 13).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_1_2 : (three 13).stop 9 230 11 [] = true := by decide +kernel
theorem three_2_1 : (three 7).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_2_2 : (three 7).stop 9 230 11 [] = true := by decide +kernel
theorem three_3_1 : (three 62).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_3_2 : (three 62).stop 9 230 11 [] = true := by decide +kernel
theorem three_4_1 : (three 8).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_4_2 : (three 8).stop 9 230 11 [] = true := by decide +kernel
theorem three_5_1 : (three 23).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_5_2 : (three 23).stop 9 230 11 [] = true := by decide +kernel
theorem three_6_1 : (three 21).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_6_2 : (three 21).stop 9 230 11 [] = true := by decide +kernel
theorem three_7_1 : (three 47).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_7_2 : (three 47).stop 9 230 11 [] = true := by decide +kernel
theorem three_8_1 : (three 9).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_8_2 : (three 9).stop 9 230 11 [] = true := by decide +kernel
theorem three_9_1 : (three 6).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_9_2 : (three 6).stop 9 230 11 [] = true := by decide +kernel
theorem three_10_1 : (three 18).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_10_2 : (three 18).stop 9 230 11 [] = true := by decide +kernel
theorem three_11_1 : (three 45).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_11_2 : (three 45).stop 9 230 11 [] = true := by decide +kernel
theorem three_12_1 : (three 87).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_12_2 : (three 87).stop 9 230 11 [] = true := by decide +kernel
theorem three_13_1 : (three 32).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_13_2 : (three 32).stop 9 230 11 [] = true := by decide +kernel
theorem three_14_1 : (three 51).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_14_2 : (three 51).stop 9 230 11 [] = true := by decide +kernel
theorem three_15_1 : (three 31).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_15_2 : (three 31).stop 9 230 11 [] = true := by decide +kernel
theorem three_16_1 : (three 19).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_16_2 : (three 19).stop 9 230 11 [] = true := by decide +kernel
theorem three_17_1 : (three 11).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_17_2 : (three 11).stop 9 230 11 [] = true := by decide +kernel
theorem three_18_1 : (three 25).cut 9 230 10 [] 0 230 = true := by decide +kernel
theorem three_18_2 : (three 25).stop 9 230 11 [] = true := by decide +kernel
theorem clique_0_1 : clique.cut 9 230 9 [] 0 230 = true := by decide +kernel
theorem clique_0_2 : clique.stop 9 230 10 [] = true := by decide +kernel
theorem pair_0_1 : pair 11 0 230 = true := by decide +kernel
theorem pair_1_1 : pair 31 0 230 = true := by decide +kernel
theorem pair_2_1 : pair 33 0 230 = true := by decide +kernel
theorem pair_3_1 : pair 57 0 230 = true := by decide +kernel
theorem pair_4_1 : pair 41 0 230 = true := by decide +kernel
theorem pair_5_1 : pair 43 0 230 = true := by decide +kernel
theorem pair_6_1 : pair 18 0 230 = true := by decide +kernel
theorem pair_7_1 : pair 56 0 230 = true := by decide +kernel
theorem pair_8_1 : pair 105 0 230 = true := by decide +kernel
theorem pair_9_1 : pair 61 0 230 = true := by decide +kernel
theorem pair_10_1 : pair 32 0 230 = true := by decide +kernel
theorem pair_11_1 : pair 106 0 230 = true := by decide +kernel
theorem pair_12_1 : pair 30 0 230 = true := by decide +kernel
theorem pair_13_1 : pair 87 0 230 = true := by decide +kernel
theorem pair_14_1 : pair 92 0 230 = true := by decide +kernel
theorem pair_15_1 : pair 58 0 230 = true := by decide +kernel
theorem pair_16_1 : pair 9 0 230 = true := by decide +kernel
theorem pair_17_1 : pair 25 0 230 = true := by decide +kernel
theorem pair_18_1 : pair 19 0 230 = true := by decide +kernel
theorem pair_19_1 : pair 28 0 230 = true := by decide +kernel
theorem pair_20_1 : pair 67 0 230 = true := by decide +kernel
theorem pair_21_1 : pair 110 0 230 = true := by decide +kernel
theorem pair_22_1 : pair 91 0 230 = true := by decide +kernel
theorem pair_23_1 : pair 48 0 230 = true := by decide +kernel
theorem pair_24_1 : pair 53 0 230 = true := by decide +kernel
theorem pair_25_1 : pair 40 0 230 = true := by decide +kernel
theorem pair_26_1 : pair 51 0 230 = true := by decide +kernel
theorem pair_27_1 : pair 47 0 230 = true := by decide +kernel
theorem pair_28_1 : pair 7 0 230 = true := by decide +kernel
theorem pair_29_1 : pair 23 0 230 = true := by decide +kernel
theorem pair_30_1 : pair 93 0 230 = true := by decide +kernel
theorem pair_31_1 : pair 69 0 230 = true := by decide +kernel
theorem pair_32_1 : pair 63 0 230 = true := by decide +kernel
theorem pair_33_1 : pair 13 0 230 = true := by decide +kernel
theorem pair_34_1 : pair 8 0 230 = true := by decide +kernel
theorem pair_35_1 : pair 89 0 230 = true := by decide +kernel
theorem pair_36_1 : pair 78 0 230 = true := by decide +kernel
theorem pair_37_1 : pair 50 0 230 = true := by decide +kernel
theorem pair_38_1 : pair 114 0 230 = true := by decide +kernel
theorem pair_39_1 : pair 62 0 230 = true := by decide +kernel
theorem pair_40_1 : pair 113 0 230 = true := by decide +kernel
theorem pair_41_1 : pair 98 0 230 = true := by decide +kernel
theorem pair_42_1 : pair 45 0 230 = true := by decide +kernel
theorem pair_43_1 : pair 34 0 230 = true := by decide +kernel
theorem pair_44_1 : pair 70 0 230 = true := by decide +kernel
theorem pair_45_1 : pair 6 0 230 = true := by decide +kernel
theorem pair_46_1 : pair 79 0 230 = true := by decide +kernel
theorem pair_47_1 : pair 84 0 230 = true := by decide +kernel
theorem pair_48_1 : pair 24 0 230 = true := by decide +kernel
theorem pair_49_1 : pair 38 0 230 = true := by decide +kernel
theorem pair_50_1 : pair 17 0 230 = true := by decide +kernel
theorem pair_51_1 : pair 46 0 230 = true := by decide +kernel
theorem pair_52_1 : pair 71 0 230 = true := by decide +kernel
theorem pair_53_1 : pair 96 0 230 = true := by decide +kernel
theorem pair_54_1 : pair 21 0 230 = true := by decide +kernel
theorem pair_55_1 : pair 90 0 230 = true := by decide +kernel
theorem pair_56_1 : pair 27 0 230 = true := by decide +kernel

end Copies.Q461
