/- q = 461: every clique has at most 12 points, every induced disjoint union of cliques at most 15 points,
   and the excess of a neighbourhood without the antipode is at most 10. -/
import RamseyCopies.Q461.S01

namespace Copies.Q461
open Copies.Double Copies.Search Copies.Wheel Finset

theorem second_0_then : SecondDead 17 [] 12 [] 0 :=
  (goodG setting ((triangle 17).state 9 230 [])).cut second_0_1 <|
  (goodG setting ((triangle 17).state 9 230 [])).cut second_0_2 <|
  (goodG setting ((triangle 17).state 9 230 [])).stop second_0_3
theorem tri_0 : TriangleDead 17 12 [] 0 :=
  (goodT setting 17).cut tri_0_1 <|
  (goodT setting 17).cut tri_0_2 <|
  (goodT setting 17).cut tri_0_3 <|
  (goodT setting 17).cut tri_0_4 <|
  (goodT setting 17).cut tri_0_5 <|
  (goodT setting 17).cut tri_0_6 <|
  (goodT setting 17).cut tri_0_7 <|
  openT setting second_0_then
theorem second_1_then : SecondDead 13 [] 12 [] 0 :=
  (goodG setting ((triangle 13).state 9 230 [])).cut second_1_1 <|
  (goodG setting ((triangle 13).state 9 230 [])).cut second_1_2 <|
  (goodG setting ((triangle 13).state 9 230 [])).stop second_1_3
theorem tri_1 : TriangleDead 13 12 [] 0 :=
  (goodT setting 13).cut tri_1_1 <|
  (goodT setting 13).cut tri_1_2 <|
  (goodT setting 13).cut tri_1_3 <|
  openT setting second_1_then
theorem tri_2 : TriangleDead 7 12 [] 0 :=
  (goodT setting 7).cut tri_2_1 <|
  (goodT setting 7).cut tri_2_2 <|
  (goodT setting 7).stop tri_2_3
theorem tri_3 : TriangleDead 62 12 [] 0 :=
  (goodT setting 62).cut tri_3_1 <|
  (goodT setting 62).stop tri_3_2
theorem tri_4 : TriangleDead 8 12 [] 0 :=
  (goodT setting 8).cut tri_4_1 <|
  (goodT setting 8).stop tri_4_2
theorem tri_5 : TriangleDead 23 12 [] 0 :=
  (goodT setting 23).cut tri_5_1 <|
  (goodT setting 23).stop tri_5_2
theorem tri_6 : TriangleDead 21 12 [] 0 :=
  (goodT setting 21).cut tri_6_1 <|
  (goodT setting 21).stop tri_6_2
theorem tri_7 : TriangleDead 47 12 [] 0 :=
  (goodT setting 47).cut tri_7_1 <|
  (goodT setting 47).stop tri_7_2
theorem tri_8 : TriangleDead 9 12 [] 0 :=
  (goodT setting 9).cut tri_8_1 <|
  (goodT setting 9).stop tri_8_2
theorem tri_9 : TriangleDead 6 12 [] 0 :=
  (goodT setting 6).cut tri_9_1 <|
  (goodT setting 6).stop tri_9_2
theorem tri_10 : TriangleDead 18 12 [] 0 :=
  (goodT setting 18).cut tri_10_1 <|
  (goodT setting 18).stop tri_10_2
theorem tri_11 : TriangleDead 45 12 [] 0 :=
  (goodT setting 45).cut tri_11_1 <|
  (goodT setting 45).stop tri_11_2
theorem tri_12 : TriangleDead 87 12 [] 0 :=
  (goodT setting 87).cut tri_12_1 <|
  (goodT setting 87).stop tri_12_2
theorem tri_13 : TriangleDead 32 12 [] 0 :=
  (goodT setting 32).cut tri_13_1 <|
  (goodT setting 32).stop tri_13_2
theorem tri_14 : TriangleDead 51 12 [] 0 :=
  (goodT setting 51).cut tri_14_1 <|
  (goodT setting 51).stop tri_14_2
theorem tri_15 : TriangleDead 31 12 [] 0 :=
  (goodT setting 31).cut tri_15_1 <|
  (goodT setting 31).stop tri_15_2
theorem tri_16 : TriangleDead 19 12 [] 0 :=
  (goodT setting 19).cut tri_16_1 <|
  (goodT setting 19).stop tri_16_2
theorem tri_17 : TriangleDead 11 12 [] 0 :=
  (goodT setting 11).cut tri_17_1 <|
  (goodT setting 11).stop tri_17_2
theorem tri_18 : TriangleDead 25 12 [] 0 :=
  (goodT setting 25).cut tri_18_1 <|
  (goodT setting 25).stop tri_18_2
theorem two_0 : TwoDead 17 10 [] 0 :=
  (goodA setting 0 6 17).cut two_0_1 <|
  (goodA setting 0 6 17).stop two_0_2
theorem two_1 : TwoDead 13 10 [] 0 :=
  (goodA setting 0 6 13).cut two_1_1 <|
  (goodA setting 0 6 13).stop two_1_2
theorem two_2 : TwoDead 7 10 [] 0 :=
  (goodA setting 0 6 7).cut two_2_1 <|
  (goodA setting 0 6 7).stop two_2_2
theorem two_3 : TwoDead 62 10 [] 0 :=
  (goodA setting 0 6 62).cut two_3_1 <|
  (goodA setting 0 6 62).stop two_3_2
theorem two_4 : TwoDead 8 10 [] 0 :=
  (goodA setting 0 6 8).cut two_4_1 <|
  (goodA setting 0 6 8).stop two_4_2
theorem two_5 : TwoDead 23 10 [] 0 :=
  (goodA setting 0 6 23).cut two_5_1 <|
  (goodA setting 0 6 23).stop two_5_2
theorem two_6 : TwoDead 21 10 [] 0 :=
  (goodA setting 0 6 21).cut two_6_1 <|
  (goodA setting 0 6 21).stop two_6_2
theorem two_7 : TwoDead 47 10 [] 0 :=
  (goodA setting 0 6 47).cut two_7_1 <|
  (goodA setting 0 6 47).stop two_7_2
theorem two_8 : TwoDead 9 10 [] 0 :=
  (goodA setting 0 6 9).cut two_8_1 <|
  (goodA setting 0 6 9).stop two_8_2
theorem two_9 : TwoDead 6 10 [] 0 :=
  (goodA setting 0 6 6).cut two_9_1 <|
  (goodA setting 0 6 6).stop two_9_2
theorem two_10 : TwoDead 18 10 [] 0 :=
  (goodA setting 0 6 18).cut two_10_1 <|
  (goodA setting 0 6 18).stop two_10_2
theorem two_11 : TwoDead 45 10 [] 0 :=
  (goodA setting 0 6 45).cut two_11_1 <|
  (goodA setting 0 6 45).stop two_11_2
theorem two_12 : TwoDead 87 10 [] 0 :=
  (goodA setting 0 6 87).cut two_12_1 <|
  (goodA setting 0 6 87).stop two_12_2
theorem two_13 : TwoDead 32 10 [] 0 :=
  (goodA setting 0 6 32).cut two_13_1 <|
  (goodA setting 0 6 32).stop two_13_2
theorem two_14 : TwoDead 51 10 [] 0 :=
  (goodA setting 0 6 51).cut two_14_1 <|
  (goodA setting 0 6 51).stop two_14_2
theorem two_15 : TwoDead 31 10 [] 0 :=
  (goodA setting 0 6 31).cut two_15_1 <|
  (goodA setting 0 6 31).stop two_15_2
theorem two_16 : TwoDead 19 10 [] 0 :=
  (goodA setting 0 6 19).cut two_16_1 <|
  (goodA setting 0 6 19).stop two_16_2
theorem two_17 : TwoDead 11 10 [] 0 :=
  (goodA setting 0 6 11).cut two_17_1 <|
  (goodA setting 0 6 11).stop two_17_2
theorem two_18 : TwoDead 25 10 [] 0 :=
  (goodA setting 0 6 25).cut two_18_1 <|
  (goodA setting 0 6 25).stop two_18_2
theorem three_0 : ThreeDead 17 11 [] 0 :=
  (goodA setting 1 9 17).cut three_0_1 <|
  (goodA setting 1 9 17).cut three_0_2 <|
  (goodA setting 1 9 17).stop three_0_3
theorem three_1 : ThreeDead 13 11 [] 0 :=
  (goodA setting 1 9 13).cut three_1_1 <|
  (goodA setting 1 9 13).stop three_1_2
theorem three_2 : ThreeDead 7 11 [] 0 :=
  (goodA setting 1 9 7).cut three_2_1 <|
  (goodA setting 1 9 7).stop three_2_2
theorem three_3 : ThreeDead 62 11 [] 0 :=
  (goodA setting 1 9 62).cut three_3_1 <|
  (goodA setting 1 9 62).stop three_3_2
theorem three_4 : ThreeDead 8 11 [] 0 :=
  (goodA setting 1 9 8).cut three_4_1 <|
  (goodA setting 1 9 8).stop three_4_2
theorem three_5 : ThreeDead 23 11 [] 0 :=
  (goodA setting 1 9 23).cut three_5_1 <|
  (goodA setting 1 9 23).stop three_5_2
theorem three_6 : ThreeDead 21 11 [] 0 :=
  (goodA setting 1 9 21).cut three_6_1 <|
  (goodA setting 1 9 21).stop three_6_2
theorem three_7 : ThreeDead 47 11 [] 0 :=
  (goodA setting 1 9 47).cut three_7_1 <|
  (goodA setting 1 9 47).stop three_7_2
theorem three_8 : ThreeDead 9 11 [] 0 :=
  (goodA setting 1 9 9).cut three_8_1 <|
  (goodA setting 1 9 9).stop three_8_2
theorem three_9 : ThreeDead 6 11 [] 0 :=
  (goodA setting 1 9 6).cut three_9_1 <|
  (goodA setting 1 9 6).stop three_9_2
theorem three_10 : ThreeDead 18 11 [] 0 :=
  (goodA setting 1 9 18).cut three_10_1 <|
  (goodA setting 1 9 18).stop three_10_2
theorem three_11 : ThreeDead 45 11 [] 0 :=
  (goodA setting 1 9 45).cut three_11_1 <|
  (goodA setting 1 9 45).stop three_11_2
theorem three_12 : ThreeDead 87 11 [] 0 :=
  (goodA setting 1 9 87).cut three_12_1 <|
  (goodA setting 1 9 87).stop three_12_2
theorem three_13 : ThreeDead 32 11 [] 0 :=
  (goodA setting 1 9 32).cut three_13_1 <|
  (goodA setting 1 9 32).stop three_13_2
theorem three_14 : ThreeDead 51 11 [] 0 :=
  (goodA setting 1 9 51).cut three_14_1 <|
  (goodA setting 1 9 51).stop three_14_2
theorem three_15 : ThreeDead 31 11 [] 0 :=
  (goodA setting 1 9 31).cut three_15_1 <|
  (goodA setting 1 9 31).stop three_15_2
theorem three_16 : ThreeDead 19 11 [] 0 :=
  (goodA setting 1 9 19).cut three_16_1 <|
  (goodA setting 1 9 19).stop three_16_2
theorem three_17 : ThreeDead 11 11 [] 0 :=
  (goodA setting 1 9 11).cut three_17_1 <|
  (goodA setting 1 9 11).stop three_17_2
theorem three_18 : ThreeDead 25 11 [] 0 :=
  (goodA setting 1 9 25).cut three_18_1 <|
  (goodA setting 1 9 25).stop three_18_2
theorem clique_0 : CliqueDead 10 [] 0 :=
  (goodK setting).cut clique_0_1 <|
  (goodK setting).stop clique_0_2
theorem pair_0 : PairDead 11 0 :=
  setting.pairs_cut pair_0_1 <|
  DeadP.none
theorem pair_1 : PairDead 31 0 :=
  setting.pairs_cut pair_1_1 <|
  DeadP.none
theorem pair_2 : PairDead 33 0 :=
  setting.pairs_cut pair_2_1 <|
  DeadP.none
theorem pair_3 : PairDead 57 0 :=
  setting.pairs_cut pair_3_1 <|
  DeadP.none
theorem pair_4 : PairDead 41 0 :=
  setting.pairs_cut pair_4_1 <|
  DeadP.none
theorem pair_5 : PairDead 43 0 :=
  setting.pairs_cut pair_5_1 <|
  DeadP.none
theorem pair_6 : PairDead 18 0 :=
  setting.pairs_cut pair_6_1 <|
  DeadP.none
theorem pair_7 : PairDead 56 0 :=
  setting.pairs_cut pair_7_1 <|
  DeadP.none
theorem pair_8 : PairDead 105 0 :=
  setting.pairs_cut pair_8_1 <|
  DeadP.none
theorem pair_9 : PairDead 61 0 :=
  setting.pairs_cut pair_9_1 <|
  DeadP.none
theorem pair_10 : PairDead 32 0 :=
  setting.pairs_cut pair_10_1 <|
  DeadP.none
theorem pair_11 : PairDead 106 0 :=
  setting.pairs_cut pair_11_1 <|
  DeadP.none
theorem pair_12 : PairDead 30 0 :=
  setting.pairs_cut pair_12_1 <|
  DeadP.none
theorem pair_13 : PairDead 87 0 :=
  setting.pairs_cut pair_13_1 <|
  DeadP.none
theorem pair_14 : PairDead 92 0 :=
  setting.pairs_cut pair_14_1 <|
  DeadP.none
theorem pair_15 : PairDead 58 0 :=
  setting.pairs_cut pair_15_1 <|
  DeadP.none
theorem pair_16 : PairDead 9 0 :=
  setting.pairs_cut pair_16_1 <|
  DeadP.none
theorem pair_17 : PairDead 25 0 :=
  setting.pairs_cut pair_17_1 <|
  DeadP.none
theorem pair_18 : PairDead 19 0 :=
  setting.pairs_cut pair_18_1 <|
  DeadP.none
theorem pair_19 : PairDead 28 0 :=
  setting.pairs_cut pair_19_1 <|
  DeadP.none
theorem pair_20 : PairDead 67 0 :=
  setting.pairs_cut pair_20_1 <|
  DeadP.none
theorem pair_21 : PairDead 110 0 :=
  setting.pairs_cut pair_21_1 <|
  DeadP.none
theorem pair_22 : PairDead 91 0 :=
  setting.pairs_cut pair_22_1 <|
  DeadP.none
theorem pair_23 : PairDead 48 0 :=
  setting.pairs_cut pair_23_1 <|
  DeadP.none
theorem pair_24 : PairDead 53 0 :=
  setting.pairs_cut pair_24_1 <|
  DeadP.none
theorem pair_25 : PairDead 40 0 :=
  setting.pairs_cut pair_25_1 <|
  DeadP.none
theorem pair_26 : PairDead 51 0 :=
  setting.pairs_cut pair_26_1 <|
  DeadP.none
theorem pair_27 : PairDead 47 0 :=
  setting.pairs_cut pair_27_1 <|
  DeadP.none
theorem pair_28 : PairDead 7 0 :=
  setting.pairs_cut pair_28_1 <|
  DeadP.none
theorem pair_29 : PairDead 23 0 :=
  setting.pairs_cut pair_29_1 <|
  DeadP.none
theorem pair_30 : PairDead 93 0 :=
  setting.pairs_cut pair_30_1 <|
  DeadP.none
theorem pair_31 : PairDead 69 0 :=
  setting.pairs_cut pair_31_1 <|
  DeadP.none
theorem pair_32 : PairDead 63 0 :=
  setting.pairs_cut pair_32_1 <|
  DeadP.none
theorem pair_33 : PairDead 13 0 :=
  setting.pairs_cut pair_33_1 <|
  DeadP.none
theorem pair_34 : PairDead 8 0 :=
  setting.pairs_cut pair_34_1 <|
  DeadP.none
theorem pair_35 : PairDead 89 0 :=
  setting.pairs_cut pair_35_1 <|
  DeadP.none
theorem pair_36 : PairDead 78 0 :=
  setting.pairs_cut pair_36_1 <|
  DeadP.none
theorem pair_37 : PairDead 50 0 :=
  setting.pairs_cut pair_37_1 <|
  DeadP.none
theorem pair_38 : PairDead 114 0 :=
  setting.pairs_cut pair_38_1 <|
  DeadP.none
theorem pair_39 : PairDead 62 0 :=
  setting.pairs_cut pair_39_1 <|
  DeadP.none
theorem pair_40 : PairDead 113 0 :=
  setting.pairs_cut pair_40_1 <|
  DeadP.none
theorem pair_41 : PairDead 98 0 :=
  setting.pairs_cut pair_41_1 <|
  DeadP.none
theorem pair_42 : PairDead 45 0 :=
  setting.pairs_cut pair_42_1 <|
  DeadP.none
theorem pair_43 : PairDead 34 0 :=
  setting.pairs_cut pair_43_1 <|
  DeadP.none
theorem pair_44 : PairDead 70 0 :=
  setting.pairs_cut pair_44_1 <|
  DeadP.none
theorem pair_45 : PairDead 6 0 :=
  setting.pairs_cut pair_45_1 <|
  DeadP.none
theorem pair_46 : PairDead 79 0 :=
  setting.pairs_cut pair_46_1 <|
  DeadP.none
theorem pair_47 : PairDead 84 0 :=
  setting.pairs_cut pair_47_1 <|
  DeadP.none
theorem pair_48 : PairDead 24 0 :=
  setting.pairs_cut pair_48_1 <|
  DeadP.none
theorem pair_49 : PairDead 38 0 :=
  setting.pairs_cut pair_49_1 <|
  DeadP.none
theorem pair_50 : PairDead 17 0 :=
  setting.pairs_cut pair_50_1 <|
  DeadP.none
theorem pair_51 : PairDead 46 0 :=
  setting.pairs_cut pair_51_1 <|
  DeadP.none
theorem pair_52 : PairDead 71 0 :=
  setting.pairs_cut pair_52_1 <|
  DeadP.none
theorem pair_53 : PairDead 96 0 :=
  setting.pairs_cut pair_53_1 <|
  DeadP.none
theorem pair_54 : PairDead 21 0 :=
  setting.pairs_cut pair_54_1 <|
  DeadP.none
theorem pair_55 : PairDead 90 0 :=
  setting.pairs_cut pair_55_1 <|
  DeadP.none
theorem pair_56 : PairDead 27 0 :=
  setting.pairs_cut pair_56_1 <|
  DeadP.none

theorem triangles : ∀ r ∈ reps, TriangleDead r 12 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨tri_0, List.forall_mem_cons.2 ⟨tri_1, List.forall_mem_cons.2 ⟨tri_2, List.forall_mem_cons.2 ⟨tri_3, List.forall_mem_cons.2 ⟨tri_4, List.forall_mem_cons.2 ⟨tri_5, List.forall_mem_cons.2 ⟨tri_6, List.forall_mem_cons.2 ⟨tri_7, List.forall_mem_cons.2 ⟨tri_8, List.forall_mem_cons.2 ⟨tri_9, List.forall_mem_cons.2 ⟨tri_10, List.forall_mem_cons.2 ⟨tri_11, List.forall_mem_cons.2 ⟨tri_12, List.forall_mem_cons.2 ⟨tri_13, List.forall_mem_cons.2 ⟨tri_14, List.forall_mem_cons.2 ⟨tri_15, List.forall_mem_cons.2 ⟨tri_16, List.forall_mem_cons.2 ⟨tri_17, List.forall_mem_cons.2 ⟨tri_18, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem twos : ∀ r ∈ reps, TwoDead r 10 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨two_0, List.forall_mem_cons.2 ⟨two_1, List.forall_mem_cons.2 ⟨two_2, List.forall_mem_cons.2 ⟨two_3, List.forall_mem_cons.2 ⟨two_4, List.forall_mem_cons.2 ⟨two_5, List.forall_mem_cons.2 ⟨two_6, List.forall_mem_cons.2 ⟨two_7, List.forall_mem_cons.2 ⟨two_8, List.forall_mem_cons.2 ⟨two_9, List.forall_mem_cons.2 ⟨two_10, List.forall_mem_cons.2 ⟨two_11, List.forall_mem_cons.2 ⟨two_12, List.forall_mem_cons.2 ⟨two_13, List.forall_mem_cons.2 ⟨two_14, List.forall_mem_cons.2 ⟨two_15, List.forall_mem_cons.2 ⟨two_16, List.forall_mem_cons.2 ⟨two_17, List.forall_mem_cons.2 ⟨two_18, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem threes : ∀ r ∈ reps, ThreeDead r 11 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨three_0, List.forall_mem_cons.2 ⟨three_1, List.forall_mem_cons.2 ⟨three_2, List.forall_mem_cons.2 ⟨three_3, List.forall_mem_cons.2 ⟨three_4, List.forall_mem_cons.2 ⟨three_5, List.forall_mem_cons.2 ⟨three_6, List.forall_mem_cons.2 ⟨three_7, List.forall_mem_cons.2 ⟨three_8, List.forall_mem_cons.2 ⟨three_9, List.forall_mem_cons.2 ⟨three_10, List.forall_mem_cons.2 ⟨three_11, List.forall_mem_cons.2 ⟨three_12, List.forall_mem_cons.2 ⟨three_13, List.forall_mem_cons.2 ⟨three_14, List.forall_mem_cons.2 ⟨three_15, List.forall_mem_cons.2 ⟨three_16, List.forall_mem_cons.2 ⟨three_17, List.forall_mem_cons.2 ⟨three_18, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem all_pairs : ∀ r ∈ reps2, PairDead r 0 := by
  unfold reps2
  exact List.forall_mem_cons.2 ⟨pair_0, List.forall_mem_cons.2 ⟨pair_1, List.forall_mem_cons.2 ⟨pair_2, List.forall_mem_cons.2 ⟨pair_3, List.forall_mem_cons.2 ⟨pair_4, List.forall_mem_cons.2 ⟨pair_5, List.forall_mem_cons.2 ⟨pair_6, List.forall_mem_cons.2 ⟨pair_7, List.forall_mem_cons.2 ⟨pair_8, List.forall_mem_cons.2 ⟨pair_9, List.forall_mem_cons.2 ⟨pair_10, List.forall_mem_cons.2 ⟨pair_11, List.forall_mem_cons.2 ⟨pair_12, List.forall_mem_cons.2 ⟨pair_13, List.forall_mem_cons.2 ⟨pair_14, List.forall_mem_cons.2 ⟨pair_15, List.forall_mem_cons.2 ⟨pair_16, List.forall_mem_cons.2 ⟨pair_17, List.forall_mem_cons.2 ⟨pair_18, List.forall_mem_cons.2 ⟨pair_19, List.forall_mem_cons.2 ⟨pair_20, List.forall_mem_cons.2 ⟨pair_21, List.forall_mem_cons.2 ⟨pair_22, List.forall_mem_cons.2 ⟨pair_23, List.forall_mem_cons.2 ⟨pair_24, List.forall_mem_cons.2 ⟨pair_25, List.forall_mem_cons.2 ⟨pair_26, List.forall_mem_cons.2 ⟨pair_27, List.forall_mem_cons.2 ⟨pair_28, List.forall_mem_cons.2 ⟨pair_29, List.forall_mem_cons.2 ⟨pair_30, List.forall_mem_cons.2 ⟨pair_31, List.forall_mem_cons.2 ⟨pair_32, List.forall_mem_cons.2 ⟨pair_33, List.forall_mem_cons.2 ⟨pair_34, List.forall_mem_cons.2 ⟨pair_35, List.forall_mem_cons.2 ⟨pair_36, List.forall_mem_cons.2 ⟨pair_37, List.forall_mem_cons.2 ⟨pair_38, List.forall_mem_cons.2 ⟨pair_39, List.forall_mem_cons.2 ⟨pair_40, List.forall_mem_cons.2 ⟨pair_41, List.forall_mem_cons.2 ⟨pair_42, List.forall_mem_cons.2 ⟨pair_43, List.forall_mem_cons.2 ⟨pair_44, List.forall_mem_cons.2 ⟨pair_45, List.forall_mem_cons.2 ⟨pair_46, List.forall_mem_cons.2 ⟨pair_47, List.forall_mem_cons.2 ⟨pair_48, List.forall_mem_cons.2 ⟨pair_49, List.forall_mem_cons.2 ⟨pair_50, List.forall_mem_cons.2 ⟨pair_51, List.forall_mem_cons.2 ⟨pair_52, List.forall_mem_cons.2 ⟨pair_53, List.forall_mem_cons.2 ⟨pair_54, List.forall_mem_cons.2 ⟨pair_55, List.forall_mem_cons.2 ⟨pair_56, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every clique has at most 12 points. -/
theorem w12 : CliqueLe 461 sq 12 := clique_jobs setting (by decide) clique_0
/-- c ≤ 15 -/
theorem c15 : ClusterLe 461 sq 15 := cluster_jobs setting w12 (by decide) (by decide) reps_ok triangles reps2_ok all_pairs
/-- e(P) ≤ 10: the excess of a neighbourhood without the antipode. -/
theorem e10 (x : W 461) (H : Finset (W 461)) (nb : ∀ y ∈ H, (base 461 sq).Adj x y) (far : bar x ∉ H) (mu : Multi (base 461 sq) H) :
    H.card ≤ parts (base 461 sq) H + 10 :=
  excess_jobs setting w12 c15 (by decide) reps_ok (fun s hs => match s, hs with
    | 0, _ => twos | 1, _ => threes
    | s+2, hs => absurd hs (by omega)) x H nb (Or.inr ⟨by decide,far⟩) mu

end Copies.Q461

#print axioms Copies.Q461.w12
#print axioms Copies.Q461.c15
#print axioms Copies.Q461.e10
