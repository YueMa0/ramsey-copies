/- q = 433: every clique has at most 12 points, every induced disjoint union of cliques at most 14 points,
   and the excess of a neighbourhood without the antipode is at most 10. -/
import RamseyCopies.Q433.S01

namespace Copies.Q433
open Copies.Double Copies.Search Copies.Wheel Finset

theorem second_0_then : SecondDead 78 [] 11 [] 0 :=
  (goodG setting ((triangle 78).state 9 216 [])).cut second_0_1 <|
  (goodG setting ((triangle 78).state 9 216 [])).cut second_0_2 <|
  (goodG setting ((triangle 78).state 9 216 [])).stop second_0_3
theorem tri_0 : TriangleDead 78 11 [] 0 :=
  (goodT setting 78).cut tri_0_1 <|
  (goodT setting 78).cut tri_0_2 <|
  (goodT setting 78).cut tri_0_3 <|
  (goodT setting 78).cut tri_0_4 <|
  (goodT setting 78).cut tri_0_5 <|
  (goodT setting 78).cut tri_0_6 <|
  (goodT setting 78).cut tri_0_7 <|
  openT setting second_0_then
theorem second_1_then : SecondDead 72 [] 11 [] 0 :=
  (goodG setting ((triangle 72).state 9 216 [])).cut second_1_1 <|
  (goodG setting ((triangle 72).state 9 216 [])).cut second_1_2 <|
  (goodG setting ((triangle 72).state 9 216 [])).stop second_1_3
theorem tri_1 : TriangleDead 72 11 [] 0 :=
  (goodT setting 72).cut tri_1_1 <|
  (goodT setting 72).cut tri_1_2 <|
  (goodT setting 72).cut tri_1_3 <|
  openT setting second_1_then
theorem tri_2 : TriangleDead 36 11 [] 0 :=
  (goodT setting 36).cut tri_2_1 <|
  (goodT setting 36).cut tri_2_2 <|
  (goodT setting 36).stop tri_2_3
theorem tri_3 : TriangleDead 1 11 [] 0 :=
  (goodT setting 1).cut tri_3_1 <|
  (goodT setting 1).cut tri_3_2 <|
  (goodT setting 1).stop tri_3_3
theorem tri_4 : TriangleDead 33 11 [] 0 :=
  (goodT setting 33).cut tri_4_1 <|
  (goodT setting 33).stop tri_4_2
theorem tri_5 : TriangleDead 3 11 [] 0 :=
  (goodT setting 3).cut tri_5_1 <|
  (goodT setting 3).stop tri_5_2
theorem tri_6 : TriangleDead 16 11 [] 0 :=
  (goodT setting 16).cut tri_6_1 <|
  (goodT setting 16).stop tri_6_2
theorem tri_7 : TriangleDead 40 11 [] 0 :=
  (goodT setting 40).cut tri_7_1 <|
  (goodT setting 40).stop tri_7_2
theorem tri_8 : TriangleDead 25 11 [] 0 :=
  (goodT setting 25).cut tri_8_1 <|
  (goodT setting 25).stop tri_8_2
theorem tri_9 : TriangleDead 49 11 [] 0 :=
  (goodT setting 49).cut tri_9_1 <|
  (goodT setting 49).stop tri_9_2
theorem tri_10 : TriangleDead 26 11 [] 0 :=
  (goodT setting 26).cut tri_10_1 <|
  (goodT setting 26).stop tri_10_2
theorem tri_11 : TriangleDead 9 11 [] 0 :=
  (goodT setting 9).cut tri_11_1 <|
  (goodT setting 9).stop tri_11_2
theorem tri_12 : TriangleDead 46 11 [] 0 :=
  (goodT setting 46).cut tri_12_1 <|
  (goodT setting 46).stop tri_12_2
theorem tri_13 : TriangleDead 2 11 [] 0 :=
  (goodT setting 2).cut tri_13_1 <|
  (goodT setting 2).stop tri_13_2
theorem tri_14 : TriangleDead 19 11 [] 0 :=
  (goodT setting 19).cut tri_14_1 <|
  (goodT setting 19).stop tri_14_2
theorem tri_15 : TriangleDead 12 11 [] 0 :=
  (goodT setting 12).cut tri_15_1 <|
  (goodT setting 12).stop tri_15_2
theorem tri_16 : TriangleDead 8 11 [] 0 :=
  (goodT setting 8).cut tri_16_1 <|
  (goodT setting 8).stop tri_16_2
theorem tri_17 : TriangleDead 15 11 [] 0 :=
  (goodT setting 15).cut tri_17_1 <|
  (goodT setting 15).stop tri_17_2
theorem tri_18 : TriangleDead 39 11 [] 0 :=
  (goodT setting 39).cut tri_18_1 <|
  (goodT setting 39).stop tri_18_2
theorem two_0 : TwoDead 78 10 [] 0 :=
  (goodA setting 0 6 78).cut two_0_1 <|
  (goodA setting 0 6 78).stop two_0_2
theorem two_1 : TwoDead 72 10 [] 0 :=
  (goodA setting 0 6 72).cut two_1_1 <|
  (goodA setting 0 6 72).stop two_1_2
theorem two_2 : TwoDead 36 10 [] 0 :=
  (goodA setting 0 6 36).cut two_2_1 <|
  (goodA setting 0 6 36).stop two_2_2
theorem two_3 : TwoDead 1 10 [] 0 :=
  (goodA setting 0 6 1).cut two_3_1 <|
  (goodA setting 0 6 1).stop two_3_2
theorem two_4 : TwoDead 33 10 [] 0 :=
  (goodA setting 0 6 33).cut two_4_1 <|
  (goodA setting 0 6 33).stop two_4_2
theorem two_5 : TwoDead 3 10 [] 0 :=
  (goodA setting 0 6 3).cut two_5_1 <|
  (goodA setting 0 6 3).stop two_5_2
theorem two_6 : TwoDead 16 10 [] 0 :=
  (goodA setting 0 6 16).cut two_6_1 <|
  (goodA setting 0 6 16).stop two_6_2
theorem two_7 : TwoDead 40 10 [] 0 :=
  (goodA setting 0 6 40).cut two_7_1 <|
  (goodA setting 0 6 40).stop two_7_2
theorem two_8 : TwoDead 25 10 [] 0 :=
  (goodA setting 0 6 25).cut two_8_1 <|
  (goodA setting 0 6 25).stop two_8_2
theorem two_9 : TwoDead 49 10 [] 0 :=
  (goodA setting 0 6 49).cut two_9_1 <|
  (goodA setting 0 6 49).stop two_9_2
theorem two_10 : TwoDead 26 10 [] 0 :=
  (goodA setting 0 6 26).cut two_10_1 <|
  (goodA setting 0 6 26).stop two_10_2
theorem two_11 : TwoDead 9 10 [] 0 :=
  (goodA setting 0 6 9).cut two_11_1 <|
  (goodA setting 0 6 9).stop two_11_2
theorem two_12 : TwoDead 46 10 [] 0 :=
  (goodA setting 0 6 46).cut two_12_1 <|
  (goodA setting 0 6 46).stop two_12_2
theorem two_13 : TwoDead 2 10 [] 0 :=
  (goodA setting 0 6 2).cut two_13_1 <|
  (goodA setting 0 6 2).stop two_13_2
theorem two_14 : TwoDead 19 10 [] 0 :=
  (goodA setting 0 6 19).cut two_14_1 <|
  (goodA setting 0 6 19).stop two_14_2
theorem two_15 : TwoDead 12 10 [] 0 :=
  (goodA setting 0 6 12).cut two_15_1 <|
  (goodA setting 0 6 12).stop two_15_2
theorem two_16 : TwoDead 8 10 [] 0 :=
  (goodA setting 0 6 8).cut two_16_1 <|
  (goodA setting 0 6 8).stop two_16_2
theorem two_17 : TwoDead 15 10 [] 0 :=
  (goodA setting 0 6 15).cut two_17_1 <|
  (goodA setting 0 6 15).stop two_17_2
theorem two_18 : TwoDead 39 10 [] 0 :=
  (goodA setting 0 6 39).cut two_18_1 <|
  (goodA setting 0 6 39).stop two_18_2
theorem clique_0 : CliqueDead 10 [] 0 :=
  (goodK setting).cut clique_0_1 <|
  (goodK setting).stop clique_0_2
theorem pair_0 : PairDead 103 0 :=
  setting.pairs_cut pair_0_1 <|
  DeadP.none
theorem pair_1 : PairDead 44 0 :=
  setting.pairs_cut pair_1_1 <|
  DeadP.none
theorem pair_2 : PairDead 45 0 :=
  setting.pairs_cut pair_2_1 <|
  DeadP.none
theorem pair_3 : PairDead 108 0 :=
  setting.pairs_cut pair_3_1 <|
  DeadP.none
theorem pair_4 : PairDead 19 0 :=
  setting.pairs_cut pair_4_1 <|
  DeadP.none
theorem pair_5 : PairDead 17 0 :=
  setting.pairs_cut pair_5_1 <|
  DeadP.none
theorem pair_6 : PairDead 39 0 :=
  setting.pairs_cut pair_6_1 <|
  DeadP.none
theorem pair_7 : PairDead 2 0 :=
  setting.pairs_cut pair_7_1 <|
  DeadP.none
theorem pair_8 : PairDead 68 0 :=
  setting.pairs_cut pair_8_1 <|
  DeadP.none
theorem pair_9 : PairDead 47 0 :=
  setting.pairs_cut pair_9_1 <|
  DeadP.none
theorem pair_10 : PairDead 59 0 :=
  setting.pairs_cut pair_10_1 <|
  DeadP.none
theorem pair_11 : PairDead 12 0 :=
  setting.pairs_cut pair_11_1 <|
  DeadP.none
theorem pair_12 : PairDead 15 0 :=
  setting.pairs_cut pair_12_1 <|
  DeadP.none
theorem pair_13 : PairDead 57 0 :=
  setting.pairs_cut pair_13_1 <|
  DeadP.none
theorem pair_14 : PairDead 36 0 :=
  setting.pairs_cut pair_14_1 <|
  DeadP.none
theorem pair_15 : PairDead 37 0 :=
  setting.pairs_cut pair_15_1 <|
  DeadP.none
theorem pair_16 : PairDead 87 0 :=
  setting.pairs_cut pair_16_1 <|
  DeadP.none
theorem pair_17 : PairDead 79 0 :=
  setting.pairs_cut pair_17_1 <|
  DeadP.none
theorem pair_18 : PairDead 49 0 :=
  setting.pairs_cut pair_18_1 <|
  DeadP.none
theorem pair_19 : PairDead 43 0 :=
  setting.pairs_cut pair_19_1 <|
  DeadP.none
theorem pair_20 : PairDead 66 0 :=
  setting.pairs_cut pair_20_1 <|
  DeadP.none
theorem pair_21 : PairDead 3 0 :=
  setting.pairs_cut pair_21_1 <|
  DeadP.none
theorem pair_22 : PairDead 94 0 :=
  setting.pairs_cut pair_22_1 <|
  DeadP.none
theorem pair_23 : PairDead 8 0 :=
  setting.pairs_cut pair_23_1 <|
  DeadP.none
theorem pair_24 : PairDead 72 0 :=
  setting.pairs_cut pair_24_1 <|
  DeadP.none
theorem pair_25 : PairDead 70 0 :=
  setting.pairs_cut pair_25_1 <|
  DeadP.none
theorem pair_26 : PairDead 9 0 :=
  setting.pairs_cut pair_26_1 <|
  DeadP.none
theorem pair_27 : PairDead 26 0 :=
  setting.pairs_cut pair_27_1 <|
  DeadP.none
theorem pair_28 : PairDead 62 0 :=
  setting.pairs_cut pair_28_1 <|
  DeadP.none
theorem pair_29 : PairDead 78 0 :=
  setting.pairs_cut pair_29_1 <|
  DeadP.none
theorem pair_30 : PairDead 52 0 :=
  setting.pairs_cut pair_30_1 <|
  DeadP.none
theorem pair_31 : PairDead 33 0 :=
  setting.pairs_cut pair_31_1 <|
  DeadP.none
theorem pair_32 : PairDead 69 0 :=
  setting.pairs_cut pair_32_1 <|
  DeadP.none
theorem pair_33 : PairDead 46 0 :=
  setting.pairs_cut pair_33_1 <|
  DeadP.none
theorem pair_34 : PairDead 92 0 :=
  setting.pairs_cut pair_34_1 <|
  DeadP.none
theorem pair_35 : PairDead 107 0 :=
  setting.pairs_cut pair_35_1 <|
  DeadP.none
theorem pair_36 : PairDead 61 0 :=
  setting.pairs_cut pair_36_1 <|
  DeadP.none
theorem pair_37 : PairDead 97 0 :=
  setting.pairs_cut pair_37_1 <|
  DeadP.none
theorem pair_38 : PairDead 48 0 :=
  setting.pairs_cut pair_38_1 <|
  DeadP.none
theorem pair_39 : PairDead 81 0 :=
  setting.pairs_cut pair_39_1 <|
  DeadP.none
theorem pair_40 : PairDead 80 0 :=
  setting.pairs_cut pair_40_1 <|
  DeadP.none
theorem pair_41 : PairDead 98 0 :=
  setting.pairs_cut pair_41_1 <|
  DeadP.none
theorem pair_42 : PairDead 55 0 :=
  setting.pairs_cut pair_42_1 <|
  DeadP.none
theorem pair_43 : PairDead 75 0 :=
  setting.pairs_cut pair_43_1 <|
  DeadP.none
theorem pair_44 : PairDead 67 0 :=
  setting.pairs_cut pair_44_1 <|
  DeadP.none
theorem pair_45 : PairDead 82 0 :=
  setting.pairs_cut pair_45_1 <|
  DeadP.none
theorem pair_46 : PairDead 100 0 :=
  setting.pairs_cut pair_46_1 <|
  DeadP.none
theorem pair_47 : PairDead 25 0 :=
  setting.pairs_cut pair_47_1 <|
  DeadP.none
theorem pair_48 : PairDead 32 0 :=
  setting.pairs_cut pair_48_1 <|
  DeadP.none
theorem pair_49 : PairDead 16 0 :=
  setting.pairs_cut pair_49_1 <|
  DeadP.none
theorem pair_50 : PairDead 7 0 :=
  setting.pairs_cut pair_50_1 <|
  DeadP.none
theorem pair_51 : PairDead 40 0 :=
  setting.pairs_cut pair_51_1 <|
  DeadP.none
theorem pair_52 : PairDead 1 0 :=
  setting.pairs_cut pair_52_1 <|
  DeadP.none
theorem pair_53 : PairDead 41 0 :=
  setting.pairs_cut pair_53_1 <|
  DeadP.none

theorem triangles : ∀ r ∈ reps, TriangleDead r 11 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨tri_0, List.forall_mem_cons.2 ⟨tri_1, List.forall_mem_cons.2 ⟨tri_2, List.forall_mem_cons.2 ⟨tri_3, List.forall_mem_cons.2 ⟨tri_4, List.forall_mem_cons.2 ⟨tri_5, List.forall_mem_cons.2 ⟨tri_6, List.forall_mem_cons.2 ⟨tri_7, List.forall_mem_cons.2 ⟨tri_8, List.forall_mem_cons.2 ⟨tri_9, List.forall_mem_cons.2 ⟨tri_10, List.forall_mem_cons.2 ⟨tri_11, List.forall_mem_cons.2 ⟨tri_12, List.forall_mem_cons.2 ⟨tri_13, List.forall_mem_cons.2 ⟨tri_14, List.forall_mem_cons.2 ⟨tri_15, List.forall_mem_cons.2 ⟨tri_16, List.forall_mem_cons.2 ⟨tri_17, List.forall_mem_cons.2 ⟨tri_18, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem twos : ∀ r ∈ reps, TwoDead r 10 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨two_0, List.forall_mem_cons.2 ⟨two_1, List.forall_mem_cons.2 ⟨two_2, List.forall_mem_cons.2 ⟨two_3, List.forall_mem_cons.2 ⟨two_4, List.forall_mem_cons.2 ⟨two_5, List.forall_mem_cons.2 ⟨two_6, List.forall_mem_cons.2 ⟨two_7, List.forall_mem_cons.2 ⟨two_8, List.forall_mem_cons.2 ⟨two_9, List.forall_mem_cons.2 ⟨two_10, List.forall_mem_cons.2 ⟨two_11, List.forall_mem_cons.2 ⟨two_12, List.forall_mem_cons.2 ⟨two_13, List.forall_mem_cons.2 ⟨two_14, List.forall_mem_cons.2 ⟨two_15, List.forall_mem_cons.2 ⟨two_16, List.forall_mem_cons.2 ⟨two_17, List.forall_mem_cons.2 ⟨two_18, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem all_pairs : ∀ r ∈ reps2, PairDead r 0 := by
  unfold reps2
  exact List.forall_mem_cons.2 ⟨pair_0, List.forall_mem_cons.2 ⟨pair_1, List.forall_mem_cons.2 ⟨pair_2, List.forall_mem_cons.2 ⟨pair_3, List.forall_mem_cons.2 ⟨pair_4, List.forall_mem_cons.2 ⟨pair_5, List.forall_mem_cons.2 ⟨pair_6, List.forall_mem_cons.2 ⟨pair_7, List.forall_mem_cons.2 ⟨pair_8, List.forall_mem_cons.2 ⟨pair_9, List.forall_mem_cons.2 ⟨pair_10, List.forall_mem_cons.2 ⟨pair_11, List.forall_mem_cons.2 ⟨pair_12, List.forall_mem_cons.2 ⟨pair_13, List.forall_mem_cons.2 ⟨pair_14, List.forall_mem_cons.2 ⟨pair_15, List.forall_mem_cons.2 ⟨pair_16, List.forall_mem_cons.2 ⟨pair_17, List.forall_mem_cons.2 ⟨pair_18, List.forall_mem_cons.2 ⟨pair_19, List.forall_mem_cons.2 ⟨pair_20, List.forall_mem_cons.2 ⟨pair_21, List.forall_mem_cons.2 ⟨pair_22, List.forall_mem_cons.2 ⟨pair_23, List.forall_mem_cons.2 ⟨pair_24, List.forall_mem_cons.2 ⟨pair_25, List.forall_mem_cons.2 ⟨pair_26, List.forall_mem_cons.2 ⟨pair_27, List.forall_mem_cons.2 ⟨pair_28, List.forall_mem_cons.2 ⟨pair_29, List.forall_mem_cons.2 ⟨pair_30, List.forall_mem_cons.2 ⟨pair_31, List.forall_mem_cons.2 ⟨pair_32, List.forall_mem_cons.2 ⟨pair_33, List.forall_mem_cons.2 ⟨pair_34, List.forall_mem_cons.2 ⟨pair_35, List.forall_mem_cons.2 ⟨pair_36, List.forall_mem_cons.2 ⟨pair_37, List.forall_mem_cons.2 ⟨pair_38, List.forall_mem_cons.2 ⟨pair_39, List.forall_mem_cons.2 ⟨pair_40, List.forall_mem_cons.2 ⟨pair_41, List.forall_mem_cons.2 ⟨pair_42, List.forall_mem_cons.2 ⟨pair_43, List.forall_mem_cons.2 ⟨pair_44, List.forall_mem_cons.2 ⟨pair_45, List.forall_mem_cons.2 ⟨pair_46, List.forall_mem_cons.2 ⟨pair_47, List.forall_mem_cons.2 ⟨pair_48, List.forall_mem_cons.2 ⟨pair_49, List.forall_mem_cons.2 ⟨pair_50, List.forall_mem_cons.2 ⟨pair_51, List.forall_mem_cons.2 ⟨pair_52, List.forall_mem_cons.2 ⟨pair_53, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every clique has at most 12 points. -/
theorem w12 : CliqueLe 433 sq 12 := clique_jobs setting (by decide) clique_0
/-- c ≤ 14 -/
theorem c14 : ClusterLe 433 sq 14 := cluster_jobs setting w12 (by decide) (by decide) reps_ok triangles reps2_ok all_pairs
/-- e(P) ≤ 10: the excess of a neighbourhood without the antipode. -/
theorem e10 (x : W 433) (H : Finset (W 433)) (nb : ∀ y ∈ H, (base 433 sq).Adj x y) (far : bar x ∉ H) (mu : Multi (base 433 sq) H) :
    H.card ≤ parts (base 433 sq) H + 10 :=
  excess_jobs setting w12 c14 (by decide) reps_ok (fun s hs => match s, hs with
    | 0, _ => twos
    | s+1, hs => absurd hs (by omega)) x H nb (Or.inr ⟨by decide,far⟩) mu

end Copies.Q433

#print axioms Copies.Q433.w12
#print axioms Copies.Q433.c14
#print axioms Copies.Q433.e10
