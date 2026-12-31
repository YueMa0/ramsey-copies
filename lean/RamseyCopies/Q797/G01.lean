/- q = 797: the pieces put together, part 1 of 1. -/
import RamseyCopies.Q797.S001
import RamseyCopies.Q797.S002
import RamseyCopies.Q797.S003
import RamseyCopies.Q797.S004
import RamseyCopies.Q797.S005
import RamseyCopies.Q797.S006
import RamseyCopies.Q797.S007
import RamseyCopies.Q797.S008

namespace Copies.Q797
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 58 steps

theorem tri_0_second : SecondDead (triangleB 103 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_41 <|
  (goodL setting half 18 15 _).cutZ tri_0_42 <|
  (goodL setting half 18 15 _).cutZ tri_0_43 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_44 <|
  ColdY.none
theorem tri_0 : TriangleDead 103 15 [] 0 :=
  (fitL setting half 18 103).cut tri_0_1 <|
  (fitL setting half 18 103).cut tri_0_2 <|
  (fitL setting half 18 103).cut tri_0_3 <|
  (fitL setting half 18 103).cut tri_0_4 <|
  (fitL setting half 18 103).cut tri_0_5 <|
  (fitL setting half 18 103).cut tri_0_6 <|
  (fitL setting half 18 103).cut tri_0_7 <|
  (fitL setting half 18 103).cut tri_0_8 <|
  (fitL setting half 18 103).cut tri_0_9 <|
  (fitL setting half 18 103).cut tri_0_10 <|
  (fitL setting half 18 103).cut tri_0_11 <|
  (fitL setting half 18 103).cut tri_0_12 <|
  (fitL setting half 18 103).cut tri_0_13 <|
  (fitL setting half 18 103).cut tri_0_14 <|
  (fitL setting half 18 103).cut tri_0_15 <|
  (fitL setting half 18 103).cut tri_0_16 <|
  (fitL setting half 18 103).cut tri_0_17 <|
  (fitL setting half 18 103).cut tri_0_18 <|
  (fitL setting half 18 103).cut tri_0_19 <|
  (fitL setting half 18 103).cut tri_0_20 <|
  (fitL setting half 18 103).cut tri_0_21 <|
  (fitL setting half 18 103).cut tri_0_22 <|
  (fitL setting half 18 103).cut tri_0_23 <|
  (fitL setting half 18 103).cut tri_0_24 <|
  (fitL setting half 18 103).cut tri_0_25 <|
  (fitL setting half 18 103).cut tri_0_26 <|
  (fitL setting half 18 103).cut tri_0_27 <|
  (fitL setting half 18 103).cut tri_0_28 <|
  (fitL setting half 18 103).cut tri_0_29 <|
  (fitL setting half 18 103).cut tri_0_30 <|
  (fitL setting half 18 103).cut tri_0_31 <|
  (fitL setting half 18 103).cut tri_0_32 <|
  (fitL setting half 18 103).cut tri_0_33 <|
  (fitL setting half 18 103).cut tri_0_34 <|
  (fitL setting half 18 103).cut tri_0_35 <|
  (fitL setting half 18 103).cut tri_0_36 <|
  (fitL setting half 18 103).cut tri_0_37 <|
  (fitL setting half 18 103).cut tri_0_38 <|
  (fitL setting half 18 103).cut tri_0_39 <|
  (fitL setting half 18 103).cut tri_0_40 <|
  openL setting tri_0_second
theorem tri_1_second : SecondDead (triangleB 91 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_1_24 <|
  (goodL setting half 18 15 _).cutZ tri_1_25 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_1_26 <|
  ColdY.none
theorem tri_1 : TriangleDead 91 15 [] 0 :=
  (fitL setting half 18 91).cut tri_1_1 <|
  (fitL setting half 18 91).cut tri_1_2 <|
  (fitL setting half 18 91).cut tri_1_3 <|
  (fitL setting half 18 91).cut tri_1_4 <|
  (fitL setting half 18 91).cut tri_1_5 <|
  (fitL setting half 18 91).cut tri_1_6 <|
  (fitL setting half 18 91).cut tri_1_7 <|
  (fitL setting half 18 91).cut tri_1_8 <|
  (fitL setting half 18 91).cut tri_1_9 <|
  (fitL setting half 18 91).cut tri_1_10 <|
  (fitL setting half 18 91).cut tri_1_11 <|
  (fitL setting half 18 91).cut tri_1_12 <|
  (fitL setting half 18 91).cut tri_1_13 <|
  (fitL setting half 18 91).cut tri_1_14 <|
  (fitL setting half 18 91).cut tri_1_15 <|
  (fitL setting half 18 91).cut tri_1_16 <|
  (fitL setting half 18 91).cut tri_1_17 <|
  (fitL setting half 18 91).cut tri_1_18 <|
  (fitL setting half 18 91).cut tri_1_19 <|
  (fitL setting half 18 91).cut tri_1_20 <|
  (fitL setting half 18 91).cut tri_1_21 <|
  (fitL setting half 18 91).cut tri_1_22 <|
  (fitL setting half 18 91).cut tri_1_23 <|
  openL setting tri_1_second
theorem tri_2_second : SecondDead (triangleB 13 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_2_13 <|
  (goodL setting half 18 15 _).cutZ tri_2_14 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_2_15 <|
  ColdY.none
theorem tri_2 : TriangleDead 13 15 [] 0 :=
  (fitL setting half 18 13).cut tri_2_1 <|
  (fitL setting half 18 13).cut tri_2_2 <|
  (fitL setting half 18 13).cut tri_2_3 <|
  (fitL setting half 18 13).cut tri_2_4 <|
  (fitL setting half 18 13).cut tri_2_5 <|
  (fitL setting half 18 13).cut tri_2_6 <|
  (fitL setting half 18 13).cut tri_2_7 <|
  (fitL setting half 18 13).cut tri_2_8 <|
  (fitL setting half 18 13).cut tri_2_9 <|
  (fitL setting half 18 13).cut tri_2_10 <|
  (fitL setting half 18 13).cut tri_2_11 <|
  (fitL setting half 18 13).cut tri_2_12 <|
  openL setting tri_2_second
theorem tri_3_second : SecondDead (triangleB 102 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_3_9 <|
  (goodL setting half 18 15 _).cutZ tri_3_10 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_3_11 <|
  ColdY.none
theorem tri_3 : TriangleDead 102 15 [] 0 :=
  (fitL setting half 18 102).cut tri_3_1 <|
  (fitL setting half 18 102).cut tri_3_2 <|
  (fitL setting half 18 102).cut tri_3_3 <|
  (fitL setting half 18 102).cut tri_3_4 <|
  (fitL setting half 18 102).cut tri_3_5 <|
  (fitL setting half 18 102).cut tri_3_6 <|
  (fitL setting half 18 102).cut tri_3_7 <|
  (fitL setting half 18 102).cut tri_3_8 <|
  openL setting tri_3_second
theorem tri_4 : TriangleDead 57 15 [] 0 :=
  (fitL setting half 18 57).cut tri_4_1 <|
  (fitL setting half 18 57).cut tri_4_2 <|
  (fitL setting half 18 57).cut tri_4_3 <|
  (fitL setting half 18 57).cut tri_4_4 <|
  (fitL setting half 18 57).stop tri_4_5
theorem tri_5 : TriangleDead 10 15 [] 0 :=
  (fitL setting half 18 10).cut tri_5_1 <|
  (fitL setting half 18 10).cut tri_5_2 <|
  (fitL setting half 18 10).cut tri_5_3 <|
  (fitL setting half 18 10).stop tri_5_4
theorem tri_6 : TriangleDead 82 15 [] 0 :=
  (fitL setting half 18 82).cut tri_6_1 <|
  (fitL setting half 18 82).cut tri_6_2 <|
  (fitL setting half 18 82).stop tri_6_3
theorem tri_7 : TriangleDead 45 15 [] 0 :=
  (fitL setting half 18 45).cut tri_7_1 <|
  (fitL setting half 18 45).stop tri_7_2
theorem tri_8 : TriangleDead 99 15 [] 0 :=
  (fitL setting half 18 99).cut tri_8_1 <|
  (fitL setting half 18 99).stop tri_8_2
theorem tri_9 : TriangleDead 159 15 [] 0 :=
  (fitL setting half 18 159).cut tri_9_1 <|
  (fitL setting half 18 159).stop tri_9_2
theorem tri_10 : TriangleDead 38 15 [] 0 :=
  (fitL setting half 18 38).cut tri_10_1 <|
  (fitL setting half 18 38).stop tri_10_2
theorem tri_11 : TriangleDead 37 15 [] 0 :=
  (fitL setting half 18 37).cut tri_11_1 <|
  (fitL setting half 18 37).stop tri_11_2
theorem tri_12 : TriangleDead 60 15 [] 0 :=
  (fitL setting half 18 60).cut tri_12_1 <|
  (fitL setting half 18 60).stop tri_12_2
theorem tri_13 : TriangleDead 64 15 [] 0 :=
  (fitL setting half 18 64).cut tri_13_1 <|
  (fitL setting half 18 64).stop tri_13_2
theorem tri_14 : TriangleDead 22 15 [] 0 :=
  (fitL setting half 18 22).cut tri_14_1 <|
  (fitL setting half 18 22).stop tri_14_2
theorem tri_15 : TriangleDead 36 15 [] 0 :=
  (fitL setting half 18 36).cut tri_15_1 <|
  (fitL setting half 18 36).stop tri_15_2
theorem tri_16 : TriangleDead 4 15 [] 0 :=
  (fitL setting half 18 4).cut tri_16_1 <|
  (fitL setting half 18 4).stop tri_16_2
theorem tri_17 : TriangleDead 2 15 [] 0 :=
  (fitL setting half 18 2).cut tri_17_1 <|
  (fitL setting half 18 2).stop tri_17_2
theorem tri_18 : TriangleDead 146 15 [] 0 :=
  (fitL setting half 18 146).cut tri_18_1 <|
  (fitL setting half 18 146).stop tri_18_2
theorem tri_19 : TriangleDead 5 15 [] 0 :=
  (fitL setting half 18 5).cut tri_19_1 <|
  (fitL setting half 18 5).stop tri_19_2
theorem tri_20 : TriangleDead 6 15 [] 0 :=
  (fitL setting half 18 6).cut tri_20_1 <|
  (fitL setting half 18 6).stop tri_20_2
theorem tri_21 : TriangleDead 32 15 [] 0 :=
  (fitL setting half 18 32).cut tri_21_1 <|
  (fitL setting half 18 32).stop tri_21_2
theorem tri_22 : TriangleDead 35 15 [] 0 :=
  (fitL setting half 18 35).cut tri_22_1 <|
  (fitL setting half 18 35).stop tri_22_2
theorem tri_23 : TriangleDead 88 15 [] 0 :=
  (fitL setting half 18 88).cut tri_23_1 <|
  (fitL setting half 18 88).stop tri_23_2
theorem tri_24 : TriangleDead 17 15 [] 0 :=
  (fitL setting half 18 17).cut tri_24_1 <|
  (fitL setting half 18 17).stop tri_24_2
theorem tri_25 : TriangleDead 8 15 [] 0 :=
  (fitL setting half 18 8).cut tri_25_1 <|
  (fitL setting half 18 8).stop tri_25_2
theorem tri_26 : TriangleDead 43 15 [] 0 :=
  (fitL setting half 18 43).cut tri_26_1 <|
  (fitL setting half 18 43).stop tri_26_2
theorem tri_27 : TriangleDead 23 15 [] 0 :=
  (fitL setting half 18 23).cut tri_27_1 <|
  (fitL setting half 18 23).stop tri_27_2
theorem tri_28 : TriangleDead 78 15 [] 0 :=
  (fitL setting half 18 78).cut tri_28_1 <|
  (fitL setting half 18 78).stop tri_28_2
theorem tri_29 : TriangleDead 104 15 [] 0 :=
  (fitL setting half 18 104).cut tri_29_1 <|
  (fitL setting half 18 104).stop tri_29_2
theorem tri_30 : TriangleDead 20 15 [] 0 :=
  (fitL setting half 18 20).cut tri_30_1 <|
  (fitL setting half 18 20).stop tri_30_2
theorem tri_31 : TriangleDead 46 15 [] 0 :=
  (fitL setting half 18 46).cut tri_31_1 <|
  (fitL setting half 18 46).stop tri_31_2
theorem tri_32 : TriangleDead 25 15 [] 0 :=
  (fitL setting half 18 25).cut tri_32_1 <|
  (fitL setting half 18 25).stop tri_32_2
theorem iso2_0 : IsolatedDead 2 103 12 [] 0 :=
  (fitS setting half 2 15 103).cut iso2_0_1 <|
  (fitS setting half 2 15 103).cut iso2_0_2 <|
  (fitS setting half 2 15 103).cut iso2_0_3 <|
  (fitS setting half 2 15 103).cut iso2_0_4 <|
  (fitS setting half 2 15 103).cut iso2_0_5 <|
  (fitS setting half 2 15 103).cut iso2_0_6 <|
  (fitS setting half 2 15 103).cut iso2_0_7 <|
  (fitS setting half 2 15 103).cut iso2_0_8 <|
  (fitS setting half 2 15 103).cut iso2_0_9 <|
  (fitS setting half 2 15 103).cut iso2_0_10 <|
  (fitS setting half 2 15 103).cut iso2_0_11 <|
  (fitS setting half 2 15 103).cut iso2_0_12 <|
  (fitS setting half 2 15 103).cut iso2_0_13 <|
  (fitS setting half 2 15 103).cut iso2_0_14 <|
  (fitS setting half 2 15 103).cut iso2_0_15 <|
  (fitS setting half 2 15 103).cut iso2_0_16 <|
  (fitS setting half 2 15 103).cut iso2_0_17 <|
  (fitS setting half 2 15 103).cut iso2_0_18 <|
  (fitS setting half 2 15 103).cut iso2_0_19 <|
  (fitS setting half 2 15 103).cut iso2_0_20 <|
  (fitS setting half 2 15 103).cut iso2_0_21 <|
  (fitS setting half 2 15 103).cut iso2_0_22 <|
  (fitS setting half 2 15 103).cut iso2_0_23 <|
  (fitS setting half 2 15 103).cut iso2_0_24 <|
  (fitS setting half 2 15 103).cut iso2_0_25 <|
  (fitS setting half 2 15 103).cut iso2_0_26 <|
  (fitS setting half 2 15 103).cut iso2_0_27 <|
  (fitS setting half 2 15 103).cut iso2_0_28 <|
  (fitS setting half 2 15 103).cut iso2_0_29 <|
  (fitS setting half 2 15 103).cut iso2_0_30 <|
  (fitS setting half 2 15 103).cut iso2_0_31 <|
  (fitS setting half 2 15 103).cut iso2_0_32 <|
  (fitS setting half 2 15 103).stop iso2_0_33
theorem iso2_1 : IsolatedDead 2 91 12 [] 0 :=
  (fitS setting half 2 15 91).cut iso2_1_1 <|
  (fitS setting half 2 15 91).cut iso2_1_2 <|
  (fitS setting half 2 15 91).cut iso2_1_3 <|
  (fitS setting half 2 15 91).cut iso2_1_4 <|
  (fitS setting half 2 15 91).cut iso2_1_5 <|
  (fitS setting half 2 15 91).cut iso2_1_6 <|
  (fitS setting half 2 15 91).cut iso2_1_7 <|
  (fitS setting half 2 15 91).cut iso2_1_8 <|
  (fitS setting half 2 15 91).cut iso2_1_9 <|
  (fitS setting half 2 15 91).cut iso2_1_10 <|
  (fitS setting half 2 15 91).cut iso2_1_11 <|
  (fitS setting half 2 15 91).cut iso2_1_12 <|
  (fitS setting half 2 15 91).cut iso2_1_13 <|
  (fitS setting half 2 15 91).cut iso2_1_14 <|
  (fitS setting half 2 15 91).cut iso2_1_15 <|
  (fitS setting half 2 15 91).cut iso2_1_16 <|
  (fitS setting half 2 15 91).cut iso2_1_17 <|
  (fitS setting half 2 15 91).cut iso2_1_18 <|
  (fitS setting half 2 15 91).cut iso2_1_19 <|
  (fitS setting half 2 15 91).cut iso2_1_20 <|
  (fitS setting half 2 15 91).cut iso2_1_21 <|
  (fitS setting half 2 15 91).cut iso2_1_22 <|
  (fitS setting half 2 15 91).cut iso2_1_23 <|
  (fitS setting half 2 15 91).cut iso2_1_24 <|
  (fitS setting half 2 15 91).cut iso2_1_25 <|
  (fitS setting half 2 15 91).cut iso2_1_26 <|
  (fitS setting half 2 15 91).cut iso2_1_27 <|
  (fitS setting half 2 15 91).cut iso2_1_28 <|
  (fitS setting half 2 15 91).cut iso2_1_29 <|
  (fitS setting half 2 15 91).stop iso2_1_30
theorem iso2_2 : IsolatedDead 2 13 12 [] 0 :=
  (fitS setting half 2 15 13).cut iso2_2_1 <|
  (fitS setting half 2 15 13).cut iso2_2_2 <|
  (fitS setting half 2 15 13).cut iso2_2_3 <|
  (fitS setting half 2 15 13).cut iso2_2_4 <|
  (fitS setting half 2 15 13).cut iso2_2_5 <|
  (fitS setting half 2 15 13).cut iso2_2_6 <|
  (fitS setting half 2 15 13).cut iso2_2_7 <|
  (fitS setting half 2 15 13).cut iso2_2_8 <|
  (fitS setting half 2 15 13).cut iso2_2_9 <|
  (fitS setting half 2 15 13).cut iso2_2_10 <|
  (fitS setting half 2 15 13).cut iso2_2_11 <|
  (fitS setting half 2 15 13).cut iso2_2_12 <|
  (fitS setting half 2 15 13).cut iso2_2_13 <|
  (fitS setting half 2 15 13).cut iso2_2_14 <|
  (fitS setting half 2 15 13).cut iso2_2_15 <|
  (fitS setting half 2 15 13).cut iso2_2_16 <|
  (fitS setting half 2 15 13).cut iso2_2_17 <|
  (fitS setting half 2 15 13).cut iso2_2_18 <|
  (fitS setting half 2 15 13).cut iso2_2_19 <|
  (fitS setting half 2 15 13).cut iso2_2_20 <|
  (fitS setting half 2 15 13).stop iso2_2_21
theorem iso2_3 : IsolatedDead 2 102 12 [] 0 :=
  (fitS setting half 2 15 102).cut iso2_3_1 <|
  (fitS setting half 2 15 102).cut iso2_3_2 <|
  (fitS setting half 2 15 102).cut iso2_3_3 <|
  (fitS setting half 2 15 102).cut iso2_3_4 <|
  (fitS setting half 2 15 102).cut iso2_3_5 <|
  (fitS setting half 2 15 102).cut iso2_3_6 <|
  (fitS setting half 2 15 102).cut iso2_3_7 <|
  (fitS setting half 2 15 102).cut iso2_3_8 <|
  (fitS setting half 2 15 102).cut iso2_3_9 <|
  (fitS setting half 2 15 102).cut iso2_3_10 <|
  (fitS setting half 2 15 102).cut iso2_3_11 <|
  (fitS setting half 2 15 102).cut iso2_3_12 <|
  (fitS setting half 2 15 102).cut iso2_3_13 <|
  (fitS setting half 2 15 102).cut iso2_3_14 <|
  (fitS setting half 2 15 102).cut iso2_3_15 <|
  (fitS setting half 2 15 102).cut iso2_3_16 <|
  (fitS setting half 2 15 102).cut iso2_3_17 <|
  (fitS setting half 2 15 102).stop iso2_3_18
theorem iso2_4 : IsolatedDead 2 57 12 [] 0 :=
  (fitS setting half 2 15 57).cut iso2_4_1 <|
  (fitS setting half 2 15 57).cut iso2_4_2 <|
  (fitS setting half 2 15 57).cut iso2_4_3 <|
  (fitS setting half 2 15 57).cut iso2_4_4 <|
  (fitS setting half 2 15 57).cut iso2_4_5 <|
  (fitS setting half 2 15 57).cut iso2_4_6 <|
  (fitS setting half 2 15 57).cut iso2_4_7 <|
  (fitS setting half 2 15 57).cut iso2_4_8 <|
  (fitS setting half 2 15 57).cut iso2_4_9 <|
  (fitS setting half 2 15 57).cut iso2_4_10 <|
  (fitS setting half 2 15 57).cut iso2_4_11 <|
  (fitS setting half 2 15 57).cut iso2_4_12 <|
  (fitS setting half 2 15 57).cut iso2_4_13 <|
  (fitS setting half 2 15 57).cut iso2_4_14 <|
  (fitS setting half 2 15 57).cut iso2_4_15 <|
  (fitS setting half 2 15 57).cut iso2_4_16 <|
  (fitS setting half 2 15 57).stop iso2_4_17
theorem iso2_5 : IsolatedDead 2 10 12 [] 0 :=
  (fitS setting half 2 15 10).cut iso2_5_1 <|
  (fitS setting half 2 15 10).cut iso2_5_2 <|
  (fitS setting half 2 15 10).cut iso2_5_3 <|
  (fitS setting half 2 15 10).cut iso2_5_4 <|
  (fitS setting half 2 15 10).cut iso2_5_5 <|
  (fitS setting half 2 15 10).cut iso2_5_6 <|
  (fitS setting half 2 15 10).cut iso2_5_7 <|
  (fitS setting half 2 15 10).cut iso2_5_8 <|
  (fitS setting half 2 15 10).cut iso2_5_9 <|
  (fitS setting half 2 15 10).stop iso2_5_10
theorem iso2_6 : IsolatedDead 2 82 12 [] 0 :=
  (fitS setting half 2 15 82).cut iso2_6_1 <|
  (fitS setting half 2 15 82).cut iso2_6_2 <|
  (fitS setting half 2 15 82).cut iso2_6_3 <|
  (fitS setting half 2 15 82).cut iso2_6_4 <|
  (fitS setting half 2 15 82).cut iso2_6_5 <|
  (fitS setting half 2 15 82).cut iso2_6_6 <|
  (fitS setting half 2 15 82).cut iso2_6_7 <|
  (fitS setting half 2 15 82).cut iso2_6_8 <|
  (fitS setting half 2 15 82).cut iso2_6_9 <|
  (fitS setting half 2 15 82).cut iso2_6_10 <|
  (fitS setting half 2 15 82).stop iso2_6_11
theorem iso2_7 : IsolatedDead 2 45 12 [] 0 :=
  (fitS setting half 2 15 45).cut iso2_7_1 <|
  (fitS setting half 2 15 45).cut iso2_7_2 <|
  (fitS setting half 2 15 45).cut iso2_7_3 <|
  (fitS setting half 2 15 45).cut iso2_7_4 <|
  (fitS setting half 2 15 45).cut iso2_7_5 <|
  (fitS setting half 2 15 45).cut iso2_7_6 <|
  (fitS setting half 2 15 45).cut iso2_7_7 <|
  (fitS setting half 2 15 45).stop iso2_7_8
theorem iso2_8 : IsolatedDead 2 99 12 [] 0 :=
  (fitS setting half 2 15 99).cut iso2_8_1 <|
  (fitS setting half 2 15 99).cut iso2_8_2 <|
  (fitS setting half 2 15 99).cut iso2_8_3 <|
  (fitS setting half 2 15 99).cut iso2_8_4 <|
  (fitS setting half 2 15 99).cut iso2_8_5 <|
  (fitS setting half 2 15 99).cut iso2_8_6 <|
  (fitS setting half 2 15 99).stop iso2_8_7
theorem iso2_9 : IsolatedDead 2 159 12 [] 0 :=
  (fitS setting half 2 15 159).cut iso2_9_1 <|
  (fitS setting half 2 15 159).cut iso2_9_2 <|
  (fitS setting half 2 15 159).cut iso2_9_3 <|
  (fitS setting half 2 15 159).stop iso2_9_4
theorem iso2_10 : IsolatedDead 2 38 12 [] 0 :=
  (fitS setting half 2 15 38).cut iso2_10_1 <|
  (fitS setting half 2 15 38).cut iso2_10_2 <|
  (fitS setting half 2 15 38).cut iso2_10_3 <|
  (fitS setting half 2 15 38).cut iso2_10_4 <|
  (fitS setting half 2 15 38).cut iso2_10_5 <|
  (fitS setting half 2 15 38).cut iso2_10_6 <|
  (fitS setting half 2 15 38).stop iso2_10_7
theorem iso2_11 : IsolatedDead 2 37 12 [] 0 :=
  (fitS setting half 2 15 37).cut iso2_11_1 <|
  (fitS setting half 2 15 37).cut iso2_11_2 <|
  (fitS setting half 2 15 37).cut iso2_11_3 <|
  (fitS setting half 2 15 37).stop iso2_11_4
theorem iso2_12 : IsolatedDead 2 60 12 [] 0 :=
  (fitS setting half 2 15 60).cut iso2_12_1 <|
  (fitS setting half 2 15 60).stop iso2_12_2
theorem iso2_13 : IsolatedDead 2 64 12 [] 0 :=
  (fitS setting half 2 15 64).cut iso2_13_1 <|
  (fitS setting half 2 15 64).cut iso2_13_2 <|
  (fitS setting half 2 15 64).stop iso2_13_3
theorem iso2_14 : IsolatedDead 2 22 12 [] 0 :=
  (fitS setting half 2 15 22).cut iso2_14_1 <|
  (fitS setting half 2 15 22).cut iso2_14_2 <|
  (fitS setting half 2 15 22).stop iso2_14_3
theorem iso2_15 : IsolatedDead 2 36 12 [] 0 :=
  (fitS setting half 2 15 36).cut iso2_15_1 <|
  (fitS setting half 2 15 36).cut iso2_15_2 <|
  (fitS setting half 2 15 36).stop iso2_15_3
theorem iso2_16 : IsolatedDead 2 4 12 [] 0 :=
  (fitS setting half 2 15 4).cut iso2_16_1 <|
  (fitS setting half 2 15 4).stop iso2_16_2
theorem iso2_17 : IsolatedDead 2 2 12 [] 0 :=
  (fitS setting half 2 15 2).cut iso2_17_1 <|
  (fitS setting half 2 15 2).stop iso2_17_2
theorem iso2_18 : IsolatedDead 2 146 12 [] 0 :=
  (fitS setting half 2 15 146).cut iso2_18_1 <|
  (fitS setting half 2 15 146).stop iso2_18_2
theorem iso2_19 : IsolatedDead 2 5 12 [] 0 :=
  (fitS setting half 2 15 5).cut iso2_19_1 <|
  (fitS setting half 2 15 5).stop iso2_19_2
theorem iso2_20 : IsolatedDead 2 6 12 [] 0 :=
  (fitS setting half 2 15 6).cut iso2_20_1 <|
  (fitS setting half 2 15 6).stop iso2_20_2
theorem iso2_21 : IsolatedDead 2 32 12 [] 0 :=
  (fitS setting half 2 15 32).cut iso2_21_1 <|
  (fitS setting half 2 15 32).stop iso2_21_2
theorem iso2_22 : IsolatedDead 2 35 12 [] 0 :=
  (fitS setting half 2 15 35).cut iso2_22_1 <|
  (fitS setting half 2 15 35).stop iso2_22_2
theorem iso2_23 : IsolatedDead 2 88 12 [] 0 :=
  (fitS setting half 2 15 88).cut iso2_23_1 <|
  (fitS setting half 2 15 88).stop iso2_23_2
theorem iso2_24 : IsolatedDead 2 17 12 [] 0 :=
  (fitS setting half 2 15 17).cut iso2_24_1 <|
  (fitS setting half 2 15 17).stop iso2_24_2
theorem iso2_25 : IsolatedDead 2 8 12 [] 0 :=
  (fitS setting half 2 15 8).cut iso2_25_1 <|
  (fitS setting half 2 15 8).stop iso2_25_2
theorem iso2_26 : IsolatedDead 2 43 12 [] 0 :=
  (fitS setting half 2 15 43).cut iso2_26_1 <|
  (fitS setting half 2 15 43).stop iso2_26_2
theorem iso2_27 : IsolatedDead 2 23 12 [] 0 :=
  (fitS setting half 2 15 23).cut iso2_27_1 <|
  (fitS setting half 2 15 23).stop iso2_27_2
theorem iso2_28 : IsolatedDead 2 78 12 [] 0 :=
  (fitS setting half 2 15 78).cut iso2_28_1 <|
  (fitS setting half 2 15 78).stop iso2_28_2
theorem iso2_29 : IsolatedDead 2 104 12 [] 0 :=
  (fitS setting half 2 15 104).cut iso2_29_1 <|
  (fitS setting half 2 15 104).stop iso2_29_2
theorem iso2_30 : IsolatedDead 2 20 12 [] 0 :=
  (fitS setting half 2 15 20).cut iso2_30_1 <|
  (fitS setting half 2 15 20).stop iso2_30_2
theorem iso2_31 : IsolatedDead 2 46 12 [] 0 :=
  (fitS setting half 2 15 46).cut iso2_31_1 <|
  (fitS setting half 2 15 46).stop iso2_31_2
theorem iso2_32 : IsolatedDead 2 25 12 [] 0 :=
  (fitS setting half 2 15 25).cut iso2_32_1 <|
  (fitS setting half 2 15 25).stop iso2_32_2
theorem iso3_0 : IsolatedDead 3 103 13 [] 0 :=
  (fitS setting half 3 16 103).cut iso3_0_1 <|
  (fitS setting half 3 16 103).cut iso3_0_2 <|
  (fitS setting half 3 16 103).cut iso3_0_3 <|
  (fitS setting half 3 16 103).cut iso3_0_4 <|
  (fitS setting half 3 16 103).cut iso3_0_5 <|
  (fitS setting half 3 16 103).cut iso3_0_6 <|
  (fitS setting half 3 16 103).cut iso3_0_7 <|
  (fitS setting half 3 16 103).cut iso3_0_8 <|
  (fitS setting half 3 16 103).cut iso3_0_9 <|
  (fitS setting half 3 16 103).cut iso3_0_10 <|
  (fitS setting half 3 16 103).cut iso3_0_11 <|
  (fitS setting half 3 16 103).cut iso3_0_12 <|
  (fitS setting half 3 16 103).cut iso3_0_13 <|
  (fitS setting half 3 16 103).cut iso3_0_14 <|
  (fitS setting half 3 16 103).cut iso3_0_15 <|
  (fitS setting half 3 16 103).cut iso3_0_16 <|
  (fitS setting half 3 16 103).cut iso3_0_17 <|
  (fitS setting half 3 16 103).cut iso3_0_18 <|
  (fitS setting half 3 16 103).cut iso3_0_19 <|
  (fitS setting half 3 16 103).cut iso3_0_20 <|
  (fitS setting half 3 16 103).cut iso3_0_21 <|
  (fitS setting half 3 16 103).cut iso3_0_22 <|
  (fitS setting half 3 16 103).cut iso3_0_23 <|
  (fitS setting half 3 16 103).cut iso3_0_24 <|
  (fitS setting half 3 16 103).cut iso3_0_25 <|
  (fitS setting half 3 16 103).cut iso3_0_26 <|
  (fitS setting half 3 16 103).cut iso3_0_27 <|
  (fitS setting half 3 16 103).cut iso3_0_28 <|
  (fitS setting half 3 16 103).cut iso3_0_29 <|
  (fitS setting half 3 16 103).cut iso3_0_30 <|
  (fitS setting half 3 16 103).cut iso3_0_31 <|
  (fitS setting half 3 16 103).cut iso3_0_32 <|
  (fitS setting half 3 16 103).stop iso3_0_33
theorem iso3_1 : IsolatedDead 3 91 13 [] 0 :=
  (fitS setting half 3 16 91).cut iso3_1_1 <|
  (fitS setting half 3 16 91).cut iso3_1_2 <|
  (fitS setting half 3 16 91).cut iso3_1_3 <|
  (fitS setting half 3 16 91).cut iso3_1_4 <|
  (fitS setting half 3 16 91).cut iso3_1_5 <|
  (fitS setting half 3 16 91).cut iso3_1_6 <|
  (fitS setting half 3 16 91).cut iso3_1_7 <|
  (fitS setting half 3 16 91).cut iso3_1_8 <|
  (fitS setting half 3 16 91).cut iso3_1_9 <|
  (fitS setting half 3 16 91).cut iso3_1_10 <|
  (fitS setting half 3 16 91).cut iso3_1_11 <|
  (fitS setting half 3 16 91).cut iso3_1_12 <|
  (fitS setting half 3 16 91).cut iso3_1_13 <|
  (fitS setting half 3 16 91).cut iso3_1_14 <|
  (fitS setting half 3 16 91).cut iso3_1_15 <|
  (fitS setting half 3 16 91).cut iso3_1_16 <|
  (fitS setting half 3 16 91).cut iso3_1_17 <|
  (fitS setting half 3 16 91).cut iso3_1_18 <|
  (fitS setting half 3 16 91).cut iso3_1_19 <|
  (fitS setting half 3 16 91).cut iso3_1_20 <|
  (fitS setting half 3 16 91).cut iso3_1_21 <|
  (fitS setting half 3 16 91).cut iso3_1_22 <|
  (fitS setting half 3 16 91).cut iso3_1_23 <|
  (fitS setting half 3 16 91).cut iso3_1_24 <|
  (fitS setting half 3 16 91).cut iso3_1_25 <|
  (fitS setting half 3 16 91).cut iso3_1_26 <|
  (fitS setting half 3 16 91).cut iso3_1_27 <|
  (fitS setting half 3 16 91).cut iso3_1_28 <|
  (fitS setting half 3 16 91).cut iso3_1_29 <|
  (fitS setting half 3 16 91).cut iso3_1_30 <|
  (fitS setting half 3 16 91).cut iso3_1_31 <|
  (fitS setting half 3 16 91).stop iso3_1_32
theorem iso3_2 : IsolatedDead 3 13 13 [] 0 :=
  (fitS setting half 3 16 13).cut iso3_2_1 <|
  (fitS setting half 3 16 13).cut iso3_2_2 <|
  (fitS setting half 3 16 13).cut iso3_2_3 <|
  (fitS setting half 3 16 13).cut iso3_2_4 <|
  (fitS setting half 3 16 13).cut iso3_2_5 <|
  (fitS setting half 3 16 13).cut iso3_2_6 <|
  (fitS setting half 3 16 13).cut iso3_2_7 <|
  (fitS setting half 3 16 13).cut iso3_2_8 <|
  (fitS setting half 3 16 13).cut iso3_2_9 <|
  (fitS setting half 3 16 13).cut iso3_2_10 <|
  (fitS setting half 3 16 13).cut iso3_2_11 <|
  (fitS setting half 3 16 13).cut iso3_2_12 <|
  (fitS setting half 3 16 13).cut iso3_2_13 <|
  (fitS setting half 3 16 13).cut iso3_2_14 <|
  (fitS setting half 3 16 13).cut iso3_2_15 <|
  (fitS setting half 3 16 13).cut iso3_2_16 <|
  (fitS setting half 3 16 13).cut iso3_2_17 <|
  (fitS setting half 3 16 13).cut iso3_2_18 <|
  (fitS setting half 3 16 13).cut iso3_2_19 <|
  (fitS setting half 3 16 13).cut iso3_2_20 <|
  (fitS setting half 3 16 13).cut iso3_2_21 <|
  (fitS setting half 3 16 13).cut iso3_2_22 <|
  (fitS setting half 3 16 13).cut iso3_2_23 <|
  (fitS setting half 3 16 13).stop iso3_2_24
theorem iso3_3 : IsolatedDead 3 102 13 [] 0 :=
  (fitS setting half 3 16 102).cut iso3_3_1 <|
  (fitS setting half 3 16 102).cut iso3_3_2 <|
  (fitS setting half 3 16 102).cut iso3_3_3 <|
  (fitS setting half 3 16 102).cut iso3_3_4 <|
  (fitS setting half 3 16 102).cut iso3_3_5 <|
  (fitS setting half 3 16 102).cut iso3_3_6 <|
  (fitS setting half 3 16 102).cut iso3_3_7 <|
  (fitS setting half 3 16 102).cut iso3_3_8 <|
  (fitS setting half 3 16 102).cut iso3_3_9 <|
  (fitS setting half 3 16 102).cut iso3_3_10 <|
  (fitS setting half 3 16 102).cut iso3_3_11 <|
  (fitS setting half 3 16 102).cut iso3_3_12 <|
  (fitS setting half 3 16 102).cut iso3_3_13 <|
  (fitS setting half 3 16 102).cut iso3_3_14 <|
  (fitS setting half 3 16 102).cut iso3_3_15 <|
  (fitS setting half 3 16 102).cut iso3_3_16 <|
  (fitS setting half 3 16 102).cut iso3_3_17 <|
  (fitS setting half 3 16 102).cut iso3_3_18 <|
  (fitS setting half 3 16 102).cut iso3_3_19 <|
  (fitS setting half 3 16 102).stop iso3_3_20
theorem iso3_4 : IsolatedDead 3 57 13 [] 0 :=
  (fitS setting half 3 16 57).cut iso3_4_1 <|
  (fitS setting half 3 16 57).cut iso3_4_2 <|
  (fitS setting half 3 16 57).cut iso3_4_3 <|
  (fitS setting half 3 16 57).cut iso3_4_4 <|
  (fitS setting half 3 16 57).cut iso3_4_5 <|
  (fitS setting half 3 16 57).cut iso3_4_6 <|
  (fitS setting half 3 16 57).cut iso3_4_7 <|
  (fitS setting half 3 16 57).cut iso3_4_8 <|
  (fitS setting half 3 16 57).cut iso3_4_9 <|
  (fitS setting half 3 16 57).cut iso3_4_10 <|
  (fitS setting half 3 16 57).cut iso3_4_11 <|
  (fitS setting half 3 16 57).cut iso3_4_12 <|
  (fitS setting half 3 16 57).cut iso3_4_13 <|
  (fitS setting half 3 16 57).cut iso3_4_14 <|
  (fitS setting half 3 16 57).cut iso3_4_15 <|
  (fitS setting half 3 16 57).cut iso3_4_16 <|
  (fitS setting half 3 16 57).cut iso3_4_17 <|
  (fitS setting half 3 16 57).cut iso3_4_18 <|
  (fitS setting half 3 16 57).cut iso3_4_19 <|
  (fitS setting half 3 16 57).cut iso3_4_20 <|
  (fitS setting half 3 16 57).stop iso3_4_21
theorem iso3_5 : IsolatedDead 3 10 13 [] 0 :=
  (fitS setting half 3 16 10).cut iso3_5_1 <|
  (fitS setting half 3 16 10).cut iso3_5_2 <|
  (fitS setting half 3 16 10).cut iso3_5_3 <|
  (fitS setting half 3 16 10).cut iso3_5_4 <|
  (fitS setting half 3 16 10).cut iso3_5_5 <|
  (fitS setting half 3 16 10).cut iso3_5_6 <|
  (fitS setting half 3 16 10).cut iso3_5_7 <|
  (fitS setting half 3 16 10).cut iso3_5_8 <|
  (fitS setting half 3 16 10).cut iso3_5_9 <|
  (fitS setting half 3 16 10).cut iso3_5_10 <|
  (fitS setting half 3 16 10).cut iso3_5_11 <|
  (fitS setting half 3 16 10).cut iso3_5_12 <|
  (fitS setting half 3 16 10).stop iso3_5_13
theorem iso3_6 : IsolatedDead 3 82 13 [] 0 :=
  (fitS setting half 3 16 82).cut iso3_6_1 <|
  (fitS setting half 3 16 82).cut iso3_6_2 <|
  (fitS setting half 3 16 82).cut iso3_6_3 <|
  (fitS setting half 3 16 82).cut iso3_6_4 <|
  (fitS setting half 3 16 82).cut iso3_6_5 <|
  (fitS setting half 3 16 82).cut iso3_6_6 <|
  (fitS setting half 3 16 82).cut iso3_6_7 <|
  (fitS setting half 3 16 82).cut iso3_6_8 <|
  (fitS setting half 3 16 82).cut iso3_6_9 <|
  (fitS setting half 3 16 82).cut iso3_6_10 <|
  (fitS setting half 3 16 82).cut iso3_6_11 <|
  (fitS setting half 3 16 82).cut iso3_6_12 <|
  (fitS setting half 3 16 82).cut iso3_6_13 <|
  (fitS setting half 3 16 82).stop iso3_6_14
theorem iso3_7 : IsolatedDead 3 45 13 [] 0 :=
  (fitS setting half 3 16 45).cut iso3_7_1 <|
  (fitS setting half 3 16 45).cut iso3_7_2 <|
  (fitS setting half 3 16 45).cut iso3_7_3 <|
  (fitS setting half 3 16 45).cut iso3_7_4 <|
  (fitS setting half 3 16 45).cut iso3_7_5 <|
  (fitS setting half 3 16 45).cut iso3_7_6 <|
  (fitS setting half 3 16 45).cut iso3_7_7 <|
  (fitS setting half 3 16 45).cut iso3_7_8 <|
  (fitS setting half 3 16 45).cut iso3_7_9 <|
  (fitS setting half 3 16 45).cut iso3_7_10 <|
  (fitS setting half 3 16 45).cut iso3_7_11 <|
  (fitS setting half 3 16 45).stop iso3_7_12
theorem iso3_8 : IsolatedDead 3 99 13 [] 0 :=
  (fitS setting half 3 16 99).cut iso3_8_1 <|
  (fitS setting half 3 16 99).cut iso3_8_2 <|
  (fitS setting half 3 16 99).cut iso3_8_3 <|
  (fitS setting half 3 16 99).cut iso3_8_4 <|
  (fitS setting half 3 16 99).cut iso3_8_5 <|
  (fitS setting half 3 16 99).cut iso3_8_6 <|
  (fitS setting half 3 16 99).cut iso3_8_7 <|
  (fitS setting half 3 16 99).cut iso3_8_8 <|
  (fitS setting half 3 16 99).cut iso3_8_9 <|
  (fitS setting half 3 16 99).stop iso3_8_10
theorem iso3_9 : IsolatedDead 3 159 13 [] 0 :=
  (fitS setting half 3 16 159).cut iso3_9_1 <|
  (fitS setting half 3 16 159).cut iso3_9_2 <|
  (fitS setting half 3 16 159).cut iso3_9_3 <|
  (fitS setting half 3 16 159).cut iso3_9_4 <|
  (fitS setting half 3 16 159).cut iso3_9_5 <|
  (fitS setting half 3 16 159).cut iso3_9_6 <|
  (fitS setting half 3 16 159).cut iso3_9_7 <|
  (fitS setting half 3 16 159).stop iso3_9_8
theorem iso3_10 : IsolatedDead 3 38 13 [] 0 :=
  (fitS setting half 3 16 38).cut iso3_10_1 <|
  (fitS setting half 3 16 38).cut iso3_10_2 <|
  (fitS setting half 3 16 38).cut iso3_10_3 <|
  (fitS setting half 3 16 38).cut iso3_10_4 <|
  (fitS setting half 3 16 38).cut iso3_10_5 <|
  (fitS setting half 3 16 38).cut iso3_10_6 <|
  (fitS setting half 3 16 38).cut iso3_10_7 <|
  (fitS setting half 3 16 38).cut iso3_10_8 <|
  (fitS setting half 3 16 38).cut iso3_10_9 <|
  (fitS setting half 3 16 38).cut iso3_10_10 <|
  (fitS setting half 3 16 38).stop iso3_10_11
theorem iso3_11 : IsolatedDead 3 37 13 [] 0 :=
  (fitS setting half 3 16 37).cut iso3_11_1 <|
  (fitS setting half 3 16 37).cut iso3_11_2 <|
  (fitS setting half 3 16 37).cut iso3_11_3 <|
  (fitS setting half 3 16 37).cut iso3_11_4 <|
  (fitS setting half 3 16 37).cut iso3_11_5 <|
  (fitS setting half 3 16 37).cut iso3_11_6 <|
  (fitS setting half 3 16 37).stop iso3_11_7
theorem iso3_12 : IsolatedDead 3 60 13 [] 0 :=
  (fitS setting half 3 16 60).cut iso3_12_1 <|
  (fitS setting half 3 16 60).cut iso3_12_2 <|
  (fitS setting half 3 16 60).cut iso3_12_3 <|
  (fitS setting half 3 16 60).stop iso3_12_4
theorem iso3_13 : IsolatedDead 3 64 13 [] 0 :=
  (fitS setting half 3 16 64).cut iso3_13_1 <|
  (fitS setting half 3 16 64).cut iso3_13_2 <|
  (fitS setting half 3 16 64).cut iso3_13_3 <|
  (fitS setting half 3 16 64).cut iso3_13_4 <|
  (fitS setting half 3 16 64).cut iso3_13_5 <|
  (fitS setting half 3 16 64).stop iso3_13_6
theorem iso3_14 : IsolatedDead 3 22 13 [] 0 :=
  (fitS setting half 3 16 22).cut iso3_14_1 <|
  (fitS setting half 3 16 22).cut iso3_14_2 <|
  (fitS setting half 3 16 22).cut iso3_14_3 <|
  (fitS setting half 3 16 22).cut iso3_14_4 <|
  (fitS setting half 3 16 22).stop iso3_14_5
theorem iso3_15 : IsolatedDead 3 36 13 [] 0 :=
  (fitS setting half 3 16 36).cut iso3_15_1 <|
  (fitS setting half 3 16 36).cut iso3_15_2 <|
  (fitS setting half 3 16 36).cut iso3_15_3 <|
  (fitS setting half 3 16 36).cut iso3_15_4 <|
  (fitS setting half 3 16 36).cut iso3_15_5 <|
  (fitS setting half 3 16 36).stop iso3_15_6
theorem iso3_16 : IsolatedDead 3 4 13 [] 0 :=
  (fitS setting half 3 16 4).cut iso3_16_1 <|
  (fitS setting half 3 16 4).cut iso3_16_2 <|
  (fitS setting half 3 16 4).stop iso3_16_3
theorem iso3_17 : IsolatedDead 3 2 13 [] 0 :=
  (fitS setting half 3 16 2).cut iso3_17_1 <|
  (fitS setting half 3 16 2).cut iso3_17_2 <|
  (fitS setting half 3 16 2).stop iso3_17_3
theorem iso3_18 : IsolatedDead 3 146 13 [] 0 :=
  (fitS setting half 3 16 146).cut iso3_18_1 <|
  (fitS setting half 3 16 146).cut iso3_18_2 <|
  (fitS setting half 3 16 146).stop iso3_18_3
theorem iso3_19 : IsolatedDead 3 5 13 [] 0 :=
  (fitS setting half 3 16 5).cut iso3_19_1 <|
  (fitS setting half 3 16 5).cut iso3_19_2 <|
  (fitS setting half 3 16 5).cut iso3_19_3 <|
  (fitS setting half 3 16 5).cut iso3_19_4 <|
  (fitS setting half 3 16 5).stop iso3_19_5
theorem iso3_20 : IsolatedDead 3 6 13 [] 0 :=
  (fitS setting half 3 16 6).cut iso3_20_1 <|
  (fitS setting half 3 16 6).stop iso3_20_2
theorem iso3_21 : IsolatedDead 3 32 13 [] 0 :=
  (fitS setting half 3 16 32).cut iso3_21_1 <|
  (fitS setting half 3 16 32).stop iso3_21_2
theorem iso3_22 : IsolatedDead 3 35 13 [] 0 :=
  (fitS setting half 3 16 35).cut iso3_22_1 <|
  (fitS setting half 3 16 35).stop iso3_22_2
theorem iso3_23 : IsolatedDead 3 88 13 [] 0 :=
  (fitS setting half 3 16 88).cut iso3_23_1 <|
  (fitS setting half 3 16 88).cut iso3_23_2 <|
  (fitS setting half 3 16 88).stop iso3_23_3
theorem iso3_24 : IsolatedDead 3 17 13 [] 0 :=
  (fitS setting half 3 16 17).cut iso3_24_1 <|
  (fitS setting half 3 16 17).cut iso3_24_2 <|
  (fitS setting half 3 16 17).stop iso3_24_3
theorem iso3_25 : IsolatedDead 3 8 13 [] 0 :=
  (fitS setting half 3 16 8).cut iso3_25_1 <|
  (fitS setting half 3 16 8).stop iso3_25_2
theorem iso3_26 : IsolatedDead 3 43 13 [] 0 :=
  (fitS setting half 3 16 43).cut iso3_26_1 <|
  (fitS setting half 3 16 43).stop iso3_26_2
theorem iso3_27 : IsolatedDead 3 23 13 [] 0 :=
  (fitS setting half 3 16 23).cut iso3_27_1 <|
  (fitS setting half 3 16 23).stop iso3_27_2
theorem iso3_28 : IsolatedDead 3 78 13 [] 0 :=
  (fitS setting half 3 16 78).cut iso3_28_1 <|
  (fitS setting half 3 16 78).stop iso3_28_2
theorem iso3_29 : IsolatedDead 3 104 13 [] 0 :=
  (fitS setting half 3 16 104).cut iso3_29_1 <|
  (fitS setting half 3 16 104).stop iso3_29_2
theorem iso3_30 : IsolatedDead 3 20 13 [] 0 :=
  (fitS setting half 3 16 20).cut iso3_30_1 <|
  (fitS setting half 3 16 20).stop iso3_30_2
theorem iso3_31 : IsolatedDead 3 46 13 [] 0 :=
  (fitS setting half 3 16 46).cut iso3_31_1 <|
  (fitS setting half 3 16 46).stop iso3_31_2
theorem iso3_32 : IsolatedDead 3 25 13 [] 0 :=
  (fitS setting half 3 16 25).cut iso3_32_1 <|
  (fitS setting half 3 16 25).stop iso3_32_2
theorem iso4_0 : IsolatedDead 4 103 14 [] 0 :=
  (fitS setting half 4 17 103).cut iso4_0_1 <|
  (fitS setting half 4 17 103).cut iso4_0_2 <|
  (fitS setting half 4 17 103).cut iso4_0_3 <|
  (fitS setting half 4 17 103).cut iso4_0_4 <|
  (fitS setting half 4 17 103).cut iso4_0_5 <|
  (fitS setting half 4 17 103).cut iso4_0_6 <|
  (fitS setting half 4 17 103).cut iso4_0_7 <|
  (fitS setting half 4 17 103).cut iso4_0_8 <|
  (fitS setting half 4 17 103).cut iso4_0_9 <|
  (fitS setting half 4 17 103).cut iso4_0_10 <|
  (fitS setting half 4 17 103).cut iso4_0_11 <|
  (fitS setting half 4 17 103).cut iso4_0_12 <|
  (fitS setting half 4 17 103).cut iso4_0_13 <|
  (fitS setting half 4 17 103).cut iso4_0_14 <|
  (fitS setting half 4 17 103).cut iso4_0_15 <|
  (fitS setting half 4 17 103).cut iso4_0_16 <|
  (fitS setting half 4 17 103).cut iso4_0_17 <|
  (fitS setting half 4 17 103).stop iso4_0_18
theorem iso4_1 : IsolatedDead 4 91 14 [] 0 :=
  (fitS setting half 4 17 91).cut iso4_1_1 <|
  (fitS setting half 4 17 91).cut iso4_1_2 <|
  (fitS setting half 4 17 91).cut iso4_1_3 <|
  (fitS setting half 4 17 91).cut iso4_1_4 <|
  (fitS setting half 4 17 91).cut iso4_1_5 <|
  (fitS setting half 4 17 91).cut iso4_1_6 <|
  (fitS setting half 4 17 91).cut iso4_1_7 <|
  (fitS setting half 4 17 91).cut iso4_1_8 <|
  (fitS setting half 4 17 91).cut iso4_1_9 <|
  (fitS setting half 4 17 91).cut iso4_1_10 <|
  (fitS setting half 4 17 91).cut iso4_1_11 <|
  (fitS setting half 4 17 91).cut iso4_1_12 <|
  (fitS setting half 4 17 91).cut iso4_1_13 <|
  (fitS setting half 4 17 91).cut iso4_1_14 <|
  (fitS setting half 4 17 91).cut iso4_1_15 <|
  (fitS setting half 4 17 91).cut iso4_1_16 <|
  (fitS setting half 4 17 91).stop iso4_1_17
theorem iso4_2 : IsolatedDead 4 13 14 [] 0 :=
  (fitS setting half 4 17 13).cut iso4_2_1 <|
  (fitS setting half 4 17 13).cut iso4_2_2 <|
  (fitS setting half 4 17 13).cut iso4_2_3 <|
  (fitS setting half 4 17 13).cut iso4_2_4 <|
  (fitS setting half 4 17 13).cut iso4_2_5 <|
  (fitS setting half 4 17 13).cut iso4_2_6 <|
  (fitS setting half 4 17 13).cut iso4_2_7 <|
  (fitS setting half 4 17 13).cut iso4_2_8 <|
  (fitS setting half 4 17 13).cut iso4_2_9 <|
  (fitS setting half 4 17 13).cut iso4_2_10 <|
  (fitS setting half 4 17 13).cut iso4_2_11 <|
  (fitS setting half 4 17 13).stop iso4_2_12
theorem iso4_3 : IsolatedDead 4 102 14 [] 0 :=
  (fitS setting half 4 17 102).cut iso4_3_1 <|
  (fitS setting half 4 17 102).cut iso4_3_2 <|
  (fitS setting half 4 17 102).cut iso4_3_3 <|
  (fitS setting half 4 17 102).cut iso4_3_4 <|
  (fitS setting half 4 17 102).cut iso4_3_5 <|
  (fitS setting half 4 17 102).cut iso4_3_6 <|
  (fitS setting half 4 17 102).cut iso4_3_7 <|
  (fitS setting half 4 17 102).cut iso4_3_8 <|
  (fitS setting half 4 17 102).cut iso4_3_9 <|
  (fitS setting half 4 17 102).cut iso4_3_10 <|
  (fitS setting half 4 17 102).stop iso4_3_11
theorem iso4_4 : IsolatedDead 4 57 14 [] 0 :=
  (fitS setting half 4 17 57).cut iso4_4_1 <|
  (fitS setting half 4 17 57).cut iso4_4_2 <|
  (fitS setting half 4 17 57).cut iso4_4_3 <|
  (fitS setting half 4 17 57).cut iso4_4_4 <|
  (fitS setting half 4 17 57).cut iso4_4_5 <|
  (fitS setting half 4 17 57).cut iso4_4_6 <|
  (fitS setting half 4 17 57).cut iso4_4_7 <|
  (fitS setting half 4 17 57).cut iso4_4_8 <|
  (fitS setting half 4 17 57).cut iso4_4_9 <|
  (fitS setting half 4 17 57).cut iso4_4_10 <|
  (fitS setting half 4 17 57).stop iso4_4_11
theorem iso4_5 : IsolatedDead 4 10 14 [] 0 :=
  (fitS setting half 4 17 10).cut iso4_5_1 <|
  (fitS setting half 4 17 10).cut iso4_5_2 <|
  (fitS setting half 4 17 10).cut iso4_5_3 <|
  (fitS setting half 4 17 10).cut iso4_5_4 <|
  (fitS setting half 4 17 10).cut iso4_5_5 <|
  (fitS setting half 4 17 10).cut iso4_5_6 <|
  (fitS setting half 4 17 10).stop iso4_5_7
theorem iso4_6 : IsolatedDead 4 82 14 [] 0 :=
  (fitS setting half 4 17 82).cut iso4_6_1 <|
  (fitS setting half 4 17 82).cut iso4_6_2 <|
  (fitS setting half 4 17 82).cut iso4_6_3 <|
  (fitS setting half 4 17 82).cut iso4_6_4 <|
  (fitS setting half 4 17 82).cut iso4_6_5 <|
  (fitS setting half 4 17 82).cut iso4_6_6 <|
  (fitS setting half 4 17 82).cut iso4_6_7 <|
  (fitS setting half 4 17 82).stop iso4_6_8
theorem iso4_7 : IsolatedDead 4 45 14 [] 0 :=
  (fitS setting half 4 17 45).cut iso4_7_1 <|
  (fitS setting half 4 17 45).cut iso4_7_2 <|
  (fitS setting half 4 17 45).cut iso4_7_3 <|
  (fitS setting half 4 17 45).cut iso4_7_4 <|
  (fitS setting half 4 17 45).cut iso4_7_5 <|
  (fitS setting half 4 17 45).cut iso4_7_6 <|
  (fitS setting half 4 17 45).stop iso4_7_7
theorem iso4_8 : IsolatedDead 4 99 14 [] 0 :=
  (fitS setting half 4 17 99).cut iso4_8_1 <|
  (fitS setting half 4 17 99).cut iso4_8_2 <|
  (fitS setting half 4 17 99).cut iso4_8_3 <|
  (fitS setting half 4 17 99).cut iso4_8_4 <|
  (fitS setting half 4 17 99).cut iso4_8_5 <|
  (fitS setting half 4 17 99).stop iso4_8_6
theorem iso4_9 : IsolatedDead 4 159 14 [] 0 :=
  (fitS setting half 4 17 159).cut iso4_9_1 <|
  (fitS setting half 4 17 159).cut iso4_9_2 <|
  (fitS setting half 4 17 159).cut iso4_9_3 <|
  (fitS setting half 4 17 159).cut iso4_9_4 <|
  (fitS setting half 4 17 159).stop iso4_9_5
theorem iso4_10 : IsolatedDead 4 38 14 [] 0 :=
  (fitS setting half 4 17 38).cut iso4_10_1 <|
  (fitS setting half 4 17 38).cut iso4_10_2 <|
  (fitS setting half 4 17 38).cut iso4_10_3 <|
  (fitS setting half 4 17 38).cut iso4_10_4 <|
  (fitS setting half 4 17 38).cut iso4_10_5 <|
  (fitS setting half 4 17 38).stop iso4_10_6
theorem iso4_11 : IsolatedDead 4 37 14 [] 0 :=
  (fitS setting half 4 17 37).cut iso4_11_1 <|
  (fitS setting half 4 17 37).cut iso4_11_2 <|
  (fitS setting half 4 17 37).cut iso4_11_3 <|
  (fitS setting half 4 17 37).stop iso4_11_4
theorem iso4_12 : IsolatedDead 4 60 14 [] 0 :=
  (fitS setting half 4 17 60).cut iso4_12_1 <|
  (fitS setting half 4 17 60).cut iso4_12_2 <|
  (fitS setting half 4 17 60).stop iso4_12_3
theorem iso4_13 : IsolatedDead 4 64 14 [] 0 :=
  (fitS setting half 4 17 64).cut iso4_13_1 <|
  (fitS setting half 4 17 64).cut iso4_13_2 <|
  (fitS setting half 4 17 64).cut iso4_13_3 <|
  (fitS setting half 4 17 64).stop iso4_13_4
theorem iso4_14 : IsolatedDead 4 22 14 [] 0 :=
  (fitS setting half 4 17 22).cut iso4_14_1 <|
  (fitS setting half 4 17 22).cut iso4_14_2 <|
  (fitS setting half 4 17 22).stop iso4_14_3
theorem iso4_15 : IsolatedDead 4 36 14 [] 0 :=
  (fitS setting half 4 17 36).cut iso4_15_1 <|
  (fitS setting half 4 17 36).cut iso4_15_2 <|
  (fitS setting half 4 17 36).cut iso4_15_3 <|
  (fitS setting half 4 17 36).stop iso4_15_4
theorem iso4_16 : IsolatedDead 4 4 14 [] 0 :=
  (fitS setting half 4 17 4).cut iso4_16_1 <|
  (fitS setting half 4 17 4).stop iso4_16_2
theorem iso4_17 : IsolatedDead 4 2 14 [] 0 :=
  (fitS setting half 4 17 2).cut iso4_17_1 <|
  (fitS setting half 4 17 2).stop iso4_17_2
theorem iso4_18 : IsolatedDead 4 146 14 [] 0 :=
  (fitS setting half 4 17 146).cut iso4_18_1 <|
  (fitS setting half 4 17 146).stop iso4_18_2
theorem iso4_19 : IsolatedDead 4 5 14 [] 0 :=
  (fitS setting half 4 17 5).cut iso4_19_1 <|
  (fitS setting half 4 17 5).cut iso4_19_2 <|
  (fitS setting half 4 17 5).stop iso4_19_3
theorem iso4_20 : IsolatedDead 4 6 14 [] 0 :=
  (fitS setting half 4 17 6).cut iso4_20_1 <|
  (fitS setting half 4 17 6).stop iso4_20_2
theorem iso4_21 : IsolatedDead 4 32 14 [] 0 :=
  (fitS setting half 4 17 32).cut iso4_21_1 <|
  (fitS setting half 4 17 32).stop iso4_21_2
theorem iso4_22 : IsolatedDead 4 35 14 [] 0 :=
  (fitS setting half 4 17 35).cut iso4_22_1 <|
  (fitS setting half 4 17 35).stop iso4_22_2
theorem iso4_23 : IsolatedDead 4 88 14 [] 0 :=
  (fitS setting half 4 17 88).cut iso4_23_1 <|
  (fitS setting half 4 17 88).stop iso4_23_2
theorem iso4_24 : IsolatedDead 4 17 14 [] 0 :=
  (fitS setting half 4 17 17).cut iso4_24_1 <|
  (fitS setting half 4 17 17).stop iso4_24_2
theorem iso4_25 : IsolatedDead 4 8 14 [] 0 :=
  (fitS setting half 4 17 8).cut iso4_25_1 <|
  (fitS setting half 4 17 8).stop iso4_25_2
theorem iso4_26 : IsolatedDead 4 43 14 [] 0 :=
  (fitS setting half 4 17 43).cut iso4_26_1 <|
  (fitS setting half 4 17 43).stop iso4_26_2
theorem iso4_27 : IsolatedDead 4 23 14 [] 0 :=
  (fitS setting half 4 17 23).cut iso4_27_1 <|
  (fitS setting half 4 17 23).stop iso4_27_2
theorem iso4_28 : IsolatedDead 4 78 14 [] 0 :=
  (fitS setting half 4 17 78).cut iso4_28_1 <|
  (fitS setting half 4 17 78).stop iso4_28_2
theorem iso4_29 : IsolatedDead 4 104 14 [] 0 :=
  (fitS setting half 4 17 104).cut iso4_29_1 <|
  (fitS setting half 4 17 104).stop iso4_29_2
theorem iso4_30 : IsolatedDead 4 20 14 [] 0 :=
  (fitS setting half 4 17 20).cut iso4_30_1 <|
  (fitS setting half 4 17 20).stop iso4_30_2
theorem iso4_31 : IsolatedDead 4 46 14 [] 0 :=
  (fitS setting half 4 17 46).cut iso4_31_1 <|
  (fitS setting half 4 17 46).stop iso4_31_2
theorem iso4_32 : IsolatedDead 4 25 14 [] 0 :=
  (fitS setting half 4 17 25).cut iso4_32_1 <|
  (fitS setting half 4 17 25).stop iso4_32_2
theorem clique_at_10_dead : CliqueDead 7 [10] 0 :=
  (goodK setting).cut clique_6 <|
  (goodK setting).cut clique_7 <|
  (goodK setting).stop clique_8
theorem clique_at_14_dead : CliqueDead 7 [14] 0 :=
  (goodK setting).cut clique_10 <|
  (goodK setting).cut clique_11 <|
  (goodK setting).stop clique_12
theorem clique_dead : CliqueDead 8 [] 0 :=
  (goodK setting).cut clique_1 <|
  (goodK setting).cut clique_2 <|
  (goodK setting).cut clique_3 <|
  (goodK setting).cut clique_4 <|
  (goodK setting).cut clique_5 <|
  (goodK setting).point (path := []) clique_at_10_dead <|
  (goodK setting).cut clique_9 <|
  (goodK setting).point (path := []) clique_at_14_dead <|
  (goodK setting).cut clique_13 <|
  (goodK setting).cut clique_14 <|
  (goodK setting).cut clique_15 <|
  (goodK setting).cut clique_16 <|
  (goodK setting).cut clique_17 <|
  (goodK setting).cut clique_18 <|
  (goodK setting).cut clique_19 <|
  (goodK setting).cut clique_20 <|
  (goodK setting).cut clique_21 <|
  (goodK setting).cut clique_22 <|
  (goodK setting).cut clique_23 <|
  (goodK setting).cut clique_24 <|
  (goodK setting).cut clique_25 <|
  (goodK setting).cut clique_26 <|
  (goodK setting).cut clique_27 <|
  (goodK setting).cut clique_28 <|
  (goodK setting).cut clique_29 <|
  (goodK setting).cut clique_30 <|
  (goodK setting).cut clique_31 <|
  (goodK setting).cut clique_32 <|
  (goodK setting).cut clique_33 <|
  (goodK setting).cut clique_34 <|
  (goodK setting).cut clique_35 <|
  (goodK setting).cut clique_36 <|
  (goodK setting).cut clique_37 <|
  (goodK setting).cut clique_38 <|
  (goodK setting).cut clique_39 <|
  (goodK setting).cut clique_40 <|
  (goodK setting).cut clique_41 <|
  (goodK setting).cut clique_42 <|
  (goodK setting).cut clique_43 <|
  (goodK setting).cut clique_44 <|
  (goodK setting).cut clique_45 <|
  (goodK setting).cut clique_46 <|
  (goodK setting).cut clique_47 <|
  (goodK setting).cut clique_48 <|
  (goodK setting).cut clique_49 <|
  (goodK setting).cut clique_50 <|
  (goodK setting).cut clique_51 <|
  (goodK setting).cut clique_52 <|
  (goodK setting).cut clique_53 <|
  (goodK setting).cut clique_54 <|
  (goodK setting).cut clique_55 <|
  (goodK setting).cut clique_56 <|
  (goodK setting).cut clique_57 <|
  (goodK setting).cut clique_58 <|
  (goodK setting).cut clique_59 <|
  (goodK setting).cut clique_60 <|
  (goodK setting).cut clique_61 <|
  (goodK setting).stop clique_62
theorem pair_0 : NextPairDead 135 15 [] 0 :=
  (goodQ setting half2 135).cutY pair_0_1 <|
  ColdY.none
theorem pair_1 : NextPairDead 23 15 [] 0 :=
  (goodQ setting half2 23).cutY pair_1_1 <|
  ColdY.none
theorem pair_2 : NextPairDead 87 15 [] 0 :=
  (goodQ setting half2 87).cutY pair_2_1 <|
  ColdY.none
theorem pair_3 : NextPairDead 182 15 [] 0 :=
  (goodQ setting half2 182).cutY pair_3_1 <|
  ColdY.none
theorem pair_4 : NextPairDead 140 15 [] 0 :=
  (goodQ setting half2 140).cutY pair_4_1 <|
  ColdY.none
theorem pair_5 : NextPairDead 109 15 [] 0 :=
  (goodQ setting half2 109).cutY pair_5_1 <|
  ColdY.none
theorem pair_6 : NextPairDead 43 15 [] 0 :=
  (goodQ setting half2 43).cutY pair_6_1 <|
  ColdY.none
theorem pair_7 : NextPairDead 47 15 [] 0 :=
  (goodQ setting half2 47).cutY pair_7_1 <|
  ColdY.none
theorem pair_8 : NextPairDead 62 15 [] 0 :=
  (goodQ setting half2 62).cutY pair_8_1 <|
  ColdY.none
theorem pair_9 : NextPairDead 108 15 [] 0 :=
  (goodQ setting half2 108).cutY pair_9_1 <|
  ColdY.none
theorem pair_10 : NextPairDead 93 15 [] 0 :=
  (goodQ setting half2 93).cutY pair_10_1 <|
  ColdY.none
theorem pair_11 : NextPairDead 95 15 [] 0 :=
  (goodQ setting half2 95).cutY pair_11_1 <|
  ColdY.none
theorem pair_12 : NextPairDead 59 15 [] 0 :=
  (goodQ setting half2 59).cutY pair_12_1 <|
  ColdY.none
theorem pair_13 : NextPairDead 97 15 [] 0 :=
  (goodQ setting half2 97).cutY pair_13_1 <|
  ColdY.none
theorem pair_14 : NextPairDead 172 15 [] 0 :=
  (goodQ setting half2 172).cutY pair_14_1 <|
  ColdY.none
theorem pair_15 : NextPairDead 88 15 [] 0 :=
  (goodQ setting half2 88).cutY pair_15_1 <|
  ColdY.none
theorem pair_16 : NextPairDead 104 15 [] 0 :=
  (goodQ setting half2 104).cutY pair_16_1 <|
  ColdY.none
theorem pair_17 : NextPairDead 184 15 [] 0 :=
  (goodQ setting half2 184).cutY pair_17_1 <|
  ColdY.none
theorem pair_18 : NextPairDead 120 15 [] 0 :=
  (goodQ setting half2 120).cutY pair_18_1 <|
  ColdY.none
theorem pair_19 : NextPairDead 190 15 [] 0 :=
  (goodQ setting half2 190).cutY pair_19_1 <|
  ColdY.none
theorem pair_20 : NextPairDead 175 15 [] 0 :=
  (goodQ setting half2 175).cutY pair_20_1 <|
  ColdY.none
theorem pair_21 : NextPairDead 32 15 [] 0 :=
  (goodQ setting half2 32).cutY pair_21_1 <|
  ColdY.none
theorem pair_22 : NextPairDead 17 15 [] 0 :=
  (goodQ setting half2 17).cutY pair_22_1 <|
  ColdY.none
theorem pair_23 : NextPairDead 132 15 [] 0 :=
  (goodQ setting half2 132).cutY pair_23_1 <|
  ColdY.none
theorem pair_24 : NextPairDead 58 15 [] 0 :=
  (goodQ setting half2 58).cutY pair_24_1 <|
  ColdY.none
theorem pair_25 : NextPairDead 25 15 [] 0 :=
  (goodQ setting half2 25).cutY pair_25_1 <|
  ColdY.none
theorem pair_26 : NextPairDead 143 15 [] 0 :=
  (goodQ setting half2 143).cutY pair_26_1 <|
  ColdY.none
theorem pair_27 : NextPairDead 78 15 [] 0 :=
  (goodQ setting half2 78).cutY pair_27_1 <|
  ColdY.none
theorem pair_28 : NextPairDead 128 15 [] 0 :=
  (goodQ setting half2 128).cutY pair_28_1 <|
  ColdY.none
theorem pair_29 : NextPairDead 86 15 [] 0 :=
  (goodQ setting half2 86).cutY pair_29_1 <|
  ColdY.none
theorem pair_30 : NextPairDead 98 15 [] 0 :=
  (goodQ setting half2 98).cutY pair_30_1 <|
  ColdY.none
theorem pair_31 : NextPairDead 137 15 [] 0 :=
  (goodQ setting half2 137).cutY pair_31_1 <|
  ColdY.none
theorem pair_32 : NextPairDead 8 15 [] 0 :=
  (goodQ setting half2 8).cutY pair_32_1 <|
  ColdY.none
theorem pair_33 : NextPairDead 5 15 [] 0 :=
  (goodQ setting half2 5).cutY pair_33_1 <|
  ColdY.none
theorem pair_34 : NextPairDead 4 15 [] 0 :=
  (goodQ setting half2 4).cutY pair_34_1 <|
  ColdY.none
theorem pair_35 : NextPairDead 51 15 [] 0 :=
  (goodQ setting half2 51).cutY pair_35_1 <|
  ColdY.none
theorem pair_36 : NextPairDead 28 15 [] 0 :=
  (goodQ setting half2 28).cutY pair_36_1 <|
  ColdY.none
theorem pair_37 : NextPairDead 127 15 [] 0 :=
  (goodQ setting half2 127).cutY pair_37_1 <|
  ColdY.none
theorem pair_38 : NextPairDead 21 15 [] 0 :=
  (goodQ setting half2 21).cutY pair_38_1 <|
  ColdY.none
theorem pair_39 : NextPairDead 189 15 [] 0 :=
  (goodQ setting half2 189).cutY pair_39_1 <|
  ColdY.none
theorem pair_40 : NextPairDead 6 15 [] 0 :=
  (goodQ setting half2 6).cutY pair_40_1 <|
  ColdY.none
theorem pair_41 : NextPairDead 194 15 [] 0 :=
  (goodQ setting half2 194).cutY pair_41_1 <|
  ColdY.none
theorem pair_42 : NextPairDead 46 15 [] 0 :=
  (goodQ setting half2 46).cutY pair_42_1 <|
  ColdY.none
theorem pair_43 : NextPairDead 34 15 [] 0 :=
  (goodQ setting half2 34).cutY pair_43_1 <|
  ColdY.none
theorem pair_44 : NextPairDead 35 15 [] 0 :=
  (goodQ setting half2 35).cutY pair_44_1 <|
  ColdY.none
theorem pair_45 : NextPairDead 146 15 [] 0 :=
  (goodQ setting half2 146).cutY pair_45_1 <|
  ColdY.none
theorem pair_46 : NextPairDead 20 15 [] 0 :=
  (goodQ setting half2 20).cutY pair_46_1 <|
  ColdY.none
theorem pair_47 : NextPairDead 114 15 [] 0 :=
  (goodQ setting half2 114).cutY pair_47_1 <|
  ColdY.none
theorem pair_48 : NextPairDead 136 15 [] 0 :=
  (goodQ setting half2 136).cutY pair_48_1 <|
  ColdY.none
theorem pair_49 : NextPairDead 64 15 [] 0 :=
  (goodQ setting half2 64).cutY pair_49_1 <|
  ColdY.none
theorem pair_50 : NextPairDead 71 15 [] 0 :=
  (goodQ setting half2 71).cutY pair_50_1 <|
  ColdY.none
theorem pair_51 : NextPairDead 60 15 [] 0 :=
  (goodQ setting half2 60).cutY pair_51_1 <|
  ColdY.none
theorem pair_52 : NextPairDead 149 15 [] 0 :=
  (goodQ setting half2 149).cutY pair_52_1 <|
  ColdY.none
theorem pair_53 : NextPairDead 176 15 [] 0 :=
  (goodQ setting half2 176).cutY pair_53_1 <|
  ColdY.none
theorem pair_54 : NextPairDead 99 15 [] 0 :=
  (goodQ setting half2 99).cutY pair_54_1 <|
  ColdY.none
theorem pair_55 : NextPairDead 84 15 [] 0 :=
  (goodQ setting half2 84).cutY pair_55_1 <|
  ColdY.none
theorem pair_56 : NextPairDead 119 15 [] 0 :=
  (goodQ setting half2 119).cutY pair_56_1 <|
  ColdY.none
theorem pair_57 : NextPairDead 151 15 [] 0 :=
  (goodQ setting half2 151).cutY pair_57_1 <|
  ColdY.none
theorem pair_58 : NextPairDead 36 15 [] 0 :=
  (goodQ setting half2 36).cutY pair_58_1 <|
  ColdY.none
theorem pair_59 : NextPairDead 167 15 [] 0 :=
  (goodQ setting half2 167).cutY pair_59_1 <|
  ColdY.none
theorem pair_60 : NextPairDead 13 15 [] 0 :=
  (goodQ setting half2 13).cutY pair_60_1 <|
  ColdY.none
theorem pair_61 : NextPairDead 121 15 [] 0 :=
  (goodQ setting half2 121).cutY pair_61_1 <|
  ColdY.none
theorem pair_62 : NextPairDead 89 15 [] 0 :=
  (goodQ setting half2 89).cutY pair_62_1 <|
  ColdY.none
theorem pair_63 : NextPairDead 107 15 [] 0 :=
  (goodQ setting half2 107).cutY pair_63_1 <|
  ColdY.none
theorem pair_64 : NextPairDead 159 15 [] 0 :=
  (goodQ setting half2 159).cutY pair_64_1 <|
  ColdY.none
theorem pair_65 : NextPairDead 113 15 [] 0 :=
  (goodQ setting half2 113).cutY pair_65_1 <|
  ColdY.none
theorem pair_66 : NextPairDead 2 15 [] 0 :=
  (goodQ setting half2 2).cutY pair_66_1 <|
  ColdY.none
theorem pair_67 : NextPairDead 45 15 [] 0 :=
  (goodQ setting half2 45).cutY pair_67_1 <|
  ColdY.none
theorem pair_68 : NextPairDead 118 15 [] 0 :=
  (goodQ setting half2 118).cutY pair_68_1 <|
  ColdY.none
theorem pair_69 : NextPairDead 38 15 [] 0 :=
  (goodQ setting half2 38).cutY pair_69_1 <|
  ColdY.none
theorem pair_70 : NextPairDead 92 15 [] 0 :=
  (goodQ setting half2 92).cutY pair_70_1 <|
  ColdY.none
theorem pair_71 : NextPairDead 156 15 [] 0 :=
  (goodQ setting half2 156).cutY pair_71_1 <|
  ColdY.none
theorem pair_72 : NextPairDead 22 15 [] 0 :=
  (goodQ setting half2 22).cutY pair_72_1 <|
  ColdY.none
theorem pair_73 : NextPairDead 77 15 [] 0 :=
  (goodQ setting half2 77).cutY pair_73_1 <|
  ColdY.none
theorem pair_74 : NextPairDead 82 15 [] 0 :=
  (goodQ setting half2 82).cutY pair_74_1 <|
  ColdY.none
theorem pair_75 : NextPairDead 65 15 [] 0 :=
  (goodQ setting half2 65).cutY pair_75_1 <|
  ColdY.none
theorem pair_76 : NextPairDead 123 15 [] 0 :=
  (goodQ setting half2 123).cutY pair_76_1 <|
  ColdY.none
theorem pair_77 : NextPairDead 37 15 [] 0 :=
  (goodQ setting half2 37).cutY pair_77_1 <|
  ColdY.none
theorem pair_78 : NextPairDead 55 15 [] 0 :=
  (goodQ setting half2 55).cutY pair_78_1 <|
  ColdY.none
theorem pair_79 : NextPairDead 185 15 [] 0 :=
  (goodQ setting half2 185).cutY pair_79_1 <|
  ColdY.none
theorem pair_80 : NextPairDead 173 15 [] 0 :=
  (goodQ setting half2 173).cutY pair_80_1 <|
  ColdY.none
theorem pair_81 : NextPairDead 166 15 [] 0 :=
  (goodQ setting half2 166).cutY pair_81_1 <|
  ColdY.none
theorem pair_82 : NextPairDead 142 15 [] 0 :=
  (goodQ setting half2 142).cutY pair_82_1 <|
  ColdY.none
theorem pair_83 : NextPairDead 111 15 [] 0 :=
  (goodQ setting half2 111).cutY pair_83_1 <|
  ColdY.none
theorem pair_84 : NextPairDead 153 15 [] 0 :=
  (goodQ setting half2 153).cutY pair_84_1 <|
  ColdY.none
theorem pair_85 : NextPairDead 148 15 [] 0 :=
  (goodQ setting half2 148).cutY pair_85_1 <|
  ColdY.none
theorem pair_86 : NextPairDead 105 15 [] 0 :=
  (goodQ setting half2 105).cutY pair_86_1 <|
  ColdY.none
theorem pair_87 : NextPairDead 91 15 [] 0 :=
  (goodQ setting half2 91).cutY pair_87_1 <|
  ColdY.none
theorem pair_88 : NextPairDead 14 15 [] 0 :=
  (goodQ setting half2 14).cutY pair_88_1 <|
  ColdY.none
theorem pair_89 : NextPairDead 138 15 [] 0 :=
  (goodQ setting half2 138).cutY pair_89_1 <|
  ColdY.none
theorem pair_90 : NextPairDead 124 15 [] 0 :=
  (goodQ setting half2 124).cutY pair_90_1 <|
  ColdY.none
theorem pair_91 : NextPairDead 10 15 [] 0 :=
  (goodQ setting half2 10).cutY pair_91_1 <|
  ColdY.none
theorem pair_92 : NextPairDead 187 15 [] 0 :=
  (goodQ setting half2 187).cutY pair_92_1 <|
  ColdY.none
theorem pair_93 : NextPairDead 102 15 [] 0 :=
  (goodQ setting half2 102).cutY pair_93_1 <|
  ColdY.none
theorem pair_94 : NextPairDead 195 15 [] 0 :=
  (goodQ setting half2 195).cutY pair_94_1 <|
  ColdY.none
theorem pair_95 : NextPairDead 57 15 [] 0 :=
  (goodQ setting half2 57).cutY pair_95_1 <|
  ColdY.none
theorem pair_96 : NextPairDead 197 15 [] 0 :=
  (goodQ setting half2 197).cutY pair_96_1 <|
  ColdY.none
theorem pair_97 : NextPairDead 103 15 [] 0 :=
  (goodQ setting half2 103).cutY pair_97_1 <|
  ColdY.none
theorem pair_98 : NextPairDead 139 15 [] 0 :=
  (goodQ setting half2 139).cutY pair_98_1 <|
  ColdY.none

end Copies.Q797
