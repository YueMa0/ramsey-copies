/- q = 733: every clique has at most 12 points, every induced disjoint union of cliques at most 16 points,
   and the excess of a neighbourhood is at most 11. -/
import RamseyCopies.Q733.S01
import RamseyCopies.Q733.S02
import RamseyCopies.Q733.S03
import RamseyCopies.Q733.S04
import RamseyCopies.Q733.S05
import RamseyCopies.Q733.S06
import RamseyCopies.Q733.S07
import RamseyCopies.Q733.S08
import RamseyCopies.Q733.S09
import RamseyCopies.Q733.S10
import RamseyCopies.Q733.S11
import RamseyCopies.Q733.S12
import RamseyCopies.Q733.S13
import RamseyCopies.Q733.S14
import RamseyCopies.Q733.S15
import RamseyCopies.Q733.S16
import RamseyCopies.Q733.S17
import RamseyCopies.Q733.S18
import RamseyCopies.Q733.S19
import RamseyCopies.Q733.S20

namespace Copies.Q733
open Copies.Double Copies.Search Copies.Wheel Finset

theorem tri_0_at_1 : TriangleDead 67 12 [1] 0 :=
  (goodT setting 67).cut tri_0_2 <|
  (goodT setting 67).cut tri_0_3 <|
  (goodT setting 67).stop tri_0_4
theorem tri_0_at_5 : TriangleDead 67 12 [5] 0 :=
  (goodT setting 67).cut tri_0_6 <|
  (goodT setting 67).cut tri_0_7 <|
  (goodT setting 67).stop tri_0_8
theorem tri_0_at_6 : TriangleDead 67 12 [6] 0 :=
  (goodT setting 67).cut tri_0_9 <|
  (goodT setting 67).cut tri_0_10 <|
  (goodT setting 67).cut tri_0_11 <|
  (goodT setting 67).stop tri_0_12
theorem tri_0_at_9 : TriangleDead 67 12 [9] 0 :=
  (goodT setting 67).cut tri_0_14 <|
  (goodT setting 67).cut tri_0_15 <|
  (goodT setting 67).stop tri_0_16
theorem tri_0_at_11 : TriangleDead 67 12 [11] 0 :=
  (goodT setting 67).cut tri_0_18 <|
  (goodT setting 67).cut tri_0_19 <|
  (goodT setting 67).stop tri_0_20
theorem tri_0_at_12 : TriangleDead 67 12 [12] 0 :=
  (goodT setting 67).cut tri_0_21 <|
  (goodT setting 67).cut tri_0_22 <|
  (goodT setting 67).stop tri_0_23
theorem tri_0_at_13 : TriangleDead 67 12 [13] 0 :=
  (goodT setting 67).cut tri_0_24 <|
  (goodT setting 67).cut tri_0_25 <|
  (goodT setting 67).stop tri_0_26
theorem tri_0_at_19 : TriangleDead 67 12 [19] 0 :=
  (goodT setting 67).cut tri_0_28 <|
  (goodT setting 67).cut tri_0_29 <|
  (goodT setting 67).stop tri_0_30
theorem tri_0_at_20 : TriangleDead 67 12 [20] 0 :=
  (goodT setting 67).cut tri_0_31 <|
  (goodT setting 67).cut tri_0_32 <|
  (goodT setting 67).stop tri_0_33
theorem tri_0_at_23 : TriangleDead 67 12 [23] 0 :=
  (goodT setting 67).cut tri_0_35 <|
  (goodT setting 67).cut tri_0_36 <|
  (goodT setting 67).stop tri_0_37
theorem tri_0_at_25 : TriangleDead 67 12 [25] 0 :=
  (goodT setting 67).cut tri_0_39 <|
  (goodT setting 67).cut tri_0_40 <|
  (goodT setting 67).stop tri_0_41
theorem tri_0_at_38 : TriangleDead 67 12 [38] 0 :=
  (goodT setting 67).cut tri_0_43 <|
  (goodT setting 67).cut tri_0_44 <|
  (goodT setting 67).stop tri_0_45
theorem tri_0_at_42 : TriangleDead 67 12 [42] 0 :=
  (goodT setting 67).cut tri_0_47 <|
  (goodT setting 67).cut tri_0_48 <|
  (goodT setting 67).stop tri_0_49
theorem tri_0_at_47 : TriangleDead 67 12 [47] 0 :=
  (goodT setting 67).cut tri_0_51 <|
  (goodT setting 67).cut tri_0_52 <|
  (goodT setting 67).stop tri_0_53
theorem tri_0_at_48 : TriangleDead 67 12 [48] 0 :=
  (goodT setting 67).cut tri_0_54 <|
  (goodT setting 67).cut tri_0_55 <|
  (goodT setting 67).stop tri_0_56
theorem tri_0_at_54 : TriangleDead 67 12 [54] 0 :=
  (goodT setting 67).cut tri_0_58 <|
  (goodT setting 67).cut tri_0_59 <|
  (goodT setting 67).stop tri_0_60
theorem tri_0_at_55 : TriangleDead 67 12 [55] 0 :=
  (goodT setting 67).cut tri_0_61 <|
  (goodT setting 67).cut tri_0_62 <|
  (goodT setting 67).stop tri_0_63
theorem tri_0_at_56 : TriangleDead 67 12 [56] 0 :=
  (goodT setting 67).cut tri_0_64 <|
  (goodT setting 67).cut tri_0_65 <|
  (goodT setting 67).stop tri_0_66
theorem tri_0_at_58 : TriangleDead 67 12 [58] 0 :=
  (goodT setting 67).cut tri_0_68 <|
  (goodT setting 67).cut tri_0_69 <|
  (goodT setting 67).stop tri_0_70
theorem tri_0_at_62 : TriangleDead 67 12 [62] 0 :=
  (goodT setting 67).cut tri_0_72 <|
  (goodT setting 67).cut tri_0_73 <|
  (goodT setting 67).stop tri_0_74
theorem tri_0_at_71 : TriangleDead 67 12 [71] 0 :=
  (goodT setting 67).cut tri_0_76 <|
  (goodT setting 67).cut tri_0_77 <|
  (goodT setting 67).stop tri_0_78
theorem tri_0_at_76 : TriangleDead 67 12 [76] 0 :=
  (goodT setting 67).cut tri_0_81 <|
  (goodT setting 67).cut tri_0_82 <|
  (goodT setting 67).stop tri_0_83
theorem tri_0_at_87 : TriangleDead 67 12 [87] 0 :=
  (goodT setting 67).cut tri_0_86 <|
  (goodT setting 67).cut tri_0_87 <|
  (goodT setting 67).stop tri_0_88
theorem tri_0_at_88 : TriangleDead 67 12 [88] 0 :=
  (goodT setting 67).cut tri_0_89 <|
  (goodT setting 67).stop tri_0_90
theorem tri_0_at_111 : TriangleDead 67 12 [111] 0 :=
  (goodT setting 67).cut tri_0_93 <|
  (goodT setting 67).cut tri_0_94 <|
  (goodT setting 67).stop tri_0_95
theorem tri_0_at_115 : TriangleDead 67 12 [115] 0 :=
  (goodT setting 67).cut tri_0_97 <|
  (goodT setting 67).stop tri_0_98
theorem tri_0_at_121 : TriangleDead 67 12 [121] 0 :=
  (goodT setting 67).cut tri_0_100 <|
  (goodT setting 67).stop tri_0_101
theorem tri_0_at_143 : TriangleDead 67 12 [143] 0 :=
  (goodT setting 67).cut tri_0_105 <|
  (goodT setting 67).stop tri_0_106
theorem tri_0_at_145 : TriangleDead 67 12 [145] 0 :=
  (goodT setting 67).cut tri_0_108 <|
  (goodT setting 67).stop tri_0_109
theorem tri_0_at_201 : TriangleDead 67 12 [201] 0 :=
  (goodT setting 67).cut tri_0_120 <|
  (goodT setting 67).stop tri_0_121
theorem tri_0_at_204 : TriangleDead 67 12 [204] 0 :=
  (goodT setting 67).cut tri_0_123 <|
  (goodT setting 67).stop tri_0_124
theorem tri_0_at_264 : TriangleDead 67 12 [264] 0 :=
  (goodT setting 67).cut tri_0_138 <|
  (goodT setting 67).stop tri_0_139
theorem rest_0_then : RestDead 67 [] 13 [] 0 :=
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_1 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_2 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_3 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_4 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_5 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_6 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_7 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_8 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_9 <|
  (goodG setting ((triangle 67).state 10 366 [])).rest rest_0_10 <|
  DeadR.none
theorem second_0_then : SecondDead 67 [] 13 [] 0 :=
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_1 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_2 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_3 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_4 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_5 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_6 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_7 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_8 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_9 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_10 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_11 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_12 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_13 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_14 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_15 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_16 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_17 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_18 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_19 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_20 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_21 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_22 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_23 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_24 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_25 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_26 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_27 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_28 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_29 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_30 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_31 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_32 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_33 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_34 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_35 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_36 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_37 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_38 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_39 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_40 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_41 <|
  (goodG setting ((triangle 67).state 10 366 [])).cut second_0_42 <|
  openG rest_0_then
theorem tri_0 : TriangleDead 67 13 [] 0 :=
  (goodT setting 67).cut tri_0_1 <|
  (goodT setting 67).point (path := []) tri_0_at_1 <|
  (goodT setting 67).cut tri_0_5 <|
  (goodT setting 67).point (path := []) tri_0_at_5 <|
  (goodT setting 67).point (path := []) tri_0_at_6 <|
  (goodT setting 67).cut tri_0_13 <|
  (goodT setting 67).point (path := []) tri_0_at_9 <|
  (goodT setting 67).cut tri_0_17 <|
  (goodT setting 67).point (path := []) tri_0_at_11 <|
  (goodT setting 67).point (path := []) tri_0_at_12 <|
  (goodT setting 67).point (path := []) tri_0_at_13 <|
  (goodT setting 67).cut tri_0_27 <|
  (goodT setting 67).point (path := []) tri_0_at_19 <|
  (goodT setting 67).point (path := []) tri_0_at_20 <|
  (goodT setting 67).cut tri_0_34 <|
  (goodT setting 67).point (path := []) tri_0_at_23 <|
  (goodT setting 67).cut tri_0_38 <|
  (goodT setting 67).point (path := []) tri_0_at_25 <|
  (goodT setting 67).cut tri_0_42 <|
  (goodT setting 67).point (path := []) tri_0_at_38 <|
  (goodT setting 67).cut tri_0_46 <|
  (goodT setting 67).point (path := []) tri_0_at_42 <|
  (goodT setting 67).cut tri_0_50 <|
  (goodT setting 67).point (path := []) tri_0_at_47 <|
  (goodT setting 67).point (path := []) tri_0_at_48 <|
  (goodT setting 67).cut tri_0_57 <|
  (goodT setting 67).point (path := []) tri_0_at_54 <|
  (goodT setting 67).point (path := []) tri_0_at_55 <|
  (goodT setting 67).point (path := []) tri_0_at_56 <|
  (goodT setting 67).cut tri_0_67 <|
  (goodT setting 67).point (path := []) tri_0_at_58 <|
  (goodT setting 67).cut tri_0_71 <|
  (goodT setting 67).point (path := []) tri_0_at_62 <|
  (goodT setting 67).cut tri_0_75 <|
  (goodT setting 67).point (path := []) tri_0_at_71 <|
  (goodT setting 67).cut tri_0_79 <|
  (goodT setting 67).cut tri_0_80 <|
  (goodT setting 67).point (path := []) tri_0_at_76 <|
  (goodT setting 67).cut tri_0_84 <|
  (goodT setting 67).cut tri_0_85 <|
  (goodT setting 67).point (path := []) tri_0_at_87 <|
  (goodT setting 67).point (path := []) tri_0_at_88 <|
  (goodT setting 67).cut tri_0_91 <|
  (goodT setting 67).cut tri_0_92 <|
  (goodT setting 67).point (path := []) tri_0_at_111 <|
  (goodT setting 67).cut tri_0_96 <|
  (goodT setting 67).point (path := []) tri_0_at_115 <|
  (goodT setting 67).cut tri_0_99 <|
  (goodT setting 67).point (path := []) tri_0_at_121 <|
  (goodT setting 67).cut tri_0_102 <|
  (goodT setting 67).cut tri_0_103 <|
  (goodT setting 67).cut tri_0_104 <|
  (goodT setting 67).point (path := []) tri_0_at_143 <|
  (goodT setting 67).cut tri_0_107 <|
  (goodT setting 67).point (path := []) tri_0_at_145 <|
  (goodT setting 67).cut tri_0_110 <|
  (goodT setting 67).cut tri_0_111 <|
  (goodT setting 67).cut tri_0_112 <|
  (goodT setting 67).cut tri_0_113 <|
  (goodT setting 67).cut tri_0_114 <|
  (goodT setting 67).cut tri_0_115 <|
  (goodT setting 67).cut tri_0_116 <|
  (goodT setting 67).cut tri_0_117 <|
  (goodT setting 67).cut tri_0_118 <|
  (goodT setting 67).cut tri_0_119 <|
  (goodT setting 67).point (path := []) tri_0_at_201 <|
  (goodT setting 67).cut tri_0_122 <|
  (goodT setting 67).point (path := []) tri_0_at_204 <|
  (goodT setting 67).cut tri_0_125 <|
  (goodT setting 67).cut tri_0_126 <|
  (goodT setting 67).cut tri_0_127 <|
  (goodT setting 67).cut tri_0_128 <|
  (goodT setting 67).cut tri_0_129 <|
  (goodT setting 67).cut tri_0_130 <|
  (goodT setting 67).cut tri_0_131 <|
  (goodT setting 67).cut tri_0_132 <|
  (goodT setting 67).cut tri_0_133 <|
  (goodT setting 67).cut tri_0_134 <|
  (goodT setting 67).cut tri_0_135 <|
  (goodT setting 67).cut tri_0_136 <|
  (goodT setting 67).cut tri_0_137 <|
  (goodT setting 67).point (path := []) tri_0_at_264 <|
  (goodT setting 67).cut tri_0_140 <|
  (goodT setting 67).cut tri_0_141 <|
  (goodT setting 67).cut tri_0_142 <|
  (goodT setting 67).cut tri_0_143 <|
  (goodT setting 67).cut tri_0_144 <|
  (goodT setting 67).cut tri_0_145 <|
  (goodT setting 67).cut tri_0_146 <|
  (goodT setting 67).cut tri_0_147 <|
  (goodT setting 67).cut tri_0_148 <|
  (goodT setting 67).cut tri_0_149 <|
  (goodT setting 67).cut tri_0_150 <|
  (goodT setting 67).cut tri_0_151 <|
  (goodT setting 67).cut tri_0_152 <|
  (goodT setting 67).cut tri_0_153 <|
  (goodT setting 67).cut tri_0_154 <|
  (goodT setting 67).cut tri_0_155 <|
  (goodT setting 67).cut tri_0_156 <|
  (goodT setting 67).cut tri_0_157 <|
  (goodT setting 67).cut tri_0_158 <|
  (goodT setting 67).cut tri_0_159 <|
  (goodT setting 67).cut tri_0_160 <|
  (goodT setting 67).cut tri_0_161 <|
  openT setting second_0_then
theorem tri_1_at_1 : TriangleDead 17 12 [1] 0 :=
  (goodT setting 17).cut tri_1_2 <|
  (goodT setting 17).cut tri_1_3 <|
  (goodT setting 17).stop tri_1_4
theorem tri_1_at_2 : TriangleDead 17 12 [2] 0 :=
  (goodT setting 17).cut tri_1_5 <|
  (goodT setting 17).cut tri_1_6 <|
  (goodT setting 17).stop tri_1_7
theorem tri_1_at_4 : TriangleDead 17 12 [4] 0 :=
  (goodT setting 17).cut tri_1_9 <|
  (goodT setting 17).cut tri_1_10 <|
  (goodT setting 17).stop tri_1_11
theorem tri_1_at_5 : TriangleDead 17 12 [5] 0 :=
  (goodT setting 17).cut tri_1_12 <|
  (goodT setting 17).cut tri_1_13 <|
  (goodT setting 17).stop tri_1_14
theorem tri_1_at_7 : TriangleDead 17 12 [7] 0 :=
  (goodT setting 17).cut tri_1_16 <|
  (goodT setting 17).cut tri_1_17 <|
  (goodT setting 17).stop tri_1_18
theorem tri_1_at_12 : TriangleDead 17 12 [12] 0 :=
  (goodT setting 17).cut tri_1_21 <|
  (goodT setting 17).cut tri_1_22 <|
  (goodT setting 17).stop tri_1_23
theorem tri_1_at_29 : TriangleDead 17 12 [29] 0 :=
  (goodT setting 17).cut tri_1_30 <|
  (goodT setting 17).cut tri_1_31 <|
  (goodT setting 17).stop tri_1_32
theorem tri_1_at_32 : TriangleDead 17 12 [32] 0 :=
  (goodT setting 17).cut tri_1_34 <|
  (goodT setting 17).cut tri_1_35 <|
  (goodT setting 17).stop tri_1_36
theorem tri_1_at_47 : TriangleDead 17 12 [47] 0 :=
  (goodT setting 17).cut tri_1_39 <|
  (goodT setting 17).cut tri_1_40 <|
  (goodT setting 17).stop tri_1_41
theorem tri_1_at_61 : TriangleDead 17 12 [61] 0 :=
  (goodT setting 17).cut tri_1_44 <|
  (goodT setting 17).cut tri_1_45 <|
  (goodT setting 17).stop tri_1_46
theorem tri_1_at_78 : TriangleDead 17 12 [78] 0 :=
  (goodT setting 17).cut tri_1_51 <|
  (goodT setting 17).cut tri_1_52 <|
  (goodT setting 17).stop tri_1_53
theorem tri_1_at_81 : TriangleDead 17 12 [81] 0 :=
  (goodT setting 17).cut tri_1_55 <|
  (goodT setting 17).cut tri_1_56 <|
  (goodT setting 17).stop tri_1_57
theorem tri_1_at_120 : TriangleDead 17 12 [120] 0 :=
  (goodT setting 17).cut tri_1_63 <|
  (goodT setting 17).stop tri_1_64
theorem tri_1_at_121 : TriangleDead 17 12 [121] 0 :=
  (goodT setting 17).cut tri_1_65 <|
  (goodT setting 17).cut tri_1_66 <|
  (goodT setting 17).stop tri_1_67
theorem rest_1_then : RestDead 17 [] 13 [] 0 :=
  (goodG setting ((triangle 17).state 10 366 [])).rest rest_1_1 <|
  (goodG setting ((triangle 17).state 10 366 [])).rest rest_1_2 <|
  (goodG setting ((triangle 17).state 10 366 [])).rest rest_1_3 <|
  (goodG setting ((triangle 17).state 10 366 [])).rest rest_1_4 <|
  DeadR.none
theorem second_1_then : SecondDead 17 [] 13 [] 0 :=
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_1 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_2 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_3 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_4 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_5 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_6 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_7 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_8 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_9 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_10 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_11 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_12 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_13 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_14 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_15 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_16 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_17 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_18 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_19 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_20 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_21 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_22 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_23 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_24 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_25 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_26 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_27 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_28 <|
  (goodG setting ((triangle 17).state 10 366 [])).cut second_1_29 <|
  openG rest_1_then
theorem tri_1 : TriangleDead 17 13 [] 0 :=
  (goodT setting 17).cut tri_1_1 <|
  (goodT setting 17).point (path := []) tri_1_at_1 <|
  (goodT setting 17).point (path := []) tri_1_at_2 <|
  (goodT setting 17).cut tri_1_8 <|
  (goodT setting 17).point (path := []) tri_1_at_4 <|
  (goodT setting 17).point (path := []) tri_1_at_5 <|
  (goodT setting 17).cut tri_1_15 <|
  (goodT setting 17).point (path := []) tri_1_at_7 <|
  (goodT setting 17).cut tri_1_19 <|
  (goodT setting 17).cut tri_1_20 <|
  (goodT setting 17).point (path := []) tri_1_at_12 <|
  (goodT setting 17).cut tri_1_24 <|
  (goodT setting 17).cut tri_1_25 <|
  (goodT setting 17).cut tri_1_26 <|
  (goodT setting 17).cut tri_1_27 <|
  (goodT setting 17).cut tri_1_28 <|
  (goodT setting 17).cut tri_1_29 <|
  (goodT setting 17).point (path := []) tri_1_at_29 <|
  (goodT setting 17).cut tri_1_33 <|
  (goodT setting 17).point (path := []) tri_1_at_32 <|
  (goodT setting 17).cut tri_1_37 <|
  (goodT setting 17).cut tri_1_38 <|
  (goodT setting 17).point (path := []) tri_1_at_47 <|
  (goodT setting 17).cut tri_1_42 <|
  (goodT setting 17).cut tri_1_43 <|
  (goodT setting 17).point (path := []) tri_1_at_61 <|
  (goodT setting 17).cut tri_1_47 <|
  (goodT setting 17).cut tri_1_48 <|
  (goodT setting 17).cut tri_1_49 <|
  (goodT setting 17).cut tri_1_50 <|
  (goodT setting 17).point (path := []) tri_1_at_78 <|
  (goodT setting 17).cut tri_1_54 <|
  (goodT setting 17).point (path := []) tri_1_at_81 <|
  (goodT setting 17).cut tri_1_58 <|
  (goodT setting 17).cut tri_1_59 <|
  (goodT setting 17).cut tri_1_60 <|
  (goodT setting 17).cut tri_1_61 <|
  (goodT setting 17).cut tri_1_62 <|
  (goodT setting 17).point (path := []) tri_1_at_120 <|
  (goodT setting 17).point (path := []) tri_1_at_121 <|
  (goodT setting 17).cut tri_1_68 <|
  (goodT setting 17).cut tri_1_69 <|
  (goodT setting 17).cut tri_1_70 <|
  (goodT setting 17).cut tri_1_71 <|
  (goodT setting 17).cut tri_1_72 <|
  (goodT setting 17).cut tri_1_73 <|
  (goodT setting 17).cut tri_1_74 <|
  (goodT setting 17).cut tri_1_75 <|
  (goodT setting 17).cut tri_1_76 <|
  (goodT setting 17).cut tri_1_77 <|
  (goodT setting 17).cut tri_1_78 <|
  (goodT setting 17).cut tri_1_79 <|
  (goodT setting 17).cut tri_1_80 <|
  (goodT setting 17).cut tri_1_81 <|
  (goodT setting 17).cut tri_1_82 <|
  (goodT setting 17).cut tri_1_83 <|
  (goodT setting 17).cut tri_1_84 <|
  (goodT setting 17).cut tri_1_85 <|
  (goodT setting 17).cut tri_1_86 <|
  (goodT setting 17).cut tri_1_87 <|
  (goodT setting 17).cut tri_1_88 <|
  (goodT setting 17).cut tri_1_89 <|
  (goodT setting 17).cut tri_1_90 <|
  (goodT setting 17).cut tri_1_91 <|
  (goodT setting 17).cut tri_1_92 <|
  (goodT setting 17).cut tri_1_93 <|
  (goodT setting 17).cut tri_1_94 <|
  (goodT setting 17).cut tri_1_95 <|
  (goodT setting 17).cut tri_1_96 <|
  (goodT setting 17).cut tri_1_97 <|
  (goodT setting 17).cut tri_1_98 <|
  (goodT setting 17).cut tri_1_99 <|
  (goodT setting 17).cut tri_1_100 <|
  (goodT setting 17).cut tri_1_101 <|
  (goodT setting 17).cut tri_1_102 <|
  (goodT setting 17).cut tri_1_103 <|
  (goodT setting 17).cut tri_1_104 <|
  (goodT setting 17).cut tri_1_105 <|
  (goodT setting 17).cut tri_1_106 <|
  (goodT setting 17).cut tri_1_107 <|
  (goodT setting 17).cut tri_1_108 <|
  (goodT setting 17).cut tri_1_109 <|
  (goodT setting 17).cut tri_1_110 <|
  (goodT setting 17).cut tri_1_111 <|
  (goodT setting 17).cut tri_1_112 <|
  (goodT setting 17).cut tri_1_113 <|
  (goodT setting 17).cut tri_1_114 <|
  openT setting second_1_then
theorem tri_2_at_5 : TriangleDead 15 12 [5] 0 :=
  (goodT setting 15).cut tri_2_3 <|
  (goodT setting 15).stop tri_2_4
theorem rest_2_then : RestDead 15 [] 13 [] 0 :=
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_1 <|
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_2 <|
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_3 <|
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_4 <|
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_5 <|
  (goodG setting ((triangle 15).state 10 366 [])).rest rest_2_6 <|
  DeadR.none
theorem second_2_then : SecondDead 15 [] 13 [] 0 :=
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_1 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_2 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_3 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_4 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_5 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_6 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_7 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_8 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_9 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_10 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_11 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_12 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_13 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_14 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_15 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_16 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_17 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_18 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_19 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_20 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_21 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_22 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_23 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_24 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_25 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_26 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_27 <|
  (goodG setting ((triangle 15).state 10 366 [])).cut second_2_28 <|
  openG rest_2_then
theorem tri_2 : TriangleDead 15 13 [] 0 :=
  (goodT setting 15).cut tri_2_1 <|
  (goodT setting 15).cut tri_2_2 <|
  (goodT setting 15).point (path := []) tri_2_at_5 <|
  (goodT setting 15).cut tri_2_5 <|
  (goodT setting 15).cut tri_2_6 <|
  (goodT setting 15).cut tri_2_7 <|
  (goodT setting 15).cut tri_2_8 <|
  (goodT setting 15).cut tri_2_9 <|
  (goodT setting 15).cut tri_2_10 <|
  (goodT setting 15).cut tri_2_11 <|
  (goodT setting 15).cut tri_2_12 <|
  (goodT setting 15).cut tri_2_13 <|
  (goodT setting 15).cut tri_2_14 <|
  (goodT setting 15).cut tri_2_15 <|
  (goodT setting 15).cut tri_2_16 <|
  (goodT setting 15).cut tri_2_17 <|
  (goodT setting 15).cut tri_2_18 <|
  (goodT setting 15).cut tri_2_19 <|
  (goodT setting 15).cut tri_2_20 <|
  (goodT setting 15).cut tri_2_21 <|
  (goodT setting 15).cut tri_2_22 <|
  (goodT setting 15).cut tri_2_23 <|
  (goodT setting 15).cut tri_2_24 <|
  (goodT setting 15).cut tri_2_25 <|
  (goodT setting 15).cut tri_2_26 <|
  (goodT setting 15).cut tri_2_27 <|
  (goodT setting 15).cut tri_2_28 <|
  (goodT setting 15).cut tri_2_29 <|
  (goodT setting 15).cut tri_2_30 <|
  (goodT setting 15).cut tri_2_31 <|
  (goodT setting 15).cut tri_2_32 <|
  (goodT setting 15).cut tri_2_33 <|
  (goodT setting 15).cut tri_2_34 <|
  (goodT setting 15).cut tri_2_35 <|
  (goodT setting 15).cut tri_2_36 <|
  (goodT setting 15).cut tri_2_37 <|
  (goodT setting 15).cut tri_2_38 <|
  (goodT setting 15).cut tri_2_39 <|
  (goodT setting 15).cut tri_2_40 <|
  (goodT setting 15).cut tri_2_41 <|
  (goodT setting 15).cut tri_2_42 <|
  (goodT setting 15).cut tri_2_43 <|
  (goodT setting 15).cut tri_2_44 <|
  (goodT setting 15).cut tri_2_45 <|
  (goodT setting 15).cut tri_2_46 <|
  (goodT setting 15).cut tri_2_47 <|
  (goodT setting 15).cut tri_2_48 <|
  (goodT setting 15).cut tri_2_49 <|
  (goodT setting 15).cut tri_2_50 <|
  (goodT setting 15).cut tri_2_51 <|
  (goodT setting 15).cut tri_2_52 <|
  (goodT setting 15).cut tri_2_53 <|
  (goodT setting 15).cut tri_2_54 <|
  openT setting second_2_then
theorem rest_3_then : RestDead 114 [] 13 [] 0 :=
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_1 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_2 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_3 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_4 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_5 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_6 <|
  (goodG setting ((triangle 114).state 10 366 [])).rest rest_3_7 <|
  DeadR.none
theorem second_3_then : SecondDead 114 [] 13 [] 0 :=
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_1 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_2 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_3 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_4 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_5 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_6 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_7 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_8 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_9 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_10 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_11 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_12 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_13 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_14 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_15 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_16 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_17 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_18 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_19 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_20 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_21 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_22 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_23 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_24 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_25 <|
  (goodG setting ((triangle 114).state 10 366 [])).cut second_3_26 <|
  openG rest_3_then
theorem tri_3 : TriangleDead 114 13 [] 0 :=
  (goodT setting 114).cut tri_3_1 <|
  (goodT setting 114).cut tri_3_2 <|
  (goodT setting 114).cut tri_3_3 <|
  (goodT setting 114).cut tri_3_4 <|
  (goodT setting 114).cut tri_3_5 <|
  (goodT setting 114).cut tri_3_6 <|
  (goodT setting 114).cut tri_3_7 <|
  (goodT setting 114).cut tri_3_8 <|
  (goodT setting 114).cut tri_3_9 <|
  (goodT setting 114).cut tri_3_10 <|
  (goodT setting 114).cut tri_3_11 <|
  (goodT setting 114).cut tri_3_12 <|
  (goodT setting 114).cut tri_3_13 <|
  (goodT setting 114).cut tri_3_14 <|
  (goodT setting 114).cut tri_3_15 <|
  (goodT setting 114).cut tri_3_16 <|
  (goodT setting 114).cut tri_3_17 <|
  (goodT setting 114).cut tri_3_18 <|
  (goodT setting 114).cut tri_3_19 <|
  (goodT setting 114).cut tri_3_20 <|
  (goodT setting 114).cut tri_3_21 <|
  (goodT setting 114).cut tri_3_22 <|
  (goodT setting 114).cut tri_3_23 <|
  (goodT setting 114).cut tri_3_24 <|
  (goodT setting 114).cut tri_3_25 <|
  (goodT setting 114).cut tri_3_26 <|
  (goodT setting 114).cut tri_3_27 <|
  (goodT setting 114).cut tri_3_28 <|
  (goodT setting 114).cut tri_3_29 <|
  (goodT setting 114).cut tri_3_30 <|
  (goodT setting 114).cut tri_3_31 <|
  (goodT setting 114).cut tri_3_32 <|
  (goodT setting 114).cut tri_3_33 <|
  openT setting second_3_then
theorem rest_4_then : RestDead 4 [] 13 [] 0 :=
  (goodG setting ((triangle 4).state 10 366 [])).rest rest_4_1 <|
  (goodG setting ((triangle 4).state 10 366 [])).rest rest_4_2 <|
  (goodG setting ((triangle 4).state 10 366 [])).rest rest_4_3 <|
  DeadR.none
theorem second_4_then : SecondDead 4 [] 13 [] 0 :=
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_1 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_2 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_3 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_4 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_5 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_6 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_7 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_8 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_9 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_10 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_11 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_12 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_13 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_14 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_15 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_16 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_17 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_18 <|
  (goodG setting ((triangle 4).state 10 366 [])).cut second_4_19 <|
  openG rest_4_then
theorem tri_4 : TriangleDead 4 13 [] 0 :=
  (goodT setting 4).cut tri_4_1 <|
  (goodT setting 4).cut tri_4_2 <|
  (goodT setting 4).cut tri_4_3 <|
  (goodT setting 4).cut tri_4_4 <|
  (goodT setting 4).cut tri_4_5 <|
  (goodT setting 4).cut tri_4_6 <|
  (goodT setting 4).cut tri_4_7 <|
  (goodT setting 4).cut tri_4_8 <|
  (goodT setting 4).cut tri_4_9 <|
  (goodT setting 4).cut tri_4_10 <|
  (goodT setting 4).cut tri_4_11 <|
  (goodT setting 4).cut tri_4_12 <|
  (goodT setting 4).cut tri_4_13 <|
  (goodT setting 4).cut tri_4_14 <|
  (goodT setting 4).cut tri_4_15 <|
  (goodT setting 4).cut tri_4_16 <|
  (goodT setting 4).cut tri_4_17 <|
  openT setting second_4_then
theorem rest_5_then : RestDead 30 [] 13 [] 0 :=
  (goodG setting ((triangle 30).state 10 366 [])).rest rest_5_1 <|
  (goodG setting ((triangle 30).state 10 366 [])).rest rest_5_2 <|
  DeadR.none
theorem second_5_then : SecondDead 30 [] 13 [] 0 :=
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_1 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_2 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_3 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_4 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_5 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_6 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_7 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_8 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_9 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_10 <|
  (goodG setting ((triangle 30).state 10 366 [])).cut second_5_11 <|
  openG rest_5_then
theorem tri_5 : TriangleDead 30 13 [] 0 :=
  (goodT setting 30).cut tri_5_1 <|
  (goodT setting 30).cut tri_5_2 <|
  (goodT setting 30).cut tri_5_3 <|
  (goodT setting 30).cut tri_5_4 <|
  (goodT setting 30).cut tri_5_5 <|
  (goodT setting 30).cut tri_5_6 <|
  (goodT setting 30).cut tri_5_7 <|
  (goodT setting 30).cut tri_5_8 <|
  openT setting second_5_then
theorem rest_6_then : RestDead 120 [] 13 [] 0 :=
  (goodG setting ((triangle 120).state 10 366 [])).rest rest_6_1 <|
  (goodG setting ((triangle 120).state 10 366 [])).rest rest_6_2 <|
  (goodG setting ((triangle 120).state 10 366 [])).rest rest_6_3 <|
  DeadR.none
theorem second_6_then : SecondDead 120 [] 13 [] 0 :=
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_1 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_2 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_3 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_4 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_5 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_6 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_7 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_8 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_9 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_10 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_11 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_12 <|
  (goodG setting ((triangle 120).state 10 366 [])).cut second_6_13 <|
  openG rest_6_then
theorem tri_6 : TriangleDead 120 13 [] 0 :=
  (goodT setting 120).cut tri_6_1 <|
  (goodT setting 120).cut tri_6_2 <|
  (goodT setting 120).cut tri_6_3 <|
  (goodT setting 120).cut tri_6_4 <|
  openT setting second_6_then
theorem rest_7_then : RestDead 58 [] 13 [] 0 :=
  (goodG setting ((triangle 58).state 10 366 [])).rest rest_7_1 <|
  (goodG setting ((triangle 58).state 10 366 [])).rest rest_7_2 <|
  (goodG setting ((triangle 58).state 10 366 [])).rest rest_7_3 <|
  DeadR.none
theorem second_7_then : SecondDead 58 [] 13 [] 0 :=
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_1 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_2 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_3 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_4 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_5 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_6 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_7 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_8 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_9 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_10 <|
  (goodG setting ((triangle 58).state 10 366 [])).cut second_7_11 <|
  openG rest_7_then
theorem tri_7 : TriangleDead 58 13 [] 0 :=
  (goodT setting 58).cut tri_7_1 <|
  (goodT setting 58).cut tri_7_2 <|
  (goodT setting 58).cut tri_7_3 <|
  openT setting second_7_then
theorem second_8_then : SecondDead 10 [] 13 [] 0 :=
  (goodG setting ((triangle 10).state 10 366 [])).cut second_8_1 <|
  (goodG setting ((triangle 10).state 10 366 [])).cut second_8_2 <|
  (goodG setting ((triangle 10).state 10 366 [])).cut second_8_3 <|
  (goodG setting ((triangle 10).state 10 366 [])).cut second_8_4 <|
  (goodG setting ((triangle 10).state 10 366 [])).cut second_8_5 <|
  (goodG setting ((triangle 10).state 10 366 [])).stop second_8_6
theorem tri_8 : TriangleDead 10 13 [] 0 :=
  (goodT setting 10).cut tri_8_1 <|
  (goodT setting 10).cut tri_8_2 <|
  openT setting second_8_then
theorem second_9_then : SecondDead 13 [] 13 [] 0 :=
  (goodG setting ((triangle 13).state 10 366 [])).cut second_9_1 <|
  (goodG setting ((triangle 13).state 10 366 [])).cut second_9_2 <|
  (goodG setting ((triangle 13).state 10 366 [])).cut second_9_3 <|
  (goodG setting ((triangle 13).state 10 366 [])).cut second_9_4 <|
  (goodG setting ((triangle 13).state 10 366 [])).stop second_9_5
theorem tri_9 : TriangleDead 13 13 [] 0 :=
  (goodT setting 13).cut tri_9_1 <|
  openT setting second_9_then
theorem second_10_then : SecondDead 5 [] 13 [] 0 :=
  (goodG setting ((triangle 5).state 10 366 [])).cut second_10_1 <|
  (goodG setting ((triangle 5).state 10 366 [])).cut second_10_2 <|
  (goodG setting ((triangle 5).state 10 366 [])).cut second_10_3 <|
  (goodG setting ((triangle 5).state 10 366 [])).cut second_10_4 <|
  (goodG setting ((triangle 5).state 10 366 [])).stop second_10_5
theorem tri_10 : TriangleDead 5 13 [] 0 :=
  (goodT setting 5).cut tri_10_1 <|
  openT setting second_10_then
theorem second_11_then : SecondDead 19 [] 13 [] 0 :=
  (goodG setting ((triangle 19).state 10 366 [])).cut second_11_1 <|
  (goodG setting ((triangle 19).state 10 366 [])).cut second_11_2 <|
  (goodG setting ((triangle 19).state 10 366 [])).cut second_11_3 <|
  (goodG setting ((triangle 19).state 10 366 [])).stop second_11_4
theorem tri_11 : TriangleDead 19 13 [] 0 :=
  (goodT setting 19).cut tri_11_1 <|
  openT setting second_11_then
theorem second_12_then : SecondDead 2 [] 13 [] 0 :=
  (goodG setting ((triangle 2).state 10 366 [])).cut second_12_1 <|
  (goodG setting ((triangle 2).state 10 366 [])).cut second_12_2 <|
  (goodG setting ((triangle 2).state 10 366 [])).cut second_12_3 <|
  (goodG setting ((triangle 2).state 10 366 [])).stop second_12_4
theorem tri_12 : TriangleDead 2 13 [] 0 :=
  (goodT setting 2).cut tri_12_1 <|
  openT setting second_12_then
theorem second_13_then : SecondDead 47 [] 13 [] 0 :=
  (goodG setting ((triangle 47).state 10 366 [])).cut second_13_1 <|
  (goodG setting ((triangle 47).state 10 366 [])).cut second_13_2 <|
  (goodG setting ((triangle 47).state 10 366 [])).stop second_13_3
theorem tri_13 : TriangleDead 47 13 [] 0 :=
  (goodT setting 47).cut tri_13_1 <|
  openT setting second_13_then
theorem tri_14 : TriangleDead 66 13 [] 0 :=
  (goodT setting 66).cut tri_14_1 <|
  (goodT setting 66).stop tri_14_2
theorem tri_15 : TriangleDead 32 13 [] 0 :=
  (goodT setting 32).cut tri_15_1 <|
  (goodT setting 32).stop tri_15_2
theorem tri_16 : TriangleDead 76 13 [] 0 :=
  (goodT setting 76).cut tri_16_1 <|
  (goodT setting 76).stop tri_16_2
theorem tri_17 : TriangleDead 42 13 [] 0 :=
  (goodT setting 42).cut tri_17_1 <|
  (goodT setting 42).stop tri_17_2
theorem tri_18 : TriangleDead 108 13 [] 0 :=
  (goodT setting 108).cut tri_18_1 <|
  (goodT setting 108).stop tri_18_2
theorem tri_19 : TriangleDead 6 13 [] 0 :=
  (goodT setting 6).cut tri_19_1 <|
  (goodT setting 6).stop tri_19_2
theorem tri_20 : TriangleDead 61 13 [] 0 :=
  (goodT setting 61).cut tri_20_1 <|
  (goodT setting 61).stop tri_20_2
theorem tri_21 : TriangleDead 56 13 [] 0 :=
  (goodT setting 56).cut tri_21_1 <|
  (goodT setting 56).stop tri_21_2
theorem tri_22 : TriangleDead 11 13 [] 0 :=
  (goodT setting 11).cut tri_22_1 <|
  (goodT setting 11).stop tri_22_2
theorem tri_23 : TriangleDead 23 13 [] 0 :=
  (goodT setting 23).cut tri_23_1 <|
  (goodT setting 23).stop tri_23_2
theorem tri_24 : TriangleDead 113 13 [] 0 :=
  (goodT setting 113).cut tri_24_1 <|
  (goodT setting 113).stop tri_24_2
theorem tri_25 : TriangleDead 12 13 [] 0 :=
  (goodT setting 12).cut tri_25_1 <|
  (goodT setting 12).stop tri_25_2
theorem tri_26 : TriangleDead 7 13 [] 0 :=
  (goodT setting 7).cut tri_26_1 <|
  (goodT setting 7).stop tri_26_2
theorem tri_27 : TriangleDead 38 13 [] 0 :=
  (goodT setting 38).cut tri_27_1 <|
  (goodT setting 38).stop tri_27_2
theorem tri_28 : TriangleDead 1 13 [] 0 :=
  (goodT setting 1).cut tri_28_1 <|
  (goodT setting 1).stop tri_28_2
theorem tri_29 : TriangleDead 121 13 [] 0 :=
  (goodT setting 121).cut tri_29_1 <|
  (goodT setting 121).stop tri_29_2
theorem tri_30 : TriangleDead 124 13 [] 0 :=
  (goodT setting 124).cut tri_30_1 <|
  (goodT setting 124).stop tri_30_2
theorem two_0 : TwoDead 67 11 [] 0 :=
  (goodA setting 0 7 67).cut two_0_1 <|
  (goodA setting 0 7 67).cut two_0_2 <|
  (goodA setting 0 7 67).cut two_0_3 <|
  (goodA setting 0 7 67).cut two_0_4 <|
  (goodA setting 0 7 67).stop two_0_5
theorem two_1 : TwoDead 17 11 [] 0 :=
  (goodA setting 0 7 17).cut two_1_1 <|
  (goodA setting 0 7 17).cut two_1_2 <|
  (goodA setting 0 7 17).cut two_1_3 <|
  (goodA setting 0 7 17).cut two_1_4 <|
  (goodA setting 0 7 17).stop two_1_5
theorem two_2 : TwoDead 15 11 [] 0 :=
  (goodA setting 0 7 15).cut two_2_1 <|
  (goodA setting 0 7 15).cut two_2_2 <|
  (goodA setting 0 7 15).stop two_2_3
theorem two_3 : TwoDead 114 11 [] 0 :=
  (goodA setting 0 7 114).cut two_3_1 <|
  (goodA setting 0 7 114).stop two_3_2
theorem two_4 : TwoDead 4 11 [] 0 :=
  (goodA setting 0 7 4).cut two_4_1 <|
  (goodA setting 0 7 4).stop two_4_2
theorem two_5 : TwoDead 30 11 [] 0 :=
  (goodA setting 0 7 30).cut two_5_1 <|
  (goodA setting 0 7 30).stop two_5_2
theorem two_6 : TwoDead 120 11 [] 0 :=
  (goodA setting 0 7 120).cut two_6_1 <|
  (goodA setting 0 7 120).stop two_6_2
theorem two_7 : TwoDead 58 11 [] 0 :=
  (goodA setting 0 7 58).cut two_7_1 <|
  (goodA setting 0 7 58).stop two_7_2
theorem two_8 : TwoDead 10 11 [] 0 :=
  (goodA setting 0 7 10).cut two_8_1 <|
  (goodA setting 0 7 10).stop two_8_2
theorem two_9 : TwoDead 13 11 [] 0 :=
  (goodA setting 0 7 13).cut two_9_1 <|
  (goodA setting 0 7 13).stop two_9_2
theorem two_10 : TwoDead 5 11 [] 0 :=
  (goodA setting 0 7 5).cut two_10_1 <|
  (goodA setting 0 7 5).stop two_10_2
theorem two_11 : TwoDead 19 11 [] 0 :=
  (goodA setting 0 7 19).cut two_11_1 <|
  (goodA setting 0 7 19).stop two_11_2
theorem two_12 : TwoDead 2 11 [] 0 :=
  (goodA setting 0 7 2).cut two_12_1 <|
  (goodA setting 0 7 2).stop two_12_2
theorem two_13 : TwoDead 47 11 [] 0 :=
  (goodA setting 0 7 47).cut two_13_1 <|
  (goodA setting 0 7 47).stop two_13_2
theorem two_14 : TwoDead 66 11 [] 0 :=
  (goodA setting 0 7 66).cut two_14_1 <|
  (goodA setting 0 7 66).stop two_14_2
theorem two_15 : TwoDead 32 11 [] 0 :=
  (goodA setting 0 7 32).cut two_15_1 <|
  (goodA setting 0 7 32).stop two_15_2
theorem two_16 : TwoDead 76 11 [] 0 :=
  (goodA setting 0 7 76).cut two_16_1 <|
  (goodA setting 0 7 76).stop two_16_2
theorem two_17 : TwoDead 42 11 [] 0 :=
  (goodA setting 0 7 42).cut two_17_1 <|
  (goodA setting 0 7 42).stop two_17_2
theorem two_18 : TwoDead 108 11 [] 0 :=
  (goodA setting 0 7 108).cut two_18_1 <|
  (goodA setting 0 7 108).stop two_18_2
theorem two_19 : TwoDead 6 11 [] 0 :=
  (goodA setting 0 7 6).cut two_19_1 <|
  (goodA setting 0 7 6).stop two_19_2
theorem two_20 : TwoDead 61 11 [] 0 :=
  (goodA setting 0 7 61).cut two_20_1 <|
  (goodA setting 0 7 61).stop two_20_2
theorem two_21 : TwoDead 56 11 [] 0 :=
  (goodA setting 0 7 56).cut two_21_1 <|
  (goodA setting 0 7 56).stop two_21_2
theorem two_22 : TwoDead 11 11 [] 0 :=
  (goodA setting 0 7 11).cut two_22_1 <|
  (goodA setting 0 7 11).stop two_22_2
theorem two_23 : TwoDead 23 11 [] 0 :=
  (goodA setting 0 7 23).cut two_23_1 <|
  (goodA setting 0 7 23).stop two_23_2
theorem two_24 : TwoDead 113 11 [] 0 :=
  (goodA setting 0 7 113).cut two_24_1 <|
  (goodA setting 0 7 113).stop two_24_2
theorem two_25 : TwoDead 12 11 [] 0 :=
  (goodA setting 0 7 12).cut two_25_1 <|
  (goodA setting 0 7 12).stop two_25_2
theorem two_26 : TwoDead 7 11 [] 0 :=
  (goodA setting 0 7 7).cut two_26_1 <|
  (goodA setting 0 7 7).stop two_26_2
theorem two_27 : TwoDead 38 11 [] 0 :=
  (goodA setting 0 7 38).cut two_27_1 <|
  (goodA setting 0 7 38).stop two_27_2
theorem two_28 : TwoDead 1 11 [] 0 :=
  (goodA setting 0 7 1).cut two_28_1 <|
  (goodA setting 0 7 1).stop two_28_2
theorem two_29 : TwoDead 121 11 [] 0 :=
  (goodA setting 0 7 121).cut two_29_1 <|
  (goodA setting 0 7 121).stop two_29_2
theorem two_30 : TwoDead 124 11 [] 0 :=
  (goodA setting 0 7 124).cut two_30_1 <|
  (goodA setting 0 7 124).stop two_30_2
theorem three_0 : ThreeDead 67 12 [] 0 :=
  (goodA setting 1 10 67).cut three_0_1 <|
  (goodA setting 1 10 67).cut three_0_2 <|
  (goodA setting 1 10 67).cut three_0_3 <|
  (goodA setting 1 10 67).cut three_0_4 <|
  (goodA setting 1 10 67).cut three_0_5 <|
  (goodA setting 1 10 67).cut three_0_6 <|
  (goodA setting 1 10 67).cut three_0_7 <|
  (goodA setting 1 10 67).cut three_0_8 <|
  (goodA setting 1 10 67).cut three_0_9 <|
  (goodA setting 1 10 67).cut three_0_10 <|
  (goodA setting 1 10 67).cut three_0_11 <|
  (goodA setting 1 10 67).cut three_0_12 <|
  (goodA setting 1 10 67).cut three_0_13 <|
  (goodA setting 1 10 67).cut three_0_14 <|
  (goodA setting 1 10 67).cut three_0_15 <|
  (goodA setting 1 10 67).cut three_0_16 <|
  (goodA setting 1 10 67).cut three_0_17 <|
  (goodA setting 1 10 67).cut three_0_18 <|
  (goodA setting 1 10 67).cut three_0_19 <|
  (goodA setting 1 10 67).cut three_0_20 <|
  (goodA setting 1 10 67).cut three_0_21 <|
  (goodA setting 1 10 67).cut three_0_22 <|
  (goodA setting 1 10 67).cut three_0_23 <|
  (goodA setting 1 10 67).cut three_0_24 <|
  (goodA setting 1 10 67).cut three_0_25 <|
  (goodA setting 1 10 67).cut three_0_26 <|
  (goodA setting 1 10 67).stop three_0_27
theorem three_1 : ThreeDead 17 12 [] 0 :=
  (goodA setting 1 10 17).cut three_1_1 <|
  (goodA setting 1 10 17).cut three_1_2 <|
  (goodA setting 1 10 17).cut three_1_3 <|
  (goodA setting 1 10 17).cut three_1_4 <|
  (goodA setting 1 10 17).cut three_1_5 <|
  (goodA setting 1 10 17).cut three_1_6 <|
  (goodA setting 1 10 17).cut three_1_7 <|
  (goodA setting 1 10 17).cut three_1_8 <|
  (goodA setting 1 10 17).cut three_1_9 <|
  (goodA setting 1 10 17).cut three_1_10 <|
  (goodA setting 1 10 17).cut three_1_11 <|
  (goodA setting 1 10 17).cut three_1_12 <|
  (goodA setting 1 10 17).cut three_1_13 <|
  (goodA setting 1 10 17).cut three_1_14 <|
  (goodA setting 1 10 17).cut three_1_15 <|
  (goodA setting 1 10 17).cut three_1_16 <|
  (goodA setting 1 10 17).cut three_1_17 <|
  (goodA setting 1 10 17).cut three_1_18 <|
  (goodA setting 1 10 17).cut three_1_19 <|
  (goodA setting 1 10 17).cut three_1_20 <|
  (goodA setting 1 10 17).cut three_1_21 <|
  (goodA setting 1 10 17).stop three_1_22
theorem three_2 : ThreeDead 15 12 [] 0 :=
  (goodA setting 1 10 15).cut three_2_1 <|
  (goodA setting 1 10 15).cut three_2_2 <|
  (goodA setting 1 10 15).cut three_2_3 <|
  (goodA setting 1 10 15).cut three_2_4 <|
  (goodA setting 1 10 15).cut three_2_5 <|
  (goodA setting 1 10 15).cut three_2_6 <|
  (goodA setting 1 10 15).cut three_2_7 <|
  (goodA setting 1 10 15).cut three_2_8 <|
  (goodA setting 1 10 15).cut three_2_9 <|
  (goodA setting 1 10 15).cut three_2_10 <|
  (goodA setting 1 10 15).cut three_2_11 <|
  (goodA setting 1 10 15).cut three_2_12 <|
  (goodA setting 1 10 15).cut three_2_13 <|
  (goodA setting 1 10 15).cut three_2_14 <|
  (goodA setting 1 10 15).cut three_2_15 <|
  (goodA setting 1 10 15).stop three_2_16
theorem three_3 : ThreeDead 114 12 [] 0 :=
  (goodA setting 1 10 114).cut three_3_1 <|
  (goodA setting 1 10 114).cut three_3_2 <|
  (goodA setting 1 10 114).cut three_3_3 <|
  (goodA setting 1 10 114).cut three_3_4 <|
  (goodA setting 1 10 114).cut three_3_5 <|
  (goodA setting 1 10 114).cut three_3_6 <|
  (goodA setting 1 10 114).cut three_3_7 <|
  (goodA setting 1 10 114).cut three_3_8 <|
  (goodA setting 1 10 114).stop three_3_9
theorem three_4 : ThreeDead 4 12 [] 0 :=
  (goodA setting 1 10 4).cut three_4_1 <|
  (goodA setting 1 10 4).cut three_4_2 <|
  (goodA setting 1 10 4).cut three_4_3 <|
  (goodA setting 1 10 4).cut three_4_4 <|
  (goodA setting 1 10 4).cut three_4_5 <|
  (goodA setting 1 10 4).cut three_4_6 <|
  (goodA setting 1 10 4).cut three_4_7 <|
  (goodA setting 1 10 4).stop three_4_8
theorem three_5 : ThreeDead 30 12 [] 0 :=
  (goodA setting 1 10 30).cut three_5_1 <|
  (goodA setting 1 10 30).cut three_5_2 <|
  (goodA setting 1 10 30).cut three_5_3 <|
  (goodA setting 1 10 30).cut three_5_4 <|
  (goodA setting 1 10 30).cut three_5_5 <|
  (goodA setting 1 10 30).cut three_5_6 <|
  (goodA setting 1 10 30).cut three_5_7 <|
  (goodA setting 1 10 30).stop three_5_8
theorem three_6 : ThreeDead 120 12 [] 0 :=
  (goodA setting 1 10 120).cut three_6_1 <|
  (goodA setting 1 10 120).cut three_6_2 <|
  (goodA setting 1 10 120).cut three_6_3 <|
  (goodA setting 1 10 120).stop three_6_4
theorem three_7 : ThreeDead 58 12 [] 0 :=
  (goodA setting 1 10 58).cut three_7_1 <|
  (goodA setting 1 10 58).cut three_7_2 <|
  (goodA setting 1 10 58).cut three_7_3 <|
  (goodA setting 1 10 58).stop three_7_4
theorem three_8 : ThreeDead 10 12 [] 0 :=
  (goodA setting 1 10 10).cut three_8_1 <|
  (goodA setting 1 10 10).cut three_8_2 <|
  (goodA setting 1 10 10).cut three_8_3 <|
  (goodA setting 1 10 10).cut three_8_4 <|
  (goodA setting 1 10 10).stop three_8_5
theorem three_9 : ThreeDead 13 12 [] 0 :=
  (goodA setting 1 10 13).cut three_9_1 <|
  (goodA setting 1 10 13).cut three_9_2 <|
  (goodA setting 1 10 13).cut three_9_3 <|
  (goodA setting 1 10 13).cut three_9_4 <|
  (goodA setting 1 10 13).stop three_9_5
theorem three_10 : ThreeDead 5 12 [] 0 :=
  (goodA setting 1 10 5).cut three_10_1 <|
  (goodA setting 1 10 5).cut three_10_2 <|
  (goodA setting 1 10 5).stop three_10_3
theorem three_11 : ThreeDead 19 12 [] 0 :=
  (goodA setting 1 10 19).cut three_11_1 <|
  (goodA setting 1 10 19).cut three_11_2 <|
  (goodA setting 1 10 19).stop three_11_3
theorem three_12 : ThreeDead 2 12 [] 0 :=
  (goodA setting 1 10 2).cut three_12_1 <|
  (goodA setting 1 10 2).stop three_12_2
theorem three_13 : ThreeDead 47 12 [] 0 :=
  (goodA setting 1 10 47).cut three_13_1 <|
  (goodA setting 1 10 47).stop three_13_2
theorem three_14 : ThreeDead 66 12 [] 0 :=
  (goodA setting 1 10 66).cut three_14_1 <|
  (goodA setting 1 10 66).stop three_14_2
theorem three_15 : ThreeDead 32 12 [] 0 :=
  (goodA setting 1 10 32).cut three_15_1 <|
  (goodA setting 1 10 32).stop three_15_2
theorem three_16 : ThreeDead 76 12 [] 0 :=
  (goodA setting 1 10 76).cut three_16_1 <|
  (goodA setting 1 10 76).stop three_16_2
theorem three_17 : ThreeDead 42 12 [] 0 :=
  (goodA setting 1 10 42).cut three_17_1 <|
  (goodA setting 1 10 42).stop three_17_2
theorem three_18 : ThreeDead 108 12 [] 0 :=
  (goodA setting 1 10 108).cut three_18_1 <|
  (goodA setting 1 10 108).stop three_18_2
theorem three_19 : ThreeDead 6 12 [] 0 :=
  (goodA setting 1 10 6).cut three_19_1 <|
  (goodA setting 1 10 6).stop three_19_2
theorem three_20 : ThreeDead 61 12 [] 0 :=
  (goodA setting 1 10 61).cut three_20_1 <|
  (goodA setting 1 10 61).stop three_20_2
theorem three_21 : ThreeDead 56 12 [] 0 :=
  (goodA setting 1 10 56).cut three_21_1 <|
  (goodA setting 1 10 56).stop three_21_2
theorem three_22 : ThreeDead 11 12 [] 0 :=
  (goodA setting 1 10 11).cut three_22_1 <|
  (goodA setting 1 10 11).stop three_22_2
theorem three_23 : ThreeDead 23 12 [] 0 :=
  (goodA setting 1 10 23).cut three_23_1 <|
  (goodA setting 1 10 23).stop three_23_2
theorem three_24 : ThreeDead 113 12 [] 0 :=
  (goodA setting 1 10 113).cut three_24_1 <|
  (goodA setting 1 10 113).stop three_24_2
theorem three_25 : ThreeDead 12 12 [] 0 :=
  (goodA setting 1 10 12).cut three_25_1 <|
  (goodA setting 1 10 12).stop three_25_2
theorem three_26 : ThreeDead 7 12 [] 0 :=
  (goodA setting 1 10 7).cut three_26_1 <|
  (goodA setting 1 10 7).stop three_26_2
theorem three_27 : ThreeDead 38 12 [] 0 :=
  (goodA setting 1 10 38).cut three_27_1 <|
  (goodA setting 1 10 38).stop three_27_2
theorem three_28 : ThreeDead 1 12 [] 0 :=
  (goodA setting 1 10 1).cut three_28_1 <|
  (goodA setting 1 10 1).stop three_28_2
theorem three_29 : ThreeDead 121 12 [] 0 :=
  (goodA setting 1 10 121).cut three_29_1 <|
  (goodA setting 1 10 121).stop three_29_2
theorem three_30 : ThreeDead 124 12 [] 0 :=
  (goodA setting 1 10 124).cut three_30_1 <|
  (goodA setting 1 10 124).stop three_30_2
theorem clique_0 : CliqueDead 10 [] 0 :=
  (goodK setting).cut clique_0_1 <|
  (goodK setting).cut clique_0_2 <|
  (goodK setting).cut clique_0_3 <|
  (goodK setting).cut clique_0_4 <|
  (goodK setting).cut clique_0_5 <|
  (goodK setting).cut clique_0_6 <|
  (goodK setting).cut clique_0_7 <|
  (goodK setting).cut clique_0_8 <|
  (goodK setting).cut clique_0_9 <|
  (goodK setting).cut clique_0_10 <|
  (goodK setting).cut clique_0_11 <|
  (goodK setting).cut clique_0_12 <|
  (goodK setting).cut clique_0_13 <|
  (goodK setting).cut clique_0_14 <|
  (goodK setting).cut clique_0_15 <|
  (goodK setting).stop clique_0_16
theorem pair_0 : PairDead 121 0 :=
  setting.pairs_cut pair_0_1 <|
  setting.pairs_cut pair_0_2 <|
  DeadP.none
theorem pair_1 : PairDead 129 0 :=
  setting.pairs_cut pair_1_1 <|
  setting.pairs_cut pair_1_2 <|
  DeadP.none
theorem pair_2 : PairDead 113 0 :=
  setting.pairs_cut pair_2_1 <|
  setting.pairs_cut pair_2_2 <|
  DeadP.none
theorem pair_3 : PairDead 71 0 :=
  setting.pairs_cut pair_3_1 <|
  setting.pairs_cut pair_3_2 <|
  DeadP.none
theorem pair_4 : PairDead 56 0 :=
  setting.pairs_cut pair_4_1 <|
  setting.pairs_cut pair_4_2 <|
  DeadP.none
theorem pair_5 : PairDead 139 0 :=
  setting.pairs_cut pair_5_1 <|
  setting.pairs_cut pair_5_2 <|
  DeadP.none
theorem pair_6 : PairDead 162 0 :=
  setting.pairs_cut pair_6_1 <|
  setting.pairs_cut pair_6_2 <|
  DeadP.none
theorem pair_7 : PairDead 85 0 :=
  setting.pairs_cut pair_7_1 <|
  setting.pairs_cut pair_7_2 <|
  DeadP.none
theorem pair_8 : PairDead 100 0 :=
  setting.pairs_cut pair_8_1 <|
  setting.pairs_cut pair_8_2 <|
  DeadP.none
theorem pair_9 : PairDead 151 0 :=
  setting.pairs_cut pair_9_1 <|
  setting.pairs_cut pair_9_2 <|
  DeadP.none
theorem pair_10 : PairDead 11 0 :=
  setting.pairs_cut pair_10_1 <|
  setting.pairs_cut pair_10_2 <|
  DeadP.none
theorem pair_11 : PairDead 125 0 :=
  setting.pairs_cut pair_11_1 <|
  setting.pairs_cut pair_11_2 <|
  DeadP.none
theorem pair_12 : PairDead 45 0 :=
  setting.pairs_cut pair_12_1 <|
  setting.pairs_cut pair_12_2 <|
  DeadP.none
theorem pair_13 : PairDead 87 0 :=
  setting.pairs_cut pair_13_1 <|
  setting.pairs_cut pair_13_2 <|
  DeadP.none
theorem pair_14 : PairDead 167 0 :=
  setting.pairs_cut pair_14_1 <|
  setting.pairs_cut pair_14_2 <|
  DeadP.none
theorem pair_15 : PairDead 2 0 :=
  setting.pairs_cut pair_15_1 <|
  setting.pairs_cut pair_15_2 <|
  DeadP.none
theorem pair_16 : PairDead 88 0 :=
  setting.pairs_cut pair_16_1 <|
  setting.pairs_cut pair_16_2 <|
  DeadP.none
theorem pair_17 : PairDead 25 0 :=
  setting.pairs_cut pair_17_1 <|
  setting.pairs_cut pair_17_2 <|
  DeadP.none
theorem pair_18 : PairDead 66 0 :=
  setting.pairs_cut pair_18_1 <|
  setting.pairs_cut pair_18_2 <|
  DeadP.none
theorem pair_19 : PairDead 74 0 :=
  setting.pairs_cut pair_19_1 <|
  setting.pairs_cut pair_19_2 <|
  DeadP.none
theorem pair_20 : PairDead 81 0 :=
  setting.pairs_cut pair_20_1 <|
  setting.pairs_cut pair_20_2 <|
  DeadP.none
theorem pair_21 : PairDead 7 0 :=
  setting.pairs_cut pair_21_1 <|
  setting.pairs_cut pair_21_2 <|
  DeadP.none
theorem pair_22 : PairDead 124 0 :=
  setting.pairs_cut pair_22_1 <|
  setting.pairs_cut pair_22_2 <|
  DeadP.none
theorem pair_23 : PairDead 165 0 :=
  setting.pairs_cut pair_23_1 <|
  setting.pairs_cut pair_23_2 <|
  DeadP.none
theorem pair_24 : PairDead 182 0 :=
  setting.pairs_cut pair_24_1 <|
  setting.pairs_cut pair_24_2 <|
  DeadP.none
theorem pair_25 : PairDead 19 0 :=
  setting.pairs_cut pair_25_1 <|
  setting.pairs_cut pair_25_2 <|
  DeadP.none
theorem pair_26 : PairDead 78 0 :=
  setting.pairs_cut pair_26_1 <|
  setting.pairs_cut pair_26_2 <|
  DeadP.none
theorem pair_27 : PairDead 38 0 :=
  setting.pairs_cut pair_27_1 <|
  setting.pairs_cut pair_27_2 <|
  DeadP.none
theorem pair_28 : PairDead 47 0 :=
  setting.pairs_cut pair_28_1 <|
  setting.pairs_cut pair_28_2 <|
  DeadP.none
theorem pair_29 : PairDead 157 0 :=
  setting.pairs_cut pair_29_1 <|
  setting.pairs_cut pair_29_2 <|
  DeadP.none
theorem pair_30 : PairDead 149 0 :=
  setting.pairs_cut pair_30_1 <|
  setting.pairs_cut pair_30_2 <|
  DeadP.none
theorem pair_31 : PairDead 31 0 :=
  setting.pairs_cut pair_31_1 <|
  setting.pairs_cut pair_31_2 <|
  DeadP.none
theorem pair_32 : PairDead 152 0 :=
  setting.pairs_cut pair_32_1 <|
  setting.pairs_cut pair_32_2 <|
  DeadP.none
theorem pair_33 : PairDead 130 0 :=
  setting.pairs_cut pair_33_1 <|
  setting.pairs_cut pair_33_2 <|
  DeadP.none
theorem pair_34 : PairDead 114 0 :=
  setting.pairs_cut pair_34_1 <|
  setting.pairs_cut pair_34_2 <|
  DeadP.none
theorem pair_35 : PairDead 41 0 :=
  setting.pairs_cut pair_35_1 <|
  setting.pairs_cut pair_35_2 <|
  DeadP.none
theorem pair_36 : PairDead 86 0 :=
  setting.pairs_cut pair_36_1 <|
  setting.pairs_cut pair_36_2 <|
  DeadP.none
theorem pair_37 : PairDead 42 0 :=
  setting.pairs_cut pair_37_1 <|
  setting.pairs_cut pair_37_2 <|
  DeadP.none
theorem pair_38 : PairDead 154 0 :=
  setting.pairs_cut pair_38_1 <|
  setting.pairs_cut pair_38_2 <|
  DeadP.none
theorem pair_39 : PairDead 108 0 :=
  setting.pairs_cut pair_39_1 <|
  setting.pairs_cut pair_39_2 <|
  DeadP.none
theorem pair_40 : PairDead 29 0 :=
  setting.pairs_cut pair_40_1 <|
  setting.pairs_cut pair_40_2 <|
  DeadP.none
theorem pair_41 : PairDead 173 0 :=
  setting.pairs_cut pair_41_1 <|
  setting.pairs_cut pair_41_2 <|
  DeadP.none
theorem pair_42 : PairDead 115 0 :=
  setting.pairs_cut pair_42_1 <|
  setting.pairs_cut pair_42_2 <|
  DeadP.none
theorem pair_43 : PairDead 111 0 :=
  setting.pairs_cut pair_43_1 <|
  setting.pairs_cut pair_43_2 <|
  DeadP.none
theorem pair_44 : PairDead 164 0 :=
  setting.pairs_cut pair_44_1 <|
  setting.pairs_cut pair_44_2 <|
  DeadP.none
theorem pair_45 : PairDead 147 0 :=
  setting.pairs_cut pair_45_1 <|
  setting.pairs_cut pair_45_2 <|
  DeadP.none
theorem pair_46 : PairDead 58 0 :=
  setting.pairs_cut pair_46_1 <|
  setting.pairs_cut pair_46_2 <|
  DeadP.none
theorem pair_47 : PairDead 21 0 :=
  setting.pairs_cut pair_47_1 <|
  setting.pairs_cut pair_47_2 <|
  DeadP.none
theorem pair_48 : PairDead 12 0 :=
  setting.pairs_cut pair_48_1 <|
  setting.pairs_cut pair_48_2 <|
  DeadP.none
theorem pair_49 : PairDead 107 0 :=
  setting.pairs_cut pair_49_1 <|
  setting.pairs_cut pair_49_2 <|
  DeadP.none
theorem pair_50 : PairDead 137 0 :=
  setting.pairs_cut pair_50_1 <|
  setting.pairs_cut pair_50_2 <|
  DeadP.none
theorem pair_51 : PairDead 102 0 :=
  setting.pairs_cut pair_51_1 <|
  DeadP.none
theorem pair_52 : PairDead 23 0 :=
  setting.pairs_cut pair_52_1 <|
  DeadP.none
theorem pair_53 : PairDead 143 0 :=
  setting.pairs_cut pair_53_1 <|
  DeadP.none
theorem pair_54 : PairDead 55 0 :=
  setting.pairs_cut pair_54_1 <|
  DeadP.none
theorem pair_55 : PairDead 67 0 :=
  setting.pairs_cut pair_55_1 <|
  DeadP.none
theorem pair_56 : PairDead 145 0 :=
  setting.pairs_cut pair_56_1 <|
  DeadP.none
theorem pair_57 : PairDead 148 0 :=
  setting.pairs_cut pair_57_1 <|
  DeadP.none
theorem pair_58 : PairDead 62 0 :=
  setting.pairs_cut pair_58_1 <|
  DeadP.none
theorem pair_59 : PairDead 1 0 :=
  setting.pairs_cut pair_59_1 <|
  DeadP.none
theorem pair_60 : PairDead 76 0 :=
  setting.pairs_cut pair_60_1 <|
  DeadP.none
theorem pair_61 : PairDead 116 0 :=
  setting.pairs_cut pair_61_1 <|
  DeadP.none
theorem pair_62 : PairDead 169 0 :=
  setting.pairs_cut pair_62_1 <|
  DeadP.none
theorem pair_63 : PairDead 6 0 :=
  setting.pairs_cut pair_63_1 <|
  DeadP.none
theorem pair_64 : PairDead 44 0 :=
  setting.pairs_cut pair_64_1 <|
  DeadP.none
theorem pair_65 : PairDead 181 0 :=
  setting.pairs_cut pair_65_1 <|
  DeadP.none
theorem pair_66 : PairDead 5 0 :=
  setting.pairs_cut pair_66_1 <|
  DeadP.none
theorem pair_67 : PairDead 30 0 :=
  setting.pairs_cut pair_67_1 <|
  DeadP.none
theorem pair_68 : PairDead 10 0 :=
  setting.pairs_cut pair_68_1 <|
  DeadP.none
theorem pair_69 : PairDead 4 0 :=
  setting.pairs_cut pair_69_1 <|
  DeadP.none
theorem pair_70 : PairDead 15 0 :=
  setting.pairs_cut pair_70_1 <|
  DeadP.none
theorem pair_71 : PairDead 104 0 :=
  setting.pairs_cut pair_71_1 <|
  DeadP.none
theorem pair_72 : PairDead 13 0 :=
  setting.pairs_cut pair_72_1 <|
  DeadP.none
theorem pair_73 : PairDead 178 0 :=
  setting.pairs_cut pair_73_1 <|
  DeadP.none
theorem pair_74 : PairDead 20 0 :=
  setting.pairs_cut pair_74_1 <|
  DeadP.none
theorem pair_75 : PairDead 177 0 :=
  setting.pairs_cut pair_75_1 <|
  DeadP.none
theorem pair_76 : PairDead 103 0 :=
  setting.pairs_cut pair_76_1 <|
  DeadP.none
theorem pair_77 : PairDead 48 0 :=
  setting.pairs_cut pair_77_1 <|
  DeadP.none
theorem pair_78 : PairDead 54 0 :=
  setting.pairs_cut pair_78_1 <|
  DeadP.none
theorem pair_79 : PairDead 64 0 :=
  setting.pairs_cut pair_79_1 <|
  DeadP.none
theorem pair_80 : PairDead 168 0 :=
  setting.pairs_cut pair_80_1 <|
  DeadP.none
theorem pair_81 : PairDead 134 0 :=
  setting.pairs_cut pair_81_1 <|
  DeadP.none
theorem pair_82 : PairDead 9 0 :=
  setting.pairs_cut pair_82_1 <|
  DeadP.none
theorem pair_83 : PairDead 32 0 :=
  setting.pairs_cut pair_83_1 <|
  DeadP.none
theorem pair_84 : PairDead 109 0 :=
  setting.pairs_cut pair_84_1 <|
  DeadP.none
theorem pair_85 : PairDead 16 0 :=
  setting.pairs_cut pair_85_1 <|
  DeadP.none
theorem pair_86 : PairDead 17 0 :=
  setting.pairs_cut pair_86_1 <|
  DeadP.none
theorem pair_87 : PairDead 93 0 :=
  setting.pairs_cut pair_87_1 <|
  DeadP.none
theorem pair_88 : PairDead 120 0 :=
  setting.pairs_cut pair_88_1 <|
  DeadP.none
theorem pair_89 : PairDead 73 0 :=
  setting.pairs_cut pair_89_1 <|
  DeadP.none
theorem pair_90 : PairDead 61 0 :=
  setting.pairs_cut pair_90_1 <|
  DeadP.none

theorem triangles : ∀ r ∈ reps, TriangleDead r 13 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨tri_0, List.forall_mem_cons.2 ⟨tri_1, List.forall_mem_cons.2 ⟨tri_2, List.forall_mem_cons.2 ⟨tri_3, List.forall_mem_cons.2 ⟨tri_4, List.forall_mem_cons.2 ⟨tri_5, List.forall_mem_cons.2 ⟨tri_6, List.forall_mem_cons.2 ⟨tri_7, List.forall_mem_cons.2 ⟨tri_8, List.forall_mem_cons.2 ⟨tri_9, List.forall_mem_cons.2 ⟨tri_10, List.forall_mem_cons.2 ⟨tri_11, List.forall_mem_cons.2 ⟨tri_12, List.forall_mem_cons.2 ⟨tri_13, List.forall_mem_cons.2 ⟨tri_14, List.forall_mem_cons.2 ⟨tri_15, List.forall_mem_cons.2 ⟨tri_16, List.forall_mem_cons.2 ⟨tri_17, List.forall_mem_cons.2 ⟨tri_18, List.forall_mem_cons.2 ⟨tri_19, List.forall_mem_cons.2 ⟨tri_20, List.forall_mem_cons.2 ⟨tri_21, List.forall_mem_cons.2 ⟨tri_22, List.forall_mem_cons.2 ⟨tri_23, List.forall_mem_cons.2 ⟨tri_24, List.forall_mem_cons.2 ⟨tri_25, List.forall_mem_cons.2 ⟨tri_26, List.forall_mem_cons.2 ⟨tri_27, List.forall_mem_cons.2 ⟨tri_28, List.forall_mem_cons.2 ⟨tri_29, List.forall_mem_cons.2 ⟨tri_30, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem twos : ∀ r ∈ reps, TwoDead r 11 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨two_0, List.forall_mem_cons.2 ⟨two_1, List.forall_mem_cons.2 ⟨two_2, List.forall_mem_cons.2 ⟨two_3, List.forall_mem_cons.2 ⟨two_4, List.forall_mem_cons.2 ⟨two_5, List.forall_mem_cons.2 ⟨two_6, List.forall_mem_cons.2 ⟨two_7, List.forall_mem_cons.2 ⟨two_8, List.forall_mem_cons.2 ⟨two_9, List.forall_mem_cons.2 ⟨two_10, List.forall_mem_cons.2 ⟨two_11, List.forall_mem_cons.2 ⟨two_12, List.forall_mem_cons.2 ⟨two_13, List.forall_mem_cons.2 ⟨two_14, List.forall_mem_cons.2 ⟨two_15, List.forall_mem_cons.2 ⟨two_16, List.forall_mem_cons.2 ⟨two_17, List.forall_mem_cons.2 ⟨two_18, List.forall_mem_cons.2 ⟨two_19, List.forall_mem_cons.2 ⟨two_20, List.forall_mem_cons.2 ⟨two_21, List.forall_mem_cons.2 ⟨two_22, List.forall_mem_cons.2 ⟨two_23, List.forall_mem_cons.2 ⟨two_24, List.forall_mem_cons.2 ⟨two_25, List.forall_mem_cons.2 ⟨two_26, List.forall_mem_cons.2 ⟨two_27, List.forall_mem_cons.2 ⟨two_28, List.forall_mem_cons.2 ⟨two_29, List.forall_mem_cons.2 ⟨two_30, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem threes : ∀ r ∈ reps, ThreeDead r 12 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨three_0, List.forall_mem_cons.2 ⟨three_1, List.forall_mem_cons.2 ⟨three_2, List.forall_mem_cons.2 ⟨three_3, List.forall_mem_cons.2 ⟨three_4, List.forall_mem_cons.2 ⟨three_5, List.forall_mem_cons.2 ⟨three_6, List.forall_mem_cons.2 ⟨three_7, List.forall_mem_cons.2 ⟨three_8, List.forall_mem_cons.2 ⟨three_9, List.forall_mem_cons.2 ⟨three_10, List.forall_mem_cons.2 ⟨three_11, List.forall_mem_cons.2 ⟨three_12, List.forall_mem_cons.2 ⟨three_13, List.forall_mem_cons.2 ⟨three_14, List.forall_mem_cons.2 ⟨three_15, List.forall_mem_cons.2 ⟨three_16, List.forall_mem_cons.2 ⟨three_17, List.forall_mem_cons.2 ⟨three_18, List.forall_mem_cons.2 ⟨three_19, List.forall_mem_cons.2 ⟨three_20, List.forall_mem_cons.2 ⟨three_21, List.forall_mem_cons.2 ⟨three_22, List.forall_mem_cons.2 ⟨three_23, List.forall_mem_cons.2 ⟨three_24, List.forall_mem_cons.2 ⟨three_25, List.forall_mem_cons.2 ⟨three_26, List.forall_mem_cons.2 ⟨three_27, List.forall_mem_cons.2 ⟨three_28, List.forall_mem_cons.2 ⟨three_29, List.forall_mem_cons.2 ⟨three_30, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem all_pairs : ∀ r ∈ reps2, PairDead r 0 := by
  unfold reps2
  exact List.forall_mem_cons.2 ⟨pair_0, List.forall_mem_cons.2 ⟨pair_1, List.forall_mem_cons.2 ⟨pair_2, List.forall_mem_cons.2 ⟨pair_3, List.forall_mem_cons.2 ⟨pair_4, List.forall_mem_cons.2 ⟨pair_5, List.forall_mem_cons.2 ⟨pair_6, List.forall_mem_cons.2 ⟨pair_7, List.forall_mem_cons.2 ⟨pair_8, List.forall_mem_cons.2 ⟨pair_9, List.forall_mem_cons.2 ⟨pair_10, List.forall_mem_cons.2 ⟨pair_11, List.forall_mem_cons.2 ⟨pair_12, List.forall_mem_cons.2 ⟨pair_13, List.forall_mem_cons.2 ⟨pair_14, List.forall_mem_cons.2 ⟨pair_15, List.forall_mem_cons.2 ⟨pair_16, List.forall_mem_cons.2 ⟨pair_17, List.forall_mem_cons.2 ⟨pair_18, List.forall_mem_cons.2 ⟨pair_19, List.forall_mem_cons.2 ⟨pair_20, List.forall_mem_cons.2 ⟨pair_21, List.forall_mem_cons.2 ⟨pair_22, List.forall_mem_cons.2 ⟨pair_23, List.forall_mem_cons.2 ⟨pair_24, List.forall_mem_cons.2 ⟨pair_25, List.forall_mem_cons.2 ⟨pair_26, List.forall_mem_cons.2 ⟨pair_27, List.forall_mem_cons.2 ⟨pair_28, List.forall_mem_cons.2 ⟨pair_29, List.forall_mem_cons.2 ⟨pair_30, List.forall_mem_cons.2 ⟨pair_31, List.forall_mem_cons.2 ⟨pair_32, List.forall_mem_cons.2 ⟨pair_33, List.forall_mem_cons.2 ⟨pair_34, List.forall_mem_cons.2 ⟨pair_35, List.forall_mem_cons.2 ⟨pair_36, List.forall_mem_cons.2 ⟨pair_37, List.forall_mem_cons.2 ⟨pair_38, List.forall_mem_cons.2 ⟨pair_39, List.forall_mem_cons.2 ⟨pair_40, List.forall_mem_cons.2 ⟨pair_41, List.forall_mem_cons.2 ⟨pair_42, List.forall_mem_cons.2 ⟨pair_43, List.forall_mem_cons.2 ⟨pair_44, List.forall_mem_cons.2 ⟨pair_45, List.forall_mem_cons.2 ⟨pair_46, List.forall_mem_cons.2 ⟨pair_47, List.forall_mem_cons.2 ⟨pair_48, List.forall_mem_cons.2 ⟨pair_49, List.forall_mem_cons.2 ⟨pair_50, List.forall_mem_cons.2 ⟨pair_51, List.forall_mem_cons.2 ⟨pair_52, List.forall_mem_cons.2 ⟨pair_53, List.forall_mem_cons.2 ⟨pair_54, List.forall_mem_cons.2 ⟨pair_55, List.forall_mem_cons.2 ⟨pair_56, List.forall_mem_cons.2 ⟨pair_57, List.forall_mem_cons.2 ⟨pair_58, List.forall_mem_cons.2 ⟨pair_59, List.forall_mem_cons.2 ⟨pair_60, List.forall_mem_cons.2 ⟨pair_61, List.forall_mem_cons.2 ⟨pair_62, List.forall_mem_cons.2 ⟨pair_63, List.forall_mem_cons.2 ⟨pair_64, List.forall_mem_cons.2 ⟨pair_65, List.forall_mem_cons.2 ⟨pair_66, List.forall_mem_cons.2 ⟨pair_67, List.forall_mem_cons.2 ⟨pair_68, List.forall_mem_cons.2 ⟨pair_69, List.forall_mem_cons.2 ⟨pair_70, List.forall_mem_cons.2 ⟨pair_71, List.forall_mem_cons.2 ⟨pair_72, List.forall_mem_cons.2 ⟨pair_73, List.forall_mem_cons.2 ⟨pair_74, List.forall_mem_cons.2 ⟨pair_75, List.forall_mem_cons.2 ⟨pair_76, List.forall_mem_cons.2 ⟨pair_77, List.forall_mem_cons.2 ⟨pair_78, List.forall_mem_cons.2 ⟨pair_79, List.forall_mem_cons.2 ⟨pair_80, List.forall_mem_cons.2 ⟨pair_81, List.forall_mem_cons.2 ⟨pair_82, List.forall_mem_cons.2 ⟨pair_83, List.forall_mem_cons.2 ⟨pair_84, List.forall_mem_cons.2 ⟨pair_85, List.forall_mem_cons.2 ⟨pair_86, List.forall_mem_cons.2 ⟨pair_87, List.forall_mem_cons.2 ⟨pair_88, List.forall_mem_cons.2 ⟨pair_89, List.forall_mem_cons.2 ⟨pair_90, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every clique has at most 12 points. -/
theorem w12 : CliqueLe 733 sq 12 := clique_jobs setting (by decide) clique_0
/-- c ≤ 16 -/
theorem c16 : ClusterLe 733 sq 16 := cluster_jobs setting w12 (by decide) (by decide) reps_ok triangles reps2_ok all_pairs
/-- e ≤ 11 -/
theorem e11 (x : W 733) (H : Finset (W 733)) (nb : ∀ y ∈ H, (base 733 sq).Adj x y) (mu : Multi (base 733 sq) H) :
    H.card ≤ parts (base 733 sq) H + 11 :=
  excess_jobs setting w12 c16 (by decide) reps_ok (fun s hs => match s, hs with
    | 0, _ => twos | 1, _ => threes
    | s+2, hs => absurd hs (by omega)) x H nb (Or.inl (by decide)) mu

end Copies.Q733

#print axioms Copies.Q733.w12
#print axioms Copies.Q733.c16
#print axioms Copies.Q733.e11
