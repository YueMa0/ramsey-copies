/- q = 1361: the pieces put together, part 10 of 15. -/
import RamseyCopies.Q1361.S063
import RamseyCopies.Q1361.S064
import RamseyCopies.Q1361.S065
import RamseyCopies.Q1361.S066
import RamseyCopies.Q1361.S067
import RamseyCopies.Q1361.S068
import RamseyCopies.Q1361.S069
import RamseyCopies.Q1361.S070
import RamseyCopies.Q1361.S071

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 238 steps

theorem iso2_14_at_6_dead : IsolatedDead 2 162 12 [6] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_2 <|
  (fitS setting half 2 16 162).cut iso2_14_3 <|
  (fitS setting half 2 16 162).cut iso2_14_4 <|
  (fitS setting half 2 16 162).stop iso2_14_5
theorem iso2_14_at_10_dead : IsolatedDead 2 162 12 [10] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_7 <|
  (fitS setting half 2 16 162).cut iso2_14_8 <|
  (fitS setting half 2 16 162).stop iso2_14_9
theorem iso2_14_at_11_dead : IsolatedDead 2 162 12 [11] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_10 <|
  (fitS setting half 2 16 162).cut iso2_14_11 <|
  (fitS setting half 2 16 162).cut iso2_14_12 <|
  (fitS setting half 2 16 162).cut iso2_14_13 <|
  (fitS setting half 2 16 162).stop iso2_14_14
theorem iso2_14_at_15_dead : IsolatedDead 2 162 12 [15] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_16 <|
  (fitS setting half 2 16 162).cut iso2_14_17 <|
  (fitS setting half 2 16 162).cut iso2_14_18 <|
  (fitS setting half 2 16 162).stop iso2_14_19
theorem iso2_14_at_23_dead : IsolatedDead 2 162 12 [23] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_21 <|
  (fitS setting half 2 16 162).cut iso2_14_22 <|
  (fitS setting half 2 16 162).cut iso2_14_23 <|
  (fitS setting half 2 16 162).stop iso2_14_24
theorem iso2_14_at_26_dead : IsolatedDead 2 162 12 [26] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_26 <|
  (fitS setting half 2 16 162).cut iso2_14_27 <|
  (fitS setting half 2 16 162).cut iso2_14_28 <|
  (fitS setting half 2 16 162).cut iso2_14_29 <|
  (fitS setting half 2 16 162).stop iso2_14_30
theorem iso2_14_at_29_dead : IsolatedDead 2 162 12 [29] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_32 <|
  (fitS setting half 2 16 162).cut iso2_14_33 <|
  (fitS setting half 2 16 162).cut iso2_14_34 <|
  (fitS setting half 2 16 162).stop iso2_14_35
theorem iso2_14_at_38_dead : IsolatedDead 2 162 12 [38] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_37 <|
  (fitS setting half 2 16 162).cut iso2_14_38 <|
  (fitS setting half 2 16 162).cut iso2_14_39 <|
  (fitS setting half 2 16 162).stop iso2_14_40
theorem iso2_14_at_61_dead : IsolatedDead 2 162 12 [61] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_42 <|
  (fitS setting half 2 16 162).cut iso2_14_43 <|
  (fitS setting half 2 16 162).cut iso2_14_44 <|
  (fitS setting half 2 16 162).stop iso2_14_45
theorem iso2_14_at_70_dead : IsolatedDead 2 162 12 [70] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_47 <|
  (fitS setting half 2 16 162).cut iso2_14_48 <|
  (fitS setting half 2 16 162).stop iso2_14_49
theorem iso2_14_at_78_dead : IsolatedDead 2 162 12 [78] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_51 <|
  (fitS setting half 2 16 162).cut iso2_14_52 <|
  (fitS setting half 2 16 162).stop iso2_14_53
theorem iso2_14_at_81_dead : IsolatedDead 2 162 12 [81] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_55 <|
  (fitS setting half 2 16 162).cut iso2_14_56 <|
  (fitS setting half 2 16 162).stop iso2_14_57
theorem iso2_14_at_89_dead : IsolatedDead 2 162 12 [89] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_59 <|
  (fitS setting half 2 16 162).cut iso2_14_60 <|
  (fitS setting half 2 16 162).stop iso2_14_61
theorem iso2_14_at_92_dead : IsolatedDead 2 162 12 [92] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_63 <|
  (fitS setting half 2 16 162).cut iso2_14_64 <|
  (fitS setting half 2 16 162).cut iso2_14_65 <|
  (fitS setting half 2 16 162).stop iso2_14_66
theorem iso2_14_at_122_dead : IsolatedDead 2 162 12 [122] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_68 <|
  (fitS setting half 2 16 162).cut iso2_14_69 <|
  (fitS setting half 2 16 162).cut iso2_14_70 <|
  (fitS setting half 2 16 162).cut iso2_14_71 <|
  (fitS setting half 2 16 162).stop iso2_14_72
theorem iso2_14_at_133_dead : IsolatedDead 2 162 12 [133] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_74 <|
  (fitS setting half 2 16 162).cut iso2_14_75 <|
  (fitS setting half 2 16 162).cut iso2_14_76 <|
  (fitS setting half 2 16 162).cut iso2_14_77 <|
  (fitS setting half 2 16 162).stop iso2_14_78
theorem iso2_14_at_139_dead : IsolatedDead 2 162 12 [139] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_80 <|
  (fitS setting half 2 16 162).cut iso2_14_81 <|
  (fitS setting half 2 16 162).stop iso2_14_82
theorem iso2_14_at_147_dead : IsolatedDead 2 162 12 [147] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_84 <|
  (fitS setting half 2 16 162).cut iso2_14_85 <|
  (fitS setting half 2 16 162).stop iso2_14_86
theorem iso2_14_at_152_dead : IsolatedDead 2 162 12 [152] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_88 <|
  (fitS setting half 2 16 162).cut iso2_14_89 <|
  (fitS setting half 2 16 162).stop iso2_14_90
theorem iso2_14_at_156_dead : IsolatedDead 2 162 12 [156] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_92 <|
  (fitS setting half 2 16 162).cut iso2_14_93 <|
  (fitS setting half 2 16 162).stop iso2_14_94
theorem iso2_14_at_196_dead : IsolatedDead 2 162 12 [196] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_96 <|
  (fitS setting half 2 16 162).cut iso2_14_97 <|
  (fitS setting half 2 16 162).cut iso2_14_98 <|
  (fitS setting half 2 16 162).stop iso2_14_99
theorem iso2_14_at_214_dead : IsolatedDead 2 162 12 [214] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_101 <|
  (fitS setting half 2 16 162).cut iso2_14_102 <|
  (fitS setting half 2 16 162).stop iso2_14_103
theorem iso2_14_at_230_dead : IsolatedDead 2 162 12 [230] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_106 <|
  (fitS setting half 2 16 162).cut iso2_14_107 <|
  (fitS setting half 2 16 162).stop iso2_14_108
theorem iso2_14_at_248_dead : IsolatedDead 2 162 12 [248] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_110 <|
  (fitS setting half 2 16 162).cut iso2_14_111 <|
  (fitS setting half 2 16 162).stop iso2_14_112
theorem iso2_14_at_279_dead : IsolatedDead 2 162 12 [279] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_116 <|
  (fitS setting half 2 16 162).cut iso2_14_117 <|
  (fitS setting half 2 16 162).stop iso2_14_118
theorem iso2_14_at_313_dead : IsolatedDead 2 162 12 [313] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_122 <|
  (fitS setting half 2 16 162).cut iso2_14_123 <|
  (fitS setting half 2 16 162).stop iso2_14_124
theorem iso2_14 : IsolatedDead 2 162 13 [] 0 :=
  (fitS setting half 2 16 162).cut iso2_14_1 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_6_dead <|
  (fitS setting half 2 16 162).cut iso2_14_6 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_10_dead <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_11_dead <|
  (fitS setting half 2 16 162).cut iso2_14_15 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_15_dead <|
  (fitS setting half 2 16 162).cut iso2_14_20 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_23_dead <|
  (fitS setting half 2 16 162).cut iso2_14_25 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_26_dead <|
  (fitS setting half 2 16 162).cut iso2_14_31 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_29_dead <|
  (fitS setting half 2 16 162).cut iso2_14_36 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_38_dead <|
  (fitS setting half 2 16 162).cut iso2_14_41 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_61_dead <|
  (fitS setting half 2 16 162).cut iso2_14_46 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_70_dead <|
  (fitS setting half 2 16 162).cut iso2_14_50 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_78_dead <|
  (fitS setting half 2 16 162).cut iso2_14_54 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_81_dead <|
  (fitS setting half 2 16 162).cut iso2_14_58 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_89_dead <|
  (fitS setting half 2 16 162).cut iso2_14_62 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_92_dead <|
  (fitS setting half 2 16 162).cut iso2_14_67 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_122_dead <|
  (fitS setting half 2 16 162).cut iso2_14_73 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_133_dead <|
  (fitS setting half 2 16 162).cut iso2_14_79 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_139_dead <|
  (fitS setting half 2 16 162).cut iso2_14_83 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_147_dead <|
  (fitS setting half 2 16 162).cut iso2_14_87 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_152_dead <|
  (fitS setting half 2 16 162).cut iso2_14_91 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_156_dead <|
  (fitS setting half 2 16 162).cut iso2_14_95 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_196_dead <|
  (fitS setting half 2 16 162).cut iso2_14_100 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_214_dead <|
  (fitS setting half 2 16 162).cut iso2_14_104 <|
  (fitS setting half 2 16 162).cut iso2_14_105 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_230_dead <|
  (fitS setting half 2 16 162).cut iso2_14_109 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_248_dead <|
  (fitS setting half 2 16 162).cut iso2_14_113 <|
  (fitS setting half 2 16 162).cut iso2_14_114 <|
  (fitS setting half 2 16 162).cut iso2_14_115 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_279_dead <|
  (fitS setting half 2 16 162).cut iso2_14_119 <|
  (fitS setting half 2 16 162).cut iso2_14_120 <|
  (fitS setting half 2 16 162).cut iso2_14_121 <|
  (fitS setting half 2 16 162).point (path := []) iso2_14_at_313_dead <|
  (fitS setting half 2 16 162).cut iso2_14_125 <|
  (fitS setting half 2 16 162).cut iso2_14_126 <|
  (fitS setting half 2 16 162).cut iso2_14_127 <|
  (fitS setting half 2 16 162).cut iso2_14_128 <|
  (fitS setting half 2 16 162).cut iso2_14_129 <|
  (fitS setting half 2 16 162).cut iso2_14_130 <|
  (fitS setting half 2 16 162).cut iso2_14_131 <|
  (fitS setting half 2 16 162).cut iso2_14_132 <|
  (fitS setting half 2 16 162).cut iso2_14_133 <|
  (fitS setting half 2 16 162).cut iso2_14_134 <|
  (fitS setting half 2 16 162).cut iso2_14_135 <|
  (fitS setting half 2 16 162).cut iso2_14_136 <|
  (fitS setting half 2 16 162).cut iso2_14_137 <|
  (fitS setting half 2 16 162).cut iso2_14_138 <|
  (fitS setting half 2 16 162).cut iso2_14_139 <|
  (fitS setting half 2 16 162).cut iso2_14_140 <|
  (fitS setting half 2 16 162).cut iso2_14_141 <|
  (fitS setting half 2 16 162).cut iso2_14_142 <|
  (fitS setting half 2 16 162).cut iso2_14_143 <|
  (fitS setting half 2 16 162).cut iso2_14_144 <|
  (fitS setting half 2 16 162).cut iso2_14_145 <|
  (fitS setting half 2 16 162).cut iso2_14_146 <|
  (fitS setting half 2 16 162).cut iso2_14_147 <|
  (fitS setting half 2 16 162).cut iso2_14_148 <|
  (fitS setting half 2 16 162).cut iso2_14_149 <|
  (fitS setting half 2 16 162).stop iso2_14_150
theorem iso2_15 : IsolatedDead 2 258 13 [] 0 :=
  (fitS setting half 2 16 258).cut iso2_15_1 <|
  (fitS setting half 2 16 258).cut iso2_15_2 <|
  (fitS setting half 2 16 258).cut iso2_15_3 <|
  (fitS setting half 2 16 258).cut iso2_15_4 <|
  (fitS setting half 2 16 258).cut iso2_15_5 <|
  (fitS setting half 2 16 258).cut iso2_15_6 <|
  (fitS setting half 2 16 258).cut iso2_15_7 <|
  (fitS setting half 2 16 258).cut iso2_15_8 <|
  (fitS setting half 2 16 258).cut iso2_15_9 <|
  (fitS setting half 2 16 258).cut iso2_15_10 <|
  (fitS setting half 2 16 258).cut iso2_15_11 <|
  (fitS setting half 2 16 258).cut iso2_15_12 <|
  (fitS setting half 2 16 258).cut iso2_15_13 <|
  (fitS setting half 2 16 258).cut iso2_15_14 <|
  (fitS setting half 2 16 258).cut iso2_15_15 <|
  (fitS setting half 2 16 258).cut iso2_15_16 <|
  (fitS setting half 2 16 258).cut iso2_15_17 <|
  (fitS setting half 2 16 258).cut iso2_15_18 <|
  (fitS setting half 2 16 258).cut iso2_15_19 <|
  (fitS setting half 2 16 258).cut iso2_15_20 <|
  (fitS setting half 2 16 258).cut iso2_15_21 <|
  (fitS setting half 2 16 258).cut iso2_15_22 <|
  (fitS setting half 2 16 258).stop iso2_15_23
theorem iso2_16 : IsolatedDead 2 29 13 [] 0 :=
  (fitS setting half 2 16 29).cut iso2_16_1 <|
  (fitS setting half 2 16 29).cut iso2_16_2 <|
  (fitS setting half 2 16 29).cut iso2_16_3 <|
  (fitS setting half 2 16 29).cut iso2_16_4 <|
  (fitS setting half 2 16 29).cut iso2_16_5 <|
  (fitS setting half 2 16 29).cut iso2_16_6 <|
  (fitS setting half 2 16 29).cut iso2_16_7 <|
  (fitS setting half 2 16 29).cut iso2_16_8 <|
  (fitS setting half 2 16 29).cut iso2_16_9 <|
  (fitS setting half 2 16 29).cut iso2_16_10 <|
  (fitS setting half 2 16 29).cut iso2_16_11 <|
  (fitS setting half 2 16 29).cut iso2_16_12 <|
  (fitS setting half 2 16 29).cut iso2_16_13 <|
  (fitS setting half 2 16 29).cut iso2_16_14 <|
  (fitS setting half 2 16 29).cut iso2_16_15 <|
  (fitS setting half 2 16 29).cut iso2_16_16 <|
  (fitS setting half 2 16 29).cut iso2_16_17 <|
  (fitS setting half 2 16 29).cut iso2_16_18 <|
  (fitS setting half 2 16 29).cut iso2_16_19 <|
  (fitS setting half 2 16 29).cut iso2_16_20 <|
  (fitS setting half 2 16 29).cut iso2_16_21 <|
  (fitS setting half 2 16 29).cut iso2_16_22 <|
  (fitS setting half 2 16 29).cut iso2_16_23 <|
  (fitS setting half 2 16 29).cut iso2_16_24 <|
  (fitS setting half 2 16 29).cut iso2_16_25 <|
  (fitS setting half 2 16 29).cut iso2_16_26 <|
  (fitS setting half 2 16 29).cut iso2_16_27 <|
  (fitS setting half 2 16 29).stop iso2_16_28
theorem iso2_17_at_2_dead : IsolatedDead 2 91 12 [2] 0 :=
  (fitS setting half 2 16 91).cut iso2_17_2 <|
  (fitS setting half 2 16 91).cut iso2_17_3 <|
  (fitS setting half 2 16 91).stop iso2_17_4
theorem iso2_17_at_10_dead : IsolatedDead 2 91 12 [10] 0 :=
  (fitS setting half 2 16 91).cut iso2_17_6 <|
  (fitS setting half 2 16 91).cut iso2_17_7 <|
  (fitS setting half 2 16 91).cut iso2_17_8 <|
  (fitS setting half 2 16 91).stop iso2_17_9
theorem iso2_17_at_39_dead : IsolatedDead 2 91 12 [39] 0 :=
  (fitS setting half 2 16 91).cut iso2_17_12 <|
  (fitS setting half 2 16 91).cut iso2_17_13 <|
  (fitS setting half 2 16 91).cut iso2_17_14 <|
  (fitS setting half 2 16 91).stop iso2_17_15
theorem iso2_17 : IsolatedDead 2 91 13 [] 0 :=
  (fitS setting half 2 16 91).cut iso2_17_1 <|
  (fitS setting half 2 16 91).point (path := []) iso2_17_at_2_dead <|
  (fitS setting half 2 16 91).cut iso2_17_5 <|
  (fitS setting half 2 16 91).point (path := []) iso2_17_at_10_dead <|
  (fitS setting half 2 16 91).cut iso2_17_10 <|
  (fitS setting half 2 16 91).cut iso2_17_11 <|
  (fitS setting half 2 16 91).point (path := []) iso2_17_at_39_dead <|
  (fitS setting half 2 16 91).cut iso2_17_16 <|
  (fitS setting half 2 16 91).cut iso2_17_17 <|
  (fitS setting half 2 16 91).cut iso2_17_18 <|
  (fitS setting half 2 16 91).cut iso2_17_19 <|
  (fitS setting half 2 16 91).cut iso2_17_20 <|
  (fitS setting half 2 16 91).cut iso2_17_21 <|
  (fitS setting half 2 16 91).cut iso2_17_22 <|
  (fitS setting half 2 16 91).cut iso2_17_23 <|
  (fitS setting half 2 16 91).cut iso2_17_24 <|
  (fitS setting half 2 16 91).cut iso2_17_25 <|
  (fitS setting half 2 16 91).cut iso2_17_26 <|
  (fitS setting half 2 16 91).cut iso2_17_27 <|
  (fitS setting half 2 16 91).cut iso2_17_28 <|
  (fitS setting half 2 16 91).cut iso2_17_29 <|
  (fitS setting half 2 16 91).cut iso2_17_30 <|
  (fitS setting half 2 16 91).cut iso2_17_31 <|
  (fitS setting half 2 16 91).cut iso2_17_32 <|
  (fitS setting half 2 16 91).cut iso2_17_33 <|
  (fitS setting half 2 16 91).cut iso2_17_34 <|
  (fitS setting half 2 16 91).cut iso2_17_35 <|
  (fitS setting half 2 16 91).cut iso2_17_36 <|
  (fitS setting half 2 16 91).cut iso2_17_37 <|
  (fitS setting half 2 16 91).cut iso2_17_38 <|
  (fitS setting half 2 16 91).cut iso2_17_39 <|
  (fitS setting half 2 16 91).cut iso2_17_40 <|
  (fitS setting half 2 16 91).stop iso2_17_41
theorem iso2_18_at_2_dead : IsolatedDead 2 25 12 [2] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_2 <|
  (fitS setting half 2 16 25).cut iso2_18_3 <|
  (fitS setting half 2 16 25).stop iso2_18_4
theorem iso2_18_at_23_dead : IsolatedDead 2 25 12 [23] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_7 <|
  (fitS setting half 2 16 25).cut iso2_18_8 <|
  (fitS setting half 2 16 25).cut iso2_18_9 <|
  (fitS setting half 2 16 25).stop iso2_18_10
theorem iso2_18_at_31_dead : IsolatedDead 2 25 12 [31] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_12 <|
  (fitS setting half 2 16 25).cut iso2_18_13 <|
  (fitS setting half 2 16 25).stop iso2_18_14
theorem iso2_18_at_43_dead : IsolatedDead 2 25 12 [43] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_17 <|
  (fitS setting half 2 16 25).cut iso2_18_18 <|
  (fitS setting half 2 16 25).cut iso2_18_19 <|
  (fitS setting half 2 16 25).stop iso2_18_20
theorem iso2_18_at_75_dead : IsolatedDead 2 25 12 [75] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_22 <|
  (fitS setting half 2 16 25).cut iso2_18_23 <|
  (fitS setting half 2 16 25).stop iso2_18_24
theorem iso2_18 : IsolatedDead 2 25 13 [] 0 :=
  (fitS setting half 2 16 25).cut iso2_18_1 <|
  (fitS setting half 2 16 25).point (path := []) iso2_18_at_2_dead <|
  (fitS setting half 2 16 25).cut iso2_18_5 <|
  (fitS setting half 2 16 25).cut iso2_18_6 <|
  (fitS setting half 2 16 25).point (path := []) iso2_18_at_23_dead <|
  (fitS setting half 2 16 25).cut iso2_18_11 <|
  (fitS setting half 2 16 25).point (path := []) iso2_18_at_31_dead <|
  (fitS setting half 2 16 25).cut iso2_18_15 <|
  (fitS setting half 2 16 25).cut iso2_18_16 <|
  (fitS setting half 2 16 25).point (path := []) iso2_18_at_43_dead <|
  (fitS setting half 2 16 25).cut iso2_18_21 <|
  (fitS setting half 2 16 25).point (path := []) iso2_18_at_75_dead <|
  (fitS setting half 2 16 25).cut iso2_18_25 <|
  (fitS setting half 2 16 25).cut iso2_18_26 <|
  (fitS setting half 2 16 25).cut iso2_18_27 <|
  (fitS setting half 2 16 25).cut iso2_18_28 <|
  (fitS setting half 2 16 25).cut iso2_18_29 <|
  (fitS setting half 2 16 25).cut iso2_18_30 <|
  (fitS setting half 2 16 25).cut iso2_18_31 <|
  (fitS setting half 2 16 25).cut iso2_18_32 <|
  (fitS setting half 2 16 25).cut iso2_18_33 <|
  (fitS setting half 2 16 25).cut iso2_18_34 <|
  (fitS setting half 2 16 25).cut iso2_18_35 <|
  (fitS setting half 2 16 25).cut iso2_18_36 <|
  (fitS setting half 2 16 25).cut iso2_18_37 <|
  (fitS setting half 2 16 25).cut iso2_18_38 <|
  (fitS setting half 2 16 25).cut iso2_18_39 <|
  (fitS setting half 2 16 25).cut iso2_18_40 <|
  (fitS setting half 2 16 25).cut iso2_18_41 <|
  (fitS setting half 2 16 25).cut iso2_18_42 <|
  (fitS setting half 2 16 25).cut iso2_18_43 <|
  (fitS setting half 2 16 25).cut iso2_18_44 <|
  (fitS setting half 2 16 25).cut iso2_18_45 <|
  (fitS setting half 2 16 25).cut iso2_18_46 <|
  (fitS setting half 2 16 25).cut iso2_18_47 <|
  (fitS setting half 2 16 25).cut iso2_18_48 <|
  (fitS setting half 2 16 25).stop iso2_18_49
theorem iso2_19 : IsolatedDead 2 106 13 [] 0 :=
  (fitS setting half 2 16 106).cut iso2_19_1 <|
  (fitS setting half 2 16 106).cut iso2_19_2 <|
  (fitS setting half 2 16 106).cut iso2_19_3 <|
  (fitS setting half 2 16 106).cut iso2_19_4 <|
  (fitS setting half 2 16 106).cut iso2_19_5 <|
  (fitS setting half 2 16 106).cut iso2_19_6 <|
  (fitS setting half 2 16 106).cut iso2_19_7 <|
  (fitS setting half 2 16 106).cut iso2_19_8 <|
  (fitS setting half 2 16 106).cut iso2_19_9 <|
  (fitS setting half 2 16 106).cut iso2_19_10 <|
  (fitS setting half 2 16 106).cut iso2_19_11 <|
  (fitS setting half 2 16 106).cut iso2_19_12 <|
  (fitS setting half 2 16 106).cut iso2_19_13 <|
  (fitS setting half 2 16 106).cut iso2_19_14 <|
  (fitS setting half 2 16 106).cut iso2_19_15 <|
  (fitS setting half 2 16 106).stop iso2_19_16
theorem iso2_20 : IsolatedDead 2 52 13 [] 0 :=
  (fitS setting half 2 16 52).cut iso2_20_1 <|
  (fitS setting half 2 16 52).cut iso2_20_2 <|
  (fitS setting half 2 16 52).cut iso2_20_3 <|
  (fitS setting half 2 16 52).cut iso2_20_4 <|
  (fitS setting half 2 16 52).cut iso2_20_5 <|
  (fitS setting half 2 16 52).cut iso2_20_6 <|
  (fitS setting half 2 16 52).cut iso2_20_7 <|
  (fitS setting half 2 16 52).cut iso2_20_8 <|
  (fitS setting half 2 16 52).cut iso2_20_9 <|
  (fitS setting half 2 16 52).cut iso2_20_10 <|
  (fitS setting half 2 16 52).cut iso2_20_11 <|
  (fitS setting half 2 16 52).cut iso2_20_12 <|
  (fitS setting half 2 16 52).cut iso2_20_13 <|
  (fitS setting half 2 16 52).cut iso2_20_14 <|
  (fitS setting half 2 16 52).cut iso2_20_15 <|
  (fitS setting half 2 16 52).stop iso2_20_16
theorem iso2_21 : IsolatedDead 2 18 13 [] 0 :=
  (fitS setting half 2 16 18).cut iso2_21_1 <|
  (fitS setting half 2 16 18).cut iso2_21_2 <|
  (fitS setting half 2 16 18).cut iso2_21_3 <|
  (fitS setting half 2 16 18).stop iso2_21_4
theorem iso2_22 : IsolatedDead 2 40 13 [] 0 :=
  (fitS setting half 2 16 40).cut iso2_22_1 <|
  (fitS setting half 2 16 40).cut iso2_22_2 <|
  (fitS setting half 2 16 40).cut iso2_22_3 <|
  (fitS setting half 2 16 40).cut iso2_22_4 <|
  (fitS setting half 2 16 40).cut iso2_22_5 <|
  (fitS setting half 2 16 40).cut iso2_22_6 <|
  (fitS setting half 2 16 40).stop iso2_22_7
theorem iso2_23 : IsolatedDead 2 144 13 [] 0 :=
  (fitS setting half 2 16 144).cut iso2_23_1 <|
  (fitS setting half 2 16 144).cut iso2_23_2 <|
  (fitS setting half 2 16 144).cut iso2_23_3 <|
  (fitS setting half 2 16 144).cut iso2_23_4 <|
  (fitS setting half 2 16 144).cut iso2_23_5 <|
  (fitS setting half 2 16 144).cut iso2_23_6 <|
  (fitS setting half 2 16 144).cut iso2_23_7 <|
  (fitS setting half 2 16 144).cut iso2_23_8 <|
  (fitS setting half 2 16 144).cut iso2_23_9 <|
  (fitS setting half 2 16 144).stop iso2_23_10
theorem iso2_24 : IsolatedDead 2 11 13 [] 0 :=
  (fitS setting half 2 16 11).cut iso2_24_1 <|
  (fitS setting half 2 16 11).cut iso2_24_2 <|
  (fitS setting half 2 16 11).cut iso2_24_3 <|
  (fitS setting half 2 16 11).stop iso2_24_4
theorem iso2_25 : IsolatedDead 2 14 13 [] 0 :=
  (fitS setting half 2 16 14).cut iso2_25_1 <|
  (fitS setting half 2 16 14).cut iso2_25_2 <|
  (fitS setting half 2 16 14).cut iso2_25_3 <|
  (fitS setting half 2 16 14).cut iso2_25_4 <|
  (fitS setting half 2 16 14).cut iso2_25_5 <|
  (fitS setting half 2 16 14).cut iso2_25_6 <|
  (fitS setting half 2 16 14).cut iso2_25_7 <|
  (fitS setting half 2 16 14).stop iso2_25_8
theorem iso2_26 : IsolatedDead 2 51 13 [] 0 :=
  (fitS setting half 2 16 51).cut iso2_26_1 <|
  (fitS setting half 2 16 51).cut iso2_26_2 <|
  (fitS setting half 2 16 51).cut iso2_26_3 <|
  (fitS setting half 2 16 51).stop iso2_26_4
theorem iso2_27 : IsolatedDead 2 35 13 [] 0 :=
  (fitS setting half 2 16 35).cut iso2_27_1 <|
  (fitS setting half 2 16 35).cut iso2_27_2 <|
  (fitS setting half 2 16 35).stop iso2_27_3
theorem iso2_28 : IsolatedDead 2 10 13 [] 0 :=
  (fitS setting half 2 16 10).cut iso2_28_1 <|
  (fitS setting half 2 16 10).stop iso2_28_2
theorem iso2_29 : IsolatedDead 2 15 13 [] 0 :=
  (fitS setting half 2 16 15).cut iso2_29_1 <|
  (fitS setting half 2 16 15).cut iso2_29_2 <|
  (fitS setting half 2 16 15).cut iso2_29_3 <|
  (fitS setting half 2 16 15).cut iso2_29_4 <|
  (fitS setting half 2 16 15).stop iso2_29_5
theorem iso2_30 : IsolatedDead 2 19 13 [] 0 :=
  (fitS setting half 2 16 19).cut iso2_30_1 <|
  (fitS setting half 2 16 19).stop iso2_30_2
theorem iso2_31 : IsolatedDead 2 120 13 [] 0 :=
  (fitS setting half 2 16 120).cut iso2_31_1 <|
  (fitS setting half 2 16 120).stop iso2_31_2
theorem iso2_32 : IsolatedDead 2 5 13 [] 0 :=
  (fitS setting half 2 16 5).cut iso2_32_1 <|
  (fitS setting half 2 16 5).cut iso2_32_2 <|
  (fitS setting half 2 16 5).stop iso2_32_3
theorem iso2_33 : IsolatedDead 2 39 13 [] 0 :=
  (fitS setting half 2 16 39).cut iso2_33_1 <|
  (fitS setting half 2 16 39).stop iso2_33_2
theorem iso2_34 : IsolatedDead 2 50 13 [] 0 :=
  (fitS setting half 2 16 50).cut iso2_34_1 <|
  (fitS setting half 2 16 50).stop iso2_34_2
theorem iso2_35 : IsolatedDead 2 2 13 [] 0 :=
  (fitS setting half 2 16 2).cut iso2_35_1 <|
  (fitS setting half 2 16 2).stop iso2_35_2
theorem iso2_36 : IsolatedDead 2 38 13 [] 0 :=
  (fitS setting half 2 16 38).cut iso2_36_1 <|
  (fitS setting half 2 16 38).stop iso2_36_2
theorem iso2_37 : IsolatedDead 2 212 13 [] 0 :=
  (fitS setting half 2 16 212).cut iso2_37_1 <|
  (fitS setting half 2 16 212).stop iso2_37_2
theorem iso2_38 : IsolatedDead 2 232 13 [] 0 :=
  (fitS setting half 2 16 232).cut iso2_38_1 <|
  (fitS setting half 2 16 232).stop iso2_38_2
theorem iso2_39 : IsolatedDead 2 89 13 [] 0 :=
  (fitS setting half 2 16 89).cut iso2_39_1 <|
  (fitS setting half 2 16 89).stop iso2_39_2
theorem iso2_40 : IsolatedDead 2 7 13 [] 0 :=
  (fitS setting half 2 16 7).cut iso2_40_1 <|
  (fitS setting half 2 16 7).stop iso2_40_2
theorem iso2_41 : IsolatedDead 2 23 13 [] 0 :=
  (fitS setting half 2 16 23).cut iso2_41_1 <|
  (fitS setting half 2 16 23).stop iso2_41_2
theorem iso2_42 : IsolatedDead 2 101 13 [] 0 :=
  (fitS setting half 2 16 101).cut iso2_42_1 <|
  (fitS setting half 2 16 101).stop iso2_42_2
theorem iso2_43 : IsolatedDead 2 31 13 [] 0 :=
  (fitS setting half 2 16 31).cut iso2_43_1 <|
  (fitS setting half 2 16 31).stop iso2_43_2
theorem iso2_44 : IsolatedDead 2 24 13 [] 0 :=
  (fitS setting half 2 16 24).cut iso2_44_1 <|
  (fitS setting half 2 16 24).stop iso2_44_2
theorem iso2_45 : IsolatedDead 2 92 13 [] 0 :=
  (fitS setting half 2 16 92).cut iso2_45_1 <|
  (fitS setting half 2 16 92).stop iso2_45_2
theorem iso2_46 : IsolatedDead 2 99 13 [] 0 :=
  (fitS setting half 2 16 99).cut iso2_46_1 <|
  (fitS setting half 2 16 99).stop iso2_46_2
theorem iso2_47 : IsolatedDead 2 122 13 [] 0 :=
  (fitS setting half 2 16 122).cut iso2_47_1 <|
  (fitS setting half 2 16 122).stop iso2_47_2
theorem iso2_48 : IsolatedDead 2 169 13 [] 0 :=
  (fitS setting half 2 16 169).cut iso2_48_1 <|
  (fitS setting half 2 16 169).stop iso2_48_2
theorem iso2_49 : IsolatedDead 2 26 13 [] 0 :=
  (fitS setting half 2 16 26).cut iso2_49_1 <|
  (fitS setting half 2 16 26).stop iso2_49_2
theorem iso2_50 : IsolatedDead 2 6 13 [] 0 :=
  (fitS setting half 2 16 6).cut iso2_50_1 <|
  (fitS setting half 2 16 6).stop iso2_50_2
theorem iso2_51 : IsolatedDead 2 30 13 [] 0 :=
  (fitS setting half 2 16 30).cut iso2_51_1 <|
  (fitS setting half 2 16 30).stop iso2_51_2
theorem iso2_52 : IsolatedDead 2 53 13 [] 0 :=
  (fitS setting half 2 16 53).cut iso2_52_1 <|
  (fitS setting half 2 16 53).stop iso2_52_2
theorem iso2_53 : IsolatedDead 2 289 13 [] 0 :=
  (fitS setting half 2 16 289).cut iso2_53_1 <|
  (fitS setting half 2 16 289).stop iso2_53_2
theorem iso2_54 : IsolatedDead 2 293 13 [] 0 :=
  (fitS setting half 2 16 293).cut iso2_54_1 <|
  (fitS setting half 2 16 293).stop iso2_54_2
theorem iso2_55 : IsolatedDead 2 16 13 [] 0 :=
  (fitS setting half 2 16 16).cut iso2_55_1 <|
  (fitS setting half 2 16 16).stop iso2_55_2
theorem iso2_56 : IsolatedDead 2 61 13 [] 0 :=
  (fitS setting half 2 16 61).cut iso2_56_1 <|
  (fitS setting half 2 16 61).stop iso2_56_2
theorem iso3_0_at_1_dead : IsolatedDead 3 108 13 [1] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_2 <|
  (fitS setting half 3 17 108).cut iso3_0_3 <|
  (fitS setting half 3 17 108).cut iso3_0_4 <|
  (fitS setting half 3 17 108).cut iso3_0_5 <|
  (fitS setting half 3 17 108).cut iso3_0_6 <|
  (fitS setting half 3 17 108).cut iso3_0_7 <|
  (fitS setting half 3 17 108).cut iso3_0_8 <|
  (fitS setting half 3 17 108).cut iso3_0_9 <|
  (fitS setting half 3 17 108).cut iso3_0_10 <|
  (fitS setting half 3 17 108).cut iso3_0_11 <|
  (fitS setting half 3 17 108).cut iso3_0_12 <|
  (fitS setting half 3 17 108).cut iso3_0_13 <|
  (fitS setting half 3 17 108).cut iso3_0_14 <|
  (fitS setting half 3 17 108).cut iso3_0_15 <|
  (fitS setting half 3 17 108).cut iso3_0_16 <|
  (fitS setting half 3 17 108).cut iso3_0_17 <|
  (fitS setting half 3 17 108).cut iso3_0_18 <|
  (fitS setting half 3 17 108).stop iso3_0_19
theorem iso3_0_at_2_dead : IsolatedDead 3 108 13 [2] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_20 <|
  (fitS setting half 3 17 108).cut iso3_0_21 <|
  (fitS setting half 3 17 108).cut iso3_0_22 <|
  (fitS setting half 3 17 108).cut iso3_0_23 <|
  (fitS setting half 3 17 108).cut iso3_0_24 <|
  (fitS setting half 3 17 108).cut iso3_0_25 <|
  (fitS setting half 3 17 108).cut iso3_0_26 <|
  (fitS setting half 3 17 108).cut iso3_0_27 <|
  (fitS setting half 3 17 108).cut iso3_0_28 <|
  (fitS setting half 3 17 108).cut iso3_0_29 <|
  (fitS setting half 3 17 108).cut iso3_0_30 <|
  (fitS setting half 3 17 108).cut iso3_0_31 <|
  (fitS setting half 3 17 108).cut iso3_0_32 <|
  (fitS setting half 3 17 108).stop iso3_0_33
theorem iso3_0_at_4_dead : IsolatedDead 3 108 13 [4] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_35 <|
  (fitS setting half 3 17 108).cut iso3_0_36 <|
  (fitS setting half 3 17 108).cut iso3_0_37 <|
  (fitS setting half 3 17 108).cut iso3_0_38 <|
  (fitS setting half 3 17 108).cut iso3_0_39 <|
  (fitS setting half 3 17 108).cut iso3_0_40 <|
  (fitS setting half 3 17 108).cut iso3_0_41 <|
  (fitS setting half 3 17 108).cut iso3_0_42 <|
  (fitS setting half 3 17 108).cut iso3_0_43 <|
  (fitS setting half 3 17 108).cut iso3_0_44 <|
  (fitS setting half 3 17 108).cut iso3_0_45 <|
  (fitS setting half 3 17 108).cut iso3_0_46 <|
  (fitS setting half 3 17 108).stop iso3_0_47
theorem iso3_0_at_6_dead : IsolatedDead 3 108 13 [6] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_49 <|
  (fitS setting half 3 17 108).cut iso3_0_50 <|
  (fitS setting half 3 17 108).cut iso3_0_51 <|
  (fitS setting half 3 17 108).cut iso3_0_52 <|
  (fitS setting half 3 17 108).cut iso3_0_53 <|
  (fitS setting half 3 17 108).cut iso3_0_54 <|
  (fitS setting half 3 17 108).cut iso3_0_55 <|
  (fitS setting half 3 17 108).cut iso3_0_56 <|
  (fitS setting half 3 17 108).cut iso3_0_57 <|
  (fitS setting half 3 17 108).cut iso3_0_58 <|
  (fitS setting half 3 17 108).cut iso3_0_59 <|
  (fitS setting half 3 17 108).cut iso3_0_60 <|
  (fitS setting half 3 17 108).cut iso3_0_61 <|
  (fitS setting half 3 17 108).cut iso3_0_62 <|
  (fitS setting half 3 17 108).cut iso3_0_63 <|
  (fitS setting half 3 17 108).cut iso3_0_64 <|
  (fitS setting half 3 17 108).cut iso3_0_65 <|
  (fitS setting half 3 17 108).stop iso3_0_66
theorem iso3_0_at_7_dead : IsolatedDead 3 108 13 [7] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_67 <|
  (fitS setting half 3 17 108).cut iso3_0_68 <|
  (fitS setting half 3 17 108).cut iso3_0_69 <|
  (fitS setting half 3 17 108).cut iso3_0_70 <|
  (fitS setting half 3 17 108).cut iso3_0_71 <|
  (fitS setting half 3 17 108).cut iso3_0_72 <|
  (fitS setting half 3 17 108).cut iso3_0_73 <|
  (fitS setting half 3 17 108).cut iso3_0_74 <|
  (fitS setting half 3 17 108).cut iso3_0_75 <|
  (fitS setting half 3 17 108).cut iso3_0_76 <|
  (fitS setting half 3 17 108).cut iso3_0_77 <|
  (fitS setting half 3 17 108).stop iso3_0_78
theorem iso3_0_at_12_dead : IsolatedDead 3 108 13 [12] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_80 <|
  (fitS setting half 3 17 108).cut iso3_0_81 <|
  (fitS setting half 3 17 108).cut iso3_0_82 <|
  (fitS setting half 3 17 108).cut iso3_0_83 <|
  (fitS setting half 3 17 108).cut iso3_0_84 <|
  (fitS setting half 3 17 108).cut iso3_0_85 <|
  (fitS setting half 3 17 108).cut iso3_0_86 <|
  (fitS setting half 3 17 108).cut iso3_0_87 <|
  (fitS setting half 3 17 108).stop iso3_0_88
theorem iso3_0_at_16_dead : IsolatedDead 3 108 13 [16] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_90 <|
  (fitS setting half 3 17 108).cut iso3_0_91 <|
  (fitS setting half 3 17 108).cut iso3_0_92 <|
  (fitS setting half 3 17 108).cut iso3_0_93 <|
  (fitS setting half 3 17 108).cut iso3_0_94 <|
  (fitS setting half 3 17 108).cut iso3_0_95 <|
  (fitS setting half 3 17 108).cut iso3_0_96 <|
  (fitS setting half 3 17 108).cut iso3_0_97 <|
  (fitS setting half 3 17 108).cut iso3_0_98 <|
  (fitS setting half 3 17 108).cut iso3_0_99 <|
  (fitS setting half 3 17 108).cut iso3_0_100 <|
  (fitS setting half 3 17 108).cut iso3_0_101 <|
  (fitS setting half 3 17 108).stop iso3_0_102
theorem iso3_0_at_18_dead : IsolatedDead 3 108 13 [18] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_104 <|
  (fitS setting half 3 17 108).cut iso3_0_105 <|
  (fitS setting half 3 17 108).cut iso3_0_106 <|
  (fitS setting half 3 17 108).cut iso3_0_107 <|
  (fitS setting half 3 17 108).cut iso3_0_108 <|
  (fitS setting half 3 17 108).cut iso3_0_109 <|
  (fitS setting half 3 17 108).cut iso3_0_110 <|
  (fitS setting half 3 17 108).cut iso3_0_111 <|
  (fitS setting half 3 17 108).cut iso3_0_112 <|
  (fitS setting half 3 17 108).cut iso3_0_113 <|
  (fitS setting half 3 17 108).cut iso3_0_114 <|
  (fitS setting half 3 17 108).cut iso3_0_115 <|
  (fitS setting half 3 17 108).cut iso3_0_116 <|
  (fitS setting half 3 17 108).stop iso3_0_117
theorem iso3_0_at_19_dead : IsolatedDead 3 108 13 [19] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_118 <|
  (fitS setting half 3 17 108).cut iso3_0_119 <|
  (fitS setting half 3 17 108).cut iso3_0_120 <|
  (fitS setting half 3 17 108).cut iso3_0_121 <|
  (fitS setting half 3 17 108).cut iso3_0_122 <|
  (fitS setting half 3 17 108).cut iso3_0_123 <|
  (fitS setting half 3 17 108).cut iso3_0_124 <|
  (fitS setting half 3 17 108).cut iso3_0_125 <|
  (fitS setting half 3 17 108).cut iso3_0_126 <|
  (fitS setting half 3 17 108).cut iso3_0_127 <|
  (fitS setting half 3 17 108).cut iso3_0_128 <|
  (fitS setting half 3 17 108).cut iso3_0_129 <|
  (fitS setting half 3 17 108).cut iso3_0_130 <|
  (fitS setting half 3 17 108).cut iso3_0_131 <|
  (fitS setting half 3 17 108).cut iso3_0_132 <|
  (fitS setting half 3 17 108).cut iso3_0_133 <|
  (fitS setting half 3 17 108).cut iso3_0_134 <|
  (fitS setting half 3 17 108).stop iso3_0_135
theorem iso3_0_at_24_dead : IsolatedDead 3 108 13 [24] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_137 <|
  (fitS setting half 3 17 108).cut iso3_0_138 <|
  (fitS setting half 3 17 108).cut iso3_0_139 <|
  (fitS setting half 3 17 108).cut iso3_0_140 <|
  (fitS setting half 3 17 108).cut iso3_0_141 <|
  (fitS setting half 3 17 108).cut iso3_0_142 <|
  (fitS setting half 3 17 108).cut iso3_0_143 <|
  (fitS setting half 3 17 108).cut iso3_0_144 <|
  (fitS setting half 3 17 108).cut iso3_0_145 <|
  (fitS setting half 3 17 108).cut iso3_0_146 <|
  (fitS setting half 3 17 108).cut iso3_0_147 <|
  (fitS setting half 3 17 108).cut iso3_0_148 <|
  (fitS setting half 3 17 108).cut iso3_0_149 <|
  (fitS setting half 3 17 108).stop iso3_0_150
theorem iso3_0_at_25_dead : IsolatedDead 3 108 13 [25] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_151 <|
  (fitS setting half 3 17 108).cut iso3_0_152 <|
  (fitS setting half 3 17 108).cut iso3_0_153 <|
  (fitS setting half 3 17 108).cut iso3_0_154 <|
  (fitS setting half 3 17 108).cut iso3_0_155 <|
  (fitS setting half 3 17 108).cut iso3_0_156 <|
  (fitS setting half 3 17 108).cut iso3_0_157 <|
  (fitS setting half 3 17 108).cut iso3_0_158 <|
  (fitS setting half 3 17 108).cut iso3_0_159 <|
  (fitS setting half 3 17 108).cut iso3_0_160 <|
  (fitS setting half 3 17 108).cut iso3_0_161 <|
  (fitS setting half 3 17 108).cut iso3_0_162 <|
  (fitS setting half 3 17 108).cut iso3_0_163 <|
  (fitS setting half 3 17 108).stop iso3_0_164
theorem iso3_0_at_30_dead : IsolatedDead 3 108 13 [30] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_166 <|
  (fitS setting half 3 17 108).cut iso3_0_167 <|
  (fitS setting half 3 17 108).cut iso3_0_168 <|
  (fitS setting half 3 17 108).cut iso3_0_169 <|
  (fitS setting half 3 17 108).cut iso3_0_170 <|
  (fitS setting half 3 17 108).cut iso3_0_171 <|
  (fitS setting half 3 17 108).cut iso3_0_172 <|
  (fitS setting half 3 17 108).cut iso3_0_173 <|
  (fitS setting half 3 17 108).cut iso3_0_174 <|
  (fitS setting half 3 17 108).cut iso3_0_175 <|
  (fitS setting half 3 17 108).cut iso3_0_176 <|
  (fitS setting half 3 17 108).stop iso3_0_177
theorem iso3_0_at_33_dead : IsolatedDead 3 108 13 [33] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_179 <|
  (fitS setting half 3 17 108).cut iso3_0_180 <|
  (fitS setting half 3 17 108).cut iso3_0_181 <|
  (fitS setting half 3 17 108).cut iso3_0_182 <|
  (fitS setting half 3 17 108).cut iso3_0_183 <|
  (fitS setting half 3 17 108).cut iso3_0_184 <|
  (fitS setting half 3 17 108).cut iso3_0_185 <|
  (fitS setting half 3 17 108).cut iso3_0_186 <|
  (fitS setting half 3 17 108).cut iso3_0_187 <|
  (fitS setting half 3 17 108).cut iso3_0_188 <|
  (fitS setting half 3 17 108).cut iso3_0_189 <|
  (fitS setting half 3 17 108).cut iso3_0_190 <|
  (fitS setting half 3 17 108).cut iso3_0_191 <|
  (fitS setting half 3 17 108).stop iso3_0_192
theorem iso3_0_at_34_dead : IsolatedDead 3 108 13 [34] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_193 <|
  (fitS setting half 3 17 108).cut iso3_0_194 <|
  (fitS setting half 3 17 108).cut iso3_0_195 <|
  (fitS setting half 3 17 108).cut iso3_0_196 <|
  (fitS setting half 3 17 108).cut iso3_0_197 <|
  (fitS setting half 3 17 108).cut iso3_0_198 <|
  (fitS setting half 3 17 108).cut iso3_0_199 <|
  (fitS setting half 3 17 108).cut iso3_0_200 <|
  (fitS setting half 3 17 108).cut iso3_0_201 <|
  (fitS setting half 3 17 108).cut iso3_0_202 <|
  (fitS setting half 3 17 108).cut iso3_0_203 <|
  (fitS setting half 3 17 108).cut iso3_0_204 <|
  (fitS setting half 3 17 108).cut iso3_0_205 <|
  (fitS setting half 3 17 108).cut iso3_0_206 <|
  (fitS setting half 3 17 108).cut iso3_0_207 <|
  (fitS setting half 3 17 108).cut iso3_0_208 <|
  (fitS setting half 3 17 108).cut iso3_0_209 <|
  (fitS setting half 3 17 108).stop iso3_0_210
theorem iso3_0_at_35_dead : IsolatedDead 3 108 13 [35] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_211 <|
  (fitS setting half 3 17 108).cut iso3_0_212 <|
  (fitS setting half 3 17 108).cut iso3_0_213 <|
  (fitS setting half 3 17 108).cut iso3_0_214 <|
  (fitS setting half 3 17 108).cut iso3_0_215 <|
  (fitS setting half 3 17 108).cut iso3_0_216 <|
  (fitS setting half 3 17 108).cut iso3_0_217 <|
  (fitS setting half 3 17 108).cut iso3_0_218 <|
  (fitS setting half 3 17 108).cut iso3_0_219 <|
  (fitS setting half 3 17 108).cut iso3_0_220 <|
  (fitS setting half 3 17 108).cut iso3_0_221 <|
  (fitS setting half 3 17 108).cut iso3_0_222 <|
  (fitS setting half 3 17 108).cut iso3_0_223 <|
  (fitS setting half 3 17 108).cut iso3_0_224 <|
  (fitS setting half 3 17 108).cut iso3_0_225 <|
  (fitS setting half 3 17 108).stop iso3_0_226
theorem iso3_0_at_38_dead : IsolatedDead 3 108 13 [38] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_228 <|
  (fitS setting half 3 17 108).cut iso3_0_229 <|
  (fitS setting half 3 17 108).cut iso3_0_230 <|
  (fitS setting half 3 17 108).cut iso3_0_231 <|
  (fitS setting half 3 17 108).cut iso3_0_232 <|
  (fitS setting half 3 17 108).cut iso3_0_233 <|
  (fitS setting half 3 17 108).cut iso3_0_234 <|
  (fitS setting half 3 17 108).cut iso3_0_235 <|
  (fitS setting half 3 17 108).cut iso3_0_236 <|
  (fitS setting half 3 17 108).cut iso3_0_237 <|
  (fitS setting half 3 17 108).cut iso3_0_238 <|
  (fitS setting half 3 17 108).cut iso3_0_239 <|
  (fitS setting half 3 17 108).cut iso3_0_240 <|
  (fitS setting half 3 17 108).cut iso3_0_241 <|
  (fitS setting half 3 17 108).cut iso3_0_242 <|
  (fitS setting half 3 17 108).cut iso3_0_243 <|
  (fitS setting half 3 17 108).stop iso3_0_244
theorem iso3_0_at_40_dead : IsolatedDead 3 108 13 [40] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_246 <|
  (fitS setting half 3 17 108).cut iso3_0_247 <|
  (fitS setting half 3 17 108).cut iso3_0_248 <|
  (fitS setting half 3 17 108).cut iso3_0_249 <|
  (fitS setting half 3 17 108).cut iso3_0_250 <|
  (fitS setting half 3 17 108).cut iso3_0_251 <|
  (fitS setting half 3 17 108).cut iso3_0_252 <|
  (fitS setting half 3 17 108).cut iso3_0_253 <|
  (fitS setting half 3 17 108).cut iso3_0_254 <|
  (fitS setting half 3 17 108).cut iso3_0_255 <|
  (fitS setting half 3 17 108).cut iso3_0_256 <|
  (fitS setting half 3 17 108).cut iso3_0_257 <|
  (fitS setting half 3 17 108).stop iso3_0_258
theorem iso3_0_at_44_dead : IsolatedDead 3 108 13 [44] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_260 <|
  (fitS setting half 3 17 108).cut iso3_0_261 <|
  (fitS setting half 3 17 108).cut iso3_0_262 <|
  (fitS setting half 3 17 108).cut iso3_0_263 <|
  (fitS setting half 3 17 108).cut iso3_0_264 <|
  (fitS setting half 3 17 108).cut iso3_0_265 <|
  (fitS setting half 3 17 108).cut iso3_0_266 <|
  (fitS setting half 3 17 108).cut iso3_0_267 <|
  (fitS setting half 3 17 108).cut iso3_0_268 <|
  (fitS setting half 3 17 108).cut iso3_0_269 <|
  (fitS setting half 3 17 108).cut iso3_0_270 <|
  (fitS setting half 3 17 108).cut iso3_0_271 <|
  (fitS setting half 3 17 108).cut iso3_0_272 <|
  (fitS setting half 3 17 108).stop iso3_0_273
theorem iso3_0_at_64_dead : IsolatedDead 3 108 13 [64] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_275 <|
  (fitS setting half 3 17 108).cut iso3_0_276 <|
  (fitS setting half 3 17 108).cut iso3_0_277 <|
  (fitS setting half 3 17 108).cut iso3_0_278 <|
  (fitS setting half 3 17 108).cut iso3_0_279 <|
  (fitS setting half 3 17 108).cut iso3_0_280 <|
  (fitS setting half 3 17 108).cut iso3_0_281 <|
  (fitS setting half 3 17 108).cut iso3_0_282 <|
  (fitS setting half 3 17 108).cut iso3_0_283 <|
  (fitS setting half 3 17 108).stop iso3_0_284
theorem iso3_0_at_68_dead : IsolatedDead 3 108 13 [68] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_286 <|
  (fitS setting half 3 17 108).cut iso3_0_287 <|
  (fitS setting half 3 17 108).cut iso3_0_288 <|
  (fitS setting half 3 17 108).cut iso3_0_289 <|
  (fitS setting half 3 17 108).cut iso3_0_290 <|
  (fitS setting half 3 17 108).cut iso3_0_291 <|
  (fitS setting half 3 17 108).cut iso3_0_292 <|
  (fitS setting half 3 17 108).cut iso3_0_293 <|
  (fitS setting half 3 17 108).cut iso3_0_294 <|
  (fitS setting half 3 17 108).cut iso3_0_295 <|
  (fitS setting half 3 17 108).stop iso3_0_296
theorem iso3_0_at_70_dead : IsolatedDead 3 108 13 [70] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_298 <|
  (fitS setting half 3 17 108).cut iso3_0_299 <|
  (fitS setting half 3 17 108).cut iso3_0_300 <|
  (fitS setting half 3 17 108).cut iso3_0_301 <|
  (fitS setting half 3 17 108).cut iso3_0_302 <|
  (fitS setting half 3 17 108).cut iso3_0_303 <|
  (fitS setting half 3 17 108).cut iso3_0_304 <|
  (fitS setting half 3 17 108).cut iso3_0_305 <|
  (fitS setting half 3 17 108).cut iso3_0_306 <|
  (fitS setting half 3 17 108).cut iso3_0_307 <|
  (fitS setting half 3 17 108).cut iso3_0_308 <|
  (fitS setting half 3 17 108).cut iso3_0_309 <|
  (fitS setting half 3 17 108).cut iso3_0_310 <|
  (fitS setting half 3 17 108).stop iso3_0_311
theorem iso3_0_at_73_dead : IsolatedDead 3 108 13 [73] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_313 <|
  (fitS setting half 3 17 108).cut iso3_0_314 <|
  (fitS setting half 3 17 108).cut iso3_0_315 <|
  (fitS setting half 3 17 108).cut iso3_0_316 <|
  (fitS setting half 3 17 108).cut iso3_0_317 <|
  (fitS setting half 3 17 108).cut iso3_0_318 <|
  (fitS setting half 3 17 108).cut iso3_0_319 <|
  (fitS setting half 3 17 108).cut iso3_0_320 <|
  (fitS setting half 3 17 108).cut iso3_0_321 <|
  (fitS setting half 3 17 108).cut iso3_0_322 <|
  (fitS setting half 3 17 108).cut iso3_0_323 <|
  (fitS setting half 3 17 108).cut iso3_0_324 <|
  (fitS setting half 3 17 108).stop iso3_0_325
theorem iso3_0_at_74_dead : IsolatedDead 3 108 13 [74] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_326 <|
  (fitS setting half 3 17 108).cut iso3_0_327 <|
  (fitS setting half 3 17 108).cut iso3_0_328 <|
  (fitS setting half 3 17 108).cut iso3_0_329 <|
  (fitS setting half 3 17 108).cut iso3_0_330 <|
  (fitS setting half 3 17 108).cut iso3_0_331 <|
  (fitS setting half 3 17 108).cut iso3_0_332 <|
  (fitS setting half 3 17 108).cut iso3_0_333 <|
  (fitS setting half 3 17 108).cut iso3_0_334 <|
  (fitS setting half 3 17 108).cut iso3_0_335 <|
  (fitS setting half 3 17 108).cut iso3_0_336 <|
  (fitS setting half 3 17 108).cut iso3_0_337 <|
  (fitS setting half 3 17 108).cut iso3_0_338 <|
  (fitS setting half 3 17 108).cut iso3_0_339 <|
  (fitS setting half 3 17 108).stop iso3_0_340
theorem iso3_0_at_75_dead : IsolatedDead 3 108 13 [75] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_341 <|
  (fitS setting half 3 17 108).cut iso3_0_342 <|
  (fitS setting half 3 17 108).cut iso3_0_343 <|
  (fitS setting half 3 17 108).cut iso3_0_344 <|
  (fitS setting half 3 17 108).cut iso3_0_345 <|
  (fitS setting half 3 17 108).cut iso3_0_346 <|
  (fitS setting half 3 17 108).cut iso3_0_347 <|
  (fitS setting half 3 17 108).cut iso3_0_348 <|
  (fitS setting half 3 17 108).cut iso3_0_349 <|
  (fitS setting half 3 17 108).cut iso3_0_350 <|
  (fitS setting half 3 17 108).cut iso3_0_351 <|
  (fitS setting half 3 17 108).stop iso3_0_352
theorem iso3_0_at_78_dead : IsolatedDead 3 108 13 [78] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_354 <|
  (fitS setting half 3 17 108).cut iso3_0_355 <|
  (fitS setting half 3 17 108).cut iso3_0_356 <|
  (fitS setting half 3 17 108).cut iso3_0_357 <|
  (fitS setting half 3 17 108).cut iso3_0_358 <|
  (fitS setting half 3 17 108).cut iso3_0_359 <|
  (fitS setting half 3 17 108).cut iso3_0_360 <|
  (fitS setting half 3 17 108).cut iso3_0_361 <|
  (fitS setting half 3 17 108).stop iso3_0_362
theorem iso3_0_at_83_dead : IsolatedDead 3 108 13 [83] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_364 <|
  (fitS setting half 3 17 108).cut iso3_0_365 <|
  (fitS setting half 3 17 108).cut iso3_0_366 <|
  (fitS setting half 3 17 108).cut iso3_0_367 <|
  (fitS setting half 3 17 108).cut iso3_0_368 <|
  (fitS setting half 3 17 108).cut iso3_0_369 <|
  (fitS setting half 3 17 108).cut iso3_0_370 <|
  (fitS setting half 3 17 108).cut iso3_0_371 <|
  (fitS setting half 3 17 108).cut iso3_0_372 <|
  (fitS setting half 3 17 108).cut iso3_0_373 <|
  (fitS setting half 3 17 108).cut iso3_0_374 <|
  (fitS setting half 3 17 108).stop iso3_0_375
theorem iso3_0_at_84_dead : IsolatedDead 3 108 13 [84] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_376 <|
  (fitS setting half 3 17 108).cut iso3_0_377 <|
  (fitS setting half 3 17 108).cut iso3_0_378 <|
  (fitS setting half 3 17 108).cut iso3_0_379 <|
  (fitS setting half 3 17 108).cut iso3_0_380 <|
  (fitS setting half 3 17 108).cut iso3_0_381 <|
  (fitS setting half 3 17 108).cut iso3_0_382 <|
  (fitS setting half 3 17 108).cut iso3_0_383 <|
  (fitS setting half 3 17 108).cut iso3_0_384 <|
  (fitS setting half 3 17 108).cut iso3_0_385 <|
  (fitS setting half 3 17 108).stop iso3_0_386
theorem iso3_0_at_89_dead : IsolatedDead 3 108 13 [89] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_388 <|
  (fitS setting half 3 17 108).cut iso3_0_389 <|
  (fitS setting half 3 17 108).cut iso3_0_390 <|
  (fitS setting half 3 17 108).cut iso3_0_391 <|
  (fitS setting half 3 17 108).cut iso3_0_392 <|
  (fitS setting half 3 17 108).cut iso3_0_393 <|
  (fitS setting half 3 17 108).cut iso3_0_394 <|
  (fitS setting half 3 17 108).cut iso3_0_395 <|
  (fitS setting half 3 17 108).cut iso3_0_396 <|
  (fitS setting half 3 17 108).cut iso3_0_397 <|
  (fitS setting half 3 17 108).stop iso3_0_398
theorem iso3_0_at_90_dead : IsolatedDead 3 108 13 [90] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_399 <|
  (fitS setting half 3 17 108).cut iso3_0_400 <|
  (fitS setting half 3 17 108).cut iso3_0_401 <|
  (fitS setting half 3 17 108).cut iso3_0_402 <|
  (fitS setting half 3 17 108).cut iso3_0_403 <|
  (fitS setting half 3 17 108).cut iso3_0_404 <|
  (fitS setting half 3 17 108).cut iso3_0_405 <|
  (fitS setting half 3 17 108).cut iso3_0_406 <|
  (fitS setting half 3 17 108).cut iso3_0_407 <|
  (fitS setting half 3 17 108).cut iso3_0_408 <|
  (fitS setting half 3 17 108).cut iso3_0_409 <|
  (fitS setting half 3 17 108).stop iso3_0_410
theorem iso3_0_at_92_dead : IsolatedDead 3 108 13 [92] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_412 <|
  (fitS setting half 3 17 108).cut iso3_0_413 <|
  (fitS setting half 3 17 108).cut iso3_0_414 <|
  (fitS setting half 3 17 108).cut iso3_0_415 <|
  (fitS setting half 3 17 108).cut iso3_0_416 <|
  (fitS setting half 3 17 108).cut iso3_0_417 <|
  (fitS setting half 3 17 108).cut iso3_0_418 <|
  (fitS setting half 3 17 108).cut iso3_0_419 <|
  (fitS setting half 3 17 108).stop iso3_0_420
theorem iso3_0_at_96_dead : IsolatedDead 3 108 13 [96] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_422 <|
  (fitS setting half 3 17 108).cut iso3_0_423 <|
  (fitS setting half 3 17 108).cut iso3_0_424 <|
  (fitS setting half 3 17 108).cut iso3_0_425 <|
  (fitS setting half 3 17 108).cut iso3_0_426 <|
  (fitS setting half 3 17 108).cut iso3_0_427 <|
  (fitS setting half 3 17 108).cut iso3_0_428 <|
  (fitS setting half 3 17 108).cut iso3_0_429 <|
  (fitS setting half 3 17 108).cut iso3_0_430 <|
  (fitS setting half 3 17 108).cut iso3_0_431 <|
  (fitS setting half 3 17 108).cut iso3_0_432 <|
  (fitS setting half 3 17 108).cut iso3_0_433 <|
  (fitS setting half 3 17 108).stop iso3_0_434
theorem iso3_0_at_101_dead : IsolatedDead 3 108 13 [101] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_436 <|
  (fitS setting half 3 17 108).cut iso3_0_437 <|
  (fitS setting half 3 17 108).cut iso3_0_438 <|
  (fitS setting half 3 17 108).cut iso3_0_439 <|
  (fitS setting half 3 17 108).cut iso3_0_440 <|
  (fitS setting half 3 17 108).cut iso3_0_441 <|
  (fitS setting half 3 17 108).cut iso3_0_442 <|
  (fitS setting half 3 17 108).stop iso3_0_443
theorem iso3_0_at_102_dead : IsolatedDead 3 108 13 [102] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_444 <|
  (fitS setting half 3 17 108).cut iso3_0_445 <|
  (fitS setting half 3 17 108).cut iso3_0_446 <|
  (fitS setting half 3 17 108).cut iso3_0_447 <|
  (fitS setting half 3 17 108).cut iso3_0_448 <|
  (fitS setting half 3 17 108).cut iso3_0_449 <|
  (fitS setting half 3 17 108).stop iso3_0_450
theorem iso3_0_at_104_dead : IsolatedDead 3 108 13 [104] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_452 <|
  (fitS setting half 3 17 108).cut iso3_0_453 <|
  (fitS setting half 3 17 108).cut iso3_0_454 <|
  (fitS setting half 3 17 108).cut iso3_0_455 <|
  (fitS setting half 3 17 108).cut iso3_0_456 <|
  (fitS setting half 3 17 108).cut iso3_0_457 <|
  (fitS setting half 3 17 108).cut iso3_0_458 <|
  (fitS setting half 3 17 108).cut iso3_0_459 <|
  (fitS setting half 3 17 108).cut iso3_0_460 <|
  (fitS setting half 3 17 108).cut iso3_0_461 <|
  (fitS setting half 3 17 108).stop iso3_0_462
theorem iso3_0_at_106_dead : IsolatedDead 3 108 13 [106] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_464 <|
  (fitS setting half 3 17 108).cut iso3_0_465 <|
  (fitS setting half 3 17 108).cut iso3_0_466 <|
  (fitS setting half 3 17 108).cut iso3_0_467 <|
  (fitS setting half 3 17 108).cut iso3_0_468 <|
  (fitS setting half 3 17 108).cut iso3_0_469 <|
  (fitS setting half 3 17 108).cut iso3_0_470 <|
  (fitS setting half 3 17 108).stop iso3_0_471
theorem iso3_0_at_107_dead : IsolatedDead 3 108 13 [107] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_472 <|
  (fitS setting half 3 17 108).cut iso3_0_473 <|
  (fitS setting half 3 17 108).cut iso3_0_474 <|
  (fitS setting half 3 17 108).cut iso3_0_475 <|
  (fitS setting half 3 17 108).cut iso3_0_476 <|
  (fitS setting half 3 17 108).cut iso3_0_477 <|
  (fitS setting half 3 17 108).cut iso3_0_478 <|
  (fitS setting half 3 17 108).cut iso3_0_479 <|
  (fitS setting half 3 17 108).cut iso3_0_480 <|
  (fitS setting half 3 17 108).cut iso3_0_481 <|
  (fitS setting half 3 17 108).cut iso3_0_482 <|
  (fitS setting half 3 17 108).cut iso3_0_483 <|
  (fitS setting half 3 17 108).stop iso3_0_484
theorem iso3_0_at_113_dead : IsolatedDead 3 108 13 [113] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_486 <|
  (fitS setting half 3 17 108).cut iso3_0_487 <|
  (fitS setting half 3 17 108).cut iso3_0_488 <|
  (fitS setting half 3 17 108).cut iso3_0_489 <|
  (fitS setting half 3 17 108).cut iso3_0_490 <|
  (fitS setting half 3 17 108).stop iso3_0_491
theorem iso3_0_at_114_dead : IsolatedDead 3 108 13 [114] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_492 <|
  (fitS setting half 3 17 108).cut iso3_0_493 <|
  (fitS setting half 3 17 108).cut iso3_0_494 <|
  (fitS setting half 3 17 108).cut iso3_0_495 <|
  (fitS setting half 3 17 108).cut iso3_0_496 <|
  (fitS setting half 3 17 108).cut iso3_0_497 <|
  (fitS setting half 3 17 108).stop iso3_0_498
theorem iso3_0_at_120_dead : IsolatedDead 3 108 13 [120] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_500 <|
  (fitS setting half 3 17 108).cut iso3_0_501 <|
  (fitS setting half 3 17 108).cut iso3_0_502 <|
  (fitS setting half 3 17 108).cut iso3_0_503 <|
  (fitS setting half 3 17 108).cut iso3_0_504 <|
  (fitS setting half 3 17 108).cut iso3_0_505 <|
  (fitS setting half 3 17 108).cut iso3_0_506 <|
  (fitS setting half 3 17 108).cut iso3_0_507 <|
  (fitS setting half 3 17 108).cut iso3_0_508 <|
  (fitS setting half 3 17 108).cut iso3_0_509 <|
  (fitS setting half 3 17 108).cut iso3_0_510 <|
  (fitS setting half 3 17 108).cut iso3_0_511 <|
  (fitS setting half 3 17 108).stop iso3_0_512
theorem iso3_0_at_122_dead : IsolatedDead 3 108 13 [122] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_514 <|
  (fitS setting half 3 17 108).cut iso3_0_515 <|
  (fitS setting half 3 17 108).cut iso3_0_516 <|
  (fitS setting half 3 17 108).cut iso3_0_517 <|
  (fitS setting half 3 17 108).cut iso3_0_518 <|
  (fitS setting half 3 17 108).cut iso3_0_519 <|
  (fitS setting half 3 17 108).cut iso3_0_520 <|
  (fitS setting half 3 17 108).cut iso3_0_521 <|
  (fitS setting half 3 17 108).cut iso3_0_522 <|
  (fitS setting half 3 17 108).cut iso3_0_523 <|
  (fitS setting half 3 17 108).stop iso3_0_524
theorem iso3_0_at_124_dead : IsolatedDead 3 108 13 [124] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_526 <|
  (fitS setting half 3 17 108).cut iso3_0_527 <|
  (fitS setting half 3 17 108).cut iso3_0_528 <|
  (fitS setting half 3 17 108).cut iso3_0_529 <|
  (fitS setting half 3 17 108).cut iso3_0_530 <|
  (fitS setting half 3 17 108).stop iso3_0_531
theorem iso3_0_at_133_dead : IsolatedDead 3 108 13 [133] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_533 <|
  (fitS setting half 3 17 108).cut iso3_0_534 <|
  (fitS setting half 3 17 108).cut iso3_0_535 <|
  (fitS setting half 3 17 108).cut iso3_0_536 <|
  (fitS setting half 3 17 108).cut iso3_0_537 <|
  (fitS setting half 3 17 108).cut iso3_0_538 <|
  (fitS setting half 3 17 108).cut iso3_0_539 <|
  (fitS setting half 3 17 108).cut iso3_0_540 <|
  (fitS setting half 3 17 108).cut iso3_0_541 <|
  (fitS setting half 3 17 108).cut iso3_0_542 <|
  (fitS setting half 3 17 108).cut iso3_0_543 <|
  (fitS setting half 3 17 108).stop iso3_0_544
theorem iso3_0_at_134_dead : IsolatedDead 3 108 13 [134] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_545 <|
  (fitS setting half 3 17 108).cut iso3_0_546 <|
  (fitS setting half 3 17 108).cut iso3_0_547 <|
  (fitS setting half 3 17 108).cut iso3_0_548 <|
  (fitS setting half 3 17 108).cut iso3_0_549 <|
  (fitS setting half 3 17 108).cut iso3_0_550 <|
  (fitS setting half 3 17 108).stop iso3_0_551
theorem iso3_0_at_138_dead : IsolatedDead 3 108 13 [138] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_553 <|
  (fitS setting half 3 17 108).cut iso3_0_554 <|
  (fitS setting half 3 17 108).cut iso3_0_555 <|
  (fitS setting half 3 17 108).cut iso3_0_556 <|
  (fitS setting half 3 17 108).cut iso3_0_557 <|
  (fitS setting half 3 17 108).stop iso3_0_558
theorem iso3_0_at_139_dead : IsolatedDead 3 108 13 [139] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_559 <|
  (fitS setting half 3 17 108).cut iso3_0_560 <|
  (fitS setting half 3 17 108).cut iso3_0_561 <|
  (fitS setting half 3 17 108).cut iso3_0_562 <|
  (fitS setting half 3 17 108).cut iso3_0_563 <|
  (fitS setting half 3 17 108).cut iso3_0_564 <|
  (fitS setting half 3 17 108).cut iso3_0_565 <|
  (fitS setting half 3 17 108).cut iso3_0_566 <|
  (fitS setting half 3 17 108).stop iso3_0_567
theorem iso3_0_at_143_dead : IsolatedDead 3 108 13 [143] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_569 <|
  (fitS setting half 3 17 108).cut iso3_0_570 <|
  (fitS setting half 3 17 108).cut iso3_0_571 <|
  (fitS setting half 3 17 108).cut iso3_0_572 <|
  (fitS setting half 3 17 108).cut iso3_0_573 <|
  (fitS setting half 3 17 108).cut iso3_0_574 <|
  (fitS setting half 3 17 108).cut iso3_0_575 <|
  (fitS setting half 3 17 108).cut iso3_0_576 <|
  (fitS setting half 3 17 108).cut iso3_0_577 <|
  (fitS setting half 3 17 108).stop iso3_0_578
theorem iso3_0_at_147_dead : IsolatedDead 3 108 13 [147] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_580 <|
  (fitS setting half 3 17 108).cut iso3_0_581 <|
  (fitS setting half 3 17 108).cut iso3_0_582 <|
  (fitS setting half 3 17 108).cut iso3_0_583 <|
  (fitS setting half 3 17 108).cut iso3_0_584 <|
  (fitS setting half 3 17 108).cut iso3_0_585 <|
  (fitS setting half 3 17 108).cut iso3_0_586 <|
  (fitS setting half 3 17 108).cut iso3_0_587 <|
  (fitS setting half 3 17 108).cut iso3_0_588 <|
  (fitS setting half 3 17 108).cut iso3_0_589 <|
  (fitS setting half 3 17 108).stop iso3_0_590
theorem iso3_0_at_151_dead : IsolatedDead 3 108 13 [151] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_592 <|
  (fitS setting half 3 17 108).cut iso3_0_593 <|
  (fitS setting half 3 17 108).cut iso3_0_594 <|
  (fitS setting half 3 17 108).cut iso3_0_595 <|
  (fitS setting half 3 17 108).cut iso3_0_596 <|
  (fitS setting half 3 17 108).cut iso3_0_597 <|
  (fitS setting half 3 17 108).stop iso3_0_598
theorem iso3_0_at_152_dead : IsolatedDead 3 108 13 [152] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_599 <|
  (fitS setting half 3 17 108).cut iso3_0_600 <|
  (fitS setting half 3 17 108).cut iso3_0_601 <|
  (fitS setting half 3 17 108).cut iso3_0_602 <|
  (fitS setting half 3 17 108).cut iso3_0_603 <|
  (fitS setting half 3 17 108).cut iso3_0_604 <|
  (fitS setting half 3 17 108).cut iso3_0_605 <|
  (fitS setting half 3 17 108).stop iso3_0_606
theorem iso3_0_at_159_dead : IsolatedDead 3 108 13 [159] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_608 <|
  (fitS setting half 3 17 108).cut iso3_0_609 <|
  (fitS setting half 3 17 108).cut iso3_0_610 <|
  (fitS setting half 3 17 108).cut iso3_0_611 <|
  (fitS setting half 3 17 108).cut iso3_0_612 <|
  (fitS setting half 3 17 108).cut iso3_0_613 <|
  (fitS setting half 3 17 108).stop iso3_0_614
theorem iso3_0_at_169_dead : IsolatedDead 3 108 13 [169] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_616 <|
  (fitS setting half 3 17 108).cut iso3_0_617 <|
  (fitS setting half 3 17 108).cut iso3_0_618 <|
  (fitS setting half 3 17 108).cut iso3_0_619 <|
  (fitS setting half 3 17 108).cut iso3_0_620 <|
  (fitS setting half 3 17 108).cut iso3_0_621 <|
  (fitS setting half 3 17 108).cut iso3_0_622 <|
  (fitS setting half 3 17 108).stop iso3_0_623
theorem iso3_0_at_171_dead : IsolatedDead 3 108 13 [171] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_625 <|
  (fitS setting half 3 17 108).cut iso3_0_626 <|
  (fitS setting half 3 17 108).cut iso3_0_627 <|
  (fitS setting half 3 17 108).cut iso3_0_628 <|
  (fitS setting half 3 17 108).cut iso3_0_629 <|
  (fitS setting half 3 17 108).cut iso3_0_630 <|
  (fitS setting half 3 17 108).cut iso3_0_631 <|
  (fitS setting half 3 17 108).cut iso3_0_632 <|
  (fitS setting half 3 17 108).stop iso3_0_633
theorem iso3_0_at_172_dead : IsolatedDead 3 108 13 [172] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_634 <|
  (fitS setting half 3 17 108).cut iso3_0_635 <|
  (fitS setting half 3 17 108).cut iso3_0_636 <|
  (fitS setting half 3 17 108).cut iso3_0_637 <|
  (fitS setting half 3 17 108).cut iso3_0_638 <|
  (fitS setting half 3 17 108).cut iso3_0_639 <|
  (fitS setting half 3 17 108).cut iso3_0_640 <|
  (fitS setting half 3 17 108).stop iso3_0_641
theorem iso3_0_at_179_dead : IsolatedDead 3 108 13 [179] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_643 <|
  (fitS setting half 3 17 108).cut iso3_0_644 <|
  (fitS setting half 3 17 108).cut iso3_0_645 <|
  (fitS setting half 3 17 108).cut iso3_0_646 <|
  (fitS setting half 3 17 108).cut iso3_0_647 <|
  (fitS setting half 3 17 108).cut iso3_0_648 <|
  (fitS setting half 3 17 108).cut iso3_0_649 <|
  (fitS setting half 3 17 108).cut iso3_0_650 <|
  (fitS setting half 3 17 108).stop iso3_0_651
theorem iso3_0_at_182_dead : IsolatedDead 3 108 13 [182] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_653 <|
  (fitS setting half 3 17 108).cut iso3_0_654 <|
  (fitS setting half 3 17 108).cut iso3_0_655 <|
  (fitS setting half 3 17 108).cut iso3_0_656 <|
  (fitS setting half 3 17 108).cut iso3_0_657 <|
  (fitS setting half 3 17 108).cut iso3_0_658 <|
  (fitS setting half 3 17 108).cut iso3_0_659 <|
  (fitS setting half 3 17 108).stop iso3_0_660
theorem iso3_0_at_186_dead : IsolatedDead 3 108 13 [186] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_662 <|
  (fitS setting half 3 17 108).cut iso3_0_663 <|
  (fitS setting half 3 17 108).cut iso3_0_664 <|
  (fitS setting half 3 17 108).cut iso3_0_665 <|
  (fitS setting half 3 17 108).cut iso3_0_666 <|
  (fitS setting half 3 17 108).stop iso3_0_667
theorem iso3_0_at_191_dead : IsolatedDead 3 108 13 [191] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_669 <|
  (fitS setting half 3 17 108).cut iso3_0_670 <|
  (fitS setting half 3 17 108).cut iso3_0_671 <|
  (fitS setting half 3 17 108).cut iso3_0_672 <|
  (fitS setting half 3 17 108).cut iso3_0_673 <|
  (fitS setting half 3 17 108).cut iso3_0_674 <|
  (fitS setting half 3 17 108).cut iso3_0_675 <|
  (fitS setting half 3 17 108).cut iso3_0_676 <|
  (fitS setting half 3 17 108).stop iso3_0_677
theorem iso3_0_at_194_dead : IsolatedDead 3 108 13 [194] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_679 <|
  (fitS setting half 3 17 108).cut iso3_0_680 <|
  (fitS setting half 3 17 108).cut iso3_0_681 <|
  (fitS setting half 3 17 108).cut iso3_0_682 <|
  (fitS setting half 3 17 108).cut iso3_0_683 <|
  (fitS setting half 3 17 108).cut iso3_0_684 <|
  (fitS setting half 3 17 108).cut iso3_0_685 <|
  (fitS setting half 3 17 108).stop iso3_0_686
theorem iso3_0_at_196_dead : IsolatedDead 3 108 13 [196] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_688 <|
  (fitS setting half 3 17 108).cut iso3_0_689 <|
  (fitS setting half 3 17 108).cut iso3_0_690 <|
  (fitS setting half 3 17 108).cut iso3_0_691 <|
  (fitS setting half 3 17 108).cut iso3_0_692 <|
  (fitS setting half 3 17 108).cut iso3_0_693 <|
  (fitS setting half 3 17 108).stop iso3_0_694
theorem iso3_0_at_204_dead : IsolatedDead 3 108 13 [204] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_696 <|
  (fitS setting half 3 17 108).cut iso3_0_697 <|
  (fitS setting half 3 17 108).cut iso3_0_698 <|
  (fitS setting half 3 17 108).cut iso3_0_699 <|
  (fitS setting half 3 17 108).cut iso3_0_700 <|
  (fitS setting half 3 17 108).stop iso3_0_701
theorem iso3_0_at_208_dead : IsolatedDead 3 108 13 [208] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_703 <|
  (fitS setting half 3 17 108).cut iso3_0_704 <|
  (fitS setting half 3 17 108).cut iso3_0_705 <|
  (fitS setting half 3 17 108).cut iso3_0_706 <|
  (fitS setting half 3 17 108).cut iso3_0_707 <|
  (fitS setting half 3 17 108).stop iso3_0_708
theorem iso3_0_at_212_dead : IsolatedDead 3 108 13 [212] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_710 <|
  (fitS setting half 3 17 108).cut iso3_0_711 <|
  (fitS setting half 3 17 108).cut iso3_0_712 <|
  (fitS setting half 3 17 108).cut iso3_0_713 <|
  (fitS setting half 3 17 108).cut iso3_0_714 <|
  (fitS setting half 3 17 108).stop iso3_0_715
theorem iso3_0_at_214_dead : IsolatedDead 3 108 13 [214] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_717 <|
  (fitS setting half 3 17 108).cut iso3_0_718 <|
  (fitS setting half 3 17 108).cut iso3_0_719 <|
  (fitS setting half 3 17 108).cut iso3_0_720 <|
  (fitS setting half 3 17 108).cut iso3_0_721 <|
  (fitS setting half 3 17 108).cut iso3_0_722 <|
  (fitS setting half 3 17 108).stop iso3_0_723
theorem iso3_0_at_215_dead : IsolatedDead 3 108 13 [215] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_724 <|
  (fitS setting half 3 17 108).cut iso3_0_725 <|
  (fitS setting half 3 17 108).cut iso3_0_726 <|
  (fitS setting half 3 17 108).cut iso3_0_727 <|
  (fitS setting half 3 17 108).cut iso3_0_728 <|
  (fitS setting half 3 17 108).cut iso3_0_729 <|
  (fitS setting half 3 17 108).cut iso3_0_730 <|
  (fitS setting half 3 17 108).stop iso3_0_731
theorem iso3_0_at_216_dead : IsolatedDead 3 108 13 [216] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_732 <|
  (fitS setting half 3 17 108).cut iso3_0_733 <|
  (fitS setting half 3 17 108).cut iso3_0_734 <|
  (fitS setting half 3 17 108).cut iso3_0_735 <|
  (fitS setting half 3 17 108).cut iso3_0_736 <|
  (fitS setting half 3 17 108).cut iso3_0_737 <|
  (fitS setting half 3 17 108).cut iso3_0_738 <|
  (fitS setting half 3 17 108).cut iso3_0_739 <|
  (fitS setting half 3 17 108).cut iso3_0_740 <|
  (fitS setting half 3 17 108).cut iso3_0_741 <|
  (fitS setting half 3 17 108).stop iso3_0_742
theorem iso3_0_at_219_dead : IsolatedDead 3 108 13 [219] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_744 <|
  (fitS setting half 3 17 108).cut iso3_0_745 <|
  (fitS setting half 3 17 108).cut iso3_0_746 <|
  (fitS setting half 3 17 108).cut iso3_0_747 <|
  (fitS setting half 3 17 108).cut iso3_0_748 <|
  (fitS setting half 3 17 108).cut iso3_0_749 <|
  (fitS setting half 3 17 108).cut iso3_0_750 <|
  (fitS setting half 3 17 108).cut iso3_0_751 <|
  (fitS setting half 3 17 108).cut iso3_0_752 <|
  (fitS setting half 3 17 108).stop iso3_0_753
theorem iso3_0_at_228_dead : IsolatedDead 3 108 13 [228] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_755 <|
  (fitS setting half 3 17 108).cut iso3_0_756 <|
  (fitS setting half 3 17 108).cut iso3_0_757 <|
  (fitS setting half 3 17 108).cut iso3_0_758 <|
  (fitS setting half 3 17 108).cut iso3_0_759 <|
  (fitS setting half 3 17 108).cut iso3_0_760 <|
  (fitS setting half 3 17 108).stop iso3_0_761
theorem iso3_0_at_230_dead : IsolatedDead 3 108 13 [230] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_763 <|
  (fitS setting half 3 17 108).cut iso3_0_764 <|
  (fitS setting half 3 17 108).cut iso3_0_765 <|
  (fitS setting half 3 17 108).stop iso3_0_766
theorem iso3_0_at_232_dead : IsolatedDead 3 108 13 [232] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_768 <|
  (fitS setting half 3 17 108).cut iso3_0_769 <|
  (fitS setting half 3 17 108).cut iso3_0_770 <|
  (fitS setting half 3 17 108).cut iso3_0_771 <|
  (fitS setting half 3 17 108).cut iso3_0_772 <|
  (fitS setting half 3 17 108).cut iso3_0_773 <|
  (fitS setting half 3 17 108).cut iso3_0_774 <|
  (fitS setting half 3 17 108).cut iso3_0_775 <|
  (fitS setting half 3 17 108).stop iso3_0_776
theorem iso3_0_at_233_dead : IsolatedDead 3 108 13 [233] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_777 <|
  (fitS setting half 3 17 108).cut iso3_0_778 <|
  (fitS setting half 3 17 108).cut iso3_0_779 <|
  (fitS setting half 3 17 108).cut iso3_0_780 <|
  (fitS setting half 3 17 108).cut iso3_0_781 <|
  (fitS setting half 3 17 108).cut iso3_0_782 <|
  (fitS setting half 3 17 108).cut iso3_0_783 <|
  (fitS setting half 3 17 108).cut iso3_0_784 <|
  (fitS setting half 3 17 108).stop iso3_0_785
theorem iso3_0_at_248_dead : IsolatedDead 3 108 13 [248] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_787 <|
  (fitS setting half 3 17 108).cut iso3_0_788 <|
  (fitS setting half 3 17 108).cut iso3_0_789 <|
  (fitS setting half 3 17 108).cut iso3_0_790 <|
  (fitS setting half 3 17 108).cut iso3_0_791 <|
  (fitS setting half 3 17 108).stop iso3_0_792
theorem iso3_0_at_255_dead : IsolatedDead 3 108 13 [255] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_794 <|
  (fitS setting half 3 17 108).cut iso3_0_795 <|
  (fitS setting half 3 17 108).cut iso3_0_796 <|
  (fitS setting half 3 17 108).stop iso3_0_797
theorem iso3_0_at_259_dead : IsolatedDead 3 108 13 [259] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_799 <|
  (fitS setting half 3 17 108).cut iso3_0_800 <|
  (fitS setting half 3 17 108).cut iso3_0_801 <|
  (fitS setting half 3 17 108).cut iso3_0_802 <|
  (fitS setting half 3 17 108).cut iso3_0_803 <|
  (fitS setting half 3 17 108).cut iso3_0_804 <|
  (fitS setting half 3 17 108).cut iso3_0_805 <|
  (fitS setting half 3 17 108).cut iso3_0_806 <|
  (fitS setting half 3 17 108).stop iso3_0_807
theorem iso3_0_at_260_dead : IsolatedDead 3 108 13 [260] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_808 <|
  (fitS setting half 3 17 108).cut iso3_0_809 <|
  (fitS setting half 3 17 108).cut iso3_0_810 <|
  (fitS setting half 3 17 108).stop iso3_0_811
theorem iso3_0_at_263_dead : IsolatedDead 3 108 13 [263] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_813 <|
  (fitS setting half 3 17 108).cut iso3_0_814 <|
  (fitS setting half 3 17 108).cut iso3_0_815 <|
  (fitS setting half 3 17 108).cut iso3_0_816 <|
  (fitS setting half 3 17 108).stop iso3_0_817
theorem iso3_0_at_270_dead : IsolatedDead 3 108 13 [270] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_819 <|
  (fitS setting half 3 17 108).cut iso3_0_820 <|
  (fitS setting half 3 17 108).cut iso3_0_821 <|
  (fitS setting half 3 17 108).cut iso3_0_822 <|
  (fitS setting half 3 17 108).cut iso3_0_823 <|
  (fitS setting half 3 17 108).cut iso3_0_824 <|
  (fitS setting half 3 17 108).cut iso3_0_825 <|
  (fitS setting half 3 17 108).cut iso3_0_826 <|
  (fitS setting half 3 17 108).cut iso3_0_827 <|
  (fitS setting half 3 17 108).cut iso3_0_828 <|
  (fitS setting half 3 17 108).stop iso3_0_829
theorem iso3_0_at_275_dead : IsolatedDead 3 108 13 [275] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_831 <|
  (fitS setting half 3 17 108).cut iso3_0_832 <|
  (fitS setting half 3 17 108).cut iso3_0_833 <|
  (fitS setting half 3 17 108).cut iso3_0_834 <|
  (fitS setting half 3 17 108).cut iso3_0_835 <|
  (fitS setting half 3 17 108).cut iso3_0_836 <|
  (fitS setting half 3 17 108).stop iso3_0_837
theorem iso3_0_at_279_dead : IsolatedDead 3 108 13 [279] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_839 <|
  (fitS setting half 3 17 108).cut iso3_0_840 <|
  (fitS setting half 3 17 108).cut iso3_0_841 <|
  (fitS setting half 3 17 108).cut iso3_0_842 <|
  (fitS setting half 3 17 108).stop iso3_0_843
theorem iso3_0_at_281_dead : IsolatedDead 3 108 13 [281] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_845 <|
  (fitS setting half 3 17 108).cut iso3_0_846 <|
  (fitS setting half 3 17 108).cut iso3_0_847 <|
  (fitS setting half 3 17 108).cut iso3_0_848 <|
  (fitS setting half 3 17 108).cut iso3_0_849 <|
  (fitS setting half 3 17 108).cut iso3_0_850 <|
  (fitS setting half 3 17 108).cut iso3_0_851 <|
  (fitS setting half 3 17 108).cut iso3_0_852 <|
  (fitS setting half 3 17 108).stop iso3_0_853
theorem iso3_0_at_282_dead : IsolatedDead 3 108 13 [282] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_854 <|
  (fitS setting half 3 17 108).cut iso3_0_855 <|
  (fitS setting half 3 17 108).cut iso3_0_856 <|
  (fitS setting half 3 17 108).cut iso3_0_857 <|
  (fitS setting half 3 17 108).cut iso3_0_858 <|
  (fitS setting half 3 17 108).stop iso3_0_859
theorem iso3_0_at_287_dead : IsolatedDead 3 108 13 [287] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_861 <|
  (fitS setting half 3 17 108).cut iso3_0_862 <|
  (fitS setting half 3 17 108).cut iso3_0_863 <|
  (fitS setting half 3 17 108).cut iso3_0_864 <|
  (fitS setting half 3 17 108).cut iso3_0_865 <|
  (fitS setting half 3 17 108).stop iso3_0_866
theorem iso3_0_at_288_dead : IsolatedDead 3 108 13 [288] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_867 <|
  (fitS setting half 3 17 108).cut iso3_0_868 <|
  (fitS setting half 3 17 108).cut iso3_0_869 <|
  (fitS setting half 3 17 108).cut iso3_0_870 <|
  (fitS setting half 3 17 108).stop iso3_0_871
theorem iso3_0_at_290_dead : IsolatedDead 3 108 13 [290] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_873 <|
  (fitS setting half 3 17 108).cut iso3_0_874 <|
  (fitS setting half 3 17 108).cut iso3_0_875 <|
  (fitS setting half 3 17 108).cut iso3_0_876 <|
  (fitS setting half 3 17 108).stop iso3_0_877
theorem iso3_0_at_296_dead : IsolatedDead 3 108 13 [296] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_879 <|
  (fitS setting half 3 17 108).cut iso3_0_880 <|
  (fitS setting half 3 17 108).cut iso3_0_881 <|
  (fitS setting half 3 17 108).cut iso3_0_882 <|
  (fitS setting half 3 17 108).cut iso3_0_883 <|
  (fitS setting half 3 17 108).cut iso3_0_884 <|
  (fitS setting half 3 17 108).cut iso3_0_885 <|
  (fitS setting half 3 17 108).stop iso3_0_886
theorem iso3_0_at_299_dead : IsolatedDead 3 108 13 [299] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_888 <|
  (fitS setting half 3 17 108).cut iso3_0_889 <|
  (fitS setting half 3 17 108).cut iso3_0_890 <|
  (fitS setting half 3 17 108).cut iso3_0_891 <|
  (fitS setting half 3 17 108).stop iso3_0_892
theorem iso3_0_at_304_dead : IsolatedDead 3 108 13 [304] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_894 <|
  (fitS setting half 3 17 108).cut iso3_0_895 <|
  (fitS setting half 3 17 108).cut iso3_0_896 <|
  (fitS setting half 3 17 108).stop iso3_0_897
theorem iso3_0_at_312_dead : IsolatedDead 3 108 13 [312] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_899 <|
  (fitS setting half 3 17 108).cut iso3_0_900 <|
  (fitS setting half 3 17 108).cut iso3_0_901 <|
  (fitS setting half 3 17 108).cut iso3_0_902 <|
  (fitS setting half 3 17 108).stop iso3_0_903
theorem iso3_0_at_325_dead : IsolatedDead 3 108 13 [325] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_905 <|
  (fitS setting half 3 17 108).cut iso3_0_906 <|
  (fitS setting half 3 17 108).cut iso3_0_907 <|
  (fitS setting half 3 17 108).stop iso3_0_908
theorem iso3_0_at_334_dead : IsolatedDead 3 108 13 [334] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_910 <|
  (fitS setting half 3 17 108).cut iso3_0_911 <|
  (fitS setting half 3 17 108).cut iso3_0_912 <|
  (fitS setting half 3 17 108).cut iso3_0_913 <|
  (fitS setting half 3 17 108).stop iso3_0_914
theorem iso3_0_at_335_dead : IsolatedDead 3 108 13 [335] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_915 <|
  (fitS setting half 3 17 108).cut iso3_0_916 <|
  (fitS setting half 3 17 108).cut iso3_0_917 <|
  (fitS setting half 3 17 108).cut iso3_0_918 <|
  (fitS setting half 3 17 108).cut iso3_0_919 <|
  (fitS setting half 3 17 108).cut iso3_0_920 <|
  (fitS setting half 3 17 108).stop iso3_0_921
theorem iso3_0_at_338_dead : IsolatedDead 3 108 13 [338] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_923 <|
  (fitS setting half 3 17 108).cut iso3_0_924 <|
  (fitS setting half 3 17 108).cut iso3_0_925 <|
  (fitS setting half 3 17 108).cut iso3_0_926 <|
  (fitS setting half 3 17 108).stop iso3_0_927
theorem iso3_0_at_339_dead : IsolatedDead 3 108 13 [339] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_928 <|
  (fitS setting half 3 17 108).cut iso3_0_929 <|
  (fitS setting half 3 17 108).cut iso3_0_930 <|
  (fitS setting half 3 17 108).cut iso3_0_931 <|
  (fitS setting half 3 17 108).stop iso3_0_932
theorem iso3_0_at_340_dead : IsolatedDead 3 108 13 [340] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_933 <|
  (fitS setting half 3 17 108).cut iso3_0_934 <|
  (fitS setting half 3 17 108).cut iso3_0_935 <|
  (fitS setting half 3 17 108).cut iso3_0_936 <|
  (fitS setting half 3 17 108).cut iso3_0_937 <|
  (fitS setting half 3 17 108).stop iso3_0_938
theorem iso3_0_at_341_dead : IsolatedDead 3 108 13 [341] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_939 <|
  (fitS setting half 3 17 108).cut iso3_0_940 <|
  (fitS setting half 3 17 108).cut iso3_0_941 <|
  (fitS setting half 3 17 108).stop iso3_0_942
theorem iso3_0_at_342_dead : IsolatedDead 3 108 13 [342] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_943 <|
  (fitS setting half 3 17 108).cut iso3_0_944 <|
  (fitS setting half 3 17 108).cut iso3_0_945 <|
  (fitS setting half 3 17 108).cut iso3_0_946 <|
  (fitS setting half 3 17 108).cut iso3_0_947 <|
  (fitS setting half 3 17 108).cut iso3_0_948 <|
  (fitS setting half 3 17 108).stop iso3_0_949
theorem iso3_0_at_345_dead : IsolatedDead 3 108 13 [345] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_951 <|
  (fitS setting half 3 17 108).cut iso3_0_952 <|
  (fitS setting half 3 17 108).cut iso3_0_953 <|
  (fitS setting half 3 17 108).stop iso3_0_954
theorem iso3_0_at_346_dead : IsolatedDead 3 108 13 [346] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_955 <|
  (fitS setting half 3 17 108).cut iso3_0_956 <|
  (fitS setting half 3 17 108).cut iso3_0_957 <|
  (fitS setting half 3 17 108).cut iso3_0_958 <|
  (fitS setting half 3 17 108).stop iso3_0_959
theorem iso3_0_at_366_dead : IsolatedDead 3 108 13 [366] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_961 <|
  (fitS setting half 3 17 108).cut iso3_0_962 <|
  (fitS setting half 3 17 108).cut iso3_0_963 <|
  (fitS setting half 3 17 108).cut iso3_0_964 <|
  (fitS setting half 3 17 108).stop iso3_0_965
theorem iso3_0_at_367_dead : IsolatedDead 3 108 13 [367] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_966 <|
  (fitS setting half 3 17 108).cut iso3_0_967 <|
  (fitS setting half 3 17 108).cut iso3_0_968 <|
  (fitS setting half 3 17 108).stop iso3_0_969
theorem iso3_0_at_368_dead : IsolatedDead 3 108 13 [368] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_970 <|
  (fitS setting half 3 17 108).cut iso3_0_971 <|
  (fitS setting half 3 17 108).cut iso3_0_972 <|
  (fitS setting half 3 17 108).stop iso3_0_973
theorem iso3_0_at_383_dead : IsolatedDead 3 108 13 [383] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_975 <|
  (fitS setting half 3 17 108).cut iso3_0_976 <|
  (fitS setting half 3 17 108).cut iso3_0_977 <|
  (fitS setting half 3 17 108).cut iso3_0_978 <|
  (fitS setting half 3 17 108).cut iso3_0_979 <|
  (fitS setting half 3 17 108).stop iso3_0_980
theorem iso3_0_at_387_dead : IsolatedDead 3 108 13 [387] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_982 <|
  (fitS setting half 3 17 108).cut iso3_0_983 <|
  (fitS setting half 3 17 108).cut iso3_0_984 <|
  (fitS setting half 3 17 108).stop iso3_0_985
theorem iso3_0_at_389_dead : IsolatedDead 3 108 13 [389] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_987 <|
  (fitS setting half 3 17 108).cut iso3_0_988 <|
  (fitS setting half 3 17 108).cut iso3_0_989 <|
  (fitS setting half 3 17 108).cut iso3_0_990 <|
  (fitS setting half 3 17 108).stop iso3_0_991
theorem iso3_0_at_390_dead : IsolatedDead 3 108 13 [390] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_992 <|
  (fitS setting half 3 17 108).cut iso3_0_993 <|
  (fitS setting half 3 17 108).cut iso3_0_994 <|
  (fitS setting half 3 17 108).cut iso3_0_995 <|
  (fitS setting half 3 17 108).stop iso3_0_996
theorem iso3_0_at_392_dead : IsolatedDead 3 108 13 [392] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_998 <|
  (fitS setting half 3 17 108).cut iso3_0_999 <|
  (fitS setting half 3 17 108).cut iso3_0_1000 <|
  (fitS setting half 3 17 108).cut iso3_0_1001 <|
  (fitS setting half 3 17 108).stop iso3_0_1002
theorem iso3_0_at_393_dead : IsolatedDead 3 108 13 [393] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1003 <|
  (fitS setting half 3 17 108).cut iso3_0_1004 <|
  (fitS setting half 3 17 108).cut iso3_0_1005 <|
  (fitS setting half 3 17 108).cut iso3_0_1006 <|
  (fitS setting half 3 17 108).stop iso3_0_1007
theorem iso3_0_at_395_dead : IsolatedDead 3 108 13 [395] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1009 <|
  (fitS setting half 3 17 108).cut iso3_0_1010 <|
  (fitS setting half 3 17 108).cut iso3_0_1011 <|
  (fitS setting half 3 17 108).stop iso3_0_1012
theorem iso3_0_at_396_dead : IsolatedDead 3 108 13 [396] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1013 <|
  (fitS setting half 3 17 108).cut iso3_0_1014 <|
  (fitS setting half 3 17 108).cut iso3_0_1015 <|
  (fitS setting half 3 17 108).cut iso3_0_1016 <|
  (fitS setting half 3 17 108).cut iso3_0_1017 <|
  (fitS setting half 3 17 108).stop iso3_0_1018
theorem iso3_0_at_398_dead : IsolatedDead 3 108 13 [398] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1020 <|
  (fitS setting half 3 17 108).cut iso3_0_1021 <|
  (fitS setting half 3 17 108).cut iso3_0_1022 <|
  (fitS setting half 3 17 108).stop iso3_0_1023
theorem iso3_0_at_399_dead : IsolatedDead 3 108 13 [399] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1024 <|
  (fitS setting half 3 17 108).cut iso3_0_1025 <|
  (fitS setting half 3 17 108).stop iso3_0_1026
theorem iso3_0_at_420_dead : IsolatedDead 3 108 13 [420] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1029 <|
  (fitS setting half 3 17 108).cut iso3_0_1030 <|
  (fitS setting half 3 17 108).stop iso3_0_1031
theorem iso3_0_at_421_dead : IsolatedDead 3 108 13 [421] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1032 <|
  (fitS setting half 3 17 108).cut iso3_0_1033 <|
  (fitS setting half 3 17 108).stop iso3_0_1034
theorem iso3_0_at_422_dead : IsolatedDead 3 108 13 [422] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1035 <|
  (fitS setting half 3 17 108).cut iso3_0_1036 <|
  (fitS setting half 3 17 108).cut iso3_0_1037 <|
  (fitS setting half 3 17 108).cut iso3_0_1038 <|
  (fitS setting half 3 17 108).stop iso3_0_1039
theorem iso3_0_at_443_dead : IsolatedDead 3 108 13 [443] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1041 <|
  (fitS setting half 3 17 108).cut iso3_0_1042 <|
  (fitS setting half 3 17 108).cut iso3_0_1043 <|
  (fitS setting half 3 17 108).stop iso3_0_1044
theorem iso3_0_at_447_dead : IsolatedDead 3 108 13 [447] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1046 <|
  (fitS setting half 3 17 108).cut iso3_0_1047 <|
  (fitS setting half 3 17 108).stop iso3_0_1048
theorem iso3_0_at_448_dead : IsolatedDead 3 108 13 [448] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1049 <|
  (fitS setting half 3 17 108).cut iso3_0_1050 <|
  (fitS setting half 3 17 108).cut iso3_0_1051 <|
  (fitS setting half 3 17 108).stop iso3_0_1052
theorem iso3_0_at_449_dead : IsolatedDead 3 108 13 [449] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1053 <|
  (fitS setting half 3 17 108).cut iso3_0_1054 <|
  (fitS setting half 3 17 108).stop iso3_0_1055
theorem iso3_0_at_501_dead : IsolatedDead 3 108 13 [501] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1066 <|
  (fitS setting half 3 17 108).cut iso3_0_1067 <|
  (fitS setting half 3 17 108).cut iso3_0_1068 <|
  (fitS setting half 3 17 108).stop iso3_0_1069
theorem iso3_0_at_506_dead : IsolatedDead 3 108 13 [506] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1071 <|
  (fitS setting half 3 17 108).cut iso3_0_1072 <|
  (fitS setting half 3 17 108).stop iso3_0_1073
theorem iso3_0_at_513_dead : IsolatedDead 3 108 13 [513] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1076 <|
  (fitS setting half 3 17 108).cut iso3_0_1077 <|
  (fitS setting half 3 17 108).stop iso3_0_1078
theorem iso3_0_at_528_dead : IsolatedDead 3 108 13 [528] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1081 <|
  (fitS setting half 3 17 108).cut iso3_0_1082 <|
  (fitS setting half 3 17 108).cut iso3_0_1083 <|
  (fitS setting half 3 17 108).stop iso3_0_1084
theorem iso3_0 : IsolatedDead 3 108 14 [] 0 :=
  (fitS setting half 3 17 108).cut iso3_0_1 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_1_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_2_dead <|
  (fitS setting half 3 17 108).cut iso3_0_34 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_4_dead <|
  (fitS setting half 3 17 108).cut iso3_0_48 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_6_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_7_dead <|
  (fitS setting half 3 17 108).cut iso3_0_79 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_12_dead <|
  (fitS setting half 3 17 108).cut iso3_0_89 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_16_dead <|
  (fitS setting half 3 17 108).cut iso3_0_103 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_18_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_19_dead <|
  (fitS setting half 3 17 108).cut iso3_0_136 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_24_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_25_dead <|
  (fitS setting half 3 17 108).cut iso3_0_165 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_30_dead <|
  (fitS setting half 3 17 108).cut iso3_0_178 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_33_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_34_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_35_dead <|
  (fitS setting half 3 17 108).cut iso3_0_227 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_38_dead <|
  (fitS setting half 3 17 108).cut iso3_0_245 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_40_dead <|
  (fitS setting half 3 17 108).cut iso3_0_259 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_44_dead <|
  (fitS setting half 3 17 108).cut iso3_0_274 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_64_dead <|
  (fitS setting half 3 17 108).cut iso3_0_285 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_68_dead <|
  (fitS setting half 3 17 108).cut iso3_0_297 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_70_dead <|
  (fitS setting half 3 17 108).cut iso3_0_312 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_73_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_74_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_75_dead <|
  (fitS setting half 3 17 108).cut iso3_0_353 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_78_dead <|
  (fitS setting half 3 17 108).cut iso3_0_363 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_83_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_84_dead <|
  (fitS setting half 3 17 108).cut iso3_0_387 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_89_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_90_dead <|
  (fitS setting half 3 17 108).cut iso3_0_411 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_92_dead <|
  (fitS setting half 3 17 108).cut iso3_0_421 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_96_dead <|
  (fitS setting half 3 17 108).cut iso3_0_435 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_101_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_102_dead <|
  (fitS setting half 3 17 108).cut iso3_0_451 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_104_dead <|
  (fitS setting half 3 17 108).cut iso3_0_463 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_106_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_107_dead <|
  (fitS setting half 3 17 108).cut iso3_0_485 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_113_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_114_dead <|
  (fitS setting half 3 17 108).cut iso3_0_499 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_120_dead <|
  (fitS setting half 3 17 108).cut iso3_0_513 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_122_dead <|
  (fitS setting half 3 17 108).cut iso3_0_525 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_124_dead <|
  (fitS setting half 3 17 108).cut iso3_0_532 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_133_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_134_dead <|
  (fitS setting half 3 17 108).cut iso3_0_552 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_138_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_139_dead <|
  (fitS setting half 3 17 108).cut iso3_0_568 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_143_dead <|
  (fitS setting half 3 17 108).cut iso3_0_579 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_147_dead <|
  (fitS setting half 3 17 108).cut iso3_0_591 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_151_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_152_dead <|
  (fitS setting half 3 17 108).cut iso3_0_607 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_159_dead <|
  (fitS setting half 3 17 108).cut iso3_0_615 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_169_dead <|
  (fitS setting half 3 17 108).cut iso3_0_624 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_171_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_172_dead <|
  (fitS setting half 3 17 108).cut iso3_0_642 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_179_dead <|
  (fitS setting half 3 17 108).cut iso3_0_652 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_182_dead <|
  (fitS setting half 3 17 108).cut iso3_0_661 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_186_dead <|
  (fitS setting half 3 17 108).cut iso3_0_668 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_191_dead <|
  (fitS setting half 3 17 108).cut iso3_0_678 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_194_dead <|
  (fitS setting half 3 17 108).cut iso3_0_687 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_196_dead <|
  (fitS setting half 3 17 108).cut iso3_0_695 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_204_dead <|
  (fitS setting half 3 17 108).cut iso3_0_702 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_208_dead <|
  (fitS setting half 3 17 108).cut iso3_0_709 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_212_dead <|
  (fitS setting half 3 17 108).cut iso3_0_716 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_214_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_215_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_216_dead <|
  (fitS setting half 3 17 108).cut iso3_0_743 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_219_dead <|
  (fitS setting half 3 17 108).cut iso3_0_754 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_228_dead <|
  (fitS setting half 3 17 108).cut iso3_0_762 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_230_dead <|
  (fitS setting half 3 17 108).cut iso3_0_767 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_232_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_233_dead <|
  (fitS setting half 3 17 108).cut iso3_0_786 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_248_dead <|
  (fitS setting half 3 17 108).cut iso3_0_793 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_255_dead <|
  (fitS setting half 3 17 108).cut iso3_0_798 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_259_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_260_dead <|
  (fitS setting half 3 17 108).cut iso3_0_812 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_263_dead <|
  (fitS setting half 3 17 108).cut iso3_0_818 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_270_dead <|
  (fitS setting half 3 17 108).cut iso3_0_830 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_275_dead <|
  (fitS setting half 3 17 108).cut iso3_0_838 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_279_dead <|
  (fitS setting half 3 17 108).cut iso3_0_844 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_281_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_282_dead <|
  (fitS setting half 3 17 108).cut iso3_0_860 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_287_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_288_dead <|
  (fitS setting half 3 17 108).cut iso3_0_872 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_290_dead <|
  (fitS setting half 3 17 108).cut iso3_0_878 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_296_dead <|
  (fitS setting half 3 17 108).cut iso3_0_887 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_299_dead <|
  (fitS setting half 3 17 108).cut iso3_0_893 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_304_dead <|
  (fitS setting half 3 17 108).cut iso3_0_898 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_312_dead <|
  (fitS setting half 3 17 108).cut iso3_0_904 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_325_dead <|
  (fitS setting half 3 17 108).cut iso3_0_909 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_334_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_335_dead <|
  (fitS setting half 3 17 108).cut iso3_0_922 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_338_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_339_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_340_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_341_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_342_dead <|
  (fitS setting half 3 17 108).cut iso3_0_950 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_345_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_346_dead <|
  (fitS setting half 3 17 108).cut iso3_0_960 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_366_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_367_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_368_dead <|
  (fitS setting half 3 17 108).cut iso3_0_974 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_383_dead <|
  (fitS setting half 3 17 108).cut iso3_0_981 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_387_dead <|
  (fitS setting half 3 17 108).cut iso3_0_986 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_389_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_390_dead <|
  (fitS setting half 3 17 108).cut iso3_0_997 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_392_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_393_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1008 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_395_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_396_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1019 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_398_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_399_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1027 <|
  (fitS setting half 3 17 108).cut iso3_0_1028 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_420_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_421_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_422_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1040 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_443_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1045 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_447_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_448_dead <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_449_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1056 <|
  (fitS setting half 3 17 108).cut iso3_0_1057 <|
  (fitS setting half 3 17 108).cut iso3_0_1058 <|
  (fitS setting half 3 17 108).cut iso3_0_1059 <|
  (fitS setting half 3 17 108).cut iso3_0_1060 <|
  (fitS setting half 3 17 108).cut iso3_0_1061 <|
  (fitS setting half 3 17 108).cut iso3_0_1062 <|
  (fitS setting half 3 17 108).cut iso3_0_1063 <|
  (fitS setting half 3 17 108).cut iso3_0_1064 <|
  (fitS setting half 3 17 108).cut iso3_0_1065 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_501_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1070 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_506_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1074 <|
  (fitS setting half 3 17 108).cut iso3_0_1075 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_513_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1079 <|
  (fitS setting half 3 17 108).cut iso3_0_1080 <|
  (fitS setting half 3 17 108).point (path := []) iso3_0_at_528_dead <|
  (fitS setting half 3 17 108).cut iso3_0_1085 <|
  (fitS setting half 3 17 108).cut iso3_0_1086 <|
  (fitS setting half 3 17 108).cut iso3_0_1087 <|
  (fitS setting half 3 17 108).cut iso3_0_1088 <|
  (fitS setting half 3 17 108).cut iso3_0_1089 <|
  (fitS setting half 3 17 108).cut iso3_0_1090 <|
  (fitS setting half 3 17 108).cut iso3_0_1091 <|
  (fitS setting half 3 17 108).cut iso3_0_1092 <|
  (fitS setting half 3 17 108).cut iso3_0_1093 <|
  (fitS setting half 3 17 108).cut iso3_0_1094 <|
  (fitS setting half 3 17 108).cut iso3_0_1095 <|
  (fitS setting half 3 17 108).cut iso3_0_1096 <|
  (fitS setting half 3 17 108).cut iso3_0_1097 <|
  (fitS setting half 3 17 108).cut iso3_0_1098 <|
  (fitS setting half 3 17 108).cut iso3_0_1099 <|
  (fitS setting half 3 17 108).cut iso3_0_1100 <|
  (fitS setting half 3 17 108).cut iso3_0_1101 <|
  (fitS setting half 3 17 108).cut iso3_0_1102 <|
  (fitS setting half 3 17 108).cut iso3_0_1103 <|
  (fitS setting half 3 17 108).cut iso3_0_1104 <|
  (fitS setting half 3 17 108).cut iso3_0_1105 <|
  (fitS setting half 3 17 108).cut iso3_0_1106 <|
  (fitS setting half 3 17 108).stop iso3_0_1107
theorem iso3_1_at_2_dead : IsolatedDead 3 63 13 [2] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_2 <|
  (fitS setting half 3 17 63).cut iso3_1_3 <|
  (fitS setting half 3 17 63).cut iso3_1_4 <|
  (fitS setting half 3 17 63).cut iso3_1_5 <|
  (fitS setting half 3 17 63).cut iso3_1_6 <|
  (fitS setting half 3 17 63).cut iso3_1_7 <|
  (fitS setting half 3 17 63).cut iso3_1_8 <|
  (fitS setting half 3 17 63).stop iso3_1_9
theorem iso3_1_at_10_dead : IsolatedDead 3 63 13 [10] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_11 <|
  (fitS setting half 3 17 63).cut iso3_1_12 <|
  (fitS setting half 3 17 63).cut iso3_1_13 <|
  (fitS setting half 3 17 63).cut iso3_1_14 <|
  (fitS setting half 3 17 63).cut iso3_1_15 <|
  (fitS setting half 3 17 63).cut iso3_1_16 <|
  (fitS setting half 3 17 63).cut iso3_1_17 <|
  (fitS setting half 3 17 63).cut iso3_1_18 <|
  (fitS setting half 3 17 63).cut iso3_1_19 <|
  (fitS setting half 3 17 63).cut iso3_1_20 <|
  (fitS setting half 3 17 63).cut iso3_1_21 <|
  (fitS setting half 3 17 63).stop iso3_1_22
theorem iso3_1_at_11_dead : IsolatedDead 3 63 13 [11] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_23 <|
  (fitS setting half 3 17 63).cut iso3_1_24 <|
  (fitS setting half 3 17 63).cut iso3_1_25 <|
  (fitS setting half 3 17 63).cut iso3_1_26 <|
  (fitS setting half 3 17 63).cut iso3_1_27 <|
  (fitS setting half 3 17 63).cut iso3_1_28 <|
  (fitS setting half 3 17 63).cut iso3_1_29 <|
  (fitS setting half 3 17 63).cut iso3_1_30 <|
  (fitS setting half 3 17 63).cut iso3_1_31 <|
  (fitS setting half 3 17 63).cut iso3_1_32 <|
  (fitS setting half 3 17 63).cut iso3_1_33 <|
  (fitS setting half 3 17 63).cut iso3_1_34 <|
  (fitS setting half 3 17 63).cut iso3_1_35 <|
  (fitS setting half 3 17 63).stop iso3_1_36
theorem iso3_1_at_12_dead : IsolatedDead 3 63 13 [12] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_37 <|
  (fitS setting half 3 17 63).cut iso3_1_38 <|
  (fitS setting half 3 17 63).cut iso3_1_39 <|
  (fitS setting half 3 17 63).cut iso3_1_40 <|
  (fitS setting half 3 17 63).cut iso3_1_41 <|
  (fitS setting half 3 17 63).cut iso3_1_42 <|
  (fitS setting half 3 17 63).cut iso3_1_43 <|
  (fitS setting half 3 17 63).cut iso3_1_44 <|
  (fitS setting half 3 17 63).cut iso3_1_45 <|
  (fitS setting half 3 17 63).cut iso3_1_46 <|
  (fitS setting half 3 17 63).cut iso3_1_47 <|
  (fitS setting half 3 17 63).cut iso3_1_48 <|
  (fitS setting half 3 17 63).stop iso3_1_49
theorem iso3_1_at_19_dead : IsolatedDead 3 63 13 [19] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_51 <|
  (fitS setting half 3 17 63).cut iso3_1_52 <|
  (fitS setting half 3 17 63).cut iso3_1_53 <|
  (fitS setting half 3 17 63).cut iso3_1_54 <|
  (fitS setting half 3 17 63).cut iso3_1_55 <|
  (fitS setting half 3 17 63).cut iso3_1_56 <|
  (fitS setting half 3 17 63).cut iso3_1_57 <|
  (fitS setting half 3 17 63).cut iso3_1_58 <|
  (fitS setting half 3 17 63).cut iso3_1_59 <|
  (fitS setting half 3 17 63).cut iso3_1_60 <|
  (fitS setting half 3 17 63).cut iso3_1_61 <|
  (fitS setting half 3 17 63).cut iso3_1_62 <|
  (fitS setting half 3 17 63).cut iso3_1_63 <|
  (fitS setting half 3 17 63).cut iso3_1_64 <|
  (fitS setting half 3 17 63).cut iso3_1_65 <|
  (fitS setting half 3 17 63).stop iso3_1_66
theorem iso3_1_at_23_dead : IsolatedDead 3 63 13 [23] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_68 <|
  (fitS setting half 3 17 63).cut iso3_1_69 <|
  (fitS setting half 3 17 63).cut iso3_1_70 <|
  (fitS setting half 3 17 63).cut iso3_1_71 <|
  (fitS setting half 3 17 63).cut iso3_1_72 <|
  (fitS setting half 3 17 63).cut iso3_1_73 <|
  (fitS setting half 3 17 63).cut iso3_1_74 <|
  (fitS setting half 3 17 63).cut iso3_1_75 <|
  (fitS setting half 3 17 63).cut iso3_1_76 <|
  (fitS setting half 3 17 63).cut iso3_1_77 <|
  (fitS setting half 3 17 63).cut iso3_1_78 <|
  (fitS setting half 3 17 63).cut iso3_1_79 <|
  (fitS setting half 3 17 63).cut iso3_1_80 <|
  (fitS setting half 3 17 63).stop iso3_1_81
theorem iso3_1_at_24_dead : IsolatedDead 3 63 13 [24] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_82 <|
  (fitS setting half 3 17 63).cut iso3_1_83 <|
  (fitS setting half 3 17 63).cut iso3_1_84 <|
  (fitS setting half 3 17 63).cut iso3_1_85 <|
  (fitS setting half 3 17 63).cut iso3_1_86 <|
  (fitS setting half 3 17 63).cut iso3_1_87 <|
  (fitS setting half 3 17 63).cut iso3_1_88 <|
  (fitS setting half 3 17 63).cut iso3_1_89 <|
  (fitS setting half 3 17 63).cut iso3_1_90 <|
  (fitS setting half 3 17 63).cut iso3_1_91 <|
  (fitS setting half 3 17 63).cut iso3_1_92 <|
  (fitS setting half 3 17 63).cut iso3_1_93 <|
  (fitS setting half 3 17 63).cut iso3_1_94 <|
  (fitS setting half 3 17 63).cut iso3_1_95 <|
  (fitS setting half 3 17 63).stop iso3_1_96
theorem iso3_1_at_25_dead : IsolatedDead 3 63 13 [25] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_97 <|
  (fitS setting half 3 17 63).cut iso3_1_98 <|
  (fitS setting half 3 17 63).cut iso3_1_99 <|
  (fitS setting half 3 17 63).cut iso3_1_100 <|
  (fitS setting half 3 17 63).cut iso3_1_101 <|
  (fitS setting half 3 17 63).cut iso3_1_102 <|
  (fitS setting half 3 17 63).cut iso3_1_103 <|
  (fitS setting half 3 17 63).cut iso3_1_104 <|
  (fitS setting half 3 17 63).cut iso3_1_105 <|
  (fitS setting half 3 17 63).cut iso3_1_106 <|
  (fitS setting half 3 17 63).cut iso3_1_107 <|
  (fitS setting half 3 17 63).stop iso3_1_108
theorem iso3_1_at_29_dead : IsolatedDead 3 63 13 [29] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_110 <|
  (fitS setting half 3 17 63).cut iso3_1_111 <|
  (fitS setting half 3 17 63).cut iso3_1_112 <|
  (fitS setting half 3 17 63).cut iso3_1_113 <|
  (fitS setting half 3 17 63).cut iso3_1_114 <|
  (fitS setting half 3 17 63).cut iso3_1_115 <|
  (fitS setting half 3 17 63).cut iso3_1_116 <|
  (fitS setting half 3 17 63).cut iso3_1_117 <|
  (fitS setting half 3 17 63).cut iso3_1_118 <|
  (fitS setting half 3 17 63).cut iso3_1_119 <|
  (fitS setting half 3 17 63).cut iso3_1_120 <|
  (fitS setting half 3 17 63).cut iso3_1_121 <|
  (fitS setting half 3 17 63).stop iso3_1_122
theorem iso3_1_at_30_dead : IsolatedDead 3 63 13 [30] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_123 <|
  (fitS setting half 3 17 63).cut iso3_1_124 <|
  (fitS setting half 3 17 63).cut iso3_1_125 <|
  (fitS setting half 3 17 63).cut iso3_1_126 <|
  (fitS setting half 3 17 63).cut iso3_1_127 <|
  (fitS setting half 3 17 63).cut iso3_1_128 <|
  (fitS setting half 3 17 63).cut iso3_1_129 <|
  (fitS setting half 3 17 63).cut iso3_1_130 <|
  (fitS setting half 3 17 63).cut iso3_1_131 <|
  (fitS setting half 3 17 63).cut iso3_1_132 <|
  (fitS setting half 3 17 63).cut iso3_1_133 <|
  (fitS setting half 3 17 63).cut iso3_1_134 <|
  (fitS setting half 3 17 63).cut iso3_1_135 <|
  (fitS setting half 3 17 63).cut iso3_1_136 <|
  (fitS setting half 3 17 63).cut iso3_1_137 <|
  (fitS setting half 3 17 63).cut iso3_1_138 <|
  (fitS setting half 3 17 63).cut iso3_1_139 <|
  (fitS setting half 3 17 63).cut iso3_1_140 <|
  (fitS setting half 3 17 63).stop iso3_1_141
theorem iso3_1_at_33_dead : IsolatedDead 3 63 13 [33] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_143 <|
  (fitS setting half 3 17 63).cut iso3_1_144 <|
  (fitS setting half 3 17 63).cut iso3_1_145 <|
  (fitS setting half 3 17 63).cut iso3_1_146 <|
  (fitS setting half 3 17 63).cut iso3_1_147 <|
  (fitS setting half 3 17 63).cut iso3_1_148 <|
  (fitS setting half 3 17 63).cut iso3_1_149 <|
  (fitS setting half 3 17 63).cut iso3_1_150 <|
  (fitS setting half 3 17 63).cut iso3_1_151 <|
  (fitS setting half 3 17 63).cut iso3_1_152 <|
  (fitS setting half 3 17 63).cut iso3_1_153 <|
  (fitS setting half 3 17 63).stop iso3_1_154
theorem iso3_1_at_34_dead : IsolatedDead 3 63 13 [34] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_155 <|
  (fitS setting half 3 17 63).cut iso3_1_156 <|
  (fitS setting half 3 17 63).cut iso3_1_157 <|
  (fitS setting half 3 17 63).cut iso3_1_158 <|
  (fitS setting half 3 17 63).cut iso3_1_159 <|
  (fitS setting half 3 17 63).cut iso3_1_160 <|
  (fitS setting half 3 17 63).cut iso3_1_161 <|
  (fitS setting half 3 17 63).cut iso3_1_162 <|
  (fitS setting half 3 17 63).cut iso3_1_163 <|
  (fitS setting half 3 17 63).cut iso3_1_164 <|
  (fitS setting half 3 17 63).cut iso3_1_165 <|
  (fitS setting half 3 17 63).cut iso3_1_166 <|
  (fitS setting half 3 17 63).stop iso3_1_167
theorem iso3_1_at_38_dead : IsolatedDead 3 63 13 [38] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_169 <|
  (fitS setting half 3 17 63).cut iso3_1_170 <|
  (fitS setting half 3 17 63).cut iso3_1_171 <|
  (fitS setting half 3 17 63).cut iso3_1_172 <|
  (fitS setting half 3 17 63).cut iso3_1_173 <|
  (fitS setting half 3 17 63).cut iso3_1_174 <|
  (fitS setting half 3 17 63).cut iso3_1_175 <|
  (fitS setting half 3 17 63).cut iso3_1_176 <|
  (fitS setting half 3 17 63).cut iso3_1_177 <|
  (fitS setting half 3 17 63).cut iso3_1_178 <|
  (fitS setting half 3 17 63).cut iso3_1_179 <|
  (fitS setting half 3 17 63).stop iso3_1_180
theorem iso3_1_at_39_dead : IsolatedDead 3 63 13 [39] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_181 <|
  (fitS setting half 3 17 63).cut iso3_1_182 <|
  (fitS setting half 3 17 63).cut iso3_1_183 <|
  (fitS setting half 3 17 63).cut iso3_1_184 <|
  (fitS setting half 3 17 63).cut iso3_1_185 <|
  (fitS setting half 3 17 63).cut iso3_1_186 <|
  (fitS setting half 3 17 63).cut iso3_1_187 <|
  (fitS setting half 3 17 63).cut iso3_1_188 <|
  (fitS setting half 3 17 63).cut iso3_1_189 <|
  (fitS setting half 3 17 63).cut iso3_1_190 <|
  (fitS setting half 3 17 63).cut iso3_1_191 <|
  (fitS setting half 3 17 63).stop iso3_1_192
theorem iso3_1_at_40_dead : IsolatedDead 3 63 13 [40] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_193 <|
  (fitS setting half 3 17 63).cut iso3_1_194 <|
  (fitS setting half 3 17 63).cut iso3_1_195 <|
  (fitS setting half 3 17 63).cut iso3_1_196 <|
  (fitS setting half 3 17 63).cut iso3_1_197 <|
  (fitS setting half 3 17 63).cut iso3_1_198 <|
  (fitS setting half 3 17 63).cut iso3_1_199 <|
  (fitS setting half 3 17 63).stop iso3_1_200
theorem iso3_1_at_44_dead : IsolatedDead 3 63 13 [44] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_202 <|
  (fitS setting half 3 17 63).cut iso3_1_203 <|
  (fitS setting half 3 17 63).cut iso3_1_204 <|
  (fitS setting half 3 17 63).cut iso3_1_205 <|
  (fitS setting half 3 17 63).cut iso3_1_206 <|
  (fitS setting half 3 17 63).cut iso3_1_207 <|
  (fitS setting half 3 17 63).cut iso3_1_208 <|
  (fitS setting half 3 17 63).cut iso3_1_209 <|
  (fitS setting half 3 17 63).cut iso3_1_210 <|
  (fitS setting half 3 17 63).stop iso3_1_211
theorem iso3_1_at_51_dead : IsolatedDead 3 63 13 [51] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_213 <|
  (fitS setting half 3 17 63).cut iso3_1_214 <|
  (fitS setting half 3 17 63).cut iso3_1_215 <|
  (fitS setting half 3 17 63).cut iso3_1_216 <|
  (fitS setting half 3 17 63).cut iso3_1_217 <|
  (fitS setting half 3 17 63).cut iso3_1_218 <|
  (fitS setting half 3 17 63).cut iso3_1_219 <|
  (fitS setting half 3 17 63).cut iso3_1_220 <|
  (fitS setting half 3 17 63).cut iso3_1_221 <|
  (fitS setting half 3 17 63).cut iso3_1_222 <|
  (fitS setting half 3 17 63).cut iso3_1_223 <|
  (fitS setting half 3 17 63).cut iso3_1_224 <|
  (fitS setting half 3 17 63).cut iso3_1_225 <|
  (fitS setting half 3 17 63).cut iso3_1_226 <|
  (fitS setting half 3 17 63).cut iso3_1_227 <|
  (fitS setting half 3 17 63).stop iso3_1_228
theorem iso3_1_at_52_dead : IsolatedDead 3 63 13 [52] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_229 <|
  (fitS setting half 3 17 63).cut iso3_1_230 <|
  (fitS setting half 3 17 63).cut iso3_1_231 <|
  (fitS setting half 3 17 63).cut iso3_1_232 <|
  (fitS setting half 3 17 63).cut iso3_1_233 <|
  (fitS setting half 3 17 63).cut iso3_1_234 <|
  (fitS setting half 3 17 63).cut iso3_1_235 <|
  (fitS setting half 3 17 63).cut iso3_1_236 <|
  (fitS setting half 3 17 63).cut iso3_1_237 <|
  (fitS setting half 3 17 63).stop iso3_1_238
theorem iso3_1_at_53_dead : IsolatedDead 3 63 13 [53] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_239 <|
  (fitS setting half 3 17 63).cut iso3_1_240 <|
  (fitS setting half 3 17 63).cut iso3_1_241 <|
  (fitS setting half 3 17 63).cut iso3_1_242 <|
  (fitS setting half 3 17 63).cut iso3_1_243 <|
  (fitS setting half 3 17 63).cut iso3_1_244 <|
  (fitS setting half 3 17 63).cut iso3_1_245 <|
  (fitS setting half 3 17 63).cut iso3_1_246 <|
  (fitS setting half 3 17 63).cut iso3_1_247 <|
  (fitS setting half 3 17 63).cut iso3_1_248 <|
  (fitS setting half 3 17 63).stop iso3_1_249
theorem iso3_1_at_61_dead : IsolatedDead 3 63 13 [61] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_251 <|
  (fitS setting half 3 17 63).cut iso3_1_252 <|
  (fitS setting half 3 17 63).cut iso3_1_253 <|
  (fitS setting half 3 17 63).cut iso3_1_254 <|
  (fitS setting half 3 17 63).cut iso3_1_255 <|
  (fitS setting half 3 17 63).cut iso3_1_256 <|
  (fitS setting half 3 17 63).cut iso3_1_257 <|
  (fitS setting half 3 17 63).cut iso3_1_258 <|
  (fitS setting half 3 17 63).stop iso3_1_259
theorem iso3_1_at_64_dead : IsolatedDead 3 63 13 [64] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_261 <|
  (fitS setting half 3 17 63).cut iso3_1_262 <|
  (fitS setting half 3 17 63).cut iso3_1_263 <|
  (fitS setting half 3 17 63).cut iso3_1_264 <|
  (fitS setting half 3 17 63).cut iso3_1_265 <|
  (fitS setting half 3 17 63).cut iso3_1_266 <|
  (fitS setting half 3 17 63).cut iso3_1_267 <|
  (fitS setting half 3 17 63).cut iso3_1_268 <|
  (fitS setting half 3 17 63).cut iso3_1_269 <|
  (fitS setting half 3 17 63).cut iso3_1_270 <|
  (fitS setting half 3 17 63).cut iso3_1_271 <|
  (fitS setting half 3 17 63).cut iso3_1_272 <|
  (fitS setting half 3 17 63).cut iso3_1_273 <|
  (fitS setting half 3 17 63).stop iso3_1_274
theorem iso3_1_at_68_dead : IsolatedDead 3 63 13 [68] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_276 <|
  (fitS setting half 3 17 63).cut iso3_1_277 <|
  (fitS setting half 3 17 63).cut iso3_1_278 <|
  (fitS setting half 3 17 63).cut iso3_1_279 <|
  (fitS setting half 3 17 63).cut iso3_1_280 <|
  (fitS setting half 3 17 63).cut iso3_1_281 <|
  (fitS setting half 3 17 63).cut iso3_1_282 <|
  (fitS setting half 3 17 63).cut iso3_1_283 <|
  (fitS setting half 3 17 63).cut iso3_1_284 <|
  (fitS setting half 3 17 63).stop iso3_1_285
theorem iso3_1_at_70_dead : IsolatedDead 3 63 13 [70] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_287 <|
  (fitS setting half 3 17 63).cut iso3_1_288 <|
  (fitS setting half 3 17 63).cut iso3_1_289 <|
  (fitS setting half 3 17 63).cut iso3_1_290 <|
  (fitS setting half 3 17 63).cut iso3_1_291 <|
  (fitS setting half 3 17 63).cut iso3_1_292 <|
  (fitS setting half 3 17 63).cut iso3_1_293 <|
  (fitS setting half 3 17 63).cut iso3_1_294 <|
  (fitS setting half 3 17 63).cut iso3_1_295 <|
  (fitS setting half 3 17 63).stop iso3_1_296
theorem iso3_1_at_73_dead : IsolatedDead 3 63 13 [73] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_298 <|
  (fitS setting half 3 17 63).cut iso3_1_299 <|
  (fitS setting half 3 17 63).cut iso3_1_300 <|
  (fitS setting half 3 17 63).cut iso3_1_301 <|
  (fitS setting half 3 17 63).cut iso3_1_302 <|
  (fitS setting half 3 17 63).cut iso3_1_303 <|
  (fitS setting half 3 17 63).stop iso3_1_304
theorem iso3_1_at_74_dead : IsolatedDead 3 63 13 [74] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_305 <|
  (fitS setting half 3 17 63).cut iso3_1_306 <|
  (fitS setting half 3 17 63).cut iso3_1_307 <|
  (fitS setting half 3 17 63).cut iso3_1_308 <|
  (fitS setting half 3 17 63).cut iso3_1_309 <|
  (fitS setting half 3 17 63).cut iso3_1_310 <|
  (fitS setting half 3 17 63).cut iso3_1_311 <|
  (fitS setting half 3 17 63).cut iso3_1_312 <|
  (fitS setting half 3 17 63).cut iso3_1_313 <|
  (fitS setting half 3 17 63).stop iso3_1_314
theorem iso3_1_at_75_dead : IsolatedDead 3 63 13 [75] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_315 <|
  (fitS setting half 3 17 63).cut iso3_1_316 <|
  (fitS setting half 3 17 63).cut iso3_1_317 <|
  (fitS setting half 3 17 63).cut iso3_1_318 <|
  (fitS setting half 3 17 63).cut iso3_1_319 <|
  (fitS setting half 3 17 63).cut iso3_1_320 <|
  (fitS setting half 3 17 63).cut iso3_1_321 <|
  (fitS setting half 3 17 63).cut iso3_1_322 <|
  (fitS setting half 3 17 63).cut iso3_1_323 <|
  (fitS setting half 3 17 63).cut iso3_1_324 <|
  (fitS setting half 3 17 63).cut iso3_1_325 <|
  (fitS setting half 3 17 63).stop iso3_1_326
theorem iso3_1_at_78_dead : IsolatedDead 3 63 13 [78] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_328 <|
  (fitS setting half 3 17 63).cut iso3_1_329 <|
  (fitS setting half 3 17 63).cut iso3_1_330 <|
  (fitS setting half 3 17 63).cut iso3_1_331 <|
  (fitS setting half 3 17 63).cut iso3_1_332 <|
  (fitS setting half 3 17 63).cut iso3_1_333 <|
  (fitS setting half 3 17 63).cut iso3_1_334 <|
  (fitS setting half 3 17 63).cut iso3_1_335 <|
  (fitS setting half 3 17 63).cut iso3_1_336 <|
  (fitS setting half 3 17 63).cut iso3_1_337 <|
  (fitS setting half 3 17 63).stop iso3_1_338
theorem iso3_1_at_81_dead : IsolatedDead 3 63 13 [81] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_340 <|
  (fitS setting half 3 17 63).cut iso3_1_341 <|
  (fitS setting half 3 17 63).cut iso3_1_342 <|
  (fitS setting half 3 17 63).cut iso3_1_343 <|
  (fitS setting half 3 17 63).cut iso3_1_344 <|
  (fitS setting half 3 17 63).cut iso3_1_345 <|
  (fitS setting half 3 17 63).cut iso3_1_346 <|
  (fitS setting half 3 17 63).cut iso3_1_347 <|
  (fitS setting half 3 17 63).cut iso3_1_348 <|
  (fitS setting half 3 17 63).cut iso3_1_349 <|
  (fitS setting half 3 17 63).cut iso3_1_350 <|
  (fitS setting half 3 17 63).cut iso3_1_351 <|
  (fitS setting half 3 17 63).stop iso3_1_352
theorem iso3_1_at_86_dead : IsolatedDead 3 63 13 [86] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_354 <|
  (fitS setting half 3 17 63).cut iso3_1_355 <|
  (fitS setting half 3 17 63).cut iso3_1_356 <|
  (fitS setting half 3 17 63).cut iso3_1_357 <|
  (fitS setting half 3 17 63).cut iso3_1_358 <|
  (fitS setting half 3 17 63).cut iso3_1_359 <|
  (fitS setting half 3 17 63).stop iso3_1_360
theorem iso3_1_at_88_dead : IsolatedDead 3 63 13 [88] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_362 <|
  (fitS setting half 3 17 63).cut iso3_1_363 <|
  (fitS setting half 3 17 63).cut iso3_1_364 <|
  (fitS setting half 3 17 63).cut iso3_1_365 <|
  (fitS setting half 3 17 63).cut iso3_1_366 <|
  (fitS setting half 3 17 63).cut iso3_1_367 <|
  (fitS setting half 3 17 63).cut iso3_1_368 <|
  (fitS setting half 3 17 63).cut iso3_1_369 <|
  (fitS setting half 3 17 63).cut iso3_1_370 <|
  (fitS setting half 3 17 63).stop iso3_1_371
theorem iso3_1_at_89_dead : IsolatedDead 3 63 13 [89] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_372 <|
  (fitS setting half 3 17 63).cut iso3_1_373 <|
  (fitS setting half 3 17 63).cut iso3_1_374 <|
  (fitS setting half 3 17 63).cut iso3_1_375 <|
  (fitS setting half 3 17 63).cut iso3_1_376 <|
  (fitS setting half 3 17 63).cut iso3_1_377 <|
  (fitS setting half 3 17 63).cut iso3_1_378 <|
  (fitS setting half 3 17 63).cut iso3_1_379 <|
  (fitS setting half 3 17 63).stop iso3_1_380
theorem iso3_1_at_92_dead : IsolatedDead 3 63 13 [92] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_382 <|
  (fitS setting half 3 17 63).cut iso3_1_383 <|
  (fitS setting half 3 17 63).cut iso3_1_384 <|
  (fitS setting half 3 17 63).cut iso3_1_385 <|
  (fitS setting half 3 17 63).cut iso3_1_386 <|
  (fitS setting half 3 17 63).cut iso3_1_387 <|
  (fitS setting half 3 17 63).cut iso3_1_388 <|
  (fitS setting half 3 17 63).cut iso3_1_389 <|
  (fitS setting half 3 17 63).cut iso3_1_390 <|
  (fitS setting half 3 17 63).cut iso3_1_391 <|
  (fitS setting half 3 17 63).cut iso3_1_392 <|
  (fitS setting half 3 17 63).cut iso3_1_393 <|
  (fitS setting half 3 17 63).stop iso3_1_394
theorem iso3_1_at_96_dead : IsolatedDead 3 63 13 [96] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_396 <|
  (fitS setting half 3 17 63).cut iso3_1_397 <|
  (fitS setting half 3 17 63).cut iso3_1_398 <|
  (fitS setting half 3 17 63).cut iso3_1_399 <|
  (fitS setting half 3 17 63).cut iso3_1_400 <|
  (fitS setting half 3 17 63).cut iso3_1_401 <|
  (fitS setting half 3 17 63).cut iso3_1_402 <|
  (fitS setting half 3 17 63).cut iso3_1_403 <|
  (fitS setting half 3 17 63).cut iso3_1_404 <|
  (fitS setting half 3 17 63).cut iso3_1_405 <|
  (fitS setting half 3 17 63).cut iso3_1_406 <|
  (fitS setting half 3 17 63).cut iso3_1_407 <|
  (fitS setting half 3 17 63).cut iso3_1_408 <|
  (fitS setting half 3 17 63).cut iso3_1_409 <|
  (fitS setting half 3 17 63).cut iso3_1_410 <|
  (fitS setting half 3 17 63).stop iso3_1_411
theorem iso3_1_at_101_dead : IsolatedDead 3 63 13 [101] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_413 <|
  (fitS setting half 3 17 63).cut iso3_1_414 <|
  (fitS setting half 3 17 63).cut iso3_1_415 <|
  (fitS setting half 3 17 63).cut iso3_1_416 <|
  (fitS setting half 3 17 63).cut iso3_1_417 <|
  (fitS setting half 3 17 63).cut iso3_1_418 <|
  (fitS setting half 3 17 63).cut iso3_1_419 <|
  (fitS setting half 3 17 63).cut iso3_1_420 <|
  (fitS setting half 3 17 63).stop iso3_1_421
theorem iso3_1_at_102_dead : IsolatedDead 3 63 13 [102] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_422 <|
  (fitS setting half 3 17 63).cut iso3_1_423 <|
  (fitS setting half 3 17 63).cut iso3_1_424 <|
  (fitS setting half 3 17 63).cut iso3_1_425 <|
  (fitS setting half 3 17 63).cut iso3_1_426 <|
  (fitS setting half 3 17 63).cut iso3_1_427 <|
  (fitS setting half 3 17 63).stop iso3_1_428
theorem iso3_1_at_106_dead : IsolatedDead 3 63 13 [106] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_430 <|
  (fitS setting half 3 17 63).cut iso3_1_431 <|
  (fitS setting half 3 17 63).cut iso3_1_432 <|
  (fitS setting half 3 17 63).cut iso3_1_433 <|
  (fitS setting half 3 17 63).cut iso3_1_434 <|
  (fitS setting half 3 17 63).cut iso3_1_435 <|
  (fitS setting half 3 17 63).cut iso3_1_436 <|
  (fitS setting half 3 17 63).cut iso3_1_437 <|
  (fitS setting half 3 17 63).cut iso3_1_438 <|
  (fitS setting half 3 17 63).stop iso3_1_439
theorem iso3_1_at_107_dead : IsolatedDead 3 63 13 [107] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_440 <|
  (fitS setting half 3 17 63).cut iso3_1_441 <|
  (fitS setting half 3 17 63).cut iso3_1_442 <|
  (fitS setting half 3 17 63).cut iso3_1_443 <|
  (fitS setting half 3 17 63).cut iso3_1_444 <|
  (fitS setting half 3 17 63).cut iso3_1_445 <|
  (fitS setting half 3 17 63).stop iso3_1_446
theorem iso3_1_at_113_dead : IsolatedDead 3 63 13 [113] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_448 <|
  (fitS setting half 3 17 63).cut iso3_1_449 <|
  (fitS setting half 3 17 63).cut iso3_1_450 <|
  (fitS setting half 3 17 63).cut iso3_1_451 <|
  (fitS setting half 3 17 63).cut iso3_1_452 <|
  (fitS setting half 3 17 63).cut iso3_1_453 <|
  (fitS setting half 3 17 63).stop iso3_1_454
theorem iso3_1_at_114_dead : IsolatedDead 3 63 13 [114] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_455 <|
  (fitS setting half 3 17 63).cut iso3_1_456 <|
  (fitS setting half 3 17 63).cut iso3_1_457 <|
  (fitS setting half 3 17 63).cut iso3_1_458 <|
  (fitS setting half 3 17 63).cut iso3_1_459 <|
  (fitS setting half 3 17 63).cut iso3_1_460 <|
  (fitS setting half 3 17 63).cut iso3_1_461 <|
  (fitS setting half 3 17 63).cut iso3_1_462 <|
  (fitS setting half 3 17 63).stop iso3_1_463
theorem iso3_1_at_124_dead : IsolatedDead 3 63 13 [124] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_465 <|
  (fitS setting half 3 17 63).cut iso3_1_466 <|
  (fitS setting half 3 17 63).cut iso3_1_467 <|
  (fitS setting half 3 17 63).cut iso3_1_468 <|
  (fitS setting half 3 17 63).cut iso3_1_469 <|
  (fitS setting half 3 17 63).stop iso3_1_470
theorem iso3_1_at_133_dead : IsolatedDead 3 63 13 [133] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_472 <|
  (fitS setting half 3 17 63).cut iso3_1_473 <|
  (fitS setting half 3 17 63).cut iso3_1_474 <|
  (fitS setting half 3 17 63).cut iso3_1_475 <|
  (fitS setting half 3 17 63).cut iso3_1_476 <|
  (fitS setting half 3 17 63).cut iso3_1_477 <|
  (fitS setting half 3 17 63).cut iso3_1_478 <|
  (fitS setting half 3 17 63).cut iso3_1_479 <|
  (fitS setting half 3 17 63).cut iso3_1_480 <|
  (fitS setting half 3 17 63).cut iso3_1_481 <|
  (fitS setting half 3 17 63).cut iso3_1_482 <|
  (fitS setting half 3 17 63).cut iso3_1_483 <|
  (fitS setting half 3 17 63).stop iso3_1_484
theorem iso3_1_at_134_dead : IsolatedDead 3 63 13 [134] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_485 <|
  (fitS setting half 3 17 63).cut iso3_1_486 <|
  (fitS setting half 3 17 63).cut iso3_1_487 <|
  (fitS setting half 3 17 63).cut iso3_1_488 <|
  (fitS setting half 3 17 63).cut iso3_1_489 <|
  (fitS setting half 3 17 63).cut iso3_1_490 <|
  (fitS setting half 3 17 63).cut iso3_1_491 <|
  (fitS setting half 3 17 63).cut iso3_1_492 <|
  (fitS setting half 3 17 63).cut iso3_1_493 <|
  (fitS setting half 3 17 63).stop iso3_1_494
theorem iso3_1_at_136_dead : IsolatedDead 3 63 13 [136] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_496 <|
  (fitS setting half 3 17 63).cut iso3_1_497 <|
  (fitS setting half 3 17 63).cut iso3_1_498 <|
  (fitS setting half 3 17 63).cut iso3_1_499 <|
  (fitS setting half 3 17 63).cut iso3_1_500 <|
  (fitS setting half 3 17 63).cut iso3_1_501 <|
  (fitS setting half 3 17 63).cut iso3_1_502 <|
  (fitS setting half 3 17 63).stop iso3_1_503
theorem iso3_1_at_138_dead : IsolatedDead 3 63 13 [138] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_505 <|
  (fitS setting half 3 17 63).cut iso3_1_506 <|
  (fitS setting half 3 17 63).cut iso3_1_507 <|
  (fitS setting half 3 17 63).cut iso3_1_508 <|
  (fitS setting half 3 17 63).cut iso3_1_509 <|
  (fitS setting half 3 17 63).cut iso3_1_510 <|
  (fitS setting half 3 17 63).cut iso3_1_511 <|
  (fitS setting half 3 17 63).cut iso3_1_512 <|
  (fitS setting half 3 17 63).stop iso3_1_513
theorem iso3_1_at_144_dead : IsolatedDead 3 63 13 [144] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_515 <|
  (fitS setting half 3 17 63).cut iso3_1_516 <|
  (fitS setting half 3 17 63).cut iso3_1_517 <|
  (fitS setting half 3 17 63).cut iso3_1_518 <|
  (fitS setting half 3 17 63).cut iso3_1_519 <|
  (fitS setting half 3 17 63).cut iso3_1_520 <|
  (fitS setting half 3 17 63).cut iso3_1_521 <|
  (fitS setting half 3 17 63).stop iso3_1_522
theorem iso3_1_at_147_dead : IsolatedDead 3 63 13 [147] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_524 <|
  (fitS setting half 3 17 63).cut iso3_1_525 <|
  (fitS setting half 3 17 63).cut iso3_1_526 <|
  (fitS setting half 3 17 63).cut iso3_1_527 <|
  (fitS setting half 3 17 63).cut iso3_1_528 <|
  (fitS setting half 3 17 63).cut iso3_1_529 <|
  (fitS setting half 3 17 63).cut iso3_1_530 <|
  (fitS setting half 3 17 63).cut iso3_1_531 <|
  (fitS setting half 3 17 63).cut iso3_1_532 <|
  (fitS setting half 3 17 63).stop iso3_1_533
theorem iso3_1_at_151_dead : IsolatedDead 3 63 13 [151] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_535 <|
  (fitS setting half 3 17 63).cut iso3_1_536 <|
  (fitS setting half 3 17 63).cut iso3_1_537 <|
  (fitS setting half 3 17 63).cut iso3_1_538 <|
  (fitS setting half 3 17 63).cut iso3_1_539 <|
  (fitS setting half 3 17 63).cut iso3_1_540 <|
  (fitS setting half 3 17 63).stop iso3_1_541
theorem iso3_1_at_152_dead : IsolatedDead 3 63 13 [152] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_542 <|
  (fitS setting half 3 17 63).cut iso3_1_543 <|
  (fitS setting half 3 17 63).cut iso3_1_544 <|
  (fitS setting half 3 17 63).cut iso3_1_545 <|
  (fitS setting half 3 17 63).cut iso3_1_546 <|
  (fitS setting half 3 17 63).cut iso3_1_547 <|
  (fitS setting half 3 17 63).stop iso3_1_548
theorem iso3_1_at_155_dead : IsolatedDead 3 63 13 [155] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_550 <|
  (fitS setting half 3 17 63).cut iso3_1_551 <|
  (fitS setting half 3 17 63).cut iso3_1_552 <|
  (fitS setting half 3 17 63).cut iso3_1_553 <|
  (fitS setting half 3 17 63).cut iso3_1_554 <|
  (fitS setting half 3 17 63).cut iso3_1_555 <|
  (fitS setting half 3 17 63).cut iso3_1_556 <|
  (fitS setting half 3 17 63).stop iso3_1_557
theorem iso3_1_at_159_dead : IsolatedDead 3 63 13 [159] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_559 <|
  (fitS setting half 3 17 63).cut iso3_1_560 <|
  (fitS setting half 3 17 63).cut iso3_1_561 <|
  (fitS setting half 3 17 63).cut iso3_1_562 <|
  (fitS setting half 3 17 63).stop iso3_1_563
theorem iso3_1_at_162_dead : IsolatedDead 3 63 13 [162] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_565 <|
  (fitS setting half 3 17 63).cut iso3_1_566 <|
  (fitS setting half 3 17 63).cut iso3_1_567 <|
  (fitS setting half 3 17 63).cut iso3_1_568 <|
  (fitS setting half 3 17 63).stop iso3_1_569
theorem iso3_1_at_163_dead : IsolatedDead 3 63 13 [163] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_570 <|
  (fitS setting half 3 17 63).cut iso3_1_571 <|
  (fitS setting half 3 17 63).cut iso3_1_572 <|
  (fitS setting half 3 17 63).cut iso3_1_573 <|
  (fitS setting half 3 17 63).stop iso3_1_574
theorem iso3_1_at_165_dead : IsolatedDead 3 63 13 [165] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_576 <|
  (fitS setting half 3 17 63).cut iso3_1_577 <|
  (fitS setting half 3 17 63).cut iso3_1_578 <|
  (fitS setting half 3 17 63).cut iso3_1_579 <|
  (fitS setting half 3 17 63).cut iso3_1_580 <|
  (fitS setting half 3 17 63).cut iso3_1_581 <|
  (fitS setting half 3 17 63).cut iso3_1_582 <|
  (fitS setting half 3 17 63).cut iso3_1_583 <|
  (fitS setting half 3 17 63).cut iso3_1_584 <|
  (fitS setting half 3 17 63).cut iso3_1_585 <|
  (fitS setting half 3 17 63).stop iso3_1_586
theorem iso3_1_at_167_dead : IsolatedDead 3 63 13 [167] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_588 <|
  (fitS setting half 3 17 63).cut iso3_1_589 <|
  (fitS setting half 3 17 63).cut iso3_1_590 <|
  (fitS setting half 3 17 63).cut iso3_1_591 <|
  (fitS setting half 3 17 63).cut iso3_1_592 <|
  (fitS setting half 3 17 63).stop iso3_1_593
theorem iso3_1_at_171_dead : IsolatedDead 3 63 13 [171] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_595 <|
  (fitS setting half 3 17 63).cut iso3_1_596 <|
  (fitS setting half 3 17 63).cut iso3_1_597 <|
  (fitS setting half 3 17 63).cut iso3_1_598 <|
  (fitS setting half 3 17 63).cut iso3_1_599 <|
  (fitS setting half 3 17 63).cut iso3_1_600 <|
  (fitS setting half 3 17 63).cut iso3_1_601 <|
  (fitS setting half 3 17 63).cut iso3_1_602 <|
  (fitS setting half 3 17 63).cut iso3_1_603 <|
  (fitS setting half 3 17 63).stop iso3_1_604
theorem iso3_1_at_174_dead : IsolatedDead 3 63 13 [174] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_606 <|
  (fitS setting half 3 17 63).cut iso3_1_607 <|
  (fitS setting half 3 17 63).cut iso3_1_608 <|
  (fitS setting half 3 17 63).cut iso3_1_609 <|
  (fitS setting half 3 17 63).cut iso3_1_610 <|
  (fitS setting half 3 17 63).cut iso3_1_611 <|
  (fitS setting half 3 17 63).cut iso3_1_612 <|
  (fitS setting half 3 17 63).stop iso3_1_613
theorem iso3_1_at_180_dead : IsolatedDead 3 63 13 [180] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_615 <|
  (fitS setting half 3 17 63).cut iso3_1_616 <|
  (fitS setting half 3 17 63).cut iso3_1_617 <|
  (fitS setting half 3 17 63).cut iso3_1_618 <|
  (fitS setting half 3 17 63).cut iso3_1_619 <|
  (fitS setting half 3 17 63).cut iso3_1_620 <|
  (fitS setting half 3 17 63).stop iso3_1_621
theorem iso3_1_at_188_dead : IsolatedDead 3 63 13 [188] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_623 <|
  (fitS setting half 3 17 63).cut iso3_1_624 <|
  (fitS setting half 3 17 63).cut iso3_1_625 <|
  (fitS setting half 3 17 63).cut iso3_1_626 <|
  (fitS setting half 3 17 63).cut iso3_1_627 <|
  (fitS setting half 3 17 63).cut iso3_1_628 <|
  (fitS setting half 3 17 63).stop iso3_1_629
theorem iso3_1_at_196_dead : IsolatedDead 3 63 13 [196] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_631 <|
  (fitS setting half 3 17 63).cut iso3_1_632 <|
  (fitS setting half 3 17 63).cut iso3_1_633 <|
  (fitS setting half 3 17 63).cut iso3_1_634 <|
  (fitS setting half 3 17 63).stop iso3_1_635
theorem iso3_1_at_214_dead : IsolatedDead 3 63 13 [214] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_637 <|
  (fitS setting half 3 17 63).cut iso3_1_638 <|
  (fitS setting half 3 17 63).cut iso3_1_639 <|
  (fitS setting half 3 17 63).cut iso3_1_640 <|
  (fitS setting half 3 17 63).cut iso3_1_641 <|
  (fitS setting half 3 17 63).cut iso3_1_642 <|
  (fitS setting half 3 17 63).stop iso3_1_643
theorem iso3_1_at_215_dead : IsolatedDead 3 63 13 [215] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_644 <|
  (fitS setting half 3 17 63).cut iso3_1_645 <|
  (fitS setting half 3 17 63).cut iso3_1_646 <|
  (fitS setting half 3 17 63).cut iso3_1_647 <|
  (fitS setting half 3 17 63).stop iso3_1_648
theorem iso3_1_at_219_dead : IsolatedDead 3 63 13 [219] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_650 <|
  (fitS setting half 3 17 63).cut iso3_1_651 <|
  (fitS setting half 3 17 63).cut iso3_1_652 <|
  (fitS setting half 3 17 63).cut iso3_1_653 <|
  (fitS setting half 3 17 63).cut iso3_1_654 <|
  (fitS setting half 3 17 63).stop iso3_1_655
theorem iso3_1_at_226_dead : IsolatedDead 3 63 13 [226] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_657 <|
  (fitS setting half 3 17 63).cut iso3_1_658 <|
  (fitS setting half 3 17 63).cut iso3_1_659 <|
  (fitS setting half 3 17 63).cut iso3_1_660 <|
  (fitS setting half 3 17 63).cut iso3_1_661 <|
  (fitS setting half 3 17 63).stop iso3_1_662
theorem iso3_1_at_228_dead : IsolatedDead 3 63 13 [228] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_664 <|
  (fitS setting half 3 17 63).cut iso3_1_665 <|
  (fitS setting half 3 17 63).cut iso3_1_666 <|
  (fitS setting half 3 17 63).cut iso3_1_667 <|
  (fitS setting half 3 17 63).cut iso3_1_668 <|
  (fitS setting half 3 17 63).stop iso3_1_669
theorem iso3_1_at_230_dead : IsolatedDead 3 63 13 [230] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_671 <|
  (fitS setting half 3 17 63).cut iso3_1_672 <|
  (fitS setting half 3 17 63).cut iso3_1_673 <|
  (fitS setting half 3 17 63).cut iso3_1_674 <|
  (fitS setting half 3 17 63).cut iso3_1_675 <|
  (fitS setting half 3 17 63).cut iso3_1_676 <|
  (fitS setting half 3 17 63).stop iso3_1_677
theorem iso3_1_at_232_dead : IsolatedDead 3 63 13 [232] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_679 <|
  (fitS setting half 3 17 63).cut iso3_1_680 <|
  (fitS setting half 3 17 63).cut iso3_1_681 <|
  (fitS setting half 3 17 63).cut iso3_1_682 <|
  (fitS setting half 3 17 63).stop iso3_1_683
theorem iso3_1_at_234_dead : IsolatedDead 3 63 13 [234] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_685 <|
  (fitS setting half 3 17 63).cut iso3_1_686 <|
  (fitS setting half 3 17 63).cut iso3_1_687 <|
  (fitS setting half 3 17 63).cut iso3_1_688 <|
  (fitS setting half 3 17 63).stop iso3_1_689
theorem iso3_1_at_236_dead : IsolatedDead 3 63 13 [236] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_691 <|
  (fitS setting half 3 17 63).cut iso3_1_692 <|
  (fitS setting half 3 17 63).cut iso3_1_693 <|
  (fitS setting half 3 17 63).cut iso3_1_694 <|
  (fitS setting half 3 17 63).cut iso3_1_695 <|
  (fitS setting half 3 17 63).cut iso3_1_696 <|
  (fitS setting half 3 17 63).cut iso3_1_697 <|
  (fitS setting half 3 17 63).cut iso3_1_698 <|
  (fitS setting half 3 17 63).cut iso3_1_699 <|
  (fitS setting half 3 17 63).stop iso3_1_700
theorem iso3_1_at_237_dead : IsolatedDead 3 63 13 [237] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_701 <|
  (fitS setting half 3 17 63).cut iso3_1_702 <|
  (fitS setting half 3 17 63).cut iso3_1_703 <|
  (fitS setting half 3 17 63).cut iso3_1_704 <|
  (fitS setting half 3 17 63).cut iso3_1_705 <|
  (fitS setting half 3 17 63).cut iso3_1_706 <|
  (fitS setting half 3 17 63).stop iso3_1_707
theorem iso3_1_at_249_dead : IsolatedDead 3 63 13 [249] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_709 <|
  (fitS setting half 3 17 63).cut iso3_1_710 <|
  (fitS setting half 3 17 63).cut iso3_1_711 <|
  (fitS setting half 3 17 63).cut iso3_1_712 <|
  (fitS setting half 3 17 63).cut iso3_1_713 <|
  (fitS setting half 3 17 63).cut iso3_1_714 <|
  (fitS setting half 3 17 63).stop iso3_1_715
theorem iso3_1_at_254_dead : IsolatedDead 3 63 13 [254] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_717 <|
  (fitS setting half 3 17 63).cut iso3_1_718 <|
  (fitS setting half 3 17 63).cut iso3_1_719 <|
  (fitS setting half 3 17 63).cut iso3_1_720 <|
  (fitS setting half 3 17 63).cut iso3_1_721 <|
  (fitS setting half 3 17 63).stop iso3_1_722
theorem iso3_1_at_279_dead : IsolatedDead 3 63 13 [279] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_724 <|
  (fitS setting half 3 17 63).cut iso3_1_725 <|
  (fitS setting half 3 17 63).cut iso3_1_726 <|
  (fitS setting half 3 17 63).cut iso3_1_727 <|
  (fitS setting half 3 17 63).cut iso3_1_728 <|
  (fitS setting half 3 17 63).cut iso3_1_729 <|
  (fitS setting half 3 17 63).stop iso3_1_730
theorem iso3_1_at_282_dead : IsolatedDead 3 63 13 [282] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_732 <|
  (fitS setting half 3 17 63).cut iso3_1_733 <|
  (fitS setting half 3 17 63).cut iso3_1_734 <|
  (fitS setting half 3 17 63).cut iso3_1_735 <|
  (fitS setting half 3 17 63).stop iso3_1_736
theorem iso3_1_at_289_dead : IsolatedDead 3 63 13 [289] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_738 <|
  (fitS setting half 3 17 63).cut iso3_1_739 <|
  (fitS setting half 3 17 63).cut iso3_1_740 <|
  (fitS setting half 3 17 63).cut iso3_1_741 <|
  (fitS setting half 3 17 63).cut iso3_1_742 <|
  (fitS setting half 3 17 63).stop iso3_1_743
theorem iso3_1_at_290_dead : IsolatedDead 3 63 13 [290] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_744 <|
  (fitS setting half 3 17 63).cut iso3_1_745 <|
  (fitS setting half 3 17 63).cut iso3_1_746 <|
  (fitS setting half 3 17 63).cut iso3_1_747 <|
  (fitS setting half 3 17 63).stop iso3_1_748
theorem iso3_1_at_291_dead : IsolatedDead 3 63 13 [291] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_749 <|
  (fitS setting half 3 17 63).cut iso3_1_750 <|
  (fitS setting half 3 17 63).cut iso3_1_751 <|
  (fitS setting half 3 17 63).cut iso3_1_752 <|
  (fitS setting half 3 17 63).cut iso3_1_753 <|
  (fitS setting half 3 17 63).cut iso3_1_754 <|
  (fitS setting half 3 17 63).stop iso3_1_755
theorem iso3_1_at_293_dead : IsolatedDead 3 63 13 [293] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_757 <|
  (fitS setting half 3 17 63).cut iso3_1_758 <|
  (fitS setting half 3 17 63).cut iso3_1_759 <|
  (fitS setting half 3 17 63).cut iso3_1_760 <|
  (fitS setting half 3 17 63).cut iso3_1_761 <|
  (fitS setting half 3 17 63).stop iso3_1_762
theorem iso3_1_at_296_dead : IsolatedDead 3 63 13 [296] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_764 <|
  (fitS setting half 3 17 63).cut iso3_1_765 <|
  (fitS setting half 3 17 63).cut iso3_1_766 <|
  (fitS setting half 3 17 63).cut iso3_1_767 <|
  (fitS setting half 3 17 63).stop iso3_1_768
theorem iso3_1_at_297_dead : IsolatedDead 3 63 13 [297] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_769 <|
  (fitS setting half 3 17 63).cut iso3_1_770 <|
  (fitS setting half 3 17 63).cut iso3_1_771 <|
  (fitS setting half 3 17 63).cut iso3_1_772 <|
  (fitS setting half 3 17 63).cut iso3_1_773 <|
  (fitS setting half 3 17 63).stop iso3_1_774
theorem iso3_1_at_299_dead : IsolatedDead 3 63 13 [299] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_776 <|
  (fitS setting half 3 17 63).cut iso3_1_777 <|
  (fitS setting half 3 17 63).cut iso3_1_778 <|
  (fitS setting half 3 17 63).cut iso3_1_779 <|
  (fitS setting half 3 17 63).stop iso3_1_780
theorem iso3_1_at_301_dead : IsolatedDead 3 63 13 [301] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_782 <|
  (fitS setting half 3 17 63).cut iso3_1_783 <|
  (fitS setting half 3 17 63).cut iso3_1_784 <|
  (fitS setting half 3 17 63).cut iso3_1_785 <|
  (fitS setting half 3 17 63).cut iso3_1_786 <|
  (fitS setting half 3 17 63).stop iso3_1_787
theorem iso3_1_at_312_dead : IsolatedDead 3 63 13 [312] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_789 <|
  (fitS setting half 3 17 63).cut iso3_1_790 <|
  (fitS setting half 3 17 63).stop iso3_1_791
theorem iso3_1_at_313_dead : IsolatedDead 3 63 13 [313] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_792 <|
  (fitS setting half 3 17 63).cut iso3_1_793 <|
  (fitS setting half 3 17 63).cut iso3_1_794 <|
  (fitS setting half 3 17 63).cut iso3_1_795 <|
  (fitS setting half 3 17 63).stop iso3_1_796
theorem iso3_1_at_321_dead : IsolatedDead 3 63 13 [321] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_798 <|
  (fitS setting half 3 17 63).cut iso3_1_799 <|
  (fitS setting half 3 17 63).cut iso3_1_800 <|
  (fitS setting half 3 17 63).cut iso3_1_801 <|
  (fitS setting half 3 17 63).cut iso3_1_802 <|
  (fitS setting half 3 17 63).cut iso3_1_803 <|
  (fitS setting half 3 17 63).stop iso3_1_804
theorem iso3_1_at_325_dead : IsolatedDead 3 63 13 [325] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_806 <|
  (fitS setting half 3 17 63).cut iso3_1_807 <|
  (fitS setting half 3 17 63).cut iso3_1_808 <|
  (fitS setting half 3 17 63).cut iso3_1_809 <|
  (fitS setting half 3 17 63).cut iso3_1_810 <|
  (fitS setting half 3 17 63).cut iso3_1_811 <|
  (fitS setting half 3 17 63).stop iso3_1_812
theorem iso3_1_at_333_dead : IsolatedDead 3 63 13 [333] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_814 <|
  (fitS setting half 3 17 63).cut iso3_1_815 <|
  (fitS setting half 3 17 63).cut iso3_1_816 <|
  (fitS setting half 3 17 63).cut iso3_1_817 <|
  (fitS setting half 3 17 63).stop iso3_1_818
theorem iso3_1_at_335_dead : IsolatedDead 3 63 13 [335] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_820 <|
  (fitS setting half 3 17 63).cut iso3_1_821 <|
  (fitS setting half 3 17 63).cut iso3_1_822 <|
  (fitS setting half 3 17 63).stop iso3_1_823
theorem iso3_1_at_338_dead : IsolatedDead 3 63 13 [338] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_825 <|
  (fitS setting half 3 17 63).cut iso3_1_826 <|
  (fitS setting half 3 17 63).cut iso3_1_827 <|
  (fitS setting half 3 17 63).cut iso3_1_828 <|
  (fitS setting half 3 17 63).cut iso3_1_829 <|
  (fitS setting half 3 17 63).cut iso3_1_830 <|
  (fitS setting half 3 17 63).cut iso3_1_831 <|
  (fitS setting half 3 17 63).stop iso3_1_832
theorem iso3_1_at_345_dead : IsolatedDead 3 63 13 [345] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_834 <|
  (fitS setting half 3 17 63).cut iso3_1_835 <|
  (fitS setting half 3 17 63).cut iso3_1_836 <|
  (fitS setting half 3 17 63).cut iso3_1_837 <|
  (fitS setting half 3 17 63).stop iso3_1_838
theorem iso3_1_at_347_dead : IsolatedDead 3 63 13 [347] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_840 <|
  (fitS setting half 3 17 63).cut iso3_1_841 <|
  (fitS setting half 3 17 63).cut iso3_1_842 <|
  (fitS setting half 3 17 63).cut iso3_1_843 <|
  (fitS setting half 3 17 63).cut iso3_1_844 <|
  (fitS setting half 3 17 63).cut iso3_1_845 <|
  (fitS setting half 3 17 63).cut iso3_1_846 <|
  (fitS setting half 3 17 63).stop iso3_1_847
theorem iso3_1_at_359_dead : IsolatedDead 3 63 13 [359] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_849 <|
  (fitS setting half 3 17 63).cut iso3_1_850 <|
  (fitS setting half 3 17 63).stop iso3_1_851
theorem iso3_1_at_368_dead : IsolatedDead 3 63 13 [368] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_853 <|
  (fitS setting half 3 17 63).cut iso3_1_854 <|
  (fitS setting half 3 17 63).cut iso3_1_855 <|
  (fitS setting half 3 17 63).cut iso3_1_856 <|
  (fitS setting half 3 17 63).cut iso3_1_857 <|
  (fitS setting half 3 17 63).cut iso3_1_858 <|
  (fitS setting half 3 17 63).stop iso3_1_859
theorem iso3_1_at_375_dead : IsolatedDead 3 63 13 [375] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_861 <|
  (fitS setting half 3 17 63).cut iso3_1_862 <|
  (fitS setting half 3 17 63).cut iso3_1_863 <|
  (fitS setting half 3 17 63).cut iso3_1_864 <|
  (fitS setting half 3 17 63).stop iso3_1_865
theorem iso3_1_at_384_dead : IsolatedDead 3 63 13 [384] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_867 <|
  (fitS setting half 3 17 63).cut iso3_1_868 <|
  (fitS setting half 3 17 63).cut iso3_1_869 <|
  (fitS setting half 3 17 63).cut iso3_1_870 <|
  (fitS setting half 3 17 63).stop iso3_1_871
theorem iso3_1_at_391_dead : IsolatedDead 3 63 13 [391] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_873 <|
  (fitS setting half 3 17 63).cut iso3_1_874 <|
  (fitS setting half 3 17 63).cut iso3_1_875 <|
  (fitS setting half 3 17 63).cut iso3_1_876 <|
  (fitS setting half 3 17 63).stop iso3_1_877
theorem iso3_1_at_396_dead : IsolatedDead 3 63 13 [396] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_879 <|
  (fitS setting half 3 17 63).cut iso3_1_880 <|
  (fitS setting half 3 17 63).stop iso3_1_881
theorem iso3_1_at_398_dead : IsolatedDead 3 63 13 [398] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_883 <|
  (fitS setting half 3 17 63).cut iso3_1_884 <|
  (fitS setting half 3 17 63).cut iso3_1_885 <|
  (fitS setting half 3 17 63).stop iso3_1_886
theorem iso3_1_at_408_dead : IsolatedDead 3 63 13 [408] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_888 <|
  (fitS setting half 3 17 63).cut iso3_1_889 <|
  (fitS setting half 3 17 63).stop iso3_1_890
theorem iso3_1_at_418_dead : IsolatedDead 3 63 13 [418] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_892 <|
  (fitS setting half 3 17 63).cut iso3_1_893 <|
  (fitS setting half 3 17 63).cut iso3_1_894 <|
  (fitS setting half 3 17 63).stop iso3_1_895
theorem iso3_1_at_422_dead : IsolatedDead 3 63 13 [422] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_897 <|
  (fitS setting half 3 17 63).cut iso3_1_898 <|
  (fitS setting half 3 17 63).cut iso3_1_899 <|
  (fitS setting half 3 17 63).stop iso3_1_900
theorem iso3_1_at_430_dead : IsolatedDead 3 63 13 [430] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_902 <|
  (fitS setting half 3 17 63).cut iso3_1_903 <|
  (fitS setting half 3 17 63).cut iso3_1_904 <|
  (fitS setting half 3 17 63).stop iso3_1_905
theorem iso3_1_at_431_dead : IsolatedDead 3 63 13 [431] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_906 <|
  (fitS setting half 3 17 63).cut iso3_1_907 <|
  (fitS setting half 3 17 63).cut iso3_1_908 <|
  (fitS setting half 3 17 63).stop iso3_1_909
theorem iso3_1_at_442_dead : IsolatedDead 3 63 13 [442] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_911 <|
  (fitS setting half 3 17 63).cut iso3_1_912 <|
  (fitS setting half 3 17 63).cut iso3_1_913 <|
  (fitS setting half 3 17 63).stop iso3_1_914
theorem iso3_1_at_450_dead : IsolatedDead 3 63 13 [450] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_918 <|
  (fitS setting half 3 17 63).cut iso3_1_919 <|
  (fitS setting half 3 17 63).stop iso3_1_920
theorem iso3_1_at_452_dead : IsolatedDead 3 63 13 [452] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_922 <|
  (fitS setting half 3 17 63).cut iso3_1_923 <|
  (fitS setting half 3 17 63).cut iso3_1_924 <|
  (fitS setting half 3 17 63).stop iso3_1_925
theorem iso3_1_at_453_dead : IsolatedDead 3 63 13 [453] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_926 <|
  (fitS setting half 3 17 63).cut iso3_1_927 <|
  (fitS setting half 3 17 63).cut iso3_1_928 <|
  (fitS setting half 3 17 63).stop iso3_1_929
theorem iso3_1_at_461_dead : IsolatedDead 3 63 13 [461] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_931 <|
  (fitS setting half 3 17 63).cut iso3_1_932 <|
  (fitS setting half 3 17 63).cut iso3_1_933 <|
  (fitS setting half 3 17 63).stop iso3_1_934
theorem iso3_1_at_468_dead : IsolatedDead 3 63 13 [468] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_936 <|
  (fitS setting half 3 17 63).cut iso3_1_937 <|
  (fitS setting half 3 17 63).stop iso3_1_938
theorem iso3_1_at_489_dead : IsolatedDead 3 63 13 [489] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_940 <|
  (fitS setting half 3 17 63).cut iso3_1_941 <|
  (fitS setting half 3 17 63).cut iso3_1_942 <|
  (fitS setting half 3 17 63).stop iso3_1_943
theorem iso3_1_at_506_dead : IsolatedDead 3 63 13 [506] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_945 <|
  (fitS setting half 3 17 63).cut iso3_1_946 <|
  (fitS setting half 3 17 63).stop iso3_1_947
theorem iso3_1_at_509_dead : IsolatedDead 3 63 13 [509] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_949 <|
  (fitS setting half 3 17 63).cut iso3_1_950 <|
  (fitS setting half 3 17 63).stop iso3_1_951
theorem iso3_1_at_513_dead : IsolatedDead 3 63 13 [513] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_953 <|
  (fitS setting half 3 17 63).cut iso3_1_954 <|
  (fitS setting half 3 17 63).stop iso3_1_955
theorem iso3_1_at_517_dead : IsolatedDead 3 63 13 [517] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_957 <|
  (fitS setting half 3 17 63).cut iso3_1_958 <|
  (fitS setting half 3 17 63).stop iso3_1_959
theorem iso3_1_at_528_dead : IsolatedDead 3 63 13 [528] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_961 <|
  (fitS setting half 3 17 63).cut iso3_1_962 <|
  (fitS setting half 3 17 63).stop iso3_1_963
theorem iso3_1_at_555_dead : IsolatedDead 3 63 13 [555] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_966 <|
  (fitS setting half 3 17 63).cut iso3_1_967 <|
  (fitS setting half 3 17 63).stop iso3_1_968
theorem iso3_1_at_569_dead : IsolatedDead 3 63 13 [569] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_970 <|
  (fitS setting half 3 17 63).cut iso3_1_971 <|
  (fitS setting half 3 17 63).stop iso3_1_972
theorem iso3_1_at_576_dead : IsolatedDead 3 63 13 [576] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_974 <|
  (fitS setting half 3 17 63).cut iso3_1_975 <|
  (fitS setting half 3 17 63).cut iso3_1_976 <|
  (fitS setting half 3 17 63).stop iso3_1_977
theorem iso3_1_at_584_dead : IsolatedDead 3 63 13 [584] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_981 <|
  (fitS setting half 3 17 63).cut iso3_1_982 <|
  (fitS setting half 3 17 63).stop iso3_1_983
theorem iso3_1 : IsolatedDead 3 63 14 [] 0 :=
  (fitS setting half 3 17 63).cut iso3_1_1 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_2_dead <|
  (fitS setting half 3 17 63).cut iso3_1_10 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_10_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_11_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_12_dead <|
  (fitS setting half 3 17 63).cut iso3_1_50 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_19_dead <|
  (fitS setting half 3 17 63).cut iso3_1_67 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_23_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_24_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_25_dead <|
  (fitS setting half 3 17 63).cut iso3_1_109 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_29_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_30_dead <|
  (fitS setting half 3 17 63).cut iso3_1_142 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_33_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_34_dead <|
  (fitS setting half 3 17 63).cut iso3_1_168 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_38_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_39_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_40_dead <|
  (fitS setting half 3 17 63).cut iso3_1_201 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_44_dead <|
  (fitS setting half 3 17 63).cut iso3_1_212 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_51_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_52_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_53_dead <|
  (fitS setting half 3 17 63).cut iso3_1_250 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_61_dead <|
  (fitS setting half 3 17 63).cut iso3_1_260 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_64_dead <|
  (fitS setting half 3 17 63).cut iso3_1_275 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_68_dead <|
  (fitS setting half 3 17 63).cut iso3_1_286 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_70_dead <|
  (fitS setting half 3 17 63).cut iso3_1_297 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_73_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_74_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_75_dead <|
  (fitS setting half 3 17 63).cut iso3_1_327 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_78_dead <|
  (fitS setting half 3 17 63).cut iso3_1_339 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_81_dead <|
  (fitS setting half 3 17 63).cut iso3_1_353 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_86_dead <|
  (fitS setting half 3 17 63).cut iso3_1_361 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_88_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_89_dead <|
  (fitS setting half 3 17 63).cut iso3_1_381 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_92_dead <|
  (fitS setting half 3 17 63).cut iso3_1_395 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_96_dead <|
  (fitS setting half 3 17 63).cut iso3_1_412 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_101_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_102_dead <|
  (fitS setting half 3 17 63).cut iso3_1_429 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_106_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_107_dead <|
  (fitS setting half 3 17 63).cut iso3_1_447 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_113_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_114_dead <|
  (fitS setting half 3 17 63).cut iso3_1_464 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_124_dead <|
  (fitS setting half 3 17 63).cut iso3_1_471 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_133_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_134_dead <|
  (fitS setting half 3 17 63).cut iso3_1_495 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_136_dead <|
  (fitS setting half 3 17 63).cut iso3_1_504 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_138_dead <|
  (fitS setting half 3 17 63).cut iso3_1_514 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_144_dead <|
  (fitS setting half 3 17 63).cut iso3_1_523 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_147_dead <|
  (fitS setting half 3 17 63).cut iso3_1_534 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_151_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_152_dead <|
  (fitS setting half 3 17 63).cut iso3_1_549 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_155_dead <|
  (fitS setting half 3 17 63).cut iso3_1_558 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_159_dead <|
  (fitS setting half 3 17 63).cut iso3_1_564 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_162_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_163_dead <|
  (fitS setting half 3 17 63).cut iso3_1_575 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_165_dead <|
  (fitS setting half 3 17 63).cut iso3_1_587 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_167_dead <|
  (fitS setting half 3 17 63).cut iso3_1_594 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_171_dead <|
  (fitS setting half 3 17 63).cut iso3_1_605 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_174_dead <|
  (fitS setting half 3 17 63).cut iso3_1_614 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_180_dead <|
  (fitS setting half 3 17 63).cut iso3_1_622 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_188_dead <|
  (fitS setting half 3 17 63).cut iso3_1_630 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_196_dead <|
  (fitS setting half 3 17 63).cut iso3_1_636 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_214_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_215_dead <|
  (fitS setting half 3 17 63).cut iso3_1_649 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_219_dead <|
  (fitS setting half 3 17 63).cut iso3_1_656 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_226_dead <|
  (fitS setting half 3 17 63).cut iso3_1_663 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_228_dead <|
  (fitS setting half 3 17 63).cut iso3_1_670 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_230_dead <|
  (fitS setting half 3 17 63).cut iso3_1_678 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_232_dead <|
  (fitS setting half 3 17 63).cut iso3_1_684 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_234_dead <|
  (fitS setting half 3 17 63).cut iso3_1_690 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_236_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_237_dead <|
  (fitS setting half 3 17 63).cut iso3_1_708 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_249_dead <|
  (fitS setting half 3 17 63).cut iso3_1_716 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_254_dead <|
  (fitS setting half 3 17 63).cut iso3_1_723 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_279_dead <|
  (fitS setting half 3 17 63).cut iso3_1_731 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_282_dead <|
  (fitS setting half 3 17 63).cut iso3_1_737 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_289_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_290_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_291_dead <|
  (fitS setting half 3 17 63).cut iso3_1_756 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_293_dead <|
  (fitS setting half 3 17 63).cut iso3_1_763 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_296_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_297_dead <|
  (fitS setting half 3 17 63).cut iso3_1_775 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_299_dead <|
  (fitS setting half 3 17 63).cut iso3_1_781 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_301_dead <|
  (fitS setting half 3 17 63).cut iso3_1_788 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_312_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_313_dead <|
  (fitS setting half 3 17 63).cut iso3_1_797 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_321_dead <|
  (fitS setting half 3 17 63).cut iso3_1_805 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_325_dead <|
  (fitS setting half 3 17 63).cut iso3_1_813 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_333_dead <|
  (fitS setting half 3 17 63).cut iso3_1_819 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_335_dead <|
  (fitS setting half 3 17 63).cut iso3_1_824 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_338_dead <|
  (fitS setting half 3 17 63).cut iso3_1_833 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_345_dead <|
  (fitS setting half 3 17 63).cut iso3_1_839 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_347_dead <|
  (fitS setting half 3 17 63).cut iso3_1_848 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_359_dead <|
  (fitS setting half 3 17 63).cut iso3_1_852 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_368_dead <|
  (fitS setting half 3 17 63).cut iso3_1_860 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_375_dead <|
  (fitS setting half 3 17 63).cut iso3_1_866 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_384_dead <|
  (fitS setting half 3 17 63).cut iso3_1_872 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_391_dead <|
  (fitS setting half 3 17 63).cut iso3_1_878 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_396_dead <|
  (fitS setting half 3 17 63).cut iso3_1_882 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_398_dead <|
  (fitS setting half 3 17 63).cut iso3_1_887 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_408_dead <|
  (fitS setting half 3 17 63).cut iso3_1_891 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_418_dead <|
  (fitS setting half 3 17 63).cut iso3_1_896 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_422_dead <|
  (fitS setting half 3 17 63).cut iso3_1_901 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_430_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_431_dead <|
  (fitS setting half 3 17 63).cut iso3_1_910 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_442_dead <|
  (fitS setting half 3 17 63).cut iso3_1_915 <|
  (fitS setting half 3 17 63).cut iso3_1_916 <|
  (fitS setting half 3 17 63).cut iso3_1_917 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_450_dead <|
  (fitS setting half 3 17 63).cut iso3_1_921 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_452_dead <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_453_dead <|
  (fitS setting half 3 17 63).cut iso3_1_930 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_461_dead <|
  (fitS setting half 3 17 63).cut iso3_1_935 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_468_dead <|
  (fitS setting half 3 17 63).cut iso3_1_939 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_489_dead <|
  (fitS setting half 3 17 63).cut iso3_1_944 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_506_dead <|
  (fitS setting half 3 17 63).cut iso3_1_948 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_509_dead <|
  (fitS setting half 3 17 63).cut iso3_1_952 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_513_dead <|
  (fitS setting half 3 17 63).cut iso3_1_956 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_517_dead <|
  (fitS setting half 3 17 63).cut iso3_1_960 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_528_dead <|
  (fitS setting half 3 17 63).cut iso3_1_964 <|
  (fitS setting half 3 17 63).cut iso3_1_965 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_555_dead <|
  (fitS setting half 3 17 63).cut iso3_1_969 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_569_dead <|
  (fitS setting half 3 17 63).cut iso3_1_973 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_576_dead <|
  (fitS setting half 3 17 63).cut iso3_1_978 <|
  (fitS setting half 3 17 63).cut iso3_1_979 <|
  (fitS setting half 3 17 63).cut iso3_1_980 <|
  (fitS setting half 3 17 63).point (path := []) iso3_1_at_584_dead <|
  (fitS setting half 3 17 63).cut iso3_1_984 <|
  (fitS setting half 3 17 63).cut iso3_1_985 <|
  (fitS setting half 3 17 63).cut iso3_1_986 <|
  (fitS setting half 3 17 63).cut iso3_1_987 <|
  (fitS setting half 3 17 63).cut iso3_1_988 <|
  (fitS setting half 3 17 63).cut iso3_1_989 <|
  (fitS setting half 3 17 63).cut iso3_1_990 <|
  (fitS setting half 3 17 63).cut iso3_1_991 <|
  (fitS setting half 3 17 63).cut iso3_1_992 <|
  (fitS setting half 3 17 63).cut iso3_1_993 <|
  (fitS setting half 3 17 63).cut iso3_1_994 <|
  (fitS setting half 3 17 63).cut iso3_1_995 <|
  (fitS setting half 3 17 63).cut iso3_1_996 <|
  (fitS setting half 3 17 63).cut iso3_1_997 <|
  (fitS setting half 3 17 63).cut iso3_1_998 <|
  (fitS setting half 3 17 63).cut iso3_1_999 <|
  (fitS setting half 3 17 63).stop iso3_1_1000

end Copies.Q1361
