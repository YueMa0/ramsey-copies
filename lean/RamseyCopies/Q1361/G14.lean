/- q = 1361: the pieces put together, part 14 of 15. -/
import RamseyCopies.Q1361.S091
import RamseyCopies.Q1361.S092
import RamseyCopies.Q1361.S093
import RamseyCopies.Q1361.S094
import RamseyCopies.Q1361.S095
import RamseyCopies.Q1361.S096
import RamseyCopies.Q1361.S097
import RamseyCopies.Q1361.S098
import RamseyCopies.Q1361.S099

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 223 steps

theorem iso3_17_at_2_dead : IsolatedDead 3 91 13 [2] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_2 <|
  (fitS setting half 3 17 91).cut iso3_17_3 <|
  (fitS setting half 3 17 91).cut iso3_17_4 <|
  (fitS setting half 3 17 91).cut iso3_17_5 <|
  (fitS setting half 3 17 91).stop iso3_17_6
theorem iso3_17_at_10_dead : IsolatedDead 3 91 13 [10] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_8 <|
  (fitS setting half 3 17 91).cut iso3_17_9 <|
  (fitS setting half 3 17 91).cut iso3_17_10 <|
  (fitS setting half 3 17 91).cut iso3_17_11 <|
  (fitS setting half 3 17 91).cut iso3_17_12 <|
  (fitS setting half 3 17 91).stop iso3_17_13
theorem iso3_17_at_16_dead : IsolatedDead 3 91 13 [16] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_15 <|
  (fitS setting half 3 17 91).cut iso3_17_16 <|
  (fitS setting half 3 17 91).cut iso3_17_17 <|
  (fitS setting half 3 17 91).stop iso3_17_18
theorem iso3_17_at_38_dead : IsolatedDead 3 91 13 [38] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_20 <|
  (fitS setting half 3 17 91).cut iso3_17_21 <|
  (fitS setting half 3 17 91).stop iso3_17_22
theorem iso3_17_at_39_dead : IsolatedDead 3 91 13 [39] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_23 <|
  (fitS setting half 3 17 91).cut iso3_17_24 <|
  (fitS setting half 3 17 91).cut iso3_17_25 <|
  (fitS setting half 3 17 91).cut iso3_17_26 <|
  (fitS setting half 3 17 91).stop iso3_17_27
theorem iso3_17_at_52_dead : IsolatedDead 3 91 13 [52] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_29 <|
  (fitS setting half 3 17 91).cut iso3_17_30 <|
  (fitS setting half 3 17 91).cut iso3_17_31 <|
  (fitS setting half 3 17 91).stop iso3_17_32
theorem iso3_17_at_53_dead : IsolatedDead 3 91 13 [53] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_33 <|
  (fitS setting half 3 17 91).cut iso3_17_34 <|
  (fitS setting half 3 17 91).cut iso3_17_35 <|
  (fitS setting half 3 17 91).stop iso3_17_36
theorem iso3_17_at_81_dead : IsolatedDead 3 91 13 [81] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_38 <|
  (fitS setting half 3 17 91).cut iso3_17_39 <|
  (fitS setting half 3 17 91).cut iso3_17_40 <|
  (fitS setting half 3 17 91).stop iso3_17_41
theorem iso3_17_at_89_dead : IsolatedDead 3 91 13 [89] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_43 <|
  (fitS setting half 3 17 91).cut iso3_17_44 <|
  (fitS setting half 3 17 91).cut iso3_17_45 <|
  (fitS setting half 3 17 91).stop iso3_17_46
theorem iso3_17_at_92_dead : IsolatedDead 3 91 13 [92] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_48 <|
  (fitS setting half 3 17 91).cut iso3_17_49 <|
  (fitS setting half 3 17 91).cut iso3_17_50 <|
  (fitS setting half 3 17 91).cut iso3_17_51 <|
  (fitS setting half 3 17 91).stop iso3_17_52
theorem iso3_17_at_114_dead : IsolatedDead 3 91 13 [114] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_54 <|
  (fitS setting half 3 17 91).cut iso3_17_55 <|
  (fitS setting half 3 17 91).stop iso3_17_56
theorem iso3_17_at_117_dead : IsolatedDead 3 91 13 [117] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_58 <|
  (fitS setting half 3 17 91).cut iso3_17_59 <|
  (fitS setting half 3 17 91).cut iso3_17_60 <|
  (fitS setting half 3 17 91).stop iso3_17_61
theorem iso3_17_at_122_dead : IsolatedDead 3 91 13 [122] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_63 <|
  (fitS setting half 3 17 91).cut iso3_17_64 <|
  (fitS setting half 3 17 91).stop iso3_17_65
theorem iso3_17_at_155_dead : IsolatedDead 3 91 13 [155] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_68 <|
  (fitS setting half 3 17 91).cut iso3_17_69 <|
  (fitS setting half 3 17 91).cut iso3_17_70 <|
  (fitS setting half 3 17 91).stop iso3_17_71
theorem iso3_17_at_165_dead : IsolatedDead 3 91 13 [165] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_73 <|
  (fitS setting half 3 17 91).cut iso3_17_74 <|
  (fitS setting half 3 17 91).stop iso3_17_75
theorem iso3_17_at_172_dead : IsolatedDead 3 91 13 [172] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_77 <|
  (fitS setting half 3 17 91).cut iso3_17_78 <|
  (fitS setting half 3 17 91).cut iso3_17_79 <|
  (fitS setting half 3 17 91).stop iso3_17_80
theorem iso3_17_at_182_dead : IsolatedDead 3 91 13 [182] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_82 <|
  (fitS setting half 3 17 91).cut iso3_17_83 <|
  (fitS setting half 3 17 91).cut iso3_17_84 <|
  (fitS setting half 3 17 91).cut iso3_17_85 <|
  (fitS setting half 3 17 91).cut iso3_17_86 <|
  (fitS setting half 3 17 91).stop iso3_17_87
theorem iso3_17_at_299_dead : IsolatedDead 3 91 13 [299] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_95 <|
  (fitS setting half 3 17 91).cut iso3_17_96 <|
  (fitS setting half 3 17 91).cut iso3_17_97 <|
  (fitS setting half 3 17 91).stop iso3_17_98
theorem iso3_17_at_319_dead : IsolatedDead 3 91 13 [319] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_100 <|
  (fitS setting half 3 17 91).cut iso3_17_101 <|
  (fitS setting half 3 17 91).cut iso3_17_102 <|
  (fitS setting half 3 17 91).stop iso3_17_103
theorem iso3_17 : IsolatedDead 3 91 14 [] 0 :=
  (fitS setting half 3 17 91).cut iso3_17_1 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_2_dead <|
  (fitS setting half 3 17 91).cut iso3_17_7 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_10_dead <|
  (fitS setting half 3 17 91).cut iso3_17_14 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_16_dead <|
  (fitS setting half 3 17 91).cut iso3_17_19 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_38_dead <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_39_dead <|
  (fitS setting half 3 17 91).cut iso3_17_28 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_52_dead <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_53_dead <|
  (fitS setting half 3 17 91).cut iso3_17_37 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_81_dead <|
  (fitS setting half 3 17 91).cut iso3_17_42 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_89_dead <|
  (fitS setting half 3 17 91).cut iso3_17_47 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_92_dead <|
  (fitS setting half 3 17 91).cut iso3_17_53 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_114_dead <|
  (fitS setting half 3 17 91).cut iso3_17_57 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_117_dead <|
  (fitS setting half 3 17 91).cut iso3_17_62 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_122_dead <|
  (fitS setting half 3 17 91).cut iso3_17_66 <|
  (fitS setting half 3 17 91).cut iso3_17_67 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_155_dead <|
  (fitS setting half 3 17 91).cut iso3_17_72 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_165_dead <|
  (fitS setting half 3 17 91).cut iso3_17_76 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_172_dead <|
  (fitS setting half 3 17 91).cut iso3_17_81 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_182_dead <|
  (fitS setting half 3 17 91).cut iso3_17_88 <|
  (fitS setting half 3 17 91).cut iso3_17_89 <|
  (fitS setting half 3 17 91).cut iso3_17_90 <|
  (fitS setting half 3 17 91).cut iso3_17_91 <|
  (fitS setting half 3 17 91).cut iso3_17_92 <|
  (fitS setting half 3 17 91).cut iso3_17_93 <|
  (fitS setting half 3 17 91).cut iso3_17_94 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_299_dead <|
  (fitS setting half 3 17 91).cut iso3_17_99 <|
  (fitS setting half 3 17 91).point (path := []) iso3_17_at_319_dead <|
  (fitS setting half 3 17 91).cut iso3_17_104 <|
  (fitS setting half 3 17 91).cut iso3_17_105 <|
  (fitS setting half 3 17 91).cut iso3_17_106 <|
  (fitS setting half 3 17 91).cut iso3_17_107 <|
  (fitS setting half 3 17 91).cut iso3_17_108 <|
  (fitS setting half 3 17 91).cut iso3_17_109 <|
  (fitS setting half 3 17 91).cut iso3_17_110 <|
  (fitS setting half 3 17 91).cut iso3_17_111 <|
  (fitS setting half 3 17 91).cut iso3_17_112 <|
  (fitS setting half 3 17 91).cut iso3_17_113 <|
  (fitS setting half 3 17 91).cut iso3_17_114 <|
  (fitS setting half 3 17 91).cut iso3_17_115 <|
  (fitS setting half 3 17 91).cut iso3_17_116 <|
  (fitS setting half 3 17 91).cut iso3_17_117 <|
  (fitS setting half 3 17 91).cut iso3_17_118 <|
  (fitS setting half 3 17 91).cut iso3_17_119 <|
  (fitS setting half 3 17 91).cut iso3_17_120 <|
  (fitS setting half 3 17 91).stop iso3_17_121
theorem iso3_18_at_2_dead : IsolatedDead 3 25 13 [2] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_2 <|
  (fitS setting half 3 17 25).cut iso3_18_3 <|
  (fitS setting half 3 17 25).cut iso3_18_4 <|
  (fitS setting half 3 17 25).cut iso3_18_5 <|
  (fitS setting half 3 17 25).stop iso3_18_6
theorem iso3_18_at_6_dead : IsolatedDead 3 25 13 [6] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_8 <|
  (fitS setting half 3 17 25).cut iso3_18_9 <|
  (fitS setting half 3 17 25).cut iso3_18_10 <|
  (fitS setting half 3 17 25).stop iso3_18_11
theorem iso3_18_at_19_dead : IsolatedDead 3 25 13 [19] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_13 <|
  (fitS setting half 3 17 25).cut iso3_18_14 <|
  (fitS setting half 3 17 25).cut iso3_18_15 <|
  (fitS setting half 3 17 25).stop iso3_18_16
theorem iso3_18_at_23_dead : IsolatedDead 3 25 13 [23] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_18 <|
  (fitS setting half 3 17 25).cut iso3_18_19 <|
  (fitS setting half 3 17 25).cut iso3_18_20 <|
  (fitS setting half 3 17 25).cut iso3_18_21 <|
  (fitS setting half 3 17 25).cut iso3_18_22 <|
  (fitS setting half 3 17 25).stop iso3_18_23
theorem iso3_18_at_30_dead : IsolatedDead 3 25 13 [30] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_25 <|
  (fitS setting half 3 17 25).cut iso3_18_26 <|
  (fitS setting half 3 17 25).cut iso3_18_27 <|
  (fitS setting half 3 17 25).cut iso3_18_28 <|
  (fitS setting half 3 17 25).stop iso3_18_29
theorem iso3_18_at_31_dead : IsolatedDead 3 25 13 [31] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_30 <|
  (fitS setting half 3 17 25).cut iso3_18_31 <|
  (fitS setting half 3 17 25).cut iso3_18_32 <|
  (fitS setting half 3 17 25).stop iso3_18_33
theorem iso3_18_at_35_dead : IsolatedDead 3 25 13 [35] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_35 <|
  (fitS setting half 3 17 25).cut iso3_18_36 <|
  (fitS setting half 3 17 25).stop iso3_18_37
theorem iso3_18_at_40_dead : IsolatedDead 3 25 13 [40] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_39 <|
  (fitS setting half 3 17 25).cut iso3_18_40 <|
  (fitS setting half 3 17 25).cut iso3_18_41 <|
  (fitS setting half 3 17 25).stop iso3_18_42
theorem iso3_18_at_43_dead : IsolatedDead 3 25 13 [43] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_44 <|
  (fitS setting half 3 17 25).cut iso3_18_45 <|
  (fitS setting half 3 17 25).cut iso3_18_46 <|
  (fitS setting half 3 17 25).cut iso3_18_47 <|
  (fitS setting half 3 17 25).cut iso3_18_48 <|
  (fitS setting half 3 17 25).cut iso3_18_49 <|
  (fitS setting half 3 17 25).stop iso3_18_50
theorem iso3_18_at_44_dead : IsolatedDead 3 25 13 [44] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_51 <|
  (fitS setting half 3 17 25).cut iso3_18_52 <|
  (fitS setting half 3 17 25).stop iso3_18_53
theorem iso3_18_at_75_dead : IsolatedDead 3 25 13 [75] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_55 <|
  (fitS setting half 3 17 25).cut iso3_18_56 <|
  (fitS setting half 3 17 25).cut iso3_18_57 <|
  (fitS setting half 3 17 25).stop iso3_18_58
theorem iso3_18_at_86_dead : IsolatedDead 3 25 13 [86] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_60 <|
  (fitS setting half 3 17 25).cut iso3_18_61 <|
  (fitS setting half 3 17 25).stop iso3_18_62
theorem iso3_18_at_88_dead : IsolatedDead 3 25 13 [88] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_64 <|
  (fitS setting half 3 17 25).cut iso3_18_65 <|
  (fitS setting half 3 17 25).cut iso3_18_66 <|
  (fitS setting half 3 17 25).stop iso3_18_67
theorem iso3_18_at_106_dead : IsolatedDead 3 25 13 [106] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_69 <|
  (fitS setting half 3 17 25).cut iso3_18_70 <|
  (fitS setting half 3 17 25).stop iso3_18_71
theorem iso3_18_at_117_dead : IsolatedDead 3 25 13 [117] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_73 <|
  (fitS setting half 3 17 25).cut iso3_18_74 <|
  (fitS setting half 3 17 25).stop iso3_18_75
theorem iso3_18_at_136_dead : IsolatedDead 3 25 13 [136] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_77 <|
  (fitS setting half 3 17 25).cut iso3_18_78 <|
  (fitS setting half 3 17 25).cut iso3_18_79 <|
  (fitS setting half 3 17 25).cut iso3_18_80 <|
  (fitS setting half 3 17 25).stop iso3_18_81
theorem iso3_18_at_163_dead : IsolatedDead 3 25 13 [163] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_83 <|
  (fitS setting half 3 17 25).cut iso3_18_84 <|
  (fitS setting half 3 17 25).cut iso3_18_85 <|
  (fitS setting half 3 17 25).stop iso3_18_86
theorem iso3_18_at_172_dead : IsolatedDead 3 25 13 [172] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_88 <|
  (fitS setting half 3 17 25).cut iso3_18_89 <|
  (fitS setting half 3 17 25).cut iso3_18_90 <|
  (fitS setting half 3 17 25).stop iso3_18_91
theorem iso3_18_at_204_dead : IsolatedDead 3 25 13 [204] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_93 <|
  (fitS setting half 3 17 25).cut iso3_18_94 <|
  (fitS setting half 3 17 25).cut iso3_18_95 <|
  (fitS setting half 3 17 25).stop iso3_18_96
theorem iso3_18_at_215_dead : IsolatedDead 3 25 13 [215] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_98 <|
  (fitS setting half 3 17 25).cut iso3_18_99 <|
  (fitS setting half 3 17 25).stop iso3_18_100
theorem iso3_18_at_216_dead : IsolatedDead 3 25 13 [216] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_101 <|
  (fitS setting half 3 17 25).cut iso3_18_102 <|
  (fitS setting half 3 17 25).stop iso3_18_103
theorem iso3_18_at_219_dead : IsolatedDead 3 25 13 [219] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_105 <|
  (fitS setting half 3 17 25).cut iso3_18_106 <|
  (fitS setting half 3 17 25).cut iso3_18_107 <|
  (fitS setting half 3 17 25).stop iso3_18_108
theorem iso3_18_at_297_dead : IsolatedDead 3 25 13 [297] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_112 <|
  (fitS setting half 3 17 25).cut iso3_18_113 <|
  (fitS setting half 3 17 25).cut iso3_18_114 <|
  (fitS setting half 3 17 25).stop iso3_18_115
theorem iso3_18_at_304_dead : IsolatedDead 3 25 13 [304] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_117 <|
  (fitS setting half 3 17 25).cut iso3_18_118 <|
  (fitS setting half 3 17 25).stop iso3_18_119
theorem iso3_18_at_313_dead : IsolatedDead 3 25 13 [313] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_121 <|
  (fitS setting half 3 17 25).cut iso3_18_122 <|
  (fitS setting half 3 17 25).stop iso3_18_123
theorem iso3_18_at_346_dead : IsolatedDead 3 25 13 [346] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_125 <|
  (fitS setting half 3 17 25).cut iso3_18_126 <|
  (fitS setting half 3 17 25).cut iso3_18_127 <|
  (fitS setting half 3 17 25).stop iso3_18_128
theorem iso3_18_at_393_dead : IsolatedDead 3 25 13 [393] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_131 <|
  (fitS setting half 3 17 25).cut iso3_18_132 <|
  (fitS setting half 3 17 25).cut iso3_18_133 <|
  (fitS setting half 3 17 25).stop iso3_18_134
theorem iso3_18 : IsolatedDead 3 25 14 [] 0 :=
  (fitS setting half 3 17 25).cut iso3_18_1 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_2_dead <|
  (fitS setting half 3 17 25).cut iso3_18_7 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_6_dead <|
  (fitS setting half 3 17 25).cut iso3_18_12 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_19_dead <|
  (fitS setting half 3 17 25).cut iso3_18_17 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_23_dead <|
  (fitS setting half 3 17 25).cut iso3_18_24 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_30_dead <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_31_dead <|
  (fitS setting half 3 17 25).cut iso3_18_34 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_35_dead <|
  (fitS setting half 3 17 25).cut iso3_18_38 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_40_dead <|
  (fitS setting half 3 17 25).cut iso3_18_43 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_43_dead <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_44_dead <|
  (fitS setting half 3 17 25).cut iso3_18_54 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_75_dead <|
  (fitS setting half 3 17 25).cut iso3_18_59 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_86_dead <|
  (fitS setting half 3 17 25).cut iso3_18_63 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_88_dead <|
  (fitS setting half 3 17 25).cut iso3_18_68 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_106_dead <|
  (fitS setting half 3 17 25).cut iso3_18_72 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_117_dead <|
  (fitS setting half 3 17 25).cut iso3_18_76 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_136_dead <|
  (fitS setting half 3 17 25).cut iso3_18_82 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_163_dead <|
  (fitS setting half 3 17 25).cut iso3_18_87 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_172_dead <|
  (fitS setting half 3 17 25).cut iso3_18_92 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_204_dead <|
  (fitS setting half 3 17 25).cut iso3_18_97 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_215_dead <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_216_dead <|
  (fitS setting half 3 17 25).cut iso3_18_104 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_219_dead <|
  (fitS setting half 3 17 25).cut iso3_18_109 <|
  (fitS setting half 3 17 25).cut iso3_18_110 <|
  (fitS setting half 3 17 25).cut iso3_18_111 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_297_dead <|
  (fitS setting half 3 17 25).cut iso3_18_116 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_304_dead <|
  (fitS setting half 3 17 25).cut iso3_18_120 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_313_dead <|
  (fitS setting half 3 17 25).cut iso3_18_124 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_346_dead <|
  (fitS setting half 3 17 25).cut iso3_18_129 <|
  (fitS setting half 3 17 25).cut iso3_18_130 <|
  (fitS setting half 3 17 25).point (path := []) iso3_18_at_393_dead <|
  (fitS setting half 3 17 25).cut iso3_18_135 <|
  (fitS setting half 3 17 25).cut iso3_18_136 <|
  (fitS setting half 3 17 25).cut iso3_18_137 <|
  (fitS setting half 3 17 25).cut iso3_18_138 <|
  (fitS setting half 3 17 25).cut iso3_18_139 <|
  (fitS setting half 3 17 25).cut iso3_18_140 <|
  (fitS setting half 3 17 25).cut iso3_18_141 <|
  (fitS setting half 3 17 25).cut iso3_18_142 <|
  (fitS setting half 3 17 25).cut iso3_18_143 <|
  (fitS setting half 3 17 25).cut iso3_18_144 <|
  (fitS setting half 3 17 25).cut iso3_18_145 <|
  (fitS setting half 3 17 25).cut iso3_18_146 <|
  (fitS setting half 3 17 25).cut iso3_18_147 <|
  (fitS setting half 3 17 25).cut iso3_18_148 <|
  (fitS setting half 3 17 25).cut iso3_18_149 <|
  (fitS setting half 3 17 25).cut iso3_18_150 <|
  (fitS setting half 3 17 25).cut iso3_18_151 <|
  (fitS setting half 3 17 25).cut iso3_18_152 <|
  (fitS setting half 3 17 25).cut iso3_18_153 <|
  (fitS setting half 3 17 25).cut iso3_18_154 <|
  (fitS setting half 3 17 25).stop iso3_18_155
theorem iso3_19_at_7_dead : IsolatedDead 3 106 13 [7] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_2 <|
  (fitS setting half 3 17 106).cut iso3_19_3 <|
  (fitS setting half 3 17 106).cut iso3_19_4 <|
  (fitS setting half 3 17 106).stop iso3_19_5
theorem iso3_19_at_10_dead : IsolatedDead 3 106 13 [10] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_7 <|
  (fitS setting half 3 17 106).cut iso3_19_8 <|
  (fitS setting half 3 17 106).stop iso3_19_9
theorem iso3_19_at_16_dead : IsolatedDead 3 106 13 [16] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_11 <|
  (fitS setting half 3 17 106).cut iso3_19_12 <|
  (fitS setting half 3 17 106).cut iso3_19_13 <|
  (fitS setting half 3 17 106).cut iso3_19_14 <|
  (fitS setting half 3 17 106).stop iso3_19_15
theorem iso3_19_at_23_dead : IsolatedDead 3 106 13 [23] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_17 <|
  (fitS setting half 3 17 106).cut iso3_19_18 <|
  (fitS setting half 3 17 106).stop iso3_19_19
theorem iso3_19_at_43_dead : IsolatedDead 3 106 13 [43] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_21 <|
  (fitS setting half 3 17 106).cut iso3_19_22 <|
  (fitS setting half 3 17 106).cut iso3_19_23 <|
  (fitS setting half 3 17 106).stop iso3_19_24
theorem iso3_19_at_96_dead : IsolatedDead 3 106 13 [96] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_26 <|
  (fitS setting half 3 17 106).cut iso3_19_27 <|
  (fitS setting half 3 17 106).cut iso3_19_28 <|
  (fitS setting half 3 17 106).stop iso3_19_29
theorem iso3_19_at_99_dead : IsolatedDead 3 106 13 [99] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_31 <|
  (fitS setting half 3 17 106).cut iso3_19_32 <|
  (fitS setting half 3 17 106).stop iso3_19_33
theorem iso3_19_at_361_dead : IsolatedDead 3 106 13 [361] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_49 <|
  (fitS setting half 3 17 106).cut iso3_19_50 <|
  (fitS setting half 3 17 106).cut iso3_19_51 <|
  (fitS setting half 3 17 106).stop iso3_19_52
theorem iso3_19 : IsolatedDead 3 106 14 [] 0 :=
  (fitS setting half 3 17 106).cut iso3_19_1 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_7_dead <|
  (fitS setting half 3 17 106).cut iso3_19_6 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_10_dead <|
  (fitS setting half 3 17 106).cut iso3_19_10 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_16_dead <|
  (fitS setting half 3 17 106).cut iso3_19_16 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_23_dead <|
  (fitS setting half 3 17 106).cut iso3_19_20 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_43_dead <|
  (fitS setting half 3 17 106).cut iso3_19_25 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_96_dead <|
  (fitS setting half 3 17 106).cut iso3_19_30 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_99_dead <|
  (fitS setting half 3 17 106).cut iso3_19_34 <|
  (fitS setting half 3 17 106).cut iso3_19_35 <|
  (fitS setting half 3 17 106).cut iso3_19_36 <|
  (fitS setting half 3 17 106).cut iso3_19_37 <|
  (fitS setting half 3 17 106).cut iso3_19_38 <|
  (fitS setting half 3 17 106).cut iso3_19_39 <|
  (fitS setting half 3 17 106).cut iso3_19_40 <|
  (fitS setting half 3 17 106).cut iso3_19_41 <|
  (fitS setting half 3 17 106).cut iso3_19_42 <|
  (fitS setting half 3 17 106).cut iso3_19_43 <|
  (fitS setting half 3 17 106).cut iso3_19_44 <|
  (fitS setting half 3 17 106).cut iso3_19_45 <|
  (fitS setting half 3 17 106).cut iso3_19_46 <|
  (fitS setting half 3 17 106).cut iso3_19_47 <|
  (fitS setting half 3 17 106).cut iso3_19_48 <|
  (fitS setting half 3 17 106).point (path := []) iso3_19_at_361_dead <|
  (fitS setting half 3 17 106).cut iso3_19_53 <|
  (fitS setting half 3 17 106).cut iso3_19_54 <|
  (fitS setting half 3 17 106).cut iso3_19_55 <|
  (fitS setting half 3 17 106).cut iso3_19_56 <|
  (fitS setting half 3 17 106).cut iso3_19_57 <|
  (fitS setting half 3 17 106).cut iso3_19_58 <|
  (fitS setting half 3 17 106).cut iso3_19_59 <|
  (fitS setting half 3 17 106).cut iso3_19_60 <|
  (fitS setting half 3 17 106).cut iso3_19_61 <|
  (fitS setting half 3 17 106).cut iso3_19_62 <|
  (fitS setting half 3 17 106).cut iso3_19_63 <|
  (fitS setting half 3 17 106).cut iso3_19_64 <|
  (fitS setting half 3 17 106).stop iso3_19_65
theorem iso3_20_at_2_dead : IsolatedDead 3 52 13 [2] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_2 <|
  (fitS setting half 3 17 52).cut iso3_20_3 <|
  (fitS setting half 3 17 52).stop iso3_20_4
theorem iso3_20_at_14_dead : IsolatedDead 3 52 13 [14] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_6 <|
  (fitS setting half 3 17 52).cut iso3_20_7 <|
  (fitS setting half 3 17 52).cut iso3_20_8 <|
  (fitS setting half 3 17 52).stop iso3_20_9
theorem iso3_20_at_19_dead : IsolatedDead 3 52 13 [19] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_11 <|
  (fitS setting half 3 17 52).cut iso3_20_12 <|
  (fitS setting half 3 17 52).cut iso3_20_13 <|
  (fitS setting half 3 17 52).stop iso3_20_14
theorem iso3_20_at_92_dead : IsolatedDead 3 52 13 [92] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_18 <|
  (fitS setting half 3 17 52).cut iso3_20_19 <|
  (fitS setting half 3 17 52).cut iso3_20_20 <|
  (fitS setting half 3 17 52).stop iso3_20_21
theorem iso3_20_at_122_dead : IsolatedDead 3 52 13 [122] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_24 <|
  (fitS setting half 3 17 52).cut iso3_20_25 <|
  (fitS setting half 3 17 52).stop iso3_20_26
theorem iso3_20_at_172_dead : IsolatedDead 3 52 13 [172] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_29 <|
  (fitS setting half 3 17 52).cut iso3_20_30 <|
  (fitS setting half 3 17 52).cut iso3_20_31 <|
  (fitS setting half 3 17 52).stop iso3_20_32
theorem iso3_20_at_217_dead : IsolatedDead 3 52 13 [217] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_35 <|
  (fitS setting half 3 17 52).cut iso3_20_36 <|
  (fitS setting half 3 17 52).stop iso3_20_37
theorem iso3_20 : IsolatedDead 3 52 14 [] 0 :=
  (fitS setting half 3 17 52).cut iso3_20_1 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_2_dead <|
  (fitS setting half 3 17 52).cut iso3_20_5 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_14_dead <|
  (fitS setting half 3 17 52).cut iso3_20_10 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_19_dead <|
  (fitS setting half 3 17 52).cut iso3_20_15 <|
  (fitS setting half 3 17 52).cut iso3_20_16 <|
  (fitS setting half 3 17 52).cut iso3_20_17 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_92_dead <|
  (fitS setting half 3 17 52).cut iso3_20_22 <|
  (fitS setting half 3 17 52).cut iso3_20_23 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_122_dead <|
  (fitS setting half 3 17 52).cut iso3_20_27 <|
  (fitS setting half 3 17 52).cut iso3_20_28 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_172_dead <|
  (fitS setting half 3 17 52).cut iso3_20_33 <|
  (fitS setting half 3 17 52).cut iso3_20_34 <|
  (fitS setting half 3 17 52).point (path := []) iso3_20_at_217_dead <|
  (fitS setting half 3 17 52).cut iso3_20_38 <|
  (fitS setting half 3 17 52).cut iso3_20_39 <|
  (fitS setting half 3 17 52).cut iso3_20_40 <|
  (fitS setting half 3 17 52).cut iso3_20_41 <|
  (fitS setting half 3 17 52).cut iso3_20_42 <|
  (fitS setting half 3 17 52).cut iso3_20_43 <|
  (fitS setting half 3 17 52).cut iso3_20_44 <|
  (fitS setting half 3 17 52).cut iso3_20_45 <|
  (fitS setting half 3 17 52).cut iso3_20_46 <|
  (fitS setting half 3 17 52).cut iso3_20_47 <|
  (fitS setting half 3 17 52).cut iso3_20_48 <|
  (fitS setting half 3 17 52).cut iso3_20_49 <|
  (fitS setting half 3 17 52).cut iso3_20_50 <|
  (fitS setting half 3 17 52).cut iso3_20_51 <|
  (fitS setting half 3 17 52).cut iso3_20_52 <|
  (fitS setting half 3 17 52).cut iso3_20_53 <|
  (fitS setting half 3 17 52).cut iso3_20_54 <|
  (fitS setting half 3 17 52).cut iso3_20_55 <|
  (fitS setting half 3 17 52).stop iso3_20_56
theorem iso3_21_at_30_dead : IsolatedDead 3 18 13 [30] 0 :=
  (fitS setting half 3 17 18).cut iso3_21_3 <|
  (fitS setting half 3 17 18).cut iso3_21_4 <|
  (fitS setting half 3 17 18).stop iso3_21_5
theorem iso3_21 : IsolatedDead 3 18 14 [] 0 :=
  (fitS setting half 3 17 18).cut iso3_21_1 <|
  (fitS setting half 3 17 18).cut iso3_21_2 <|
  (fitS setting half 3 17 18).point (path := []) iso3_21_at_30_dead <|
  (fitS setting half 3 17 18).cut iso3_21_6 <|
  (fitS setting half 3 17 18).cut iso3_21_7 <|
  (fitS setting half 3 17 18).cut iso3_21_8 <|
  (fitS setting half 3 17 18).cut iso3_21_9 <|
  (fitS setting half 3 17 18).cut iso3_21_10 <|
  (fitS setting half 3 17 18).cut iso3_21_11 <|
  (fitS setting half 3 17 18).cut iso3_21_12 <|
  (fitS setting half 3 17 18).cut iso3_21_13 <|
  (fitS setting half 3 17 18).cut iso3_21_14 <|
  (fitS setting half 3 17 18).cut iso3_21_15 <|
  (fitS setting half 3 17 18).cut iso3_21_16 <|
  (fitS setting half 3 17 18).cut iso3_21_17 <|
  (fitS setting half 3 17 18).cut iso3_21_18 <|
  (fitS setting half 3 17 18).cut iso3_21_19 <|
  (fitS setting half 3 17 18).cut iso3_21_20 <|
  (fitS setting half 3 17 18).stop iso3_21_21
theorem iso3_22_at_5_dead : IsolatedDead 3 40 13 [5] 0 :=
  (fitS setting half 3 17 40).cut iso3_22_2 <|
  (fitS setting half 3 17 40).cut iso3_22_3 <|
  (fitS setting half 3 17 40).stop iso3_22_4
theorem iso3_22_at_15_dead : IsolatedDead 3 40 13 [15] 0 :=
  (fitS setting half 3 17 40).cut iso3_22_6 <|
  (fitS setting half 3 17 40).cut iso3_22_7 <|
  (fitS setting half 3 17 40).stop iso3_22_8
theorem iso3_22_at_92_dead : IsolatedDead 3 40 13 [92] 0 :=
  (fitS setting half 3 17 40).cut iso3_22_13 <|
  (fitS setting half 3 17 40).cut iso3_22_14 <|
  (fitS setting half 3 17 40).stop iso3_22_15
theorem iso3_22 : IsolatedDead 3 40 14 [] 0 :=
  (fitS setting half 3 17 40).cut iso3_22_1 <|
  (fitS setting half 3 17 40).point (path := []) iso3_22_at_5_dead <|
  (fitS setting half 3 17 40).cut iso3_22_5 <|
  (fitS setting half 3 17 40).point (path := []) iso3_22_at_15_dead <|
  (fitS setting half 3 17 40).cut iso3_22_9 <|
  (fitS setting half 3 17 40).cut iso3_22_10 <|
  (fitS setting half 3 17 40).cut iso3_22_11 <|
  (fitS setting half 3 17 40).cut iso3_22_12 <|
  (fitS setting half 3 17 40).point (path := []) iso3_22_at_92_dead <|
  (fitS setting half 3 17 40).cut iso3_22_16 <|
  (fitS setting half 3 17 40).cut iso3_22_17 <|
  (fitS setting half 3 17 40).cut iso3_22_18 <|
  (fitS setting half 3 17 40).cut iso3_22_19 <|
  (fitS setting half 3 17 40).cut iso3_22_20 <|
  (fitS setting half 3 17 40).cut iso3_22_21 <|
  (fitS setting half 3 17 40).cut iso3_22_22 <|
  (fitS setting half 3 17 40).cut iso3_22_23 <|
  (fitS setting half 3 17 40).cut iso3_22_24 <|
  (fitS setting half 3 17 40).cut iso3_22_25 <|
  (fitS setting half 3 17 40).cut iso3_22_26 <|
  (fitS setting half 3 17 40).cut iso3_22_27 <|
  (fitS setting half 3 17 40).cut iso3_22_28 <|
  (fitS setting half 3 17 40).cut iso3_22_29 <|
  (fitS setting half 3 17 40).cut iso3_22_30 <|
  (fitS setting half 3 17 40).cut iso3_22_31 <|
  (fitS setting half 3 17 40).cut iso3_22_32 <|
  (fitS setting half 3 17 40).stop iso3_22_33
theorem iso3_23_at_6_dead : IsolatedDead 3 144 13 [6] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_2 <|
  (fitS setting half 3 17 144).cut iso3_23_3 <|
  (fitS setting half 3 17 144).stop iso3_23_4
theorem iso3_23_at_11_dead : IsolatedDead 3 144 13 [11] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_6 <|
  (fitS setting half 3 17 144).cut iso3_23_7 <|
  (fitS setting half 3 17 144).stop iso3_23_8
theorem iso3_23_at_133_dead : IsolatedDead 3 144 13 [133] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_13 <|
  (fitS setting half 3 17 144).cut iso3_23_14 <|
  (fitS setting half 3 17 144).cut iso3_23_15 <|
  (fitS setting half 3 17 144).cut iso3_23_16 <|
  (fitS setting half 3 17 144).stop iso3_23_17
theorem iso3_23_at_155_dead : IsolatedDead 3 144 13 [155] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_20 <|
  (fitS setting half 3 17 144).cut iso3_23_21 <|
  (fitS setting half 3 17 144).stop iso3_23_22
theorem iso3_23_at_228_dead : IsolatedDead 3 144 13 [228] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_25 <|
  (fitS setting half 3 17 144).cut iso3_23_26 <|
  (fitS setting half 3 17 144).stop iso3_23_27
theorem iso3_23 : IsolatedDead 3 144 14 [] 0 :=
  (fitS setting half 3 17 144).cut iso3_23_1 <|
  (fitS setting half 3 17 144).point (path := []) iso3_23_at_6_dead <|
  (fitS setting half 3 17 144).cut iso3_23_5 <|
  (fitS setting half 3 17 144).point (path := []) iso3_23_at_11_dead <|
  (fitS setting half 3 17 144).cut iso3_23_9 <|
  (fitS setting half 3 17 144).cut iso3_23_10 <|
  (fitS setting half 3 17 144).cut iso3_23_11 <|
  (fitS setting half 3 17 144).cut iso3_23_12 <|
  (fitS setting half 3 17 144).point (path := []) iso3_23_at_133_dead <|
  (fitS setting half 3 17 144).cut iso3_23_18 <|
  (fitS setting half 3 17 144).cut iso3_23_19 <|
  (fitS setting half 3 17 144).point (path := []) iso3_23_at_155_dead <|
  (fitS setting half 3 17 144).cut iso3_23_23 <|
  (fitS setting half 3 17 144).cut iso3_23_24 <|
  (fitS setting half 3 17 144).point (path := []) iso3_23_at_228_dead <|
  (fitS setting half 3 17 144).cut iso3_23_28 <|
  (fitS setting half 3 17 144).cut iso3_23_29 <|
  (fitS setting half 3 17 144).cut iso3_23_30 <|
  (fitS setting half 3 17 144).cut iso3_23_31 <|
  (fitS setting half 3 17 144).cut iso3_23_32 <|
  (fitS setting half 3 17 144).cut iso3_23_33 <|
  (fitS setting half 3 17 144).cut iso3_23_34 <|
  (fitS setting half 3 17 144).cut iso3_23_35 <|
  (fitS setting half 3 17 144).cut iso3_23_36 <|
  (fitS setting half 3 17 144).cut iso3_23_37 <|
  (fitS setting half 3 17 144).cut iso3_23_38 <|
  (fitS setting half 3 17 144).cut iso3_23_39 <|
  (fitS setting half 3 17 144).cut iso3_23_40 <|
  (fitS setting half 3 17 144).cut iso3_23_41 <|
  (fitS setting half 3 17 144).cut iso3_23_42 <|
  (fitS setting half 3 17 144).stop iso3_23_43
theorem iso3_24 : IsolatedDead 3 11 14 [] 0 :=
  (fitS setting half 3 17 11).cut iso3_24_1 <|
  (fitS setting half 3 17 11).cut iso3_24_2 <|
  (fitS setting half 3 17 11).cut iso3_24_3 <|
  (fitS setting half 3 17 11).cut iso3_24_4 <|
  (fitS setting half 3 17 11).cut iso3_24_5 <|
  (fitS setting half 3 17 11).cut iso3_24_6 <|
  (fitS setting half 3 17 11).cut iso3_24_7 <|
  (fitS setting half 3 17 11).cut iso3_24_8 <|
  (fitS setting half 3 17 11).cut iso3_24_9 <|
  (fitS setting half 3 17 11).cut iso3_24_10 <|
  (fitS setting half 3 17 11).cut iso3_24_11 <|
  (fitS setting half 3 17 11).cut iso3_24_12 <|
  (fitS setting half 3 17 11).cut iso3_24_13 <|
  (fitS setting half 3 17 11).cut iso3_24_14 <|
  (fitS setting half 3 17 11).cut iso3_24_15 <|
  (fitS setting half 3 17 11).cut iso3_24_16 <|
  (fitS setting half 3 17 11).cut iso3_24_17 <|
  (fitS setting half 3 17 11).cut iso3_24_18 <|
  (fitS setting half 3 17 11).cut iso3_24_19 <|
  (fitS setting half 3 17 11).stop iso3_24_20
theorem iso3_25_at_7_dead : IsolatedDead 3 14 13 [7] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_2 <|
  (fitS setting half 3 17 14).cut iso3_25_3 <|
  (fitS setting half 3 17 14).cut iso3_25_4 <|
  (fitS setting half 3 17 14).stop iso3_25_5
theorem iso3_25_at_10_dead : IsolatedDead 3 14 13 [10] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_7 <|
  (fitS setting half 3 17 14).cut iso3_25_8 <|
  (fitS setting half 3 17 14).cut iso3_25_9 <|
  (fitS setting half 3 17 14).cut iso3_25_10 <|
  (fitS setting half 3 17 14).stop iso3_25_11
theorem iso3_25_at_15_dead : IsolatedDead 3 14 13 [15] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_13 <|
  (fitS setting half 3 17 14).cut iso3_25_14 <|
  (fitS setting half 3 17 14).cut iso3_25_15 <|
  (fitS setting half 3 17 14).cut iso3_25_16 <|
  (fitS setting half 3 17 14).stop iso3_25_17
theorem iso3_25_at_26_dead : IsolatedDead 3 14 13 [26] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_19 <|
  (fitS setting half 3 17 14).cut iso3_25_20 <|
  (fitS setting half 3 17 14).cut iso3_25_21 <|
  (fitS setting half 3 17 14).stop iso3_25_22
theorem iso3_25_at_84_dead : IsolatedDead 3 14 13 [84] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_26 <|
  (fitS setting half 3 17 14).cut iso3_25_27 <|
  (fitS setting half 3 17 14).cut iso3_25_28 <|
  (fitS setting half 3 17 14).stop iso3_25_29
theorem iso3_25_at_296_dead : IsolatedDead 3 14 13 [296] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_35 <|
  (fitS setting half 3 17 14).cut iso3_25_36 <|
  (fitS setting half 3 17 14).stop iso3_25_37
theorem iso3_25 : IsolatedDead 3 14 14 [] 0 :=
  (fitS setting half 3 17 14).cut iso3_25_1 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_7_dead <|
  (fitS setting half 3 17 14).cut iso3_25_6 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_10_dead <|
  (fitS setting half 3 17 14).cut iso3_25_12 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_15_dead <|
  (fitS setting half 3 17 14).cut iso3_25_18 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_26_dead <|
  (fitS setting half 3 17 14).cut iso3_25_23 <|
  (fitS setting half 3 17 14).cut iso3_25_24 <|
  (fitS setting half 3 17 14).cut iso3_25_25 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_84_dead <|
  (fitS setting half 3 17 14).cut iso3_25_30 <|
  (fitS setting half 3 17 14).cut iso3_25_31 <|
  (fitS setting half 3 17 14).cut iso3_25_32 <|
  (fitS setting half 3 17 14).cut iso3_25_33 <|
  (fitS setting half 3 17 14).cut iso3_25_34 <|
  (fitS setting half 3 17 14).point (path := []) iso3_25_at_296_dead <|
  (fitS setting half 3 17 14).cut iso3_25_38 <|
  (fitS setting half 3 17 14).cut iso3_25_39 <|
  (fitS setting half 3 17 14).cut iso3_25_40 <|
  (fitS setting half 3 17 14).cut iso3_25_41 <|
  (fitS setting half 3 17 14).cut iso3_25_42 <|
  (fitS setting half 3 17 14).cut iso3_25_43 <|
  (fitS setting half 3 17 14).cut iso3_25_44 <|
  (fitS setting half 3 17 14).cut iso3_25_45 <|
  (fitS setting half 3 17 14).cut iso3_25_46 <|
  (fitS setting half 3 17 14).cut iso3_25_47 <|
  (fitS setting half 3 17 14).stop iso3_25_48
theorem iso3_26_at_53_dead : IsolatedDead 3 51 13 [53] 0 :=
  (fitS setting half 3 17 51).cut iso3_26_3 <|
  (fitS setting half 3 17 51).cut iso3_26_4 <|
  (fitS setting half 3 17 51).stop iso3_26_5
theorem iso3_26 : IsolatedDead 3 51 14 [] 0 :=
  (fitS setting half 3 17 51).cut iso3_26_1 <|
  (fitS setting half 3 17 51).cut iso3_26_2 <|
  (fitS setting half 3 17 51).point (path := []) iso3_26_at_53_dead <|
  (fitS setting half 3 17 51).cut iso3_26_6 <|
  (fitS setting half 3 17 51).cut iso3_26_7 <|
  (fitS setting half 3 17 51).cut iso3_26_8 <|
  (fitS setting half 3 17 51).cut iso3_26_9 <|
  (fitS setting half 3 17 51).cut iso3_26_10 <|
  (fitS setting half 3 17 51).cut iso3_26_11 <|
  (fitS setting half 3 17 51).cut iso3_26_12 <|
  (fitS setting half 3 17 51).cut iso3_26_13 <|
  (fitS setting half 3 17 51).cut iso3_26_14 <|
  (fitS setting half 3 17 51).cut iso3_26_15 <|
  (fitS setting half 3 17 51).cut iso3_26_16 <|
  (fitS setting half 3 17 51).cut iso3_26_17 <|
  (fitS setting half 3 17 51).cut iso3_26_18 <|
  (fitS setting half 3 17 51).cut iso3_26_19 <|
  (fitS setting half 3 17 51).cut iso3_26_20 <|
  (fitS setting half 3 17 51).cut iso3_26_21 <|
  (fitS setting half 3 17 51).cut iso3_26_22 <|
  (fitS setting half 3 17 51).stop iso3_26_23
theorem iso3_27 : IsolatedDead 3 35 14 [] 0 :=
  (fitS setting half 3 17 35).cut iso3_27_1 <|
  (fitS setting half 3 17 35).cut iso3_27_2 <|
  (fitS setting half 3 17 35).cut iso3_27_3 <|
  (fitS setting half 3 17 35).cut iso3_27_4 <|
  (fitS setting half 3 17 35).cut iso3_27_5 <|
  (fitS setting half 3 17 35).cut iso3_27_6 <|
  (fitS setting half 3 17 35).cut iso3_27_7 <|
  (fitS setting half 3 17 35).cut iso3_27_8 <|
  (fitS setting half 3 17 35).cut iso3_27_9 <|
  (fitS setting half 3 17 35).cut iso3_27_10 <|
  (fitS setting half 3 17 35).cut iso3_27_11 <|
  (fitS setting half 3 17 35).cut iso3_27_12 <|
  (fitS setting half 3 17 35).cut iso3_27_13 <|
  (fitS setting half 3 17 35).cut iso3_27_14 <|
  (fitS setting half 3 17 35).cut iso3_27_15 <|
  (fitS setting half 3 17 35).cut iso3_27_16 <|
  (fitS setting half 3 17 35).stop iso3_27_17
theorem iso3_28 : IsolatedDead 3 10 14 [] 0 :=
  (fitS setting half 3 17 10).cut iso3_28_1 <|
  (fitS setting half 3 17 10).cut iso3_28_2 <|
  (fitS setting half 3 17 10).cut iso3_28_3 <|
  (fitS setting half 3 17 10).cut iso3_28_4 <|
  (fitS setting half 3 17 10).cut iso3_28_5 <|
  (fitS setting half 3 17 10).cut iso3_28_6 <|
  (fitS setting half 3 17 10).cut iso3_28_7 <|
  (fitS setting half 3 17 10).cut iso3_28_8 <|
  (fitS setting half 3 17 10).cut iso3_28_9 <|
  (fitS setting half 3 17 10).stop iso3_28_10
theorem iso3_29_at_99_dead : IsolatedDead 3 15 13 [99] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_3 <|
  (fitS setting half 3 17 15).cut iso3_29_4 <|
  (fitS setting half 3 17 15).cut iso3_29_5 <|
  (fitS setting half 3 17 15).stop iso3_29_6
theorem iso3_29_at_117_dead : IsolatedDead 3 15 13 [117] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_8 <|
  (fitS setting half 3 17 15).cut iso3_29_9 <|
  (fitS setting half 3 17 15).stop iso3_29_10
theorem iso3_29_at_122_dead : IsolatedDead 3 15 13 [122] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_12 <|
  (fitS setting half 3 17 15).cut iso3_29_13 <|
  (fitS setting half 3 17 15).cut iso3_29_14 <|
  (fitS setting half 3 17 15).stop iso3_29_15
theorem iso3_29_at_171_dead : IsolatedDead 3 15 13 [171] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_17 <|
  (fitS setting half 3 17 15).cut iso3_29_18 <|
  (fitS setting half 3 17 15).stop iso3_29_19
theorem iso3_29_at_227_dead : IsolatedDead 3 15 13 [227] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_21 <|
  (fitS setting half 3 17 15).cut iso3_29_22 <|
  (fitS setting half 3 17 15).stop iso3_29_23
theorem iso3_29_at_296_dead : IsolatedDead 3 15 13 [296] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_25 <|
  (fitS setting half 3 17 15).cut iso3_29_26 <|
  (fitS setting half 3 17 15).stop iso3_29_27
theorem iso3_29_at_297_dead : IsolatedDead 3 15 13 [297] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_28 <|
  (fitS setting half 3 17 15).cut iso3_29_29 <|
  (fitS setting half 3 17 15).stop iso3_29_30
theorem iso3_29 : IsolatedDead 3 15 14 [] 0 :=
  (fitS setting half 3 17 15).cut iso3_29_1 <|
  (fitS setting half 3 17 15).cut iso3_29_2 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_99_dead <|
  (fitS setting half 3 17 15).cut iso3_29_7 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_117_dead <|
  (fitS setting half 3 17 15).cut iso3_29_11 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_122_dead <|
  (fitS setting half 3 17 15).cut iso3_29_16 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_171_dead <|
  (fitS setting half 3 17 15).cut iso3_29_20 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_227_dead <|
  (fitS setting half 3 17 15).cut iso3_29_24 <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_296_dead <|
  (fitS setting half 3 17 15).point (path := []) iso3_29_at_297_dead <|
  (fitS setting half 3 17 15).cut iso3_29_31 <|
  (fitS setting half 3 17 15).cut iso3_29_32 <|
  (fitS setting half 3 17 15).cut iso3_29_33 <|
  (fitS setting half 3 17 15).cut iso3_29_34 <|
  (fitS setting half 3 17 15).cut iso3_29_35 <|
  (fitS setting half 3 17 15).cut iso3_29_36 <|
  (fitS setting half 3 17 15).stop iso3_29_37
theorem iso3_30 : IsolatedDead 3 19 14 [] 0 :=
  (fitS setting half 3 17 19).cut iso3_30_1 <|
  (fitS setting half 3 17 19).cut iso3_30_2 <|
  (fitS setting half 3 17 19).cut iso3_30_3 <|
  (fitS setting half 3 17 19).cut iso3_30_4 <|
  (fitS setting half 3 17 19).cut iso3_30_5 <|
  (fitS setting half 3 17 19).cut iso3_30_6 <|
  (fitS setting half 3 17 19).stop iso3_30_7
theorem iso3_31 : IsolatedDead 3 120 14 [] 0 :=
  (fitS setting half 3 17 120).cut iso3_31_1 <|
  (fitS setting half 3 17 120).cut iso3_31_2 <|
  (fitS setting half 3 17 120).cut iso3_31_3 <|
  (fitS setting half 3 17 120).cut iso3_31_4 <|
  (fitS setting half 3 17 120).cut iso3_31_5 <|
  (fitS setting half 3 17 120).cut iso3_31_6 <|
  (fitS setting half 3 17 120).cut iso3_31_7 <|
  (fitS setting half 3 17 120).stop iso3_31_8
theorem iso3_32 : IsolatedDead 3 5 14 [] 0 :=
  (fitS setting half 3 17 5).cut iso3_32_1 <|
  (fitS setting half 3 17 5).cut iso3_32_2 <|
  (fitS setting half 3 17 5).cut iso3_32_3 <|
  (fitS setting half 3 17 5).cut iso3_32_4 <|
  (fitS setting half 3 17 5).cut iso3_32_5 <|
  (fitS setting half 3 17 5).cut iso3_32_6 <|
  (fitS setting half 3 17 5).cut iso3_32_7 <|
  (fitS setting half 3 17 5).cut iso3_32_8 <|
  (fitS setting half 3 17 5).cut iso3_32_9 <|
  (fitS setting half 3 17 5).cut iso3_32_10 <|
  (fitS setting half 3 17 5).cut iso3_32_11 <|
  (fitS setting half 3 17 5).cut iso3_32_12 <|
  (fitS setting half 3 17 5).cut iso3_32_13 <|
  (fitS setting half 3 17 5).stop iso3_32_14
theorem iso3_33_at_122_dead : IsolatedDead 3 39 13 [122] 0 :=
  (fitS setting half 3 17 39).cut iso3_33_3 <|
  (fitS setting half 3 17 39).cut iso3_33_4 <|
  (fitS setting half 3 17 39).stop iso3_33_5
theorem iso3_33 : IsolatedDead 3 39 14 [] 0 :=
  (fitS setting half 3 17 39).cut iso3_33_1 <|
  (fitS setting half 3 17 39).cut iso3_33_2 <|
  (fitS setting half 3 17 39).point (path := []) iso3_33_at_122_dead <|
  (fitS setting half 3 17 39).cut iso3_33_6 <|
  (fitS setting half 3 17 39).cut iso3_33_7 <|
  (fitS setting half 3 17 39).cut iso3_33_8 <|
  (fitS setting half 3 17 39).cut iso3_33_9 <|
  (fitS setting half 3 17 39).stop iso3_33_10
theorem iso3_34 : IsolatedDead 3 50 14 [] 0 :=
  (fitS setting half 3 17 50).cut iso3_34_1 <|
  (fitS setting half 3 17 50).stop iso3_34_2
theorem iso3_35 : IsolatedDead 3 2 14 [] 0 :=
  (fitS setting half 3 17 2).cut iso3_35_1 <|
  (fitS setting half 3 17 2).stop iso3_35_2
theorem iso3_36 : IsolatedDead 3 38 14 [] 0 :=
  (fitS setting half 3 17 38).cut iso3_36_1 <|
  (fitS setting half 3 17 38).cut iso3_36_2 <|
  (fitS setting half 3 17 38).stop iso3_36_3
theorem iso3_37 : IsolatedDead 3 212 14 [] 0 :=
  (fitS setting half 3 17 212).cut iso3_37_1 <|
  (fitS setting half 3 17 212).cut iso3_37_2 <|
  (fitS setting half 3 17 212).stop iso3_37_3
theorem iso3_38 : IsolatedDead 3 232 14 [] 0 :=
  (fitS setting half 3 17 232).cut iso3_38_1 <|
  (fitS setting half 3 17 232).stop iso3_38_2
theorem iso3_39 : IsolatedDead 3 89 14 [] 0 :=
  (fitS setting half 3 17 89).cut iso3_39_1 <|
  (fitS setting half 3 17 89).stop iso3_39_2
theorem iso3_40 : IsolatedDead 3 7 14 [] 0 :=
  (fitS setting half 3 17 7).cut iso3_40_1 <|
  (fitS setting half 3 17 7).stop iso3_40_2
theorem iso3_41 : IsolatedDead 3 23 14 [] 0 :=
  (fitS setting half 3 17 23).cut iso3_41_1 <|
  (fitS setting half 3 17 23).stop iso3_41_2
theorem iso3_42 : IsolatedDead 3 101 14 [] 0 :=
  (fitS setting half 3 17 101).cut iso3_42_1 <|
  (fitS setting half 3 17 101).stop iso3_42_2
theorem iso3_43 : IsolatedDead 3 31 14 [] 0 :=
  (fitS setting half 3 17 31).cut iso3_43_1 <|
  (fitS setting half 3 17 31).stop iso3_43_2
theorem iso3_44 : IsolatedDead 3 24 14 [] 0 :=
  (fitS setting half 3 17 24).cut iso3_44_1 <|
  (fitS setting half 3 17 24).stop iso3_44_2
theorem iso3_45 : IsolatedDead 3 92 14 [] 0 :=
  (fitS setting half 3 17 92).cut iso3_45_1 <|
  (fitS setting half 3 17 92).stop iso3_45_2
theorem iso3_46 : IsolatedDead 3 99 14 [] 0 :=
  (fitS setting half 3 17 99).cut iso3_46_1 <|
  (fitS setting half 3 17 99).stop iso3_46_2
theorem iso3_47 : IsolatedDead 3 122 14 [] 0 :=
  (fitS setting half 3 17 122).cut iso3_47_1 <|
  (fitS setting half 3 17 122).stop iso3_47_2
theorem iso3_48 : IsolatedDead 3 169 14 [] 0 :=
  (fitS setting half 3 17 169).cut iso3_48_1 <|
  (fitS setting half 3 17 169).stop iso3_48_2
theorem iso3_49 : IsolatedDead 3 26 14 [] 0 :=
  (fitS setting half 3 17 26).cut iso3_49_1 <|
  (fitS setting half 3 17 26).stop iso3_49_2
theorem iso3_50 : IsolatedDead 3 6 14 [] 0 :=
  (fitS setting half 3 17 6).cut iso3_50_1 <|
  (fitS setting half 3 17 6).stop iso3_50_2
theorem iso3_51 : IsolatedDead 3 30 14 [] 0 :=
  (fitS setting half 3 17 30).cut iso3_51_1 <|
  (fitS setting half 3 17 30).stop iso3_51_2
theorem iso3_52 : IsolatedDead 3 53 14 [] 0 :=
  (fitS setting half 3 17 53).cut iso3_52_1 <|
  (fitS setting half 3 17 53).stop iso3_52_2
theorem iso3_53 : IsolatedDead 3 289 14 [] 0 :=
  (fitS setting half 3 17 289).cut iso3_53_1 <|
  (fitS setting half 3 17 289).stop iso3_53_2
theorem iso3_54 : IsolatedDead 3 293 14 [] 0 :=
  (fitS setting half 3 17 293).cut iso3_54_1 <|
  (fitS setting half 3 17 293).stop iso3_54_2
theorem iso3_55 : IsolatedDead 3 16 14 [] 0 :=
  (fitS setting half 3 17 16).cut iso3_55_1 <|
  (fitS setting half 3 17 16).stop iso3_55_2
theorem iso3_56 : IsolatedDead 3 61 14 [] 0 :=
  (fitS setting half 3 17 61).cut iso3_56_1 <|
  (fitS setting half 3 17 61).stop iso3_56_2
theorem clique_at_1_dead : CliqueDead 10 [1] 0 :=
  (goodK setting).cut clique_2 <|
  (goodK setting).cut clique_3 <|
  (goodK setting).cut clique_4 <|
  (goodK setting).cut clique_5 <|
  (goodK setting).cut clique_6 <|
  (goodK setting).cut clique_7 <|
  (goodK setting).cut clique_8 <|
  (goodK setting).cut clique_9 <|
  (goodK setting).cut clique_10 <|
  (goodK setting).cut clique_11 <|
  (goodK setting).cut clique_12 <|
  (goodK setting).cut clique_13 <|
  (goodK setting).cut clique_14 <|
  (goodK setting).cut clique_15 <|
  (goodK setting).cut clique_16 <|
  (goodK setting).cut clique_17 <|
  (goodK setting).cut clique_18 <|
  (goodK setting).cut clique_19 <|
  (goodK setting).cut clique_20 <|
  (goodK setting).stop clique_21
theorem clique_at_2_dead : CliqueDead 10 [2] 0 :=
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
  (goodK setting).stop clique_34
theorem clique_at_4_dead : CliqueDead 10 [4] 0 :=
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
  (goodK setting).stop clique_51
theorem clique_at_5_dead : CliqueDead 10 [5] 0 :=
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
theorem clique_at_6_dead : CliqueDead 10 [6] 0 :=
  (goodK setting).cut clique_63 <|
  (goodK setting).cut clique_64 <|
  (goodK setting).cut clique_65 <|
  (goodK setting).cut clique_66 <|
  (goodK setting).cut clique_67 <|
  (goodK setting).cut clique_68 <|
  (goodK setting).cut clique_69 <|
  (goodK setting).cut clique_70 <|
  (goodK setting).cut clique_71 <|
  (goodK setting).cut clique_72 <|
  (goodK setting).cut clique_73 <|
  (goodK setting).stop clique_74
theorem clique_at_7_dead : CliqueDead 10 [7] 0 :=
  (goodK setting).cut clique_75 <|
  (goodK setting).cut clique_76 <|
  (goodK setting).cut clique_77 <|
  (goodK setting).cut clique_78 <|
  (goodK setting).cut clique_79 <|
  (goodK setting).cut clique_80 <|
  (goodK setting).cut clique_81 <|
  (goodK setting).cut clique_82 <|
  (goodK setting).cut clique_83 <|
  (goodK setting).cut clique_84 <|
  (goodK setting).stop clique_85
theorem clique_at_10_dead : CliqueDead 10 [10] 0 :=
  (goodK setting).cut clique_87 <|
  (goodK setting).cut clique_88 <|
  (goodK setting).cut clique_89 <|
  (goodK setting).cut clique_90 <|
  (goodK setting).cut clique_91 <|
  (goodK setting).cut clique_92 <|
  (goodK setting).cut clique_93 <|
  (goodK setting).cut clique_94 <|
  (goodK setting).cut clique_95 <|
  (goodK setting).cut clique_96 <|
  (goodK setting).cut clique_97 <|
  (goodK setting).stop clique_98
theorem clique_at_11_dead : CliqueDead 10 [11] 0 :=
  (goodK setting).cut clique_99 <|
  (goodK setting).cut clique_100 <|
  (goodK setting).cut clique_101 <|
  (goodK setting).cut clique_102 <|
  (goodK setting).cut clique_103 <|
  (goodK setting).cut clique_104 <|
  (goodK setting).cut clique_105 <|
  (goodK setting).cut clique_106 <|
  (goodK setting).cut clique_107 <|
  (goodK setting).cut clique_108 <|
  (goodK setting).cut clique_109 <|
  (goodK setting).cut clique_110 <|
  (goodK setting).cut clique_111 <|
  (goodK setting).cut clique_112 <|
  (goodK setting).stop clique_113
theorem clique_at_12_dead : CliqueDead 10 [12] 0 :=
  (goodK setting).cut clique_114 <|
  (goodK setting).cut clique_115 <|
  (goodK setting).cut clique_116 <|
  (goodK setting).cut clique_117 <|
  (goodK setting).cut clique_118 <|
  (goodK setting).cut clique_119 <|
  (goodK setting).cut clique_120 <|
  (goodK setting).cut clique_121 <|
  (goodK setting).cut clique_122 <|
  (goodK setting).cut clique_123 <|
  (goodK setting).cut clique_124 <|
  (goodK setting).cut clique_125 <|
  (goodK setting).cut clique_126 <|
  (goodK setting).stop clique_127
theorem clique_at_14_dead : CliqueDead 10 [14] 0 :=
  (goodK setting).cut clique_129 <|
  (goodK setting).cut clique_130 <|
  (goodK setting).cut clique_131 <|
  (goodK setting).cut clique_132 <|
  (goodK setting).cut clique_133 <|
  (goodK setting).cut clique_134 <|
  (goodK setting).cut clique_135 <|
  (goodK setting).cut clique_136 <|
  (goodK setting).cut clique_137 <|
  (goodK setting).cut clique_138 <|
  (goodK setting).stop clique_139
theorem clique_at_15_dead : CliqueDead 10 [15] 0 :=
  (goodK setting).cut clique_140 <|
  (goodK setting).cut clique_141 <|
  (goodK setting).cut clique_142 <|
  (goodK setting).cut clique_143 <|
  (goodK setting).cut clique_144 <|
  (goodK setting).cut clique_145 <|
  (goodK setting).cut clique_146 <|
  (goodK setting).cut clique_147 <|
  (goodK setting).cut clique_148 <|
  (goodK setting).stop clique_149
theorem clique_at_16_dead : CliqueDead 10 [16] 0 :=
  (goodK setting).cut clique_150 <|
  (goodK setting).cut clique_151 <|
  (goodK setting).cut clique_152 <|
  (goodK setting).cut clique_153 <|
  (goodK setting).cut clique_154 <|
  (goodK setting).cut clique_155 <|
  (goodK setting).cut clique_156 <|
  (goodK setting).stop clique_157
theorem clique_at_18_dead : CliqueDead 10 [18] 0 :=
  (goodK setting).cut clique_159 <|
  (goodK setting).cut clique_160 <|
  (goodK setting).cut clique_161 <|
  (goodK setting).cut clique_162 <|
  (goodK setting).cut clique_163 <|
  (goodK setting).cut clique_164 <|
  (goodK setting).cut clique_165 <|
  (goodK setting).cut clique_166 <|
  (goodK setting).cut clique_167 <|
  (goodK setting).cut clique_168 <|
  (goodK setting).cut clique_169 <|
  (goodK setting).cut clique_170 <|
  (goodK setting).cut clique_171 <|
  (goodK setting).stop clique_172
theorem clique_at_19_dead : CliqueDead 10 [19] 0 :=
  (goodK setting).cut clique_173 <|
  (goodK setting).cut clique_174 <|
  (goodK setting).cut clique_175 <|
  (goodK setting).cut clique_176 <|
  (goodK setting).cut clique_177 <|
  (goodK setting).cut clique_178 <|
  (goodK setting).cut clique_179 <|
  (goodK setting).cut clique_180 <|
  (goodK setting).cut clique_181 <|
  (goodK setting).cut clique_182 <|
  (goodK setting).stop clique_183
theorem clique_at_23_dead : CliqueDead 10 [23] 0 :=
  (goodK setting).cut clique_185 <|
  (goodK setting).cut clique_186 <|
  (goodK setting).cut clique_187 <|
  (goodK setting).cut clique_188 <|
  (goodK setting).cut clique_189 <|
  (goodK setting).cut clique_190 <|
  (goodK setting).cut clique_191 <|
  (goodK setting).cut clique_192 <|
  (goodK setting).cut clique_193 <|
  (goodK setting).cut clique_194 <|
  (goodK setting).stop clique_195
theorem clique_at_24_dead : CliqueDead 10 [24] 0 :=
  (goodK setting).cut clique_196 <|
  (goodK setting).cut clique_197 <|
  (goodK setting).cut clique_198 <|
  (goodK setting).cut clique_199 <|
  (goodK setting).cut clique_200 <|
  (goodK setting).cut clique_201 <|
  (goodK setting).cut clique_202 <|
  (goodK setting).cut clique_203 <|
  (goodK setting).cut clique_204 <|
  (goodK setting).cut clique_205 <|
  (goodK setting).stop clique_206
theorem clique_at_25_dead : CliqueDead 10 [25] 0 :=
  (goodK setting).cut clique_207 <|
  (goodK setting).cut clique_208 <|
  (goodK setting).cut clique_209 <|
  (goodK setting).cut clique_210 <|
  (goodK setting).cut clique_211 <|
  (goodK setting).cut clique_212 <|
  (goodK setting).cut clique_213 <|
  (goodK setting).cut clique_214 <|
  (goodK setting).cut clique_215 <|
  (goodK setting).stop clique_216
theorem clique_at_26_dead : CliqueDead 10 [26] 0 :=
  (goodK setting).cut clique_217 <|
  (goodK setting).cut clique_218 <|
  (goodK setting).cut clique_219 <|
  (goodK setting).cut clique_220 <|
  (goodK setting).cut clique_221 <|
  (goodK setting).cut clique_222 <|
  (goodK setting).cut clique_223 <|
  (goodK setting).cut clique_224 <|
  (goodK setting).stop clique_225
theorem clique_at_29_dead : CliqueDead 10 [29] 0 :=
  (goodK setting).cut clique_227 <|
  (goodK setting).cut clique_228 <|
  (goodK setting).cut clique_229 <|
  (goodK setting).cut clique_230 <|
  (goodK setting).cut clique_231 <|
  (goodK setting).cut clique_232 <|
  (goodK setting).cut clique_233 <|
  (goodK setting).cut clique_234 <|
  (goodK setting).cut clique_235 <|
  (goodK setting).cut clique_236 <|
  (goodK setting).cut clique_237 <|
  (goodK setting).stop clique_238
theorem clique_at_30_dead : CliqueDead 10 [30] 0 :=
  (goodK setting).cut clique_239 <|
  (goodK setting).cut clique_240 <|
  (goodK setting).cut clique_241 <|
  (goodK setting).cut clique_242 <|
  (goodK setting).cut clique_243 <|
  (goodK setting).cut clique_244 <|
  (goodK setting).stop clique_245
theorem clique_at_31_dead : CliqueDead 10 [31] 0 :=
  (goodK setting).cut clique_246 <|
  (goodK setting).cut clique_247 <|
  (goodK setting).cut clique_248 <|
  (goodK setting).cut clique_249 <|
  (goodK setting).cut clique_250 <|
  (goodK setting).cut clique_251 <|
  (goodK setting).cut clique_252 <|
  (goodK setting).cut clique_253 <|
  (goodK setting).cut clique_254 <|
  (goodK setting).stop clique_255
theorem clique_at_33_dead : CliqueDead 10 [33] 0 :=
  (goodK setting).cut clique_257 <|
  (goodK setting).cut clique_258 <|
  (goodK setting).cut clique_259 <|
  (goodK setting).cut clique_260 <|
  (goodK setting).cut clique_261 <|
  (goodK setting).cut clique_262 <|
  (goodK setting).cut clique_263 <|
  (goodK setting).cut clique_264 <|
  (goodK setting).cut clique_265 <|
  (goodK setting).cut clique_266 <|
  (goodK setting).cut clique_267 <|
  (goodK setting).stop clique_268
theorem clique_at_34_dead : CliqueDead 10 [34] 0 :=
  (goodK setting).cut clique_269 <|
  (goodK setting).cut clique_270 <|
  (goodK setting).cut clique_271 <|
  (goodK setting).cut clique_272 <|
  (goodK setting).cut clique_273 <|
  (goodK setting).cut clique_274 <|
  (goodK setting).cut clique_275 <|
  (goodK setting).cut clique_276 <|
  (goodK setting).cut clique_277 <|
  (goodK setting).cut clique_278 <|
  (goodK setting).stop clique_279
theorem clique_at_35_dead : CliqueDead 10 [35] 0 :=
  (goodK setting).cut clique_280 <|
  (goodK setting).cut clique_281 <|
  (goodK setting).cut clique_282 <|
  (goodK setting).cut clique_283 <|
  (goodK setting).cut clique_284 <|
  (goodK setting).cut clique_285 <|
  (goodK setting).cut clique_286 <|
  (goodK setting).stop clique_287
theorem clique_at_38_dead : CliqueDead 10 [38] 0 :=
  (goodK setting).cut clique_289 <|
  (goodK setting).cut clique_290 <|
  (goodK setting).cut clique_291 <|
  (goodK setting).cut clique_292 <|
  (goodK setting).cut clique_293 <|
  (goodK setting).cut clique_294 <|
  (goodK setting).cut clique_295 <|
  (goodK setting).cut clique_296 <|
  (goodK setting).stop clique_297
theorem clique_at_39_dead : CliqueDead 10 [39] 0 :=
  (goodK setting).cut clique_298 <|
  (goodK setting).cut clique_299 <|
  (goodK setting).cut clique_300 <|
  (goodK setting).cut clique_301 <|
  (goodK setting).cut clique_302 <|
  (goodK setting).cut clique_303 <|
  (goodK setting).cut clique_304 <|
  (goodK setting).stop clique_305
theorem clique_at_40_dead : CliqueDead 10 [40] 0 :=
  (goodK setting).cut clique_306 <|
  (goodK setting).cut clique_307 <|
  (goodK setting).cut clique_308 <|
  (goodK setting).cut clique_309 <|
  (goodK setting).cut clique_310 <|
  (goodK setting).cut clique_311 <|
  (goodK setting).cut clique_312 <|
  (goodK setting).cut clique_313 <|
  (goodK setting).cut clique_314 <|
  (goodK setting).stop clique_315
theorem clique_at_43_dead : CliqueDead 10 [43] 0 :=
  (goodK setting).cut clique_317 <|
  (goodK setting).cut clique_318 <|
  (goodK setting).cut clique_319 <|
  (goodK setting).cut clique_320 <|
  (goodK setting).cut clique_321 <|
  (goodK setting).cut clique_322 <|
  (goodK setting).cut clique_323 <|
  (goodK setting).stop clique_324
theorem clique_at_44_dead : CliqueDead 10 [44] 0 :=
  (goodK setting).cut clique_325 <|
  (goodK setting).cut clique_326 <|
  (goodK setting).cut clique_327 <|
  (goodK setting).cut clique_328 <|
  (goodK setting).cut clique_329 <|
  (goodK setting).cut clique_330 <|
  (goodK setting).cut clique_331 <|
  (goodK setting).stop clique_332
theorem clique_at_50_dead : CliqueDead 10 [50] 0 :=
  (goodK setting).cut clique_334 <|
  (goodK setting).cut clique_335 <|
  (goodK setting).cut clique_336 <|
  (goodK setting).cut clique_337 <|
  (goodK setting).cut clique_338 <|
  (goodK setting).cut clique_339 <|
  (goodK setting).cut clique_340 <|
  (goodK setting).cut clique_341 <|
  (goodK setting).cut clique_342 <|
  (goodK setting).stop clique_343
theorem clique_at_51_dead : CliqueDead 10 [51] 0 :=
  (goodK setting).cut clique_344 <|
  (goodK setting).cut clique_345 <|
  (goodK setting).cut clique_346 <|
  (goodK setting).cut clique_347 <|
  (goodK setting).cut clique_348 <|
  (goodK setting).cut clique_349 <|
  (goodK setting).cut clique_350 <|
  (goodK setting).cut clique_351 <|
  (goodK setting).cut clique_352 <|
  (goodK setting).stop clique_353
theorem clique_at_52_dead : CliqueDead 10 [52] 0 :=
  (goodK setting).cut clique_354 <|
  (goodK setting).cut clique_355 <|
  (goodK setting).cut clique_356 <|
  (goodK setting).cut clique_357 <|
  (goodK setting).cut clique_358 <|
  (goodK setting).cut clique_359 <|
  (goodK setting).cut clique_360 <|
  (goodK setting).cut clique_361 <|
  (goodK setting).cut clique_362 <|
  (goodK setting).cut clique_363 <|
  (goodK setting).cut clique_364 <|
  (goodK setting).stop clique_365
theorem clique_at_53_dead : CliqueDead 10 [53] 0 :=
  (goodK setting).cut clique_366 <|
  (goodK setting).cut clique_367 <|
  (goodK setting).cut clique_368 <|
  (goodK setting).cut clique_369 <|
  (goodK setting).cut clique_370 <|
  (goodK setting).cut clique_371 <|
  (goodK setting).stop clique_372
theorem clique_at_61_dead : CliqueDead 10 [61] 0 :=
  (goodK setting).cut clique_374 <|
  (goodK setting).cut clique_375 <|
  (goodK setting).cut clique_376 <|
  (goodK setting).cut clique_377 <|
  (goodK setting).cut clique_378 <|
  (goodK setting).cut clique_379 <|
  (goodK setting).cut clique_380 <|
  (goodK setting).stop clique_381
theorem clique_at_63_dead : CliqueDead 10 [63] 0 :=
  (goodK setting).cut clique_383 <|
  (goodK setting).cut clique_384 <|
  (goodK setting).cut clique_385 <|
  (goodK setting).cut clique_386 <|
  (goodK setting).cut clique_387 <|
  (goodK setting).cut clique_388 <|
  (goodK setting).cut clique_389 <|
  (goodK setting).cut clique_390 <|
  (goodK setting).stop clique_391
theorem clique_at_64_dead : CliqueDead 10 [64] 0 :=
  (goodK setting).cut clique_392 <|
  (goodK setting).cut clique_393 <|
  (goodK setting).cut clique_394 <|
  (goodK setting).cut clique_395 <|
  (goodK setting).cut clique_396 <|
  (goodK setting).cut clique_397 <|
  (goodK setting).cut clique_398 <|
  (goodK setting).stop clique_399
theorem clique_at_68_dead : CliqueDead 10 [68] 0 :=
  (goodK setting).cut clique_401 <|
  (goodK setting).cut clique_402 <|
  (goodK setting).cut clique_403 <|
  (goodK setting).cut clique_404 <|
  (goodK setting).cut clique_405 <|
  (goodK setting).cut clique_406 <|
  (goodK setting).cut clique_407 <|
  (goodK setting).stop clique_408
theorem clique_at_70_dead : CliqueDead 10 [70] 0 :=
  (goodK setting).cut clique_410 <|
  (goodK setting).cut clique_411 <|
  (goodK setting).cut clique_412 <|
  (goodK setting).cut clique_413 <|
  (goodK setting).cut clique_414 <|
  (goodK setting).cut clique_415 <|
  (goodK setting).cut clique_416 <|
  (goodK setting).cut clique_417 <|
  (goodK setting).stop clique_418
theorem clique_at_71_dead : CliqueDead 10 [71] 0 :=
  (goodK setting).cut clique_419 <|
  (goodK setting).cut clique_420 <|
  (goodK setting).cut clique_421 <|
  (goodK setting).cut clique_422 <|
  (goodK setting).cut clique_423 <|
  (goodK setting).cut clique_424 <|
  (goodK setting).cut clique_425 <|
  (goodK setting).cut clique_426 <|
  (goodK setting).cut clique_427 <|
  (goodK setting).cut clique_428 <|
  (goodK setting).stop clique_429
theorem clique_at_73_dead : CliqueDead 10 [73] 0 :=
  (goodK setting).cut clique_431 <|
  (goodK setting).cut clique_432 <|
  (goodK setting).cut clique_433 <|
  (goodK setting).cut clique_434 <|
  (goodK setting).cut clique_435 <|
  (goodK setting).cut clique_436 <|
  (goodK setting).cut clique_437 <|
  (goodK setting).cut clique_438 <|
  (goodK setting).stop clique_439
theorem clique_at_74_dead : CliqueDead 10 [74] 0 :=
  (goodK setting).cut clique_440 <|
  (goodK setting).cut clique_441 <|
  (goodK setting).cut clique_442 <|
  (goodK setting).cut clique_443 <|
  (goodK setting).cut clique_444 <|
  (goodK setting).cut clique_445 <|
  (goodK setting).cut clique_446 <|
  (goodK setting).stop clique_447
theorem clique_at_75_dead : CliqueDead 10 [75] 0 :=
  (goodK setting).cut clique_448 <|
  (goodK setting).cut clique_449 <|
  (goodK setting).cut clique_450 <|
  (goodK setting).cut clique_451 <|
  (goodK setting).cut clique_452 <|
  (goodK setting).cut clique_453 <|
  (goodK setting).stop clique_454
theorem clique_at_78_dead : CliqueDead 10 [78] 0 :=
  (goodK setting).cut clique_456 <|
  (goodK setting).cut clique_457 <|
  (goodK setting).cut clique_458 <|
  (goodK setting).cut clique_459 <|
  (goodK setting).cut clique_460 <|
  (goodK setting).stop clique_461
theorem clique_at_81_dead : CliqueDead 10 [81] 0 :=
  (goodK setting).cut clique_463 <|
  (goodK setting).cut clique_464 <|
  (goodK setting).cut clique_465 <|
  (goodK setting).cut clique_466 <|
  (goodK setting).cut clique_467 <|
  (goodK setting).cut clique_468 <|
  (goodK setting).cut clique_469 <|
  (goodK setting).cut clique_470 <|
  (goodK setting).stop clique_471
theorem clique_at_83_dead : CliqueDead 10 [83] 0 :=
  (goodK setting).cut clique_473 <|
  (goodK setting).cut clique_474 <|
  (goodK setting).cut clique_475 <|
  (goodK setting).cut clique_476 <|
  (goodK setting).cut clique_477 <|
  (goodK setting).cut clique_478 <|
  (goodK setting).cut clique_479 <|
  (goodK setting).stop clique_480
theorem clique_at_84_dead : CliqueDead 10 [84] 0 :=
  (goodK setting).cut clique_481 <|
  (goodK setting).cut clique_482 <|
  (goodK setting).cut clique_483 <|
  (goodK setting).cut clique_484 <|
  (goodK setting).cut clique_485 <|
  (goodK setting).cut clique_486 <|
  (goodK setting).stop clique_487
theorem clique_at_86_dead : CliqueDead 10 [86] 0 :=
  (goodK setting).cut clique_489 <|
  (goodK setting).cut clique_490 <|
  (goodK setting).cut clique_491 <|
  (goodK setting).cut clique_492 <|
  (goodK setting).cut clique_493 <|
  (goodK setting).stop clique_494
theorem clique_at_88_dead : CliqueDead 10 [88] 0 :=
  (goodK setting).cut clique_496 <|
  (goodK setting).cut clique_497 <|
  (goodK setting).cut clique_498 <|
  (goodK setting).cut clique_499 <|
  (goodK setting).cut clique_500 <|
  (goodK setting).stop clique_501
theorem clique_at_89_dead : CliqueDead 10 [89] 0 :=
  (goodK setting).cut clique_502 <|
  (goodK setting).cut clique_503 <|
  (goodK setting).cut clique_504 <|
  (goodK setting).cut clique_505 <|
  (goodK setting).cut clique_506 <|
  (goodK setting).stop clique_507
theorem clique_at_90_dead : CliqueDead 10 [90] 0 :=
  (goodK setting).cut clique_508 <|
  (goodK setting).cut clique_509 <|
  (goodK setting).cut clique_510 <|
  (goodK setting).cut clique_511 <|
  (goodK setting).cut clique_512 <|
  (goodK setting).cut clique_513 <|
  (goodK setting).stop clique_514
theorem clique_at_91_dead : CliqueDead 10 [91] 0 :=
  (goodK setting).cut clique_515 <|
  (goodK setting).cut clique_516 <|
  (goodK setting).cut clique_517 <|
  (goodK setting).cut clique_518 <|
  (goodK setting).cut clique_519 <|
  (goodK setting).cut clique_520 <|
  (goodK setting).cut clique_521 <|
  (goodK setting).cut clique_522 <|
  (goodK setting).stop clique_523
theorem clique_at_92_dead : CliqueDead 10 [92] 0 :=
  (goodK setting).cut clique_524 <|
  (goodK setting).cut clique_525 <|
  (goodK setting).cut clique_526 <|
  (goodK setting).cut clique_527 <|
  (goodK setting).cut clique_528 <|
  (goodK setting).stop clique_529
theorem clique_at_96_dead : CliqueDead 10 [96] 0 :=
  (goodK setting).cut clique_531 <|
  (goodK setting).cut clique_532 <|
  (goodK setting).cut clique_533 <|
  (goodK setting).cut clique_534 <|
  (goodK setting).stop clique_535
theorem clique_at_99_dead : CliqueDead 10 [99] 0 :=
  (goodK setting).cut clique_537 <|
  (goodK setting).cut clique_538 <|
  (goodK setting).cut clique_539 <|
  (goodK setting).cut clique_540 <|
  (goodK setting).cut clique_541 <|
  (goodK setting).stop clique_542
theorem clique_at_100_dead : CliqueDead 10 [100] 0 :=
  (goodK setting).cut clique_543 <|
  (goodK setting).cut clique_544 <|
  (goodK setting).cut clique_545 <|
  (goodK setting).cut clique_546 <|
  (goodK setting).cut clique_547 <|
  (goodK setting).stop clique_548
theorem clique_at_101_dead : CliqueDead 10 [101] 0 :=
  (goodK setting).cut clique_549 <|
  (goodK setting).cut clique_550 <|
  (goodK setting).cut clique_551 <|
  (goodK setting).cut clique_552 <|
  (goodK setting).stop clique_553
theorem clique_at_102_dead : CliqueDead 10 [102] 0 :=
  (goodK setting).cut clique_554 <|
  (goodK setting).cut clique_555 <|
  (goodK setting).cut clique_556 <|
  (goodK setting).cut clique_557 <|
  (goodK setting).cut clique_558 <|
  (goodK setting).stop clique_559
theorem clique_at_104_dead : CliqueDead 10 [104] 0 :=
  (goodK setting).cut clique_561 <|
  (goodK setting).cut clique_562 <|
  (goodK setting).cut clique_563 <|
  (goodK setting).cut clique_564 <|
  (goodK setting).stop clique_565
theorem clique_at_105_dead : CliqueDead 10 [105] 0 :=
  (goodK setting).cut clique_566 <|
  (goodK setting).cut clique_567 <|
  (goodK setting).cut clique_568 <|
  (goodK setting).cut clique_569 <|
  (goodK setting).cut clique_570 <|
  (goodK setting).cut clique_571 <|
  (goodK setting).stop clique_572
theorem clique_at_106_dead : CliqueDead 10 [106] 0 :=
  (goodK setting).cut clique_573 <|
  (goodK setting).cut clique_574 <|
  (goodK setting).cut clique_575 <|
  (goodK setting).cut clique_576 <|
  (goodK setting).stop clique_577
theorem clique_at_107_dead : CliqueDead 10 [107] 0 :=
  (goodK setting).cut clique_578 <|
  (goodK setting).cut clique_579 <|
  (goodK setting).cut clique_580 <|
  (goodK setting).cut clique_581 <|
  (goodK setting).cut clique_582 <|
  (goodK setting).stop clique_583
theorem clique_at_108_dead : CliqueDead 10 [108] 0 :=
  (goodK setting).cut clique_584 <|
  (goodK setting).cut clique_585 <|
  (goodK setting).cut clique_586 <|
  (goodK setting).cut clique_587 <|
  (goodK setting).cut clique_588 <|
  (goodK setting).stop clique_589
theorem clique_at_111_dead : CliqueDead 10 [111] 0 :=
  (goodK setting).cut clique_591 <|
  (goodK setting).cut clique_592 <|
  (goodK setting).cut clique_593 <|
  (goodK setting).cut clique_594 <|
  (goodK setting).cut clique_595 <|
  (goodK setting).stop clique_596
theorem clique_at_113_dead : CliqueDead 10 [113] 0 :=
  (goodK setting).cut clique_598 <|
  (goodK setting).cut clique_599 <|
  (goodK setting).cut clique_600 <|
  (goodK setting).cut clique_601 <|
  (goodK setting).stop clique_602
theorem clique_at_114_dead : CliqueDead 10 [114] 0 :=
  (goodK setting).cut clique_603 <|
  (goodK setting).cut clique_604 <|
  (goodK setting).cut clique_605 <|
  (goodK setting).stop clique_606
theorem clique_at_117_dead : CliqueDead 10 [117] 0 :=
  (goodK setting).cut clique_608 <|
  (goodK setting).cut clique_609 <|
  (goodK setting).cut clique_610 <|
  (goodK setting).stop clique_611
theorem clique_at_120_dead : CliqueDead 10 [120] 0 :=
  (goodK setting).cut clique_613 <|
  (goodK setting).cut clique_614 <|
  (goodK setting).cut clique_615 <|
  (goodK setting).cut clique_616 <|
  (goodK setting).cut clique_617 <|
  (goodK setting).stop clique_618
theorem clique_at_122_dead : CliqueDead 10 [122] 0 :=
  (goodK setting).cut clique_620 <|
  (goodK setting).cut clique_621 <|
  (goodK setting).cut clique_622 <|
  (goodK setting).stop clique_623
theorem clique_at_124_dead : CliqueDead 10 [124] 0 :=
  (goodK setting).cut clique_625 <|
  (goodK setting).cut clique_626 <|
  (goodK setting).cut clique_627 <|
  (goodK setting).cut clique_628 <|
  (goodK setting).stop clique_629
theorem clique_at_125_dead : CliqueDead 10 [125] 0 :=
  (goodK setting).cut clique_630 <|
  (goodK setting).cut clique_631 <|
  (goodK setting).cut clique_632 <|
  (goodK setting).cut clique_633 <|
  (goodK setting).stop clique_634
theorem clique_at_133_dead : CliqueDead 10 [133] 0 :=
  (goodK setting).cut clique_636 <|
  (goodK setting).cut clique_637 <|
  (goodK setting).cut clique_638 <|
  (goodK setting).cut clique_639 <|
  (goodK setting).cut clique_640 <|
  (goodK setting).stop clique_641
theorem clique_at_134_dead : CliqueDead 10 [134] 0 :=
  (goodK setting).cut clique_642 <|
  (goodK setting).cut clique_643 <|
  (goodK setting).cut clique_644 <|
  (goodK setting).cut clique_645 <|
  (goodK setting).stop clique_646
theorem clique_at_136_dead : CliqueDead 10 [136] 0 :=
  (goodK setting).cut clique_648 <|
  (goodK setting).cut clique_649 <|
  (goodK setting).cut clique_650 <|
  (goodK setting).stop clique_651
theorem clique_at_138_dead : CliqueDead 10 [138] 0 :=
  (goodK setting).cut clique_653 <|
  (goodK setting).cut clique_654 <|
  (goodK setting).cut clique_655 <|
  (goodK setting).cut clique_656 <|
  (goodK setting).stop clique_657
theorem clique_at_139_dead : CliqueDead 10 [139] 0 :=
  (goodK setting).cut clique_658 <|
  (goodK setting).cut clique_659 <|
  (goodK setting).stop clique_660
theorem clique_at_140_dead : CliqueDead 10 [140] 0 :=
  (goodK setting).cut clique_661 <|
  (goodK setting).cut clique_662 <|
  (goodK setting).cut clique_663 <|
  (goodK setting).stop clique_664
theorem clique_at_143_dead : CliqueDead 10 [143] 0 :=
  (goodK setting).cut clique_666 <|
  (goodK setting).cut clique_667 <|
  (goodK setting).cut clique_668 <|
  (goodK setting).stop clique_669
theorem clique_at_144_dead : CliqueDead 10 [144] 0 :=
  (goodK setting).cut clique_670 <|
  (goodK setting).cut clique_671 <|
  (goodK setting).cut clique_672 <|
  (goodK setting).stop clique_673
theorem clique_at_147_dead : CliqueDead 10 [147] 0 :=
  (goodK setting).cut clique_675 <|
  (goodK setting).cut clique_676 <|
  (goodK setting).cut clique_677 <|
  (goodK setting).cut clique_678 <|
  (goodK setting).stop clique_679
theorem clique_at_151_dead : CliqueDead 10 [151] 0 :=
  (goodK setting).cut clique_681 <|
  (goodK setting).cut clique_682 <|
  (goodK setting).cut clique_683 <|
  (goodK setting).cut clique_684 <|
  (goodK setting).stop clique_685
theorem clique_at_152_dead : CliqueDead 10 [152] 0 :=
  (goodK setting).cut clique_686 <|
  (goodK setting).cut clique_687 <|
  (goodK setting).cut clique_688 <|
  (goodK setting).stop clique_689
theorem clique_at_155_dead : CliqueDead 10 [155] 0 :=
  (goodK setting).cut clique_691 <|
  (goodK setting).cut clique_692 <|
  (goodK setting).cut clique_693 <|
  (goodK setting).cut clique_694 <|
  (goodK setting).stop clique_695
theorem clique_at_156_dead : CliqueDead 10 [156] 0 :=
  (goodK setting).cut clique_696 <|
  (goodK setting).cut clique_697 <|
  (goodK setting).cut clique_698 <|
  (goodK setting).stop clique_699
theorem clique_at_159_dead : CliqueDead 10 [159] 0 :=
  (goodK setting).cut clique_701 <|
  (goodK setting).cut clique_702 <|
  (goodK setting).cut clique_703 <|
  (goodK setting).cut clique_704 <|
  (goodK setting).stop clique_705
theorem clique_at_162_dead : CliqueDead 10 [162] 0 :=
  (goodK setting).cut clique_707 <|
  (goodK setting).cut clique_708 <|
  (goodK setting).cut clique_709 <|
  (goodK setting).cut clique_710 <|
  (goodK setting).stop clique_711
theorem clique_at_163_dead : CliqueDead 10 [163] 0 :=
  (goodK setting).cut clique_712 <|
  (goodK setting).cut clique_713 <|
  (goodK setting).cut clique_714 <|
  (goodK setting).stop clique_715
theorem clique_at_165_dead : CliqueDead 10 [165] 0 :=
  (goodK setting).cut clique_717 <|
  (goodK setting).cut clique_718 <|
  (goodK setting).cut clique_719 <|
  (goodK setting).stop clique_720
theorem clique_at_167_dead : CliqueDead 10 [167] 0 :=
  (goodK setting).cut clique_722 <|
  (goodK setting).cut clique_723 <|
  (goodK setting).cut clique_724 <|
  (goodK setting).stop clique_725
theorem clique_at_171_dead : CliqueDead 10 [171] 0 :=
  (goodK setting).cut clique_727 <|
  (goodK setting).cut clique_728 <|
  (goodK setting).cut clique_729 <|
  (goodK setting).stop clique_730
theorem clique_at_172_dead : CliqueDead 10 [172] 0 :=
  (goodK setting).cut clique_731 <|
  (goodK setting).cut clique_732 <|
  (goodK setting).stop clique_733
theorem clique_at_173_dead : CliqueDead 10 [173] 0 :=
  (goodK setting).cut clique_734 <|
  (goodK setting).cut clique_735 <|
  (goodK setting).cut clique_736 <|
  (goodK setting).stop clique_737
theorem clique_at_174_dead : CliqueDead 10 [174] 0 :=
  (goodK setting).cut clique_738 <|
  (goodK setting).cut clique_739 <|
  (goodK setting).stop clique_740
theorem clique_at_179_dead : CliqueDead 10 [179] 0 :=
  (goodK setting).cut clique_742 <|
  (goodK setting).cut clique_743 <|
  (goodK setting).cut clique_744 <|
  (goodK setting).stop clique_745
theorem clique_at_180_dead : CliqueDead 10 [180] 0 :=
  (goodK setting).cut clique_746 <|
  (goodK setting).cut clique_747 <|
  (goodK setting).cut clique_748 <|
  (goodK setting).stop clique_749
theorem clique_at_182_dead : CliqueDead 10 [182] 0 :=
  (goodK setting).cut clique_751 <|
  (goodK setting).cut clique_752 <|
  (goodK setting).cut clique_753 <|
  (goodK setting).stop clique_754
theorem clique_at_184_dead : CliqueDead 10 [184] 0 :=
  (goodK setting).cut clique_756 <|
  (goodK setting).cut clique_757 <|
  (goodK setting).cut clique_758 <|
  (goodK setting).stop clique_759
theorem clique_at_186_dead : CliqueDead 10 [186] 0 :=
  (goodK setting).cut clique_761 <|
  (goodK setting).cut clique_762 <|
  (goodK setting).stop clique_763
theorem clique_at_188_dead : CliqueDead 10 [188] 0 :=
  (goodK setting).cut clique_765 <|
  (goodK setting).cut clique_766 <|
  (goodK setting).cut clique_767 <|
  (goodK setting).stop clique_768
theorem clique_at_190_dead : CliqueDead 10 [190] 0 :=
  (goodK setting).cut clique_770 <|
  (goodK setting).cut clique_771 <|
  (goodK setting).stop clique_772
theorem clique_at_194_dead : CliqueDead 10 [194] 0 :=
  (goodK setting).cut clique_774 <|
  (goodK setting).cut clique_775 <|
  (goodK setting).stop clique_776
theorem clique_at_204_dead : CliqueDead 10 [204] 0 :=
  (goodK setting).cut clique_778 <|
  (goodK setting).cut clique_779 <|
  (goodK setting).stop clique_780
theorem clique_at_208_dead : CliqueDead 10 [208] 0 :=
  (goodK setting).cut clique_782 <|
  (goodK setting).cut clique_783 <|
  (goodK setting).cut clique_784 <|
  (goodK setting).stop clique_785
theorem clique_at_212_dead : CliqueDead 10 [212] 0 :=
  (goodK setting).cut clique_787 <|
  (goodK setting).cut clique_788 <|
  (goodK setting).stop clique_789
theorem clique_at_214_dead : CliqueDead 10 [214] 0 :=
  (goodK setting).cut clique_791 <|
  (goodK setting).cut clique_792 <|
  (goodK setting).cut clique_793 <|
  (goodK setting).stop clique_794
theorem clique_at_215_dead : CliqueDead 10 [215] 0 :=
  (goodK setting).cut clique_795 <|
  (goodK setting).cut clique_796 <|
  (goodK setting).stop clique_797
theorem clique_at_216_dead : CliqueDead 10 [216] 0 :=
  (goodK setting).cut clique_798 <|
  (goodK setting).cut clique_799 <|
  (goodK setting).stop clique_800
theorem clique_at_226_dead : CliqueDead 10 [226] 0 :=
  (goodK setting).cut clique_804 <|
  (goodK setting).cut clique_805 <|
  (goodK setting).stop clique_806
theorem clique_at_227_dead : CliqueDead 10 [227] 0 :=
  (goodK setting).cut clique_807 <|
  (goodK setting).cut clique_808 <|
  (goodK setting).stop clique_809
theorem clique_at_228_dead : CliqueDead 10 [228] 0 :=
  (goodK setting).cut clique_810 <|
  (goodK setting).cut clique_811 <|
  (goodK setting).stop clique_812
theorem clique_at_231_dead : CliqueDead 10 [231] 0 :=
  (goodK setting).cut clique_814 <|
  (goodK setting).cut clique_815 <|
  (goodK setting).cut clique_816 <|
  (goodK setting).stop clique_817
theorem clique_at_232_dead : CliqueDead 10 [232] 0 :=
  (goodK setting).cut clique_818 <|
  (goodK setting).cut clique_819 <|
  (goodK setting).stop clique_820
theorem clique_at_236_dead : CliqueDead 10 [236] 0 :=
  (goodK setting).cut clique_823 <|
  (goodK setting).cut clique_824 <|
  (goodK setting).stop clique_825
theorem clique_at_275_dead : CliqueDead 10 [275] 0 :=
  (goodK setting).cut clique_842 <|
  (goodK setting).cut clique_843 <|
  (goodK setting).stop clique_844
theorem clique_dead : CliqueDead 11 [] 0 :=
  (goodK setting).cut clique_1 <|
  (goodK setting).point (path := []) clique_at_1_dead <|
  (goodK setting).point (path := []) clique_at_2_dead <|
  (goodK setting).cut clique_35 <|
  (goodK setting).point (path := []) clique_at_4_dead <|
  (goodK setting).point (path := []) clique_at_5_dead <|
  (goodK setting).point (path := []) clique_at_6_dead <|
  (goodK setting).point (path := []) clique_at_7_dead <|
  (goodK setting).cut clique_86 <|
  (goodK setting).point (path := []) clique_at_10_dead <|
  (goodK setting).point (path := []) clique_at_11_dead <|
  (goodK setting).point (path := []) clique_at_12_dead <|
  (goodK setting).cut clique_128 <|
  (goodK setting).point (path := []) clique_at_14_dead <|
  (goodK setting).point (path := []) clique_at_15_dead <|
  (goodK setting).point (path := []) clique_at_16_dead <|
  (goodK setting).cut clique_158 <|
  (goodK setting).point (path := []) clique_at_18_dead <|
  (goodK setting).point (path := []) clique_at_19_dead <|
  (goodK setting).cut clique_184 <|
  (goodK setting).point (path := []) clique_at_23_dead <|
  (goodK setting).point (path := []) clique_at_24_dead <|
  (goodK setting).point (path := []) clique_at_25_dead <|
  (goodK setting).point (path := []) clique_at_26_dead <|
  (goodK setting).cut clique_226 <|
  (goodK setting).point (path := []) clique_at_29_dead <|
  (goodK setting).point (path := []) clique_at_30_dead <|
  (goodK setting).point (path := []) clique_at_31_dead <|
  (goodK setting).cut clique_256 <|
  (goodK setting).point (path := []) clique_at_33_dead <|
  (goodK setting).point (path := []) clique_at_34_dead <|
  (goodK setting).point (path := []) clique_at_35_dead <|
  (goodK setting).cut clique_288 <|
  (goodK setting).point (path := []) clique_at_38_dead <|
  (goodK setting).point (path := []) clique_at_39_dead <|
  (goodK setting).point (path := []) clique_at_40_dead <|
  (goodK setting).cut clique_316 <|
  (goodK setting).point (path := []) clique_at_43_dead <|
  (goodK setting).point (path := []) clique_at_44_dead <|
  (goodK setting).cut clique_333 <|
  (goodK setting).point (path := []) clique_at_50_dead <|
  (goodK setting).point (path := []) clique_at_51_dead <|
  (goodK setting).point (path := []) clique_at_52_dead <|
  (goodK setting).point (path := []) clique_at_53_dead <|
  (goodK setting).cut clique_373 <|
  (goodK setting).point (path := []) clique_at_61_dead <|
  (goodK setting).cut clique_382 <|
  (goodK setting).point (path := []) clique_at_63_dead <|
  (goodK setting).point (path := []) clique_at_64_dead <|
  (goodK setting).cut clique_400 <|
  (goodK setting).point (path := []) clique_at_68_dead <|
  (goodK setting).cut clique_409 <|
  (goodK setting).point (path := []) clique_at_70_dead <|
  (goodK setting).point (path := []) clique_at_71_dead <|
  (goodK setting).cut clique_430 <|
  (goodK setting).point (path := []) clique_at_73_dead <|
  (goodK setting).point (path := []) clique_at_74_dead <|
  (goodK setting).point (path := []) clique_at_75_dead <|
  (goodK setting).cut clique_455 <|
  (goodK setting).point (path := []) clique_at_78_dead <|
  (goodK setting).cut clique_462 <|
  (goodK setting).point (path := []) clique_at_81_dead <|
  (goodK setting).cut clique_472 <|
  (goodK setting).point (path := []) clique_at_83_dead <|
  (goodK setting).point (path := []) clique_at_84_dead <|
  (goodK setting).cut clique_488 <|
  (goodK setting).point (path := []) clique_at_86_dead <|
  (goodK setting).cut clique_495 <|
  (goodK setting).point (path := []) clique_at_88_dead <|
  (goodK setting).point (path := []) clique_at_89_dead <|
  (goodK setting).point (path := []) clique_at_90_dead <|
  (goodK setting).point (path := []) clique_at_91_dead <|
  (goodK setting).point (path := []) clique_at_92_dead <|
  (goodK setting).cut clique_530 <|
  (goodK setting).point (path := []) clique_at_96_dead <|
  (goodK setting).cut clique_536 <|
  (goodK setting).point (path := []) clique_at_99_dead <|
  (goodK setting).point (path := []) clique_at_100_dead <|
  (goodK setting).point (path := []) clique_at_101_dead <|
  (goodK setting).point (path := []) clique_at_102_dead <|
  (goodK setting).cut clique_560 <|
  (goodK setting).point (path := []) clique_at_104_dead <|
  (goodK setting).point (path := []) clique_at_105_dead <|
  (goodK setting).point (path := []) clique_at_106_dead <|
  (goodK setting).point (path := []) clique_at_107_dead <|
  (goodK setting).point (path := []) clique_at_108_dead <|
  (goodK setting).cut clique_590 <|
  (goodK setting).point (path := []) clique_at_111_dead <|
  (goodK setting).cut clique_597 <|
  (goodK setting).point (path := []) clique_at_113_dead <|
  (goodK setting).point (path := []) clique_at_114_dead <|
  (goodK setting).cut clique_607 <|
  (goodK setting).point (path := []) clique_at_117_dead <|
  (goodK setting).cut clique_612 <|
  (goodK setting).point (path := []) clique_at_120_dead <|
  (goodK setting).cut clique_619 <|
  (goodK setting).point (path := []) clique_at_122_dead <|
  (goodK setting).cut clique_624 <|
  (goodK setting).point (path := []) clique_at_124_dead <|
  (goodK setting).point (path := []) clique_at_125_dead <|
  (goodK setting).cut clique_635 <|
  (goodK setting).point (path := []) clique_at_133_dead <|
  (goodK setting).point (path := []) clique_at_134_dead <|
  (goodK setting).cut clique_647 <|
  (goodK setting).point (path := []) clique_at_136_dead <|
  (goodK setting).cut clique_652 <|
  (goodK setting).point (path := []) clique_at_138_dead <|
  (goodK setting).point (path := []) clique_at_139_dead <|
  (goodK setting).point (path := []) clique_at_140_dead <|
  (goodK setting).cut clique_665 <|
  (goodK setting).point (path := []) clique_at_143_dead <|
  (goodK setting).point (path := []) clique_at_144_dead <|
  (goodK setting).cut clique_674 <|
  (goodK setting).point (path := []) clique_at_147_dead <|
  (goodK setting).cut clique_680 <|
  (goodK setting).point (path := []) clique_at_151_dead <|
  (goodK setting).point (path := []) clique_at_152_dead <|
  (goodK setting).cut clique_690 <|
  (goodK setting).point (path := []) clique_at_155_dead <|
  (goodK setting).point (path := []) clique_at_156_dead <|
  (goodK setting).cut clique_700 <|
  (goodK setting).point (path := []) clique_at_159_dead <|
  (goodK setting).cut clique_706 <|
  (goodK setting).point (path := []) clique_at_162_dead <|
  (goodK setting).point (path := []) clique_at_163_dead <|
  (goodK setting).cut clique_716 <|
  (goodK setting).point (path := []) clique_at_165_dead <|
  (goodK setting).cut clique_721 <|
  (goodK setting).point (path := []) clique_at_167_dead <|
  (goodK setting).cut clique_726 <|
  (goodK setting).point (path := []) clique_at_171_dead <|
  (goodK setting).point (path := []) clique_at_172_dead <|
  (goodK setting).point (path := []) clique_at_173_dead <|
  (goodK setting).point (path := []) clique_at_174_dead <|
  (goodK setting).cut clique_741 <|
  (goodK setting).point (path := []) clique_at_179_dead <|
  (goodK setting).point (path := []) clique_at_180_dead <|
  (goodK setting).cut clique_750 <|
  (goodK setting).point (path := []) clique_at_182_dead <|
  (goodK setting).cut clique_755 <|
  (goodK setting).point (path := []) clique_at_184_dead <|
  (goodK setting).cut clique_760 <|
  (goodK setting).point (path := []) clique_at_186_dead <|
  (goodK setting).cut clique_764 <|
  (goodK setting).point (path := []) clique_at_188_dead <|
  (goodK setting).cut clique_769 <|
  (goodK setting).point (path := []) clique_at_190_dead <|
  (goodK setting).cut clique_773 <|
  (goodK setting).point (path := []) clique_at_194_dead <|
  (goodK setting).cut clique_777 <|
  (goodK setting).point (path := []) clique_at_204_dead <|
  (goodK setting).cut clique_781 <|
  (goodK setting).point (path := []) clique_at_208_dead <|
  (goodK setting).cut clique_786 <|
  (goodK setting).point (path := []) clique_at_212_dead <|
  (goodK setting).cut clique_790 <|
  (goodK setting).point (path := []) clique_at_214_dead <|
  (goodK setting).point (path := []) clique_at_215_dead <|
  (goodK setting).point (path := []) clique_at_216_dead <|
  (goodK setting).cut clique_801 <|
  (goodK setting).cut clique_802 <|
  (goodK setting).cut clique_803 <|
  (goodK setting).point (path := []) clique_at_226_dead <|
  (goodK setting).point (path := []) clique_at_227_dead <|
  (goodK setting).point (path := []) clique_at_228_dead <|
  (goodK setting).cut clique_813 <|
  (goodK setting).point (path := []) clique_at_231_dead <|
  (goodK setting).point (path := []) clique_at_232_dead <|
  (goodK setting).cut clique_821 <|
  (goodK setting).cut clique_822 <|
  (goodK setting).point (path := []) clique_at_236_dead <|
  (goodK setting).cut clique_826 <|
  (goodK setting).cut clique_827 <|
  (goodK setting).cut clique_828 <|
  (goodK setting).cut clique_829 <|
  (goodK setting).cut clique_830 <|
  (goodK setting).cut clique_831 <|
  (goodK setting).cut clique_832 <|
  (goodK setting).cut clique_833 <|
  (goodK setting).cut clique_834 <|
  (goodK setting).cut clique_835 <|
  (goodK setting).cut clique_836 <|
  (goodK setting).cut clique_837 <|
  (goodK setting).cut clique_838 <|
  (goodK setting).cut clique_839 <|
  (goodK setting).cut clique_840 <|
  (goodK setting).cut clique_841 <|
  (goodK setting).point (path := []) clique_at_275_dead <|
  (goodK setting).cut clique_845 <|
  (goodK setting).cut clique_846 <|
  (goodK setting).cut clique_847 <|
  (goodK setting).cut clique_848 <|
  (goodK setting).cut clique_849 <|
  (goodK setting).cut clique_850 <|
  (goodK setting).cut clique_851 <|
  (goodK setting).cut clique_852 <|
  (goodK setting).cut clique_853 <|
  (goodK setting).cut clique_854 <|
  (goodK setting).cut clique_855 <|
  (goodK setting).cut clique_856 <|
  (goodK setting).cut clique_857 <|
  (goodK setting).cut clique_858 <|
  (goodK setting).cut clique_859 <|
  (goodK setting).cut clique_860 <|
  (goodK setting).cut clique_861 <|
  (goodK setting).cut clique_862 <|
  (goodK setting).cut clique_863 <|
  (goodK setting).cut clique_864 <|
  (goodK setting).cut clique_865 <|
  (goodK setting).cut clique_866 <|
  (goodK setting).cut clique_867 <|
  (goodK setting).cut clique_868 <|
  (goodK setting).cut clique_869 <|
  (goodK setting).cut clique_870 <|
  (goodK setting).cut clique_871 <|
  (goodK setting).cut clique_872 <|
  (goodK setting).cut clique_873 <|
  (goodK setting).cut clique_874 <|
  (goodK setting).cut clique_875 <|
  (goodK setting).cut clique_876 <|
  (goodK setting).cut clique_877 <|
  (goodK setting).cut clique_878 <|
  (goodK setting).stop clique_879
theorem pair_0 : NextPairDead 223 15 [] 0 :=
  (goodQ setting half2 223).cutY pair_0_1 <|
  (goodQ setting half2 223).cutY pair_0_2 <|
  (goodQ setting half2 223).cutY pair_0_3 <|
  (goodQ setting half2 223).cutY pair_0_4 <|
  (goodQ setting half2 223).cutY pair_0_5 <|
  (goodQ setting half2 223).cutY pair_0_6 <|
  (goodQ setting half2 223).cutY pair_0_7 <|
  (goodQ setting half2 223).cutY pair_0_8 <|
  (goodQ setting half2 223).cutY pair_0_9 <|
  ColdY.none
theorem pair_1 : NextPairDead 139 15 [] 0 :=
  (goodQ setting half2 139).cutY pair_1_1 <|
  (goodQ setting half2 139).cutY pair_1_2 <|
  (goodQ setting half2 139).cutY pair_1_3 <|
  (goodQ setting half2 139).cutY pair_1_4 <|
  (goodQ setting half2 139).cutY pair_1_5 <|
  (goodQ setting half2 139).cutY pair_1_6 <|
  (goodQ setting half2 139).cutY pair_1_7 <|
  (goodQ setting half2 139).cutY pair_1_8 <|
  (goodQ setting half2 139).cutY pair_1_9 <|
  ColdY.none
theorem pair_2 : NextPairDead 53 15 [] 0 :=
  (goodQ setting half2 53).cutY pair_2_1 <|
  (goodQ setting half2 53).cutY pair_2_2 <|
  (goodQ setting half2 53).cutY pair_2_3 <|
  (goodQ setting half2 53).cutY pair_2_4 <|
  (goodQ setting half2 53).cutY pair_2_5 <|
  (goodQ setting half2 53).cutY pair_2_6 <|
  (goodQ setting half2 53).cutY pair_2_7 <|
  (goodQ setting half2 53).cutY pair_2_8 <|
  (goodQ setting half2 53).cutY pair_2_9 <|
  ColdY.none
theorem pair_3 : NextPairDead 61 15 [] 0 :=
  (goodQ setting half2 61).cutY pair_3_1 <|
  (goodQ setting half2 61).cutY pair_3_2 <|
  (goodQ setting half2 61).cutY pair_3_3 <|
  (goodQ setting half2 61).cutY pair_3_4 <|
  (goodQ setting half2 61).cutY pair_3_5 <|
  (goodQ setting half2 61).cutY pair_3_6 <|
  (goodQ setting half2 61).cutY pair_3_7 <|
  (goodQ setting half2 61).cutY pair_3_8 <|
  (goodQ setting half2 61).cutY pair_3_9 <|
  ColdY.none
theorem pair_4 : NextPairDead 171 15 [] 0 :=
  (goodQ setting half2 171).cutY pair_4_1 <|
  (goodQ setting half2 171).cutY pair_4_2 <|
  (goodQ setting half2 171).cutY pair_4_3 <|
  (goodQ setting half2 171).cutY pair_4_4 <|
  (goodQ setting half2 171).cutY pair_4_5 <|
  (goodQ setting half2 171).cutY pair_4_6 <|
  (goodQ setting half2 171).cutY pair_4_7 <|
  (goodQ setting half2 171).cutY pair_4_8 <|
  (goodQ setting half2 171).cutY pair_4_9 <|
  ColdY.none
theorem pair_5 : NextPairDead 289 15 [] 0 :=
  (goodQ setting half2 289).cutY pair_5_1 <|
  (goodQ setting half2 289).cutY pair_5_2 <|
  (goodQ setting half2 289).cutY pair_5_3 <|
  (goodQ setting half2 289).cutY pair_5_4 <|
  (goodQ setting half2 289).cutY pair_5_5 <|
  (goodQ setting half2 289).cutY pair_5_6 <|
  (goodQ setting half2 289).cutY pair_5_7 <|
  (goodQ setting half2 289).cutY pair_5_8 <|
  (goodQ setting half2 289).cutY pair_5_9 <|
  ColdY.none
theorem pair_6 : NextPairDead 16 15 [] 0 :=
  (goodQ setting half2 16).cutY pair_6_1 <|
  (goodQ setting half2 16).cutY pair_6_2 <|
  (goodQ setting half2 16).cutY pair_6_3 <|
  (goodQ setting half2 16).cutY pair_6_4 <|
  (goodQ setting half2 16).cutY pair_6_5 <|
  (goodQ setting half2 16).cutY pair_6_6 <|
  (goodQ setting half2 16).cutY pair_6_7 <|
  (goodQ setting half2 16).cutY pair_6_8 <|
  (goodQ setting half2 16).cutY pair_6_9 <|
  ColdY.none
theorem pair_7 : NextPairDead 152 15 [] 0 :=
  (goodQ setting half2 152).cutY pair_7_1 <|
  (goodQ setting half2 152).cutY pair_7_2 <|
  (goodQ setting half2 152).cutY pair_7_3 <|
  (goodQ setting half2 152).cutY pair_7_4 <|
  (goodQ setting half2 152).cutY pair_7_5 <|
  (goodQ setting half2 152).cutY pair_7_6 <|
  (goodQ setting half2 152).cutY pair_7_7 <|
  (goodQ setting half2 152).cutY pair_7_8 <|
  (goodQ setting half2 152).cutY pair_7_9 <|
  ColdY.none
theorem pair_8 : NextPairDead 319 15 [] 0 :=
  (goodQ setting half2 319).cutY pair_8_1 <|
  (goodQ setting half2 319).cutY pair_8_2 <|
  (goodQ setting half2 319).cutY pair_8_3 <|
  (goodQ setting half2 319).cutY pair_8_4 <|
  (goodQ setting half2 319).cutY pair_8_5 <|
  (goodQ setting half2 319).cutY pair_8_6 <|
  (goodQ setting half2 319).cutY pair_8_7 <|
  (goodQ setting half2 319).cutY pair_8_8 <|
  (goodQ setting half2 319).cutY pair_8_9 <|
  ColdY.none
theorem pair_9 : NextPairDead 122 15 [] 0 :=
  (goodQ setting half2 122).cutY pair_9_1 <|
  (goodQ setting half2 122).cutY pair_9_2 <|
  (goodQ setting half2 122).cutY pair_9_3 <|
  (goodQ setting half2 122).cutY pair_9_4 <|
  (goodQ setting half2 122).cutY pair_9_5 <|
  (goodQ setting half2 122).cutY pair_9_6 <|
  (goodQ setting half2 122).cutY pair_9_7 <|
  (goodQ setting half2 122).cutY pair_9_8 <|
  (goodQ setting half2 122).cutY pair_9_9 <|
  (goodQ setting half2 122).cutY pair_9_10 <|
  ColdY.none
theorem pair_10 : NextPairDead 297 15 [] 0 :=
  (goodQ setting half2 297).cutY pair_10_1 <|
  (goodQ setting half2 297).cutY pair_10_2 <|
  (goodQ setting half2 297).cutY pair_10_3 <|
  (goodQ setting half2 297).cutY pair_10_4 <|
  (goodQ setting half2 297).cutY pair_10_5 <|
  (goodQ setting half2 297).cutY pair_10_6 <|
  (goodQ setting half2 297).cutY pair_10_7 <|
  (goodQ setting half2 297).cutY pair_10_8 <|
  (goodQ setting half2 297).cutY pair_10_9 <|
  ColdY.none
theorem pair_11 : NextPairDead 196 15 [] 0 :=
  (goodQ setting half2 196).cutY pair_11_1 <|
  (goodQ setting half2 196).cutY pair_11_2 <|
  (goodQ setting half2 196).cutY pair_11_3 <|
  (goodQ setting half2 196).cutY pair_11_4 <|
  (goodQ setting half2 196).cutY pair_11_5 <|
  (goodQ setting half2 196).cutY pair_11_6 <|
  (goodQ setting half2 196).cutY pair_11_7 <|
  (goodQ setting half2 196).cutY pair_11_8 <|
  (goodQ setting half2 196).cutY pair_11_9 <|
  (goodQ setting half2 196).cutY pair_11_10 <|
  ColdY.none
theorem pair_12 : NextPairDead 299 15 [] 0 :=
  (goodQ setting half2 299).cutY pair_12_1 <|
  (goodQ setting half2 299).cutY pair_12_2 <|
  (goodQ setting half2 299).cutY pair_12_3 <|
  (goodQ setting half2 299).cutY pair_12_4 <|
  (goodQ setting half2 299).cutY pair_12_5 <|
  (goodQ setting half2 299).cutY pair_12_6 <|
  (goodQ setting half2 299).cutY pair_12_7 <|
  (goodQ setting half2 299).cutY pair_12_8 <|
  (goodQ setting half2 299).cutY pair_12_9 <|
  (goodQ setting half2 299).cutY pair_12_10 <|
  ColdY.none
theorem pair_13 : NextPairDead 96 15 [] 0 :=
  (goodQ setting half2 96).cutY pair_13_1 <|
  (goodQ setting half2 96).cutY pair_13_2 <|
  (goodQ setting half2 96).cutY pair_13_3 <|
  (goodQ setting half2 96).cutY pair_13_4 <|
  (goodQ setting half2 96).cutY pair_13_5 <|
  (goodQ setting half2 96).cutY pair_13_6 <|
  (goodQ setting half2 96).cutY pair_13_7 <|
  (goodQ setting half2 96).cutY pair_13_8 <|
  (goodQ setting half2 96).cutY pair_13_9 <|
  (goodQ setting half2 96).cutY pair_13_10 <|
  ColdY.none
theorem pair_14 : NextPairDead 296 15 [] 0 :=
  (goodQ setting half2 296).cutY pair_14_1 <|
  (goodQ setting half2 296).cutY pair_14_2 <|
  (goodQ setting half2 296).cutY pair_14_3 <|
  (goodQ setting half2 296).cutY pair_14_4 <|
  (goodQ setting half2 296).cutY pair_14_5 <|
  (goodQ setting half2 296).cutY pair_14_6 <|
  (goodQ setting half2 296).cutY pair_14_7 <|
  (goodQ setting half2 296).cutY pair_14_8 <|
  (goodQ setting half2 296).cutY pair_14_9 <|
  (goodQ setting half2 296).cutY pair_14_10 <|
  ColdY.none
theorem pair_15 : NextPairDead 114 15 [] 0 :=
  (goodQ setting half2 114).cutY pair_15_1 <|
  (goodQ setting half2 114).cutY pair_15_2 <|
  (goodQ setting half2 114).cutY pair_15_3 <|
  (goodQ setting half2 114).cutY pair_15_4 <|
  (goodQ setting half2 114).cutY pair_15_5 <|
  (goodQ setting half2 114).cutY pair_15_6 <|
  (goodQ setting half2 114).cutY pair_15_7 <|
  (goodQ setting half2 114).cutY pair_15_8 <|
  (goodQ setting half2 114).cutY pair_15_9 <|
  (goodQ setting half2 114).cutY pair_15_10 <|
  ColdY.none
theorem pair_16 : NextPairDead 333 15 [] 0 :=
  (goodQ setting half2 333).cutY pair_16_1 <|
  (goodQ setting half2 333).cutY pair_16_2 <|
  (goodQ setting half2 333).cutY pair_16_3 <|
  (goodQ setting half2 333).cutY pair_16_4 <|
  (goodQ setting half2 333).cutY pair_16_5 <|
  (goodQ setting half2 333).cutY pair_16_6 <|
  (goodQ setting half2 333).cutY pair_16_7 <|
  (goodQ setting half2 333).cutY pair_16_8 <|
  (goodQ setting half2 333).cutY pair_16_9 <|
  (goodQ setting half2 333).cutY pair_16_10 <|
  ColdY.none
theorem pair_17 : NextPairDead 217 15 [] 0 :=
  (goodQ setting half2 217).cutY pair_17_1 <|
  (goodQ setting half2 217).cutY pair_17_2 <|
  (goodQ setting half2 217).cutY pair_17_3 <|
  (goodQ setting half2 217).cutY pair_17_4 <|
  (goodQ setting half2 217).cutY pair_17_5 <|
  (goodQ setting half2 217).cutY pair_17_6 <|
  (goodQ setting half2 217).cutY pair_17_7 <|
  (goodQ setting half2 217).cutY pair_17_8 <|
  (goodQ setting half2 217).cutY pair_17_9 <|
  (goodQ setting half2 217).cutY pair_17_10 <|
  (goodQ setting half2 217).cutY pair_17_11 <|
  ColdY.none
theorem pair_18 : NextPairDead 339 15 [] 0 :=
  (goodQ setting half2 339).cutY pair_18_1 <|
  (goodQ setting half2 339).cutY pair_18_2 <|
  (goodQ setting half2 339).cutY pair_18_3 <|
  (goodQ setting half2 339).cutY pair_18_4 <|
  (goodQ setting half2 339).cutY pair_18_5 <|
  (goodQ setting half2 339).cutY pair_18_6 <|
  (goodQ setting half2 339).cutY pair_18_7 <|
  (goodQ setting half2 339).cutY pair_18_8 <|
  (goodQ setting half2 339).cutY pair_18_9 <|
  (goodQ setting half2 339).cutY pair_18_10 <|
  ColdY.none
theorem pair_19 : NextPairDead 30 15 [] 0 :=
  (goodQ setting half2 30).cutY pair_19_1 <|
  (goodQ setting half2 30).cutY pair_19_2 <|
  (goodQ setting half2 30).cutY pair_19_3 <|
  (goodQ setting half2 30).cutY pair_19_4 <|
  (goodQ setting half2 30).cutY pair_19_5 <|
  (goodQ setting half2 30).cutY pair_19_6 <|
  (goodQ setting half2 30).cutY pair_19_7 <|
  (goodQ setting half2 30).cutY pair_19_8 <|
  (goodQ setting half2 30).cutY pair_19_9 <|
  (goodQ setting half2 30).cutY pair_19_10 <|
  ColdY.none
theorem pair_20 : NextPairDead 293 15 [] 0 :=
  (goodQ setting half2 293).cutY pair_20_1 <|
  (goodQ setting half2 293).cutY pair_20_2 <|
  (goodQ setting half2 293).cutY pair_20_3 <|
  (goodQ setting half2 293).cutY pair_20_4 <|
  (goodQ setting half2 293).cutY pair_20_5 <|
  (goodQ setting half2 293).cutY pair_20_6 <|
  (goodQ setting half2 293).cutY pair_20_7 <|
  (goodQ setting half2 293).cutY pair_20_8 <|
  (goodQ setting half2 293).cutY pair_20_9 <|
  (goodQ setting half2 293).cutY pair_20_10 <|
  ColdY.none
theorem pair_21 : NextPairDead 143 15 [] 0 :=
  (goodQ setting half2 143).cutY pair_21_1 <|
  (goodQ setting half2 143).cutY pair_21_2 <|
  (goodQ setting half2 143).cutY pair_21_3 <|
  (goodQ setting half2 143).cutY pair_21_4 <|
  (goodQ setting half2 143).cutY pair_21_5 <|
  (goodQ setting half2 143).cutY pair_21_6 <|
  (goodQ setting half2 143).cutY pair_21_7 <|
  (goodQ setting half2 143).cutY pair_21_8 <|
  (goodQ setting half2 143).cutY pair_21_9 <|
  (goodQ setting half2 143).cutY pair_21_10 <|
  ColdY.none
theorem pair_22 : NextPairDead 155 15 [] 0 :=
  (goodQ setting half2 155).cutY pair_22_1 <|
  (goodQ setting half2 155).cutY pair_22_2 <|
  (goodQ setting half2 155).cutY pair_22_3 <|
  (goodQ setting half2 155).cutY pair_22_4 <|
  (goodQ setting half2 155).cutY pair_22_5 <|
  (goodQ setting half2 155).cutY pair_22_6 <|
  (goodQ setting half2 155).cutY pair_22_7 <|
  (goodQ setting half2 155).cutY pair_22_8 <|
  (goodQ setting half2 155).cutY pair_22_9 <|
  (goodQ setting half2 155).cutY pair_22_10 <|
  ColdY.none
theorem pair_23 : NextPairDead 23 15 [] 0 :=
  (goodQ setting half2 23).cutY pair_23_1 <|
  (goodQ setting half2 23).cutY pair_23_2 <|
  (goodQ setting half2 23).cutY pair_23_3 <|
  (goodQ setting half2 23).cutY pair_23_4 <|
  (goodQ setting half2 23).cutY pair_23_5 <|
  (goodQ setting half2 23).cutY pair_23_6 <|
  (goodQ setting half2 23).cutY pair_23_7 <|
  (goodQ setting half2 23).cutY pair_23_8 <|
  (goodQ setting half2 23).cutY pair_23_9 <|
  (goodQ setting half2 23).cutY pair_23_10 <|
  ColdY.none
theorem pair_24 : NextPairDead 249 15 [] 0 :=
  (goodQ setting half2 249).cutY pair_24_1 <|
  (goodQ setting half2 249).cutY pair_24_2 <|
  (goodQ setting half2 249).cutY pair_24_3 <|
  (goodQ setting half2 249).cutY pair_24_4 <|
  (goodQ setting half2 249).cutY pair_24_5 <|
  (goodQ setting half2 249).cutY pair_24_6 <|
  (goodQ setting half2 249).cutY pair_24_7 <|
  (goodQ setting half2 249).cutY pair_24_8 <|
  (goodQ setting half2 249).cutY pair_24_9 <|
  (goodQ setting half2 249).cutY pair_24_10 <|
  ColdY.none
theorem pair_25 : NextPairDead 133 15 [] 0 :=
  (goodQ setting half2 133).cutY pair_25_1 <|
  (goodQ setting half2 133).cutY pair_25_2 <|
  (goodQ setting half2 133).cutY pair_25_3 <|
  (goodQ setting half2 133).cutY pair_25_4 <|
  (goodQ setting half2 133).cutY pair_25_5 <|
  (goodQ setting half2 133).cutY pair_25_6 <|
  (goodQ setting half2 133).cutY pair_25_7 <|
  (goodQ setting half2 133).cutY pair_25_8 <|
  (goodQ setting half2 133).cutY pair_25_9 <|
  (goodQ setting half2 133).cutY pair_25_10 <|
  ColdY.none
theorem pair_26 : NextPairDead 10 15 [] 0 :=
  (goodQ setting half2 10).cutY pair_26_1 <|
  (goodQ setting half2 10).cutY pair_26_2 <|
  (goodQ setting half2 10).cutY pair_26_3 <|
  (goodQ setting half2 10).cutY pair_26_4 <|
  (goodQ setting half2 10).cutY pair_26_5 <|
  (goodQ setting half2 10).cutY pair_26_6 <|
  (goodQ setting half2 10).cutY pair_26_7 <|
  (goodQ setting half2 10).cutY pair_26_8 <|
  (goodQ setting half2 10).cutY pair_26_9 <|
  (goodQ setting half2 10).cutY pair_26_10 <|
  ColdY.none
theorem pair_27 : NextPairDead 204 15 [] 0 :=
  (goodQ setting half2 204).cutY pair_27_1 <|
  (goodQ setting half2 204).cutY pair_27_2 <|
  (goodQ setting half2 204).cutY pair_27_3 <|
  (goodQ setting half2 204).cutY pair_27_4 <|
  (goodQ setting half2 204).cutY pair_27_5 <|
  (goodQ setting half2 204).cutY pair_27_6 <|
  (goodQ setting half2 204).cutY pair_27_7 <|
  (goodQ setting half2 204).cutY pair_27_8 <|
  (goodQ setting half2 204).cutY pair_27_9 <|
  (goodQ setting half2 204).cutY pair_27_10 <|
  (goodQ setting half2 204).cutY pair_27_11 <|
  ColdY.none
theorem pair_28 : NextPairDead 89 15 [] 0 :=
  (goodQ setting half2 89).cutY pair_28_1 <|
  (goodQ setting half2 89).cutY pair_28_2 <|
  (goodQ setting half2 89).cutY pair_28_3 <|
  (goodQ setting half2 89).cutY pair_28_4 <|
  (goodQ setting half2 89).cutY pair_28_5 <|
  (goodQ setting half2 89).cutY pair_28_6 <|
  (goodQ setting half2 89).cutY pair_28_7 <|
  (goodQ setting half2 89).cutY pair_28_8 <|
  (goodQ setting half2 89).cutY pair_28_9 <|
  (goodQ setting half2 89).cutY pair_28_10 <|
  ColdY.none
theorem pair_29 : NextPairDead 338 15 [] 0 :=
  (goodQ setting half2 338).cutY pair_29_1 <|
  (goodQ setting half2 338).cutY pair_29_2 <|
  (goodQ setting half2 338).cutY pair_29_3 <|
  (goodQ setting half2 338).cutY pair_29_4 <|
  (goodQ setting half2 338).cutY pair_29_5 <|
  (goodQ setting half2 338).cutY pair_29_6 <|
  (goodQ setting half2 338).cutY pair_29_7 <|
  (goodQ setting half2 338).cutY pair_29_8 <|
  (goodQ setting half2 338).cutY pair_29_9 <|
  (goodQ setting half2 338).cutY pair_29_10 <|
  (goodQ setting half2 338).cutY pair_29_11 <|
  ColdY.none
theorem pair_30 : NextPairDead 117 15 [] 0 :=
  (goodQ setting half2 117).cutY pair_30_1 <|
  (goodQ setting half2 117).cutY pair_30_2 <|
  (goodQ setting half2 117).cutY pair_30_3 <|
  (goodQ setting half2 117).cutY pair_30_4 <|
  (goodQ setting half2 117).cutY pair_30_5 <|
  (goodQ setting half2 117).cutY pair_30_6 <|
  (goodQ setting half2 117).cutY pair_30_7 <|
  (goodQ setting half2 117).cutY pair_30_8 <|
  (goodQ setting half2 117).cutY pair_30_9 <|
  (goodQ setting half2 117).cutY pair_30_10 <|
  (goodQ setting half2 117).cutY pair_30_11 <|
  ColdY.none
theorem pair_31 : NextPairDead 31 15 [] 0 :=
  (goodQ setting half2 31).cutY pair_31_1 <|
  (goodQ setting half2 31).cutY pair_31_2 <|
  (goodQ setting half2 31).cutY pair_31_3 <|
  (goodQ setting half2 31).cutY pair_31_4 <|
  (goodQ setting half2 31).cutY pair_31_5 <|
  (goodQ setting half2 31).cutY pair_31_6 <|
  (goodQ setting half2 31).cutY pair_31_7 <|
  (goodQ setting half2 31).cutY pair_31_8 <|
  (goodQ setting half2 31).cutY pair_31_9 <|
  (goodQ setting half2 31).cutY pair_31_10 <|
  ColdY.none
theorem pair_32 : NextPairDead 19 15 [] 0 :=
  (goodQ setting half2 19).cutY pair_32_1 <|
  (goodQ setting half2 19).cutY pair_32_2 <|
  (goodQ setting half2 19).cutY pair_32_3 <|
  (goodQ setting half2 19).cutY pair_32_4 <|
  (goodQ setting half2 19).cutY pair_32_5 <|
  (goodQ setting half2 19).cutY pair_32_6 <|
  (goodQ setting half2 19).cutY pair_32_7 <|
  (goodQ setting half2 19).cutY pair_32_8 <|
  (goodQ setting half2 19).cutY pair_32_9 <|
  (goodQ setting half2 19).cutY pair_32_10 <|
  ColdY.none
theorem pair_33 : NextPairDead 250 15 [] 0 :=
  (goodQ setting half2 250).cutY pair_33_1 <|
  (goodQ setting half2 250).cutY pair_33_2 <|
  (goodQ setting half2 250).cutY pair_33_3 <|
  (goodQ setting half2 250).cutY pair_33_4 <|
  (goodQ setting half2 250).cutY pair_33_5 <|
  (goodQ setting half2 250).cutY pair_33_6 <|
  (goodQ setting half2 250).cutY pair_33_7 <|
  (goodQ setting half2 250).cutY pair_33_8 <|
  (goodQ setting half2 250).cutY pair_33_9 <|
  (goodQ setting half2 250).cutY pair_33_10 <|
  (goodQ setting half2 250).cutY pair_33_11 <|
  ColdY.none
theorem pair_34 : NextPairDead 248 15 [] 0 :=
  (goodQ setting half2 248).cutY pair_34_1 <|
  (goodQ setting half2 248).cutY pair_34_2 <|
  (goodQ setting half2 248).cutY pair_34_3 <|
  (goodQ setting half2 248).cutY pair_34_4 <|
  (goodQ setting half2 248).cutY pair_34_5 <|
  (goodQ setting half2 248).cutY pair_34_6 <|
  (goodQ setting half2 248).cutY pair_34_7 <|
  (goodQ setting half2 248).cutY pair_34_8 <|
  (goodQ setting half2 248).cutY pair_34_9 <|
  (goodQ setting half2 248).cutY pair_34_10 <|
  ColdY.none
theorem pair_35 : NextPairDead 172 15 [] 0 :=
  (goodQ setting half2 172).cutY pair_35_1 <|
  (goodQ setting half2 172).cutY pair_35_2 <|
  (goodQ setting half2 172).cutY pair_35_3 <|
  (goodQ setting half2 172).cutY pair_35_4 <|
  (goodQ setting half2 172).cutY pair_35_5 <|
  (goodQ setting half2 172).cutY pair_35_6 <|
  (goodQ setting half2 172).cutY pair_35_7 <|
  (goodQ setting half2 172).cutY pair_35_8 <|
  (goodQ setting half2 172).cutY pair_35_9 <|
  (goodQ setting half2 172).cutY pair_35_10 <|
  ColdY.none
theorem pair_36 : NextPairDead 219 15 [] 0 :=
  (goodQ setting half2 219).cutY pair_36_1 <|
  (goodQ setting half2 219).cutY pair_36_2 <|
  (goodQ setting half2 219).cutY pair_36_3 <|
  (goodQ setting half2 219).cutY pair_36_4 <|
  (goodQ setting half2 219).cutY pair_36_5 <|
  (goodQ setting half2 219).cutY pair_36_6 <|
  (goodQ setting half2 219).cutY pair_36_7 <|
  (goodQ setting half2 219).cutY pair_36_8 <|
  (goodQ setting half2 219).cutY pair_36_9 <|
  (goodQ setting half2 219).cutY pair_36_10 <|
  ColdY.none
theorem pair_37 : NextPairDead 312 15 [] 0 :=
  (goodQ setting half2 312).cutY pair_37_1 <|
  (goodQ setting half2 312).cutY pair_37_2 <|
  (goodQ setting half2 312).cutY pair_37_3 <|
  (goodQ setting half2 312).cutY pair_37_4 <|
  (goodQ setting half2 312).cutY pair_37_5 <|
  (goodQ setting half2 312).cutY pair_37_6 <|
  (goodQ setting half2 312).cutY pair_37_7 <|
  (goodQ setting half2 312).cutY pair_37_8 <|
  (goodQ setting half2 312).cutY pair_37_9 <|
  (goodQ setting half2 312).cutY pair_37_10 <|
  ColdY.none
theorem pair_38 : NextPairDead 334 15 [] 0 :=
  (goodQ setting half2 334).cutY pair_38_1 <|
  (goodQ setting half2 334).cutY pair_38_2 <|
  (goodQ setting half2 334).cutY pair_38_3 <|
  (goodQ setting half2 334).cutY pair_38_4 <|
  (goodQ setting half2 334).cutY pair_38_5 <|
  (goodQ setting half2 334).cutY pair_38_6 <|
  (goodQ setting half2 334).cutY pair_38_7 <|
  (goodQ setting half2 334).cutY pair_38_8 <|
  (goodQ setting half2 334).cutY pair_38_9 <|
  (goodQ setting half2 334).cutY pair_38_10 <|
  ColdY.none
theorem pair_39 : NextPairDead 216 15 [] 0 :=
  (goodQ setting half2 216).cutY pair_39_1 <|
  (goodQ setting half2 216).cutY pair_39_2 <|
  (goodQ setting half2 216).cutY pair_39_3 <|
  (goodQ setting half2 216).cutY pair_39_4 <|
  (goodQ setting half2 216).cutY pair_39_5 <|
  (goodQ setting half2 216).cutY pair_39_6 <|
  (goodQ setting half2 216).cutY pair_39_7 <|
  (goodQ setting half2 216).cutY pair_39_8 <|
  (goodQ setting half2 216).cutY pair_39_9 <|
  (goodQ setting half2 216).cutY pair_39_10 <|
  ColdY.none
theorem pair_40 : NextPairDead 184 15 [] 0 :=
  (goodQ setting half2 184).cutY pair_40_1 <|
  (goodQ setting half2 184).cutY pair_40_2 <|
  (goodQ setting half2 184).cutY pair_40_3 <|
  (goodQ setting half2 184).cutY pair_40_4 <|
  (goodQ setting half2 184).cutY pair_40_5 <|
  (goodQ setting half2 184).cutY pair_40_6 <|
  (goodQ setting half2 184).cutY pair_40_7 <|
  (goodQ setting half2 184).cutY pair_40_8 <|
  (goodQ setting half2 184).cutY pair_40_9 <|
  (goodQ setting half2 184).cutY pair_40_10 <|
  ColdY.none
theorem pair_41 : NextPairDead 15 15 [] 0 :=
  (goodQ setting half2 15).cutY pair_41_1 <|
  (goodQ setting half2 15).cutY pair_41_2 <|
  (goodQ setting half2 15).cutY pair_41_3 <|
  (goodQ setting half2 15).cutY pair_41_4 <|
  (goodQ setting half2 15).cutY pair_41_5 <|
  (goodQ setting half2 15).cutY pair_41_6 <|
  (goodQ setting half2 15).cutY pair_41_7 <|
  (goodQ setting half2 15).cutY pair_41_8 <|
  (goodQ setting half2 15).cutY pair_41_9 <|
  (goodQ setting half2 15).cutY pair_41_10 <|
  ColdY.none
theorem pair_42 : NextPairDead 156 15 [] 0 :=
  (goodQ setting half2 156).cutY pair_42_1 <|
  (goodQ setting half2 156).cutY pair_42_2 <|
  (goodQ setting half2 156).cutY pair_42_3 <|
  (goodQ setting half2 156).cutY pair_42_4 <|
  (goodQ setting half2 156).cutY pair_42_5 <|
  (goodQ setting half2 156).cutY pair_42_6 <|
  (goodQ setting half2 156).cutY pair_42_7 <|
  (goodQ setting half2 156).cutY pair_42_8 <|
  (goodQ setting half2 156).cutY pair_42_9 <|
  (goodQ setting half2 156).cutY pair_42_10 <|
  ColdY.none
theorem pair_43 : NextPairDead 228 15 [] 0 :=
  (goodQ setting half2 228).cutY pair_43_1 <|
  (goodQ setting half2 228).cutY pair_43_2 <|
  (goodQ setting half2 228).cutY pair_43_3 <|
  (goodQ setting half2 228).cutY pair_43_4 <|
  (goodQ setting half2 228).cutY pair_43_5 <|
  (goodQ setting half2 228).cutY pair_43_6 <|
  (goodQ setting half2 228).cutY pair_43_7 <|
  (goodQ setting half2 228).cutY pair_43_8 <|
  (goodQ setting half2 228).cutY pair_43_9 <|
  (goodQ setting half2 228).cutY pair_43_10 <|
  ColdY.none
theorem pair_44 : NextPairDead 281 15 [] 0 :=
  (goodQ setting half2 281).cutY pair_44_1 <|
  (goodQ setting half2 281).cutY pair_44_2 <|
  (goodQ setting half2 281).cutY pair_44_3 <|
  (goodQ setting half2 281).cutY pair_44_4 <|
  (goodQ setting half2 281).cutY pair_44_5 <|
  (goodQ setting half2 281).cutY pair_44_6 <|
  (goodQ setting half2 281).cutY pair_44_7 <|
  (goodQ setting half2 281).cutY pair_44_8 <|
  (goodQ setting half2 281).cutY pair_44_9 <|
  (goodQ setting half2 281).cutY pair_44_10 <|
  ColdY.none
theorem pair_45 : NextPairDead 233 15 [] 0 :=
  (goodQ setting half2 233).cutY pair_45_1 <|
  (goodQ setting half2 233).cutY pair_45_2 <|
  (goodQ setting half2 233).cutY pair_45_3 <|
  (goodQ setting half2 233).cutY pair_45_4 <|
  (goodQ setting half2 233).cutY pair_45_5 <|
  (goodQ setting half2 233).cutY pair_45_6 <|
  (goodQ setting half2 233).cutY pair_45_7 <|
  (goodQ setting half2 233).cutY pair_45_8 <|
  (goodQ setting half2 233).cutY pair_45_9 <|
  (goodQ setting half2 233).cutY pair_45_10 <|
  ColdY.none
theorem pair_46 : NextPairDead 313 15 [] 0 :=
  (goodQ setting half2 313).cutY pair_46_1 <|
  (goodQ setting half2 313).cutY pair_46_2 <|
  (goodQ setting half2 313).cutY pair_46_3 <|
  (goodQ setting half2 313).cutY pair_46_4 <|
  (goodQ setting half2 313).cutY pair_46_5 <|
  (goodQ setting half2 313).cutY pair_46_6 <|
  (goodQ setting half2 313).cutY pair_46_7 <|
  (goodQ setting half2 313).cutY pair_46_8 <|
  (goodQ setting half2 313).cutY pair_46_9 <|
  (goodQ setting half2 313).cutY pair_46_10 <|
  ColdY.none
theorem pair_47 : NextPairDead 272 15 [] 0 :=
  (goodQ setting half2 272).cutY pair_47_1 <|
  (goodQ setting half2 272).cutY pair_47_2 <|
  (goodQ setting half2 272).cutY pair_47_3 <|
  (goodQ setting half2 272).cutY pair_47_4 <|
  (goodQ setting half2 272).cutY pair_47_5 <|
  (goodQ setting half2 272).cutY pair_47_6 <|
  (goodQ setting half2 272).cutY pair_47_7 <|
  (goodQ setting half2 272).cutY pair_47_8 <|
  (goodQ setting half2 272).cutY pair_47_9 <|
  (goodQ setting half2 272).cutY pair_47_10 <|
  ColdY.none
theorem pair_48 : NextPairDead 6 15 [] 0 :=
  (goodQ setting half2 6).cutY pair_48_1 <|
  (goodQ setting half2 6).cutY pair_48_2 <|
  (goodQ setting half2 6).cutY pair_48_3 <|
  (goodQ setting half2 6).cutY pair_48_4 <|
  (goodQ setting half2 6).cutY pair_48_5 <|
  (goodQ setting half2 6).cutY pair_48_6 <|
  (goodQ setting half2 6).cutY pair_48_7 <|
  (goodQ setting half2 6).cutY pair_48_8 <|
  (goodQ setting half2 6).cutY pair_48_9 <|
  (goodQ setting half2 6).cutY pair_48_10 <|
  ColdY.none
theorem pair_49 : NextPairDead 147 15 [] 0 :=
  (goodQ setting half2 147).cutY pair_49_1 <|
  (goodQ setting half2 147).cutY pair_49_2 <|
  (goodQ setting half2 147).cutY pair_49_3 <|
  (goodQ setting half2 147).cutY pair_49_4 <|
  (goodQ setting half2 147).cutY pair_49_5 <|
  (goodQ setting half2 147).cutY pair_49_6 <|
  (goodQ setting half2 147).cutY pair_49_7 <|
  (goodQ setting half2 147).cutY pair_49_8 <|
  (goodQ setting half2 147).cutY pair_49_9 <|
  (goodQ setting half2 147).cutY pair_49_10 <|
  ColdY.none
theorem pair_50 : NextPairDead 86 15 [] 0 :=
  (goodQ setting half2 86).cutY pair_50_1 <|
  (goodQ setting half2 86).cutY pair_50_2 <|
  (goodQ setting half2 86).cutY pair_50_3 <|
  (goodQ setting half2 86).cutY pair_50_4 <|
  (goodQ setting half2 86).cutY pair_50_5 <|
  (goodQ setting half2 86).cutY pair_50_6 <|
  (goodQ setting half2 86).cutY pair_50_7 <|
  (goodQ setting half2 86).cutY pair_50_8 <|
  (goodQ setting half2 86).cutY pair_50_9 <|
  (goodQ setting half2 86).cutY pair_50_10 <|
  (goodQ setting half2 86).cutY pair_50_11 <|
  ColdY.none
theorem pair_51 : NextPairDead 14 15 [] 0 :=
  (goodQ setting half2 14).cutY pair_51_1 <|
  (goodQ setting half2 14).cutY pair_51_2 <|
  (goodQ setting half2 14).cutY pair_51_3 <|
  (goodQ setting half2 14).cutY pair_51_4 <|
  (goodQ setting half2 14).cutY pair_51_5 <|
  (goodQ setting half2 14).cutY pair_51_6 <|
  (goodQ setting half2 14).cutY pair_51_7 <|
  (goodQ setting half2 14).cutY pair_51_8 <|
  (goodQ setting half2 14).cutY pair_51_9 <|
  ColdY.none
theorem pair_52 : NextPairDead 212 15 [] 0 :=
  (goodQ setting half2 212).cutY pair_52_1 <|
  (goodQ setting half2 212).cutY pair_52_2 <|
  (goodQ setting half2 212).cutY pair_52_3 <|
  (goodQ setting half2 212).cutY pair_52_4 <|
  (goodQ setting half2 212).cutY pair_52_5 <|
  (goodQ setting half2 212).cutY pair_52_6 <|
  (goodQ setting half2 212).cutY pair_52_7 <|
  (goodQ setting half2 212).cutY pair_52_8 <|
  (goodQ setting half2 212).cutY pair_52_9 <|
  ColdY.none
theorem pair_53 : NextPairDead 182 15 [] 0 :=
  (goodQ setting half2 182).cutY pair_53_1 <|
  (goodQ setting half2 182).cutY pair_53_2 <|
  (goodQ setting half2 182).cutY pair_53_3 <|
  (goodQ setting half2 182).cutY pair_53_4 <|
  (goodQ setting half2 182).cutY pair_53_5 <|
  (goodQ setting half2 182).cutY pair_53_6 <|
  (goodQ setting half2 182).cutY pair_53_7 <|
  (goodQ setting half2 182).cutY pair_53_8 <|
  (goodQ setting half2 182).cutY pair_53_9 <|
  (goodQ setting half2 182).cutY pair_53_10 <|
  ColdY.none
theorem pair_54 : NextPairDead 26 15 [] 0 :=
  (goodQ setting half2 26).cutY pair_54_1 <|
  (goodQ setting half2 26).cutY pair_54_2 <|
  (goodQ setting half2 26).cutY pair_54_3 <|
  (goodQ setting half2 26).cutY pair_54_4 <|
  (goodQ setting half2 26).cutY pair_54_5 <|
  (goodQ setting half2 26).cutY pair_54_6 <|
  (goodQ setting half2 26).cutY pair_54_7 <|
  (goodQ setting half2 26).cutY pair_54_8 <|
  (goodQ setting half2 26).cutY pair_54_9 <|
  (goodQ setting half2 26).cutY pair_54_10 <|
  ColdY.none
theorem pair_55 : NextPairDead 78 15 [] 0 :=
  (goodQ setting half2 78).cutY pair_55_1 <|
  (goodQ setting half2 78).cutY pair_55_2 <|
  (goodQ setting half2 78).cutY pair_55_3 <|
  (goodQ setting half2 78).cutY pair_55_4 <|
  (goodQ setting half2 78).cutY pair_55_5 <|
  (goodQ setting half2 78).cutY pair_55_6 <|
  (goodQ setting half2 78).cutY pair_55_7 <|
  (goodQ setting half2 78).cutY pair_55_8 <|
  (goodQ setting half2 78).cutY pair_55_9 <|
  ColdY.none
theorem pair_56 : NextPairDead 88 15 [] 0 :=
  (goodQ setting half2 88).cutY pair_56_1 <|
  (goodQ setting half2 88).cutY pair_56_2 <|
  (goodQ setting half2 88).cutY pair_56_3 <|
  (goodQ setting half2 88).cutY pair_56_4 <|
  (goodQ setting half2 88).cutY pair_56_5 <|
  (goodQ setting half2 88).cutY pair_56_6 <|
  (goodQ setting half2 88).cutY pair_56_7 <|
  (goodQ setting half2 88).cutY pair_56_8 <|
  (goodQ setting half2 88).cutY pair_56_9 <|
  (goodQ setting half2 88).cutY pair_56_10 <|
  ColdY.none
theorem pair_57 : NextPairDead 43 15 [] 0 :=
  (goodQ setting half2 43).cutY pair_57_1 <|
  (goodQ setting half2 43).cutY pair_57_2 <|
  (goodQ setting half2 43).cutY pair_57_3 <|
  (goodQ setting half2 43).cutY pair_57_4 <|
  (goodQ setting half2 43).cutY pair_57_5 <|
  (goodQ setting half2 43).cutY pair_57_6 <|
  (goodQ setting half2 43).cutY pair_57_7 <|
  (goodQ setting half2 43).cutY pair_57_8 <|
  (goodQ setting half2 43).cutY pair_57_9 <|
  ColdY.none
theorem pair_58 : NextPairDead 165 15 [] 0 :=
  (goodQ setting half2 165).cutY pair_58_1 <|
  (goodQ setting half2 165).cutY pair_58_2 <|
  (goodQ setting half2 165).cutY pair_58_3 <|
  (goodQ setting half2 165).cutY pair_58_4 <|
  (goodQ setting half2 165).cutY pair_58_5 <|
  (goodQ setting half2 165).cutY pair_58_6 <|
  (goodQ setting half2 165).cutY pair_58_7 <|
  (goodQ setting half2 165).cutY pair_58_8 <|
  (goodQ setting half2 165).cutY pair_58_9 <|
  (goodQ setting half2 165).cutY pair_58_10 <|
  ColdY.none
theorem pair_59 : NextPairDead 24 15 [] 0 :=
  (goodQ setting half2 24).cutY pair_59_1 <|
  (goodQ setting half2 24).cutY pair_59_2 <|
  (goodQ setting half2 24).cutY pair_59_3 <|
  (goodQ setting half2 24).cutY pair_59_4 <|
  (goodQ setting half2 24).cutY pair_59_5 <|
  (goodQ setting half2 24).cutY pair_59_6 <|
  (goodQ setting half2 24).cutY pair_59_7 <|
  (goodQ setting half2 24).cutY pair_59_8 <|
  (goodQ setting half2 24).cutY pair_59_9 <|
  (goodQ setting half2 24).cutY pair_59_10 <|
  ColdY.none
theorem pair_60 : NextPairDead 51 15 [] 0 :=
  (goodQ setting half2 51).cutY pair_60_1 <|
  (goodQ setting half2 51).cutY pair_60_2 <|
  (goodQ setting half2 51).cutY pair_60_3 <|
  (goodQ setting half2 51).cutY pair_60_4 <|
  (goodQ setting half2 51).cutY pair_60_5 <|
  (goodQ setting half2 51).cutY pair_60_6 <|
  (goodQ setting half2 51).cutY pair_60_7 <|
  (goodQ setting half2 51).cutY pair_60_8 <|
  (goodQ setting half2 51).cutY pair_60_9 <|
  (goodQ setting half2 51).cutY pair_60_10 <|
  ColdY.none
theorem pair_61 : NextPairDead 236 15 [] 0 :=
  (goodQ setting half2 236).cutY pair_61_1 <|
  (goodQ setting half2 236).cutY pair_61_2 <|
  (goodQ setting half2 236).cutY pair_61_3 <|
  (goodQ setting half2 236).cutY pair_61_4 <|
  (goodQ setting half2 236).cutY pair_61_5 <|
  (goodQ setting half2 236).cutY pair_61_6 <|
  (goodQ setting half2 236).cutY pair_61_7 <|
  (goodQ setting half2 236).cutY pair_61_8 <|
  (goodQ setting half2 236).cutY pair_61_9 <|
  ColdY.none
theorem pair_62 : NextPairDead 84 15 [] 0 :=
  (goodQ setting half2 84).cutY pair_62_1 <|
  (goodQ setting half2 84).cutY pair_62_2 <|
  (goodQ setting half2 84).cutY pair_62_3 <|
  (goodQ setting half2 84).cutY pair_62_4 <|
  (goodQ setting half2 84).cutY pair_62_5 <|
  (goodQ setting half2 84).cutY pair_62_6 <|
  (goodQ setting half2 84).cutY pair_62_7 <|
  (goodQ setting half2 84).cutY pair_62_8 <|
  (goodQ setting half2 84).cutY pair_62_9 <|
  ColdY.none
theorem pair_63 : NextPairDead 104 15 [] 0 :=
  (goodQ setting half2 104).cutY pair_63_1 <|
  (goodQ setting half2 104).cutY pair_63_2 <|
  (goodQ setting half2 104).cutY pair_63_3 <|
  (goodQ setting half2 104).cutY pair_63_4 <|
  (goodQ setting half2 104).cutY pair_63_5 <|
  (goodQ setting half2 104).cutY pair_63_6 <|
  (goodQ setting half2 104).cutY pair_63_7 <|
  (goodQ setting half2 104).cutY pair_63_8 <|
  (goodQ setting half2 104).cutY pair_63_9 <|
  ColdY.none
theorem pair_64 : NextPairDead 25 15 [] 0 :=
  (goodQ setting half2 25).cutY pair_64_1 <|
  (goodQ setting half2 25).cutY pair_64_2 <|
  (goodQ setting half2 25).cutY pair_64_3 <|
  (goodQ setting half2 25).cutY pair_64_4 <|
  (goodQ setting half2 25).cutY pair_64_5 <|
  (goodQ setting half2 25).cutY pair_64_6 <|
  (goodQ setting half2 25).cutY pair_64_7 <|
  (goodQ setting half2 25).cutY pair_64_8 <|
  (goodQ setting half2 25).cutY pair_64_9 <|
  (goodQ setting half2 25).cutY pair_64_10 <|
  ColdY.none
theorem pair_65 : NextPairDead 304 15 [] 0 :=
  (goodQ setting half2 304).cutY pair_65_1 <|
  (goodQ setting half2 304).cutY pair_65_2 <|
  (goodQ setting half2 304).cutY pair_65_3 <|
  (goodQ setting half2 304).cutY pair_65_4 <|
  (goodQ setting half2 304).cutY pair_65_5 <|
  (goodQ setting half2 304).cutY pair_65_6 <|
  (goodQ setting half2 304).cutY pair_65_7 <|
  (goodQ setting half2 304).cutY pair_65_8 <|
  (goodQ setting half2 304).cutY pair_65_9 <|
  (goodQ setting half2 304).cutY pair_65_10 <|
  ColdY.none
theorem pair_66 : NextPairDead 38 15 [] 0 :=
  (goodQ setting half2 38).cutY pair_66_1 <|
  (goodQ setting half2 38).cutY pair_66_2 <|
  (goodQ setting half2 38).cutY pair_66_3 <|
  (goodQ setting half2 38).cutY pair_66_4 <|
  (goodQ setting half2 38).cutY pair_66_5 <|
  (goodQ setting half2 38).cutY pair_66_6 <|
  (goodQ setting half2 38).cutY pair_66_7 <|
  (goodQ setting half2 38).cutY pair_66_8 <|
  (goodQ setting half2 38).cutY pair_66_9 <|
  (goodQ setting half2 38).cutY pair_66_10 <|
  ColdY.none
theorem pair_67 : NextPairDead 335 15 [] 0 :=
  (goodQ setting half2 335).cutY pair_67_1 <|
  (goodQ setting half2 335).cutY pair_67_2 <|
  (goodQ setting half2 335).cutY pair_67_3 <|
  (goodQ setting half2 335).cutY pair_67_4 <|
  (goodQ setting half2 335).cutY pair_67_5 <|
  (goodQ setting half2 335).cutY pair_67_6 <|
  (goodQ setting half2 335).cutY pair_67_7 <|
  (goodQ setting half2 335).cutY pair_67_8 <|
  (goodQ setting half2 335).cutY pair_67_9 <|
  ColdY.none
theorem pair_68 : NextPairDead 7 15 [] 0 :=
  (goodQ setting half2 7).cutY pair_68_1 <|
  (goodQ setting half2 7).cutY pair_68_2 <|
  (goodQ setting half2 7).cutY pair_68_3 <|
  (goodQ setting half2 7).cutY pair_68_4 <|
  (goodQ setting half2 7).cutY pair_68_5 <|
  (goodQ setting half2 7).cutY pair_68_6 <|
  (goodQ setting half2 7).cutY pair_68_7 <|
  (goodQ setting half2 7).cutY pair_68_8 <|
  (goodQ setting half2 7).cutY pair_68_9 <|
  ColdY.none
theorem pair_69 : NextPairDead 169 15 [] 0 :=
  (goodQ setting half2 169).cutY pair_69_1 <|
  (goodQ setting half2 169).cutY pair_69_2 <|
  (goodQ setting half2 169).cutY pair_69_3 <|
  (goodQ setting half2 169).cutY pair_69_4 <|
  (goodQ setting half2 169).cutY pair_69_5 <|
  (goodQ setting half2 169).cutY pair_69_6 <|
  (goodQ setting half2 169).cutY pair_69_7 <|
  (goodQ setting half2 169).cutY pair_69_8 <|
  (goodQ setting half2 169).cutY pair_69_9 <|
  ColdY.none
theorem pair_70 : NextPairDead 237 15 [] 0 :=
  (goodQ setting half2 237).cutY pair_70_1 <|
  (goodQ setting half2 237).cutY pair_70_2 <|
  (goodQ setting half2 237).cutY pair_70_3 <|
  (goodQ setting half2 237).cutY pair_70_4 <|
  (goodQ setting half2 237).cutY pair_70_5 <|
  (goodQ setting half2 237).cutY pair_70_6 <|
  (goodQ setting half2 237).cutY pair_70_7 <|
  (goodQ setting half2 237).cutY pair_70_8 <|
  (goodQ setting half2 237).cutY pair_70_9 <|
  ColdY.none
theorem pair_71 : NextPairDead 140 15 [] 0 :=
  (goodQ setting half2 140).cutY pair_71_1 <|
  (goodQ setting half2 140).cutY pair_71_2 <|
  (goodQ setting half2 140).cutY pair_71_3 <|
  (goodQ setting half2 140).cutY pair_71_4 <|
  (goodQ setting half2 140).cutY pair_71_5 <|
  (goodQ setting half2 140).cutY pair_71_6 <|
  (goodQ setting half2 140).cutY pair_71_7 <|
  (goodQ setting half2 140).cutY pair_71_8 <|
  (goodQ setting half2 140).cutY pair_71_9 <|
  ColdY.none
theorem pair_72 : NextPairDead 144 15 [] 0 :=
  (goodQ setting half2 144).cutY pair_72_1 <|
  (goodQ setting half2 144).cutY pair_72_2 <|
  (goodQ setting half2 144).cutY pair_72_3 <|
  (goodQ setting half2 144).cutY pair_72_4 <|
  (goodQ setting half2 144).cutY pair_72_5 <|
  (goodQ setting half2 144).cutY pair_72_6 <|
  (goodQ setting half2 144).cutY pair_72_7 <|
  (goodQ setting half2 144).cutY pair_72_8 <|
  (goodQ setting half2 144).cutY pair_72_9 <|
  ColdY.none
theorem pair_73 : NextPairDead 124 15 [] 0 :=
  (goodQ setting half2 124).cutY pair_73_1 <|
  (goodQ setting half2 124).cutY pair_73_2 <|
  (goodQ setting half2 124).cutY pair_73_3 <|
  (goodQ setting half2 124).cutY pair_73_4 <|
  (goodQ setting half2 124).cutY pair_73_5 <|
  (goodQ setting half2 124).cutY pair_73_6 <|
  (goodQ setting half2 124).cutY pair_73_7 <|
  (goodQ setting half2 124).cutY pair_73_8 <|
  (goodQ setting half2 124).cutY pair_73_9 <|
  ColdY.none
theorem pair_74 : NextPairDead 291 15 [] 0 :=
  (goodQ setting half2 291).cutY pair_74_1 <|
  (goodQ setting half2 291).cutY pair_74_2 <|
  (goodQ setting half2 291).cutY pair_74_3 <|
  (goodQ setting half2 291).cutY pair_74_4 <|
  (goodQ setting half2 291).cutY pair_74_5 <|
  (goodQ setting half2 291).cutY pair_74_6 <|
  (goodQ setting half2 291).cutY pair_74_7 <|
  (goodQ setting half2 291).cutY pair_74_8 <|
  (goodQ setting half2 291).cutY pair_74_9 <|
  ColdY.none
theorem pair_75 : NextPairDead 92 15 [] 0 :=
  (goodQ setting half2 92).cutY pair_75_1 <|
  (goodQ setting half2 92).cutY pair_75_2 <|
  (goodQ setting half2 92).cutY pair_75_3 <|
  (goodQ setting half2 92).cutY pair_75_4 <|
  (goodQ setting half2 92).cutY pair_75_5 <|
  (goodQ setting half2 92).cutY pair_75_6 <|
  (goodQ setting half2 92).cutY pair_75_7 <|
  (goodQ setting half2 92).cutY pair_75_8 <|
  (goodQ setting half2 92).cutY pair_75_9 <|
  ColdY.none
theorem pair_76 : NextPairDead 35 15 [] 0 :=
  (goodQ setting half2 35).cutY pair_76_1 <|
  (goodQ setting half2 35).cutY pair_76_2 <|
  (goodQ setting half2 35).cutY pair_76_3 <|
  (goodQ setting half2 35).cutY pair_76_4 <|
  (goodQ setting half2 35).cutY pair_76_5 <|
  (goodQ setting half2 35).cutY pair_76_6 <|
  (goodQ setting half2 35).cutY pair_76_7 <|
  (goodQ setting half2 35).cutY pair_76_8 <|
  (goodQ setting half2 35).cutY pair_76_9 <|
  ColdY.none
theorem pair_77 : NextPairDead 39 15 [] 0 :=
  (goodQ setting half2 39).cutY pair_77_1 <|
  (goodQ setting half2 39).cutY pair_77_2 <|
  (goodQ setting half2 39).cutY pair_77_3 <|
  (goodQ setting half2 39).cutY pair_77_4 <|
  (goodQ setting half2 39).cutY pair_77_5 <|
  (goodQ setting half2 39).cutY pair_77_6 <|
  (goodQ setting half2 39).cutY pair_77_7 <|
  (goodQ setting half2 39).cutY pair_77_8 <|
  (goodQ setting half2 39).cutY pair_77_9 <|
  ColdY.none
theorem pair_78 : NextPairDead 5 15 [] 0 :=
  (goodQ setting half2 5).cutY pair_78_1 <|
  (goodQ setting half2 5).cutY pair_78_2 <|
  (goodQ setting half2 5).cutY pair_78_3 <|
  (goodQ setting half2 5).cutY pair_78_4 <|
  (goodQ setting half2 5).cutY pair_78_5 <|
  (goodQ setting half2 5).cutY pair_78_6 <|
  (goodQ setting half2 5).cutY pair_78_7 <|
  (goodQ setting half2 5).cutY pair_78_8 <|
  (goodQ setting half2 5).cutY pair_78_9 <|
  ColdY.none
theorem pair_79 : NextPairDead 191 15 [] 0 :=
  (goodQ setting half2 191).cutY pair_79_1 <|
  (goodQ setting half2 191).cutY pair_79_2 <|
  (goodQ setting half2 191).cutY pair_79_3 <|
  (goodQ setting half2 191).cutY pair_79_4 <|
  (goodQ setting half2 191).cutY pair_79_5 <|
  (goodQ setting half2 191).cutY pair_79_6 <|
  (goodQ setting half2 191).cutY pair_79_7 <|
  (goodQ setting half2 191).cutY pair_79_8 <|
  (goodQ setting half2 191).cutY pair_79_9 <|
  ColdY.none
theorem pair_80 : NextPairDead 231 15 [] 0 :=
  (goodQ setting half2 231).cutY pair_80_1 <|
  (goodQ setting half2 231).cutY pair_80_2 <|
  (goodQ setting half2 231).cutY pair_80_3 <|
  (goodQ setting half2 231).cutY pair_80_4 <|
  (goodQ setting half2 231).cutY pair_80_5 <|
  (goodQ setting half2 231).cutY pair_80_6 <|
  (goodQ setting half2 231).cutY pair_80_7 <|
  (goodQ setting half2 231).cutY pair_80_8 <|
  (goodQ setting half2 231).cutY pair_80_9 <|
  ColdY.none
theorem pair_81 : NextPairDead 100 15 [] 0 :=
  (goodQ setting half2 100).cutY pair_81_1 <|
  (goodQ setting half2 100).cutY pair_81_2 <|
  (goodQ setting half2 100).cutY pair_81_3 <|
  (goodQ setting half2 100).cutY pair_81_4 <|
  (goodQ setting half2 100).cutY pair_81_5 <|
  (goodQ setting half2 100).cutY pair_81_6 <|
  (goodQ setting half2 100).cutY pair_81_7 <|
  (goodQ setting half2 100).cutY pair_81_8 <|
  (goodQ setting half2 100).cutY pair_81_9 <|
  ColdY.none
theorem pair_82 : NextPairDead 227 15 [] 0 :=
  (goodQ setting half2 227).cutY pair_82_1 <|
  (goodQ setting half2 227).cutY pair_82_2 <|
  (goodQ setting half2 227).cutY pair_82_3 <|
  (goodQ setting half2 227).cutY pair_82_4 <|
  (goodQ setting half2 227).cutY pair_82_5 <|
  (goodQ setting half2 227).cutY pair_82_6 <|
  (goodQ setting half2 227).cutY pair_82_7 <|
  (goodQ setting half2 227).cutY pair_82_8 <|
  (goodQ setting half2 227).cutY pair_82_9 <|
  ColdY.none
theorem pair_83 : NextPairDead 2 15 [] 0 :=
  (goodQ setting half2 2).cutY pair_83_1 <|
  (goodQ setting half2 2).cutY pair_83_2 <|
  (goodQ setting half2 2).cutY pair_83_3 <|
  (goodQ setting half2 2).cutY pair_83_4 <|
  (goodQ setting half2 2).cutY pair_83_5 <|
  (goodQ setting half2 2).cutY pair_83_6 <|
  (goodQ setting half2 2).cutY pair_83_7 <|
  (goodQ setting half2 2).cutY pair_83_8 <|
  (goodQ setting half2 2).cutY pair_83_9 <|
  ColdY.none
theorem pair_84 : NextPairDead 40 15 [] 0 :=
  (goodQ setting half2 40).cutY pair_84_1 <|
  (goodQ setting half2 40).cutY pair_84_2 <|
  (goodQ setting half2 40).cutY pair_84_3 <|
  (goodQ setting half2 40).cutY pair_84_4 <|
  (goodQ setting half2 40).cutY pair_84_5 <|
  (goodQ setting half2 40).cutY pair_84_6 <|
  (goodQ setting half2 40).cutY pair_84_7 <|
  (goodQ setting half2 40).cutY pair_84_8 <|
  (goodQ setting half2 40).cutY pair_84_9 <|
  ColdY.none
theorem pair_85 : NextPairDead 194 15 [] 0 :=
  (goodQ setting half2 194).cutY pair_85_1 <|
  (goodQ setting half2 194).cutY pair_85_2 <|
  (goodQ setting half2 194).cutY pair_85_3 <|
  (goodQ setting half2 194).cutY pair_85_4 <|
  (goodQ setting half2 194).cutY pair_85_5 <|
  (goodQ setting half2 194).cutY pair_85_6 <|
  (goodQ setting half2 194).cutY pair_85_7 <|
  (goodQ setting half2 194).cutY pair_85_8 <|
  (goodQ setting half2 194).cutY pair_85_9 <|
  ColdY.none
theorem pair_86 : NextPairDead 325 15 [] 0 :=
  (goodQ setting half2 325).cutY pair_86_1 <|
  (goodQ setting half2 325).cutY pair_86_2 <|
  (goodQ setting half2 325).cutY pair_86_3 <|
  (goodQ setting half2 325).cutY pair_86_4 <|
  (goodQ setting half2 325).cutY pair_86_5 <|
  (goodQ setting half2 325).cutY pair_86_6 <|
  (goodQ setting half2 325).cutY pair_86_7 <|
  (goodQ setting half2 325).cutY pair_86_8 <|
  (goodQ setting half2 325).cutY pair_86_9 <|
  ColdY.none
theorem pair_87 : NextPairDead 106 15 [] 0 :=
  (goodQ setting half2 106).cutY pair_87_1 <|
  (goodQ setting half2 106).cutY pair_87_2 <|
  (goodQ setting half2 106).cutY pair_87_3 <|
  (goodQ setting half2 106).cutY pair_87_4 <|
  (goodQ setting half2 106).cutY pair_87_5 <|
  (goodQ setting half2 106).cutY pair_87_6 <|
  (goodQ setting half2 106).cutY pair_87_7 <|
  (goodQ setting half2 106).cutY pair_87_8 <|
  (goodQ setting half2 106).cutY pair_87_9 <|
  ColdY.none
theorem pair_88 : NextPairDead 167 15 [] 0 :=
  (goodQ setting half2 167).cutY pair_88_1 <|
  (goodQ setting half2 167).cutY pair_88_2 <|
  (goodQ setting half2 167).cutY pair_88_3 <|
  (goodQ setting half2 167).cutY pair_88_4 <|
  (goodQ setting half2 167).cutY pair_88_5 <|
  (goodQ setting half2 167).cutY pair_88_6 <|
  (goodQ setting half2 167).cutY pair_88_7 <|
  (goodQ setting half2 167).cutY pair_88_8 <|
  (goodQ setting half2 167).cutY pair_88_9 <|
  ColdY.none
theorem pair_89 : NextPairDead 101 15 [] 0 :=
  (goodQ setting half2 101).cutY pair_89_1 <|
  (goodQ setting half2 101).cutY pair_89_2 <|
  (goodQ setting half2 101).cutY pair_89_3 <|
  (goodQ setting half2 101).cutY pair_89_4 <|
  (goodQ setting half2 101).cutY pair_89_5 <|
  (goodQ setting half2 101).cutY pair_89_6 <|
  (goodQ setting half2 101).cutY pair_89_7 <|
  (goodQ setting half2 101).cutY pair_89_8 <|
  (goodQ setting half2 101).cutY pair_89_9 <|
  ColdY.none
theorem pair_90 : NextPairDead 70 15 [] 0 :=
  (goodQ setting half2 70).cutY pair_90_1 <|
  (goodQ setting half2 70).cutY pair_90_2 <|
  (goodQ setting half2 70).cutY pair_90_3 <|
  (goodQ setting half2 70).cutY pair_90_4 <|
  (goodQ setting half2 70).cutY pair_90_5 <|
  (goodQ setting half2 70).cutY pair_90_6 <|
  (goodQ setting half2 70).cutY pair_90_7 <|
  (goodQ setting half2 70).cutY pair_90_8 <|
  (goodQ setting half2 70).cutY pair_90_9 <|
  ColdY.none
theorem pair_91 : NextPairDead 90 15 [] 0 :=
  (goodQ setting half2 90).cutY pair_91_1 <|
  (goodQ setting half2 90).cutY pair_91_2 <|
  (goodQ setting half2 90).cutY pair_91_3 <|
  (goodQ setting half2 90).cutY pair_91_4 <|
  (goodQ setting half2 90).cutY pair_91_5 <|
  (goodQ setting half2 90).cutY pair_91_6 <|
  (goodQ setting half2 90).cutY pair_91_7 <|
  (goodQ setting half2 90).cutY pair_91_8 <|
  (goodQ setting half2 90).cutY pair_91_9 <|
  ColdY.none
theorem pair_92 : NextPairDead 179 15 [] 0 :=
  (goodQ setting half2 179).cutY pair_92_1 <|
  (goodQ setting half2 179).cutY pair_92_2 <|
  (goodQ setting half2 179).cutY pair_92_3 <|
  (goodQ setting half2 179).cutY pair_92_4 <|
  (goodQ setting half2 179).cutY pair_92_5 <|
  (goodQ setting half2 179).cutY pair_92_6 <|
  (goodQ setting half2 179).cutY pair_92_7 <|
  (goodQ setting half2 179).cutY pair_92_8 <|
  (goodQ setting half2 179).cutY pair_92_9 <|
  ColdY.none
theorem pair_93 : NextPairDead 190 15 [] 0 :=
  (goodQ setting half2 190).cutY pair_93_1 <|
  (goodQ setting half2 190).cutY pair_93_2 <|
  (goodQ setting half2 190).cutY pair_93_3 <|
  (goodQ setting half2 190).cutY pair_93_4 <|
  (goodQ setting half2 190).cutY pair_93_5 <|
  (goodQ setting half2 190).cutY pair_93_6 <|
  (goodQ setting half2 190).cutY pair_93_7 <|
  (goodQ setting half2 190).cutY pair_93_8 <|
  (goodQ setting half2 190).cutY pair_93_9 <|
  ColdY.none
theorem pair_94 : NextPairDead 136 15 [] 0 :=
  (goodQ setting half2 136).cutY pair_94_1 <|
  (goodQ setting half2 136).cutY pair_94_2 <|
  (goodQ setting half2 136).cutY pair_94_3 <|
  (goodQ setting half2 136).cutY pair_94_4 <|
  (goodQ setting half2 136).cutY pair_94_5 <|
  (goodQ setting half2 136).cutY pair_94_6 <|
  (goodQ setting half2 136).cutY pair_94_7 <|
  (goodQ setting half2 136).cutY pair_94_8 <|
  (goodQ setting half2 136).cutY pair_94_9 <|
  ColdY.none
theorem pair_95 : NextPairDead 259 15 [] 0 :=
  (goodQ setting half2 259).cutY pair_95_1 <|
  (goodQ setting half2 259).cutY pair_95_2 <|
  (goodQ setting half2 259).cutY pair_95_3 <|
  (goodQ setting half2 259).cutY pair_95_4 <|
  (goodQ setting half2 259).cutY pair_95_5 <|
  (goodQ setting half2 259).cutY pair_95_6 <|
  (goodQ setting half2 259).cutY pair_95_7 <|
  (goodQ setting half2 259).cutY pair_95_8 <|
  (goodQ setting half2 259).cutY pair_95_9 <|
  ColdY.none
theorem pair_96 : NextPairDead 234 15 [] 0 :=
  (goodQ setting half2 234).cutY pair_96_1 <|
  (goodQ setting half2 234).cutY pair_96_2 <|
  (goodQ setting half2 234).cutY pair_96_3 <|
  (goodQ setting half2 234).cutY pair_96_4 <|
  (goodQ setting half2 234).cutY pair_96_5 <|
  (goodQ setting half2 234).cutY pair_96_6 <|
  (goodQ setting half2 234).cutY pair_96_7 <|
  (goodQ setting half2 234).cutY pair_96_8 <|
  (goodQ setting half2 234).cutY pair_96_9 <|
  ColdY.none
theorem pair_97 : NextPairDead 50 15 [] 0 :=
  (goodQ setting half2 50).cutY pair_97_1 <|
  (goodQ setting half2 50).cutY pair_97_2 <|
  (goodQ setting half2 50).cutY pair_97_3 <|
  (goodQ setting half2 50).cutY pair_97_4 <|
  (goodQ setting half2 50).cutY pair_97_5 <|
  (goodQ setting half2 50).cutY pair_97_6 <|
  (goodQ setting half2 50).cutY pair_97_7 <|
  (goodQ setting half2 50).cutY pair_97_8 <|
  ColdY.none
theorem pair_98 : NextPairDead 238 15 [] 0 :=
  (goodQ setting half2 238).cutY pair_98_1 <|
  (goodQ setting half2 238).cutY pair_98_2 <|
  (goodQ setting half2 238).cutY pair_98_3 <|
  (goodQ setting half2 238).cutY pair_98_4 <|
  (goodQ setting half2 238).cutY pair_98_5 <|
  (goodQ setting half2 238).cutY pair_98_6 <|
  (goodQ setting half2 238).cutY pair_98_7 <|
  (goodQ setting half2 238).cutY pair_98_8 <|
  ColdY.none
theorem pair_99 : NextPairDead 91 15 [] 0 :=
  (goodQ setting half2 91).cutY pair_99_1 <|
  (goodQ setting half2 91).cutY pair_99_2 <|
  (goodQ setting half2 91).cutY pair_99_3 <|
  (goodQ setting half2 91).cutY pair_99_4 <|
  (goodQ setting half2 91).cutY pair_99_5 <|
  (goodQ setting half2 91).cutY pair_99_6 <|
  (goodQ setting half2 91).cutY pair_99_7 <|
  (goodQ setting half2 91).cutY pair_99_8 <|
  ColdY.none
theorem pair_100 : NextPairDead 321 15 [] 0 :=
  (goodQ setting half2 321).cutY pair_100_1 <|
  (goodQ setting half2 321).cutY pair_100_2 <|
  (goodQ setting half2 321).cutY pair_100_3 <|
  (goodQ setting half2 321).cutY pair_100_4 <|
  (goodQ setting half2 321).cutY pair_100_5 <|
  (goodQ setting half2 321).cutY pair_100_6 <|
  (goodQ setting half2 321).cutY pair_100_7 <|
  (goodQ setting half2 321).cutY pair_100_8 <|
  ColdY.none
theorem pair_101 : NextPairDead 328 15 [] 0 :=
  (goodQ setting half2 328).cutY pair_101_1 <|
  (goodQ setting half2 328).cutY pair_101_2 <|
  (goodQ setting half2 328).cutY pair_101_3 <|
  (goodQ setting half2 328).cutY pair_101_4 <|
  (goodQ setting half2 328).cutY pair_101_5 <|
  (goodQ setting half2 328).cutY pair_101_6 <|
  (goodQ setting half2 328).cutY pair_101_7 <|
  (goodQ setting half2 328).cutY pair_101_8 <|
  ColdY.none
theorem pair_102 : NextPairDead 279 15 [] 0 :=
  (goodQ setting half2 279).cutY pair_102_1 <|
  (goodQ setting half2 279).cutY pair_102_2 <|
  (goodQ setting half2 279).cutY pair_102_3 <|
  (goodQ setting half2 279).cutY pair_102_4 <|
  (goodQ setting half2 279).cutY pair_102_5 <|
  (goodQ setting half2 279).cutY pair_102_6 <|
  (goodQ setting half2 279).cutY pair_102_7 <|
  (goodQ setting half2 279).cutY pair_102_8 <|
  ColdY.none
theorem pair_103 : NextPairDead 107 15 [] 0 :=
  (goodQ setting half2 107).cutY pair_103_1 <|
  (goodQ setting half2 107).cutY pair_103_2 <|
  (goodQ setting half2 107).cutY pair_103_3 <|
  (goodQ setting half2 107).cutY pair_103_4 <|
  (goodQ setting half2 107).cutY pair_103_5 <|
  (goodQ setting half2 107).cutY pair_103_6 <|
  (goodQ setting half2 107).cutY pair_103_7 <|
  (goodQ setting half2 107).cutY pair_103_8 <|
  ColdY.none
theorem pair_104 : NextPairDead 315 15 [] 0 :=
  (goodQ setting half2 315).cutY pair_104_1 <|
  (goodQ setting half2 315).cutY pair_104_2 <|
  (goodQ setting half2 315).cutY pair_104_3 <|
  (goodQ setting half2 315).cutY pair_104_4 <|
  (goodQ setting half2 315).cutY pair_104_5 <|
  (goodQ setting half2 315).cutY pair_104_6 <|
  (goodQ setting half2 315).cutY pair_104_7 <|
  (goodQ setting half2 315).cutY pair_104_8 <|
  ColdY.none
theorem pair_105 : NextPairDead 75 15 [] 0 :=
  (goodQ setting half2 75).cutY pair_105_1 <|
  (goodQ setting half2 75).cutY pair_105_2 <|
  (goodQ setting half2 75).cutY pair_105_3 <|
  (goodQ setting half2 75).cutY pair_105_4 <|
  (goodQ setting half2 75).cutY pair_105_5 <|
  (goodQ setting half2 75).cutY pair_105_6 <|
  (goodQ setting half2 75).cutY pair_105_7 <|
  ColdY.none
theorem pair_106 : NextPairDead 111 15 [] 0 :=
  (goodQ setting half2 111).cutY pair_106_1 <|
  (goodQ setting half2 111).cutY pair_106_2 <|
  (goodQ setting half2 111).cutY pair_106_3 <|
  (goodQ setting half2 111).cutY pair_106_4 <|
  (goodQ setting half2 111).cutY pair_106_5 <|
  (goodQ setting half2 111).cutY pair_106_6 <|
  (goodQ setting half2 111).cutY pair_106_7 <|
  (goodQ setting half2 111).cutY pair_106_8 <|
  ColdY.none
theorem pair_107 : NextPairDead 113 15 [] 0 :=
  (goodQ setting half2 113).cutY pair_107_1 <|
  (goodQ setting half2 113).cutY pair_107_2 <|
  (goodQ setting half2 113).cutY pair_107_3 <|
  (goodQ setting half2 113).cutY pair_107_4 <|
  (goodQ setting half2 113).cutY pair_107_5 <|
  (goodQ setting half2 113).cutY pair_107_6 <|
  (goodQ setting half2 113).cutY pair_107_7 <|
  (goodQ setting half2 113).cutY pair_107_8 <|
  ColdY.none
theorem pair_108 : NextPairDead 99 15 [] 0 :=
  (goodQ setting half2 99).cutY pair_108_1 <|
  (goodQ setting half2 99).cutY pair_108_2 <|
  (goodQ setting half2 99).cutY pair_108_3 <|
  (goodQ setting half2 99).cutY pair_108_4 <|
  (goodQ setting half2 99).cutY pair_108_5 <|
  (goodQ setting half2 99).cutY pair_108_6 <|
  (goodQ setting half2 99).cutY pair_108_7 <|
  ColdY.none
theorem pair_109 : NextPairDead 120 15 [] 0 :=
  (goodQ setting half2 120).cutY pair_109_1 <|
  (goodQ setting half2 120).cutY pair_109_2 <|
  (goodQ setting half2 120).cutY pair_109_3 <|
  (goodQ setting half2 120).cutY pair_109_4 <|
  (goodQ setting half2 120).cutY pair_109_5 <|
  (goodQ setting half2 120).cutY pair_109_6 <|
  (goodQ setting half2 120).cutY pair_109_7 <|
  (goodQ setting half2 120).cutY pair_109_8 <|
  ColdY.none
theorem pair_110 : NextPairDead 44 15 [] 0 :=
  (goodQ setting half2 44).cutY pair_110_1 <|
  (goodQ setting half2 44).cutY pair_110_2 <|
  (goodQ setting half2 44).cutY pair_110_3 <|
  (goodQ setting half2 44).cutY pair_110_4 <|
  (goodQ setting half2 44).cutY pair_110_5 <|
  (goodQ setting half2 44).cutY pair_110_6 <|
  (goodQ setting half2 44).cutY pair_110_7 <|
  (goodQ setting half2 44).cutY pair_110_8 <|
  ColdY.none
theorem pair_111 : NextPairDead 258 15 [] 0 :=
  (goodQ setting half2 258).cutY pair_111_1 <|
  (goodQ setting half2 258).cutY pair_111_2 <|
  (goodQ setting half2 258).cutY pair_111_3 <|
  (goodQ setting half2 258).cutY pair_111_4 <|
  (goodQ setting half2 258).cutY pair_111_5 <|
  (goodQ setting half2 258).cutY pair_111_6 <|
  (goodQ setting half2 258).cutY pair_111_7 <|
  (goodQ setting half2 258).cutY pair_111_8 <|
  ColdY.none
theorem pair_112 : NextPairDead 105 15 [] 0 :=
  (goodQ setting half2 105).cutY pair_112_1 <|
  (goodQ setting half2 105).cutY pair_112_2 <|
  (goodQ setting half2 105).cutY pair_112_3 <|
  (goodQ setting half2 105).cutY pair_112_4 <|
  (goodQ setting half2 105).cutY pair_112_5 <|
  (goodQ setting half2 105).cutY pair_112_6 <|
  (goodQ setting half2 105).cutY pair_112_7 <|
  (goodQ setting half2 105).cutY pair_112_8 <|
  ColdY.none
theorem pair_113 : NextPairDead 18 15 [] 0 :=
  (goodQ setting half2 18).cutY pair_113_1 <|
  (goodQ setting half2 18).cutY pair_113_2 <|
  (goodQ setting half2 18).cutY pair_113_3 <|
  (goodQ setting half2 18).cutY pair_113_4 <|
  (goodQ setting half2 18).cutY pair_113_5 <|
  (goodQ setting half2 18).cutY pair_113_6 <|
  (goodQ setting half2 18).cutY pair_113_7 <|
  (goodQ setting half2 18).cutY pair_113_8 <|
  ColdY.none
theorem pair_114 : NextPairDead 174 15 [] 0 :=
  (goodQ setting half2 174).cutY pair_114_1 <|
  (goodQ setting half2 174).cutY pair_114_2 <|
  (goodQ setting half2 174).cutY pair_114_3 <|
  (goodQ setting half2 174).cutY pair_114_4 <|
  (goodQ setting half2 174).cutY pair_114_5 <|
  (goodQ setting half2 174).cutY pair_114_6 <|
  (goodQ setting half2 174).cutY pair_114_7 <|
  ColdY.none

end Copies.Q1361
