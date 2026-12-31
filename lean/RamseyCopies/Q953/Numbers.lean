/- q = 953: every clique has at most 12 points, every induced disjoint union of cliques at most 18 points,
   and the excess of a neighbourhood is at most 12. -/
import RamseyCopies.Q953.S01
import RamseyCopies.Q953.S02
import RamseyCopies.Q953.S03
import RamseyCopies.Q953.S04
import RamseyCopies.Q953.S05
import RamseyCopies.Q953.S06
import RamseyCopies.Q953.S07
import RamseyCopies.Q953.S08
import RamseyCopies.Q953.S09
import RamseyCopies.Q953.S10
import RamseyCopies.Q953.S11
import RamseyCopies.Q953.S12
import RamseyCopies.Q953.S13
import RamseyCopies.Q953.S14
import RamseyCopies.Q953.S15
import RamseyCopies.Q953.S16
import RamseyCopies.Q953.S17
import RamseyCopies.Q953.S18
import RamseyCopies.Q953.S19
import RamseyCopies.Q953.S20
import RamseyCopies.Q953.S21
import RamseyCopies.Q953.S22
import RamseyCopies.Q953.S23
import RamseyCopies.Q953.S24
import RamseyCopies.Q953.S25
import RamseyCopies.Q953.S26
import RamseyCopies.Q953.S27
import RamseyCopies.Q953.S28
import RamseyCopies.Q953.S29
import RamseyCopies.Q953.S30
import RamseyCopies.Q953.S31
import RamseyCopies.Q953.S32
import RamseyCopies.Q953.S33
import RamseyCopies.Q953.S34
import RamseyCopies.Q953.S35
import RamseyCopies.Q953.S36
import RamseyCopies.Q953.S37
import RamseyCopies.Q953.S38
import RamseyCopies.Q953.S39
import RamseyCopies.Q953.S40
import RamseyCopies.Q953.S41
import RamseyCopies.Q953.S42
import RamseyCopies.Q953.S43
import RamseyCopies.Q953.S44
import RamseyCopies.Q953.S45
import RamseyCopies.Q953.S46
import RamseyCopies.Q953.S47
import RamseyCopies.Q953.S48
import RamseyCopies.Q953.S49
import RamseyCopies.Q953.S50
import RamseyCopies.Q953.S51
import RamseyCopies.Q953.S52
import RamseyCopies.Q953.S53
import RamseyCopies.Q953.S54
import RamseyCopies.Q953.S55
import RamseyCopies.Q953.S56
import RamseyCopies.Q953.S57
import RamseyCopies.Q953.S58
import RamseyCopies.Q953.S59
import RamseyCopies.Q953.S60
import RamseyCopies.Q953.S61
import RamseyCopies.Q953.S62
import RamseyCopies.Q953.S63
import RamseyCopies.Q953.S64
import RamseyCopies.Q953.S65
import RamseyCopies.Q953.S66
import RamseyCopies.Q953.S67
import RamseyCopies.Q953.S68
import RamseyCopies.Q953.S69
import RamseyCopies.Q953.S70
import RamseyCopies.Q953.S71
import RamseyCopies.Q953.S72
import RamseyCopies.Q953.S73
import RamseyCopies.Q953.S74
import RamseyCopies.Q953.S75
import RamseyCopies.Q953.S76
import RamseyCopies.Q953.S77
import RamseyCopies.Q953.S78
import RamseyCopies.Q953.S79
import RamseyCopies.Q953.S80
import RamseyCopies.Q953.S81
import RamseyCopies.Q953.S82
import RamseyCopies.Q953.S83
import RamseyCopies.Q953.S84
import RamseyCopies.Q953.S85
import RamseyCopies.Q953.S86
import RamseyCopies.Q953.S87

namespace Copies.Q953
open Copies.Double Copies.Search Copies.Wheel Finset

theorem tri_0_at_14 : TriangleDead 1 14 [14] 0 :=
  (goodT setting 1).cut tri_0_2 <|
  (goodT setting 1).cut tri_0_3 <|
  (goodT setting 1).cut tri_0_4 <|
  (goodT setting 1).cut tri_0_5 <|
  (goodT setting 1).cut tri_0_6 <|
  (goodT setting 1).stop tri_0_7
theorem second_0_at_25_then : SecondDead 1 [25] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [25])).cut second_0_1 <|
  (goodG setting ((triangle 1).state 10 476 [25])).cut second_0_2 <|
  (goodG setting ((triangle 1).state 10 476 [25])).stop second_0_3
theorem tri_0_at_25 : TriangleDead 1 14 [25] 0 :=
  (goodT setting 1).cut tri_0_9 <|
  (goodT setting 1).cut tri_0_10 <|
  (goodT setting 1).cut tri_0_11 <|
  (goodT setting 1).cut tri_0_12 <|
  (goodT setting 1).cut tri_0_13 <|
  (goodT setting 1).cut tri_0_14 <|
  (goodT setting 1).cut tri_0_15 <|
  openT setting second_0_at_25_then
theorem tri_0_at_26 : TriangleDead 1 14 [26] 0 :=
  (goodT setting 1).cut tri_0_16 <|
  (goodT setting 1).cut tri_0_17 <|
  (goodT setting 1).cut tri_0_18 <|
  (goodT setting 1).cut tri_0_19 <|
  (goodT setting 1).stop tri_0_20
theorem second_0_at_33_then : SecondDead 1 [33] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [33])).cut second_0_4 <|
  (goodG setting ((triangle 1).state 10 476 [33])).cut second_0_5 <|
  (goodG setting ((triangle 1).state 10 476 [33])).stop second_0_6
theorem tri_0_at_33 : TriangleDead 1 14 [33] 0 :=
  (goodT setting 1).cut tri_0_22 <|
  (goodT setting 1).cut tri_0_23 <|
  (goodT setting 1).cut tri_0_24 <|
  (goodT setting 1).cut tri_0_25 <|
  openT setting second_0_at_33_then
theorem second_0_at_36_then : SecondDead 1 [36] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [36])).cut second_0_7 <|
  (goodG setting ((triangle 1).state 10 476 [36])).cut second_0_8 <|
  (goodG setting ((triangle 1).state 10 476 [36])).cut second_0_9 <|
  (goodG setting ((triangle 1).state 10 476 [36])).stop second_0_10
theorem tri_0_at_36 : TriangleDead 1 14 [36] 0 :=
  (goodT setting 1).cut tri_0_27 <|
  (goodT setting 1).cut tri_0_28 <|
  (goodT setting 1).cut tri_0_29 <|
  (goodT setting 1).cut tri_0_30 <|
  (goodT setting 1).cut tri_0_31 <|
  (goodT setting 1).cut tri_0_32 <|
  (goodT setting 1).cut tri_0_33 <|
  openT setting second_0_at_36_then
theorem tri_0_at_46 : TriangleDead 1 14 [46] 0 :=
  (goodT setting 1).cut tri_0_35 <|
  (goodT setting 1).cut tri_0_36 <|
  (goodT setting 1).cut tri_0_37 <|
  (goodT setting 1).stop tri_0_38
theorem tri_0_at_49 : TriangleDead 1 14 [49] 0 :=
  (goodT setting 1).cut tri_0_40 <|
  (goodT setting 1).cut tri_0_41 <|
  (goodT setting 1).cut tri_0_42 <|
  (goodT setting 1).cut tri_0_43 <|
  (goodT setting 1).stop tri_0_44
theorem second_0_at_50_then : SecondDead 1 [50] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [50])).cut second_0_11 <|
  (goodG setting ((triangle 1).state 10 476 [50])).cut second_0_12 <|
  (goodG setting ((triangle 1).state 10 476 [50])).stop second_0_13
theorem tri_0_at_50 : TriangleDead 1 14 [50] 0 :=
  (goodT setting 1).cut tri_0_45 <|
  (goodT setting 1).cut tri_0_46 <|
  (goodT setting 1).cut tri_0_47 <|
  (goodT setting 1).cut tri_0_48 <|
  (goodT setting 1).cut tri_0_49 <|
  (goodT setting 1).cut tri_0_50 <|
  openT setting second_0_at_50_then
theorem tri_0_at_55 : TriangleDead 1 14 [55] 0 :=
  (goodT setting 1).cut tri_0_52 <|
  (goodT setting 1).cut tri_0_53 <|
  (goodT setting 1).cut tri_0_54 <|
  (goodT setting 1).stop tri_0_55
theorem second_0_at_60_then : SecondDead 1 [60] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [60])).cut second_0_14 <|
  (goodG setting ((triangle 1).state 10 476 [60])).cut second_0_15 <|
  (goodG setting ((triangle 1).state 10 476 [60])).stop second_0_16
theorem tri_0_at_60 : TriangleDead 1 14 [60] 0 :=
  (goodT setting 1).cut tri_0_57 <|
  (goodT setting 1).cut tri_0_58 <|
  (goodT setting 1).cut tri_0_59 <|
  (goodT setting 1).cut tri_0_60 <|
  openT setting second_0_at_60_then
theorem tri_0_at_61 : TriangleDead 1 14 [61] 0 :=
  (goodT setting 1).cut tri_0_61 <|
  (goodT setting 1).cut tri_0_62 <|
  (goodT setting 1).cut tri_0_63 <|
  (goodT setting 1).cut tri_0_64 <|
  (goodT setting 1).stop tri_0_65
theorem second_0_at_62_then : SecondDead 1 [62] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [62])).cut second_0_17 <|
  (goodG setting ((triangle 1).state 10 476 [62])).cut second_0_18 <|
  (goodG setting ((triangle 1).state 10 476 [62])).stop second_0_19
theorem tri_0_at_62 : TriangleDead 1 14 [62] 0 :=
  (goodT setting 1).cut tri_0_66 <|
  (goodT setting 1).cut tri_0_67 <|
  (goodT setting 1).cut tri_0_68 <|
  (goodT setting 1).cut tri_0_69 <|
  openT setting second_0_at_62_then
theorem second_0_at_63_then : SecondDead 1 [63] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [63])).cut second_0_20 <|
  (goodG setting ((triangle 1).state 10 476 [63])).cut second_0_21 <|
  (goodG setting ((triangle 1).state 10 476 [63])).stop second_0_22
theorem tri_0_at_63 : TriangleDead 1 14 [63] 0 :=
  (goodT setting 1).cut tri_0_70 <|
  (goodT setting 1).cut tri_0_71 <|
  (goodT setting 1).cut tri_0_72 <|
  openT setting second_0_at_63_then
theorem tri_0_at_64 : TriangleDead 1 14 [64] 0 :=
  (goodT setting 1).cut tri_0_73 <|
  (goodT setting 1).cut tri_0_74 <|
  (goodT setting 1).cut tri_0_75 <|
  (goodT setting 1).cut tri_0_76 <|
  (goodT setting 1).stop tri_0_77
theorem tri_0_at_67 : TriangleDead 1 14 [67] 0 :=
  (goodT setting 1).cut tri_0_79 <|
  (goodT setting 1).cut tri_0_80 <|
  (goodT setting 1).cut tri_0_81 <|
  (goodT setting 1).cut tri_0_82 <|
  (goodT setting 1).cut tri_0_83 <|
  (goodT setting 1).stop tri_0_84
theorem tri_0_at_76 : TriangleDead 1 14 [76] 0 :=
  (goodT setting 1).cut tri_0_86 <|
  (goodT setting 1).cut tri_0_87 <|
  (goodT setting 1).cut tri_0_88 <|
  (goodT setting 1).stop tri_0_89
theorem tri_0_at_77 : TriangleDead 1 14 [77] 0 :=
  (goodT setting 1).cut tri_0_90 <|
  (goodT setting 1).cut tri_0_91 <|
  (goodT setting 1).cut tri_0_92 <|
  (goodT setting 1).cut tri_0_93 <|
  (goodT setting 1).stop tri_0_94
theorem second_0_at_78_then : SecondDead 1 [78] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [78])).cut second_0_23 <|
  (goodG setting ((triangle 1).state 10 476 [78])).cut second_0_24 <|
  (goodG setting ((triangle 1).state 10 476 [78])).stop second_0_25
theorem tri_0_at_78 : TriangleDead 1 14 [78] 0 :=
  (goodT setting 1).cut tri_0_95 <|
  (goodT setting 1).cut tri_0_96 <|
  (goodT setting 1).cut tri_0_97 <|
  openT setting second_0_at_78_then
theorem tri_0_at_90 : TriangleDead 1 14 [90] 0 :=
  (goodT setting 1).cut tri_0_99 <|
  (goodT setting 1).cut tri_0_100 <|
  (goodT setting 1).cut tri_0_101 <|
  (goodT setting 1).stop tri_0_102
theorem second_0_at_91_then : SecondDead 1 [91] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [91])).cut second_0_26 <|
  (goodG setting ((triangle 1).state 10 476 [91])).cut second_0_27 <|
  (goodG setting ((triangle 1).state 10 476 [91])).stop second_0_28
theorem tri_0_at_91 : TriangleDead 1 14 [91] 0 :=
  (goodT setting 1).cut tri_0_103 <|
  (goodT setting 1).cut tri_0_104 <|
  (goodT setting 1).cut tri_0_105 <|
  openT setting second_0_at_91_then
theorem tri_0_at_92 : TriangleDead 1 14 [92] 0 :=
  (goodT setting 1).cut tri_0_106 <|
  (goodT setting 1).cut tri_0_107 <|
  (goodT setting 1).stop tri_0_108
theorem tri_0_at_99 : TriangleDead 1 14 [99] 0 :=
  (goodT setting 1).cut tri_0_110 <|
  (goodT setting 1).cut tri_0_111 <|
  (goodT setting 1).cut tri_0_112 <|
  (goodT setting 1).stop tri_0_113
theorem tri_0_at_100 : TriangleDead 1 14 [100] 0 :=
  (goodT setting 1).cut tri_0_114 <|
  (goodT setting 1).cut tri_0_115 <|
  (goodT setting 1).cut tri_0_116 <|
  (goodT setting 1).cut tri_0_117 <|
  (goodT setting 1).stop tri_0_118
theorem second_0_at_101_then : SecondDead 1 [101] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [101])).cut second_0_29 <|
  (goodG setting ((triangle 1).state 10 476 [101])).cut second_0_30 <|
  (goodG setting ((triangle 1).state 10 476 [101])).stop second_0_31
theorem tri_0_at_101 : TriangleDead 1 14 [101] 0 :=
  (goodT setting 1).cut tri_0_119 <|
  (goodT setting 1).cut tri_0_120 <|
  (goodT setting 1).cut tri_0_121 <|
  (goodT setting 1).cut tri_0_122 <|
  openT setting second_0_at_101_then
theorem second_0_at_110_then : SecondDead 1 [110] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [110])).cut second_0_32 <|
  (goodG setting ((triangle 1).state 10 476 [110])).cut second_0_33 <|
  (goodG setting ((triangle 1).state 10 476 [110])).stop second_0_34
theorem tri_0_at_110 : TriangleDead 1 14 [110] 0 :=
  (goodT setting 1).cut tri_0_124 <|
  (goodT setting 1).cut tri_0_125 <|
  (goodT setting 1).cut tri_0_126 <|
  openT setting second_0_at_110_then
theorem second_0_at_111_then : SecondDead 1 [111] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [111])).cut second_0_35 <|
  (goodG setting ((triangle 1).state 10 476 [111])).cut second_0_36 <|
  (goodG setting ((triangle 1).state 10 476 [111])).cut second_0_37 <|
  (goodG setting ((triangle 1).state 10 476 [111])).stop second_0_38
theorem tri_0_at_111 : TriangleDead 1 14 [111] 0 :=
  (goodT setting 1).cut tri_0_127 <|
  (goodT setting 1).cut tri_0_128 <|
  (goodT setting 1).cut tri_0_129 <|
  (goodT setting 1).cut tri_0_130 <|
  openT setting second_0_at_111_then
theorem second_0_at_116_then : SecondDead 1 [116] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [116])).cut second_0_39 <|
  (goodG setting ((triangle 1).state 10 476 [116])).cut second_0_40 <|
  (goodG setting ((triangle 1).state 10 476 [116])).stop second_0_41
theorem tri_0_at_116 : TriangleDead 1 14 [116] 0 :=
  (goodT setting 1).cut tri_0_132 <|
  (goodT setting 1).cut tri_0_133 <|
  (goodT setting 1).cut tri_0_134 <|
  openT setting second_0_at_116_then
theorem tri_0_at_117 : TriangleDead 1 14 [117] 0 :=
  (goodT setting 1).cut tri_0_135 <|
  (goodT setting 1).cut tri_0_136 <|
  (goodT setting 1).cut tri_0_137 <|
  (goodT setting 1).stop tri_0_138
theorem tri_0_at_122 : TriangleDead 1 14 [122] 0 :=
  (goodT setting 1).cut tri_0_140 <|
  (goodT setting 1).cut tri_0_141 <|
  (goodT setting 1).cut tri_0_142 <|
  (goodT setting 1).stop tri_0_143
theorem second_0_at_123_then : SecondDead 1 [123] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [123])).cut second_0_42 <|
  (goodG setting ((triangle 1).state 10 476 [123])).cut second_0_43 <|
  (goodG setting ((triangle 1).state 10 476 [123])).stop second_0_44
theorem tri_0_at_123 : TriangleDead 1 14 [123] 0 :=
  (goodT setting 1).cut tri_0_144 <|
  (goodT setting 1).cut tri_0_145 <|
  (goodT setting 1).cut tri_0_146 <|
  openT setting second_0_at_123_then
theorem second_0_at_130_then : SecondDead 1 [130] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [130])).cut second_0_45 <|
  (goodG setting ((triangle 1).state 10 476 [130])).cut second_0_46 <|
  (goodG setting ((triangle 1).state 10 476 [130])).stop second_0_47
theorem tri_0_at_130 : TriangleDead 1 14 [130] 0 :=
  (goodT setting 1).cut tri_0_148 <|
  (goodT setting 1).cut tri_0_149 <|
  (goodT setting 1).cut tri_0_150 <|
  (goodT setting 1).cut tri_0_151 <|
  openT setting second_0_at_130_then
theorem tri_0_at_133 : TriangleDead 1 14 [133] 0 :=
  (goodT setting 1).cut tri_0_153 <|
  (goodT setting 1).cut tri_0_154 <|
  (goodT setting 1).stop tri_0_155
theorem second_0_at_157_then : SecondDead 1 [157] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [157])).cut second_0_48 <|
  (goodG setting ((triangle 1).state 10 476 [157])).cut second_0_49 <|
  (goodG setting ((triangle 1).state 10 476 [157])).stop second_0_50
theorem tri_0_at_157 : TriangleDead 1 14 [157] 0 :=
  (goodT setting 1).cut tri_0_157 <|
  (goodT setting 1).cut tri_0_158 <|
  (goodT setting 1).cut tri_0_159 <|
  (goodT setting 1).cut tri_0_160 <|
  openT setting second_0_at_157_then
theorem second_0_at_160_then : SecondDead 1 [160] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [160])).cut second_0_51 <|
  (goodG setting ((triangle 1).state 10 476 [160])).cut second_0_52 <|
  (goodG setting ((triangle 1).state 10 476 [160])).stop second_0_53
theorem tri_0_at_160 : TriangleDead 1 14 [160] 0 :=
  (goodT setting 1).cut tri_0_162 <|
  (goodT setting 1).cut tri_0_163 <|
  (goodT setting 1).cut tri_0_164 <|
  openT setting second_0_at_160_then
theorem second_0_at_164_then : SecondDead 1 [164] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [164])).cut second_0_54 <|
  (goodG setting ((triangle 1).state 10 476 [164])).cut second_0_55 <|
  (goodG setting ((triangle 1).state 10 476 [164])).stop second_0_56
theorem tri_0_at_164 : TriangleDead 1 14 [164] 0 :=
  (goodT setting 1).cut tri_0_166 <|
  (goodT setting 1).cut tri_0_167 <|
  (goodT setting 1).cut tri_0_168 <|
  openT setting second_0_at_164_then
theorem second_0_at_165_then : SecondDead 1 [165] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [165])).cut second_0_57 <|
  (goodG setting ((triangle 1).state 10 476 [165])).cut second_0_58 <|
  (goodG setting ((triangle 1).state 10 476 [165])).stop second_0_59
theorem tri_0_at_165 : TriangleDead 1 14 [165] 0 :=
  (goodT setting 1).cut tri_0_169 <|
  (goodT setting 1).cut tri_0_170 <|
  (goodT setting 1).cut tri_0_171 <|
  openT setting second_0_at_165_then
theorem tri_0_at_166 : TriangleDead 1 14 [166] 0 :=
  (goodT setting 1).cut tri_0_172 <|
  (goodT setting 1).cut tri_0_173 <|
  (goodT setting 1).cut tri_0_174 <|
  (goodT setting 1).stop tri_0_175
theorem second_0_at_170_then : SecondDead 1 [170] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [170])).cut second_0_60 <|
  (goodG setting ((triangle 1).state 10 476 [170])).cut second_0_61 <|
  (goodG setting ((triangle 1).state 10 476 [170])).cut second_0_62 <|
  (goodG setting ((triangle 1).state 10 476 [170])).stop second_0_63
theorem tri_0_at_170 : TriangleDead 1 14 [170] 0 :=
  (goodT setting 1).cut tri_0_177 <|
  (goodT setting 1).cut tri_0_178 <|
  (goodT setting 1).cut tri_0_179 <|
  (goodT setting 1).cut tri_0_180 <|
  (goodT setting 1).cut tri_0_181 <|
  openT setting second_0_at_170_then
theorem tri_0_at_182 : TriangleDead 1 14 [182] 0 :=
  (goodT setting 1).cut tri_0_183 <|
  (goodT setting 1).cut tri_0_184 <|
  (goodT setting 1).cut tri_0_185 <|
  (goodT setting 1).stop tri_0_186
theorem second_0_at_183_then : SecondDead 1 [183] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [183])).cut second_0_64 <|
  (goodG setting ((triangle 1).state 10 476 [183])).cut second_0_65 <|
  (goodG setting ((triangle 1).state 10 476 [183])).stop second_0_66
theorem tri_0_at_183 : TriangleDead 1 14 [183] 0 :=
  (goodT setting 1).cut tri_0_187 <|
  (goodT setting 1).cut tri_0_188 <|
  (goodT setting 1).cut tri_0_189 <|
  openT setting second_0_at_183_then
theorem second_0_at_186_then : SecondDead 1 [186] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [186])).cut second_0_67 <|
  (goodG setting ((triangle 1).state 10 476 [186])).cut second_0_68 <|
  (goodG setting ((triangle 1).state 10 476 [186])).stop second_0_69
theorem tri_0_at_186 : TriangleDead 1 14 [186] 0 :=
  (goodT setting 1).cut tri_0_191 <|
  (goodT setting 1).cut tri_0_192 <|
  (goodT setting 1).cut tri_0_193 <|
  openT setting second_0_at_186_then
theorem second_0_at_187_then : SecondDead 1 [187] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [187])).cut second_0_70 <|
  (goodG setting ((triangle 1).state 10 476 [187])).cut second_0_71 <|
  (goodG setting ((triangle 1).state 10 476 [187])).stop second_0_72
theorem tri_0_at_187 : TriangleDead 1 14 [187] 0 :=
  (goodT setting 1).cut tri_0_194 <|
  (goodT setting 1).cut tri_0_195 <|
  (goodT setting 1).cut tri_0_196 <|
  openT setting second_0_at_187_then
theorem tri_0_at_188 : TriangleDead 1 14 [188] 0 :=
  (goodT setting 1).cut tri_0_197 <|
  (goodT setting 1).cut tri_0_198 <|
  (goodT setting 1).stop tri_0_199
theorem second_0_at_189_then : SecondDead 1 [189] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [189])).cut second_0_73 <|
  (goodG setting ((triangle 1).state 10 476 [189])).cut second_0_74 <|
  (goodG setting ((triangle 1).state 10 476 [189])).stop second_0_75
theorem tri_0_at_189 : TriangleDead 1 14 [189] 0 :=
  (goodT setting 1).cut tri_0_200 <|
  (goodT setting 1).cut tri_0_201 <|
  (goodT setting 1).cut tri_0_202 <|
  openT setting second_0_at_189_then
theorem second_0_at_190_then : SecondDead 1 [190] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [190])).cut second_0_76 <|
  (goodG setting ((triangle 1).state 10 476 [190])).cut second_0_77 <|
  (goodG setting ((triangle 1).state 10 476 [190])).stop second_0_78
theorem tri_0_at_190 : TriangleDead 1 14 [190] 0 :=
  (goodT setting 1).cut tri_0_203 <|
  (goodT setting 1).cut tri_0_204 <|
  (goodT setting 1).cut tri_0_205 <|
  openT setting second_0_at_190_then
theorem second_0_at_191_then : SecondDead 1 [191] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [191])).cut second_0_79 <|
  (goodG setting ((triangle 1).state 10 476 [191])).cut second_0_80 <|
  (goodG setting ((triangle 1).state 10 476 [191])).stop second_0_81
theorem tri_0_at_191 : TriangleDead 1 14 [191] 0 :=
  (goodT setting 1).cut tri_0_206 <|
  (goodT setting 1).cut tri_0_207 <|
  openT setting second_0_at_191_then
theorem tri_0_at_192 : TriangleDead 1 14 [192] 0 :=
  (goodT setting 1).cut tri_0_208 <|
  (goodT setting 1).cut tri_0_209 <|
  (goodT setting 1).stop tri_0_210
theorem tri_0_at_193 : TriangleDead 1 14 [193] 0 :=
  (goodT setting 1).cut tri_0_211 <|
  (goodT setting 1).cut tri_0_212 <|
  (goodT setting 1).stop tri_0_213
theorem second_0_at_194_then : SecondDead 1 [194] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [194])).cut second_0_82 <|
  (goodG setting ((triangle 1).state 10 476 [194])).cut second_0_83 <|
  (goodG setting ((triangle 1).state 10 476 [194])).stop second_0_84
theorem tri_0_at_194 : TriangleDead 1 14 [194] 0 :=
  (goodT setting 1).cut tri_0_214 <|
  (goodT setting 1).cut tri_0_215 <|
  (goodT setting 1).cut tri_0_216 <|
  openT setting second_0_at_194_then
theorem tri_0_at_199 : TriangleDead 1 14 [199] 0 :=
  (goodT setting 1).cut tri_0_218 <|
  (goodT setting 1).cut tri_0_219 <|
  (goodT setting 1).stop tri_0_220
theorem second_0_at_204_then : SecondDead 1 [204] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [204])).cut second_0_85 <|
  (goodG setting ((triangle 1).state 10 476 [204])).cut second_0_86 <|
  (goodG setting ((triangle 1).state 10 476 [204])).stop second_0_87
theorem tri_0_at_204 : TriangleDead 1 14 [204] 0 :=
  (goodT setting 1).cut tri_0_222 <|
  (goodT setting 1).cut tri_0_223 <|
  (goodT setting 1).cut tri_0_224 <|
  openT setting second_0_at_204_then
theorem tri_0_at_205 : TriangleDead 1 14 [205] 0 :=
  (goodT setting 1).cut tri_0_225 <|
  (goodT setting 1).cut tri_0_226 <|
  (goodT setting 1).stop tri_0_227
theorem second_0_at_206_then : SecondDead 1 [206] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [206])).cut second_0_88 <|
  (goodG setting ((triangle 1).state 10 476 [206])).cut second_0_89 <|
  (goodG setting ((triangle 1).state 10 476 [206])).stop second_0_90
theorem tri_0_at_206 : TriangleDead 1 14 [206] 0 :=
  (goodT setting 1).cut tri_0_228 <|
  (goodT setting 1).cut tri_0_229 <|
  (goodT setting 1).cut tri_0_230 <|
  openT setting second_0_at_206_then
theorem second_0_at_209_then : SecondDead 1 [209] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [209])).cut second_0_91 <|
  (goodG setting ((triangle 1).state 10 476 [209])).cut second_0_92 <|
  (goodG setting ((triangle 1).state 10 476 [209])).cut second_0_93 <|
  (goodG setting ((triangle 1).state 10 476 [209])).stop second_0_94
theorem tri_0_at_209 : TriangleDead 1 14 [209] 0 :=
  (goodT setting 1).cut tri_0_232 <|
  (goodT setting 1).cut tri_0_233 <|
  (goodT setting 1).cut tri_0_234 <|
  openT setting second_0_at_209_then
theorem second_0_at_214_then : SecondDead 1 [214] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [214])).cut second_0_95 <|
  (goodG setting ((triangle 1).state 10 476 [214])).cut second_0_96 <|
  (goodG setting ((triangle 1).state 10 476 [214])).stop second_0_97
theorem tri_0_at_214 : TriangleDead 1 14 [214] 0 :=
  (goodT setting 1).cut tri_0_236 <|
  (goodT setting 1).cut tri_0_237 <|
  openT setting second_0_at_214_then
theorem second_0_at_218_then : SecondDead 1 [218] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [218])).cut second_0_98 <|
  (goodG setting ((triangle 1).state 10 476 [218])).cut second_0_99 <|
  (goodG setting ((triangle 1).state 10 476 [218])).stop second_0_100
theorem tri_0_at_218 : TriangleDead 1 14 [218] 0 :=
  (goodT setting 1).cut tri_0_239 <|
  (goodT setting 1).cut tri_0_240 <|
  openT setting second_0_at_218_then
theorem second_0_at_225_then : SecondDead 1 [225] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [225])).cut second_0_101 <|
  (goodG setting ((triangle 1).state 10 476 [225])).cut second_0_102 <|
  (goodG setting ((triangle 1).state 10 476 [225])).cut second_0_103 <|
  (goodG setting ((triangle 1).state 10 476 [225])).stop second_0_104
theorem tri_0_at_225 : TriangleDead 1 14 [225] 0 :=
  (goodT setting 1).cut tri_0_242 <|
  (goodT setting 1).cut tri_0_243 <|
  (goodT setting 1).cut tri_0_244 <|
  openT setting second_0_at_225_then
theorem second_0_at_228_then : SecondDead 1 [228] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [228])).cut second_0_105 <|
  (goodG setting ((triangle 1).state 10 476 [228])).cut second_0_106 <|
  (goodG setting ((triangle 1).state 10 476 [228])).stop second_0_107
theorem tri_0_at_228 : TriangleDead 1 14 [228] 0 :=
  (goodT setting 1).cut tri_0_246 <|
  (goodT setting 1).cut tri_0_247 <|
  (goodT setting 1).cut tri_0_248 <|
  openT setting second_0_at_228_then
theorem second_0_at_229_then : SecondDead 1 [229] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [229])).cut second_0_108 <|
  (goodG setting ((triangle 1).state 10 476 [229])).cut second_0_109 <|
  (goodG setting ((triangle 1).state 10 476 [229])).stop second_0_110
theorem tri_0_at_229 : TriangleDead 1 14 [229] 0 :=
  (goodT setting 1).cut tri_0_249 <|
  (goodT setting 1).cut tri_0_250 <|
  openT setting second_0_at_229_then
theorem second_0_at_230_then : SecondDead 1 [230] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [230])).cut second_0_111 <|
  (goodG setting ((triangle 1).state 10 476 [230])).cut second_0_112 <|
  (goodG setting ((triangle 1).state 10 476 [230])).stop second_0_113
theorem tri_0_at_230 : TriangleDead 1 14 [230] 0 :=
  (goodT setting 1).cut tri_0_251 <|
  (goodT setting 1).cut tri_0_252 <|
  (goodT setting 1).cut tri_0_253 <|
  openT setting second_0_at_230_then
theorem tri_0_at_233 : TriangleDead 1 14 [233] 0 :=
  (goodT setting 1).cut tri_0_255 <|
  (goodT setting 1).cut tri_0_256 <|
  (goodT setting 1).stop tri_0_257
theorem second_0_at_234_then : SecondDead 1 [234] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [234])).cut second_0_114 <|
  (goodG setting ((triangle 1).state 10 476 [234])).cut second_0_115 <|
  (goodG setting ((triangle 1).state 10 476 [234])).stop second_0_116
theorem tri_0_at_234 : TriangleDead 1 14 [234] 0 :=
  (goodT setting 1).cut tri_0_258 <|
  (goodT setting 1).cut tri_0_259 <|
  openT setting second_0_at_234_then
theorem second_0_at_243_then : SecondDead 1 [243] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [243])).cut second_0_117 <|
  (goodG setting ((triangle 1).state 10 476 [243])).cut second_0_118 <|
  (goodG setting ((triangle 1).state 10 476 [243])).stop second_0_119
theorem tri_0_at_243 : TriangleDead 1 14 [243] 0 :=
  (goodT setting 1).cut tri_0_261 <|
  (goodT setting 1).cut tri_0_262 <|
  openT setting second_0_at_243_then
theorem tri_0_at_244 : TriangleDead 1 14 [244] 0 :=
  (goodT setting 1).cut tri_0_263 <|
  (goodT setting 1).cut tri_0_264 <|
  (goodT setting 1).stop tri_0_265
theorem tri_0_at_247 : TriangleDead 1 14 [247] 0 :=
  (goodT setting 1).cut tri_0_267 <|
  (goodT setting 1).cut tri_0_268 <|
  (goodT setting 1).stop tri_0_269
theorem second_0_at_248_then : SecondDead 1 [248] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [248])).cut second_0_120 <|
  (goodG setting ((triangle 1).state 10 476 [248])).cut second_0_121 <|
  (goodG setting ((triangle 1).state 10 476 [248])).cut second_0_122 <|
  (goodG setting ((triangle 1).state 10 476 [248])).stop second_0_123
theorem tri_0_at_248 : TriangleDead 1 14 [248] 0 :=
  (goodT setting 1).cut tri_0_270 <|
  (goodT setting 1).cut tri_0_271 <|
  (goodT setting 1).cut tri_0_272 <|
  openT setting second_0_at_248_then
theorem second_0_at_249_then : SecondDead 1 [249] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [249])).cut second_0_124 <|
  (goodG setting ((triangle 1).state 10 476 [249])).cut second_0_125 <|
  (goodG setting ((triangle 1).state 10 476 [249])).stop second_0_126
theorem tri_0_at_249 : TriangleDead 1 14 [249] 0 :=
  (goodT setting 1).cut tri_0_273 <|
  (goodT setting 1).cut tri_0_274 <|
  openT setting second_0_at_249_then
theorem tri_0_at_252 : TriangleDead 1 14 [252] 0 :=
  (goodT setting 1).cut tri_0_276 <|
  (goodT setting 1).cut tri_0_277 <|
  (goodT setting 1).stop tri_0_278
theorem second_0_at_259_then : SecondDead 1 [259] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [259])).cut second_0_127 <|
  (goodG setting ((triangle 1).state 10 476 [259])).cut second_0_128 <|
  (goodG setting ((triangle 1).state 10 476 [259])).stop second_0_129
theorem tri_0_at_259 : TriangleDead 1 14 [259] 0 :=
  (goodT setting 1).cut tri_0_280 <|
  (goodT setting 1).cut tri_0_281 <|
  openT setting second_0_at_259_then
theorem second_0_at_263_then : SecondDead 1 [263] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [263])).cut second_0_130 <|
  (goodG setting ((triangle 1).state 10 476 [263])).cut second_0_131 <|
  (goodG setting ((triangle 1).state 10 476 [263])).stop second_0_132
theorem tri_0_at_263 : TriangleDead 1 14 [263] 0 :=
  (goodT setting 1).cut tri_0_283 <|
  (goodT setting 1).cut tri_0_284 <|
  openT setting second_0_at_263_then
theorem tri_0_at_268 : TriangleDead 1 14 [268] 0 :=
  (goodT setting 1).cut tri_0_286 <|
  (goodT setting 1).stop tri_0_287
theorem tri_0_at_271 : TriangleDead 1 14 [271] 0 :=
  (goodT setting 1).cut tri_0_289 <|
  (goodT setting 1).cut tri_0_290 <|
  (goodT setting 1).stop tri_0_291
theorem second_0_at_272_then : SecondDead 1 [272] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [272])).cut second_0_133 <|
  (goodG setting ((triangle 1).state 10 476 [272])).cut second_0_134 <|
  (goodG setting ((triangle 1).state 10 476 [272])).stop second_0_135
theorem tri_0_at_272 : TriangleDead 1 14 [272] 0 :=
  (goodT setting 1).cut tri_0_292 <|
  (goodT setting 1).cut tri_0_293 <|
  openT setting second_0_at_272_then
theorem second_0_at_273_then : SecondDead 1 [273] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [273])).cut second_0_136 <|
  (goodG setting ((triangle 1).state 10 476 [273])).cut second_0_137 <|
  (goodG setting ((triangle 1).state 10 476 [273])).stop second_0_138
theorem tri_0_at_273 : TriangleDead 1 14 [273] 0 :=
  (goodT setting 1).cut tri_0_294 <|
  openT setting second_0_at_273_then
theorem second_0_at_278_then : SecondDead 1 [278] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [278])).cut second_0_139 <|
  (goodG setting ((triangle 1).state 10 476 [278])).cut second_0_140 <|
  (goodG setting ((triangle 1).state 10 476 [278])).stop second_0_141
theorem tri_0_at_278 : TriangleDead 1 14 [278] 0 :=
  (goodT setting 1).cut tri_0_296 <|
  (goodT setting 1).cut tri_0_297 <|
  openT setting second_0_at_278_then
theorem tri_0_at_283 : TriangleDead 1 14 [283] 0 :=
  (goodT setting 1).cut tri_0_299 <|
  (goodT setting 1).stop tri_0_300
theorem tri_0_at_284 : TriangleDead 1 14 [284] 0 :=
  (goodT setting 1).cut tri_0_301 <|
  (goodT setting 1).cut tri_0_302 <|
  (goodT setting 1).stop tri_0_303
theorem tri_0_at_285 : TriangleDead 1 14 [285] 0 :=
  (goodT setting 1).cut tri_0_304 <|
  (goodT setting 1).stop tri_0_305
theorem second_0_at_286_then : SecondDead 1 [286] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [286])).cut second_0_142 <|
  (goodG setting ((triangle 1).state 10 476 [286])).cut second_0_143 <|
  (goodG setting ((triangle 1).state 10 476 [286])).stop second_0_144
theorem tri_0_at_286 : TriangleDead 1 14 [286] 0 :=
  (goodT setting 1).cut tri_0_306 <|
  openT setting second_0_at_286_then
theorem second_0_at_288_then : SecondDead 1 [288] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [288])).cut second_0_145 <|
  (goodG setting ((triangle 1).state 10 476 [288])).cut second_0_146 <|
  (goodG setting ((triangle 1).state 10 476 [288])).stop second_0_147
theorem tri_0_at_288 : TriangleDead 1 14 [288] 0 :=
  (goodT setting 1).cut tri_0_308 <|
  openT setting second_0_at_288_then
theorem second_0_at_289_then : SecondDead 1 [289] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [289])).cut second_0_148 <|
  (goodG setting ((triangle 1).state 10 476 [289])).cut second_0_149 <|
  (goodG setting ((triangle 1).state 10 476 [289])).stop second_0_150
theorem tri_0_at_289 : TriangleDead 1 14 [289] 0 :=
  (goodT setting 1).cut tri_0_309 <|
  (goodT setting 1).cut tri_0_310 <|
  openT setting second_0_at_289_then
theorem second_0_at_290_then : SecondDead 1 [290] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [290])).cut second_0_151 <|
  (goodG setting ((triangle 1).state 10 476 [290])).cut second_0_152 <|
  (goodG setting ((triangle 1).state 10 476 [290])).stop second_0_153
theorem tri_0_at_290 : TriangleDead 1 14 [290] 0 :=
  (goodT setting 1).cut tri_0_311 <|
  openT setting second_0_at_290_then
theorem tri_0_at_291 : TriangleDead 1 14 [291] 0 :=
  (goodT setting 1).cut tri_0_312 <|
  (goodT setting 1).stop tri_0_313
theorem tri_0_at_294 : TriangleDead 1 14 [294] 0 :=
  (goodT setting 1).cut tri_0_315 <|
  (goodT setting 1).cut tri_0_316 <|
  (goodT setting 1).stop tri_0_317
theorem second_0_at_295_then : SecondDead 1 [295] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [295])).cut second_0_154 <|
  (goodG setting ((triangle 1).state 10 476 [295])).cut second_0_155 <|
  (goodG setting ((triangle 1).state 10 476 [295])).stop second_0_156
theorem tri_0_at_295 : TriangleDead 1 14 [295] 0 :=
  (goodT setting 1).cut tri_0_318 <|
  openT setting second_0_at_295_then
theorem second_0_at_311_then : SecondDead 1 [311] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [311])).cut second_0_157 <|
  (goodG setting ((triangle 1).state 10 476 [311])).cut second_0_158 <|
  (goodG setting ((triangle 1).state 10 476 [311])).stop second_0_159
theorem tri_0_at_311 : TriangleDead 1 14 [311] 0 :=
  (goodT setting 1).cut tri_0_320 <|
  (goodT setting 1).cut tri_0_321 <|
  openT setting second_0_at_311_then
theorem tri_0_at_312 : TriangleDead 1 14 [312] 0 :=
  (goodT setting 1).cut tri_0_322 <|
  (goodT setting 1).stop tri_0_323
theorem second_0_at_313_then : SecondDead 1 [313] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [313])).cut second_0_160 <|
  (goodG setting ((triangle 1).state 10 476 [313])).cut second_0_161 <|
  (goodG setting ((triangle 1).state 10 476 [313])).cut second_0_162 <|
  (goodG setting ((triangle 1).state 10 476 [313])).stop second_0_163
theorem tri_0_at_313 : TriangleDead 1 14 [313] 0 :=
  (goodT setting 1).cut tri_0_324 <|
  openT setting second_0_at_313_then
theorem second_0_at_317_then : SecondDead 1 [317] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [317])).cut second_0_164 <|
  (goodG setting ((triangle 1).state 10 476 [317])).cut second_0_165 <|
  (goodG setting ((triangle 1).state 10 476 [317])).cut second_0_166 <|
  (goodG setting ((triangle 1).state 10 476 [317])).stop second_0_167
theorem tri_0_at_317 : TriangleDead 1 14 [317] 0 :=
  (goodT setting 1).cut tri_0_326 <|
  (goodT setting 1).cut tri_0_327 <|
  openT setting second_0_at_317_then
theorem second_0_at_344_then : SecondDead 1 [344] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [344])).cut second_0_168 <|
  (goodG setting ((triangle 1).state 10 476 [344])).cut second_0_169 <|
  (goodG setting ((triangle 1).state 10 476 [344])).stop second_0_170
theorem tri_0_at_344 : TriangleDead 1 14 [344] 0 :=
  (goodT setting 1).cut tri_0_329 <|
  openT setting second_0_at_344_then
theorem tri_0_at_347 : TriangleDead 1 14 [347] 0 :=
  (goodT setting 1).cut tri_0_331 <|
  (goodT setting 1).stop tri_0_332
theorem second_0_at_354_then : SecondDead 1 [354] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [354])).cut second_0_171 <|
  (goodG setting ((triangle 1).state 10 476 [354])).cut second_0_172 <|
  (goodG setting ((triangle 1).state 10 476 [354])).stop second_0_173
theorem tri_0_at_354 : TriangleDead 1 14 [354] 0 :=
  (goodT setting 1).cut tri_0_334 <|
  openT setting second_0_at_354_then
theorem tri_0_at_355 : TriangleDead 1 14 [355] 0 :=
  (goodT setting 1).cut tri_0_335 <|
  (goodT setting 1).stop tri_0_336
theorem second_0_at_360_then : SecondDead 1 [360] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [360])).cut second_0_174 <|
  (goodG setting ((triangle 1).state 10 476 [360])).cut second_0_175 <|
  (goodG setting ((triangle 1).state 10 476 [360])).cut second_0_176 <|
  (goodG setting ((triangle 1).state 10 476 [360])).stop second_0_177
theorem tri_0_at_360 : TriangleDead 1 14 [360] 0 :=
  (goodT setting 1).cut tri_0_338 <|
  openT setting second_0_at_360_then
theorem tri_0_at_361 : TriangleDead 1 14 [361] 0 :=
  (goodT setting 1).cut tri_0_339 <|
  (goodT setting 1).stop tri_0_340
theorem second_0_at_366_then : SecondDead 1 [366] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [366])).cut second_0_178 <|
  (goodG setting ((triangle 1).state 10 476 [366])).cut second_0_179 <|
  (goodG setting ((triangle 1).state 10 476 [366])).stop second_0_180
theorem tri_0_at_366 : TriangleDead 1 14 [366] 0 :=
  (goodT setting 1).cut tri_0_342 <|
  openT setting second_0_at_366_then
theorem second_0_at_367_then : SecondDead 1 [367] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [367])).cut second_0_181 <|
  (goodG setting ((triangle 1).state 10 476 [367])).cut second_0_182 <|
  (goodG setting ((triangle 1).state 10 476 [367])).stop second_0_183
theorem tri_0_at_367 : TriangleDead 1 14 [367] 0 :=
  (goodT setting 1).cut tri_0_343 <|
  openT setting second_0_at_367_then
theorem second_0_at_377_then : SecondDead 1 [377] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [377])).cut second_0_184 <|
  (goodG setting ((triangle 1).state 10 476 [377])).cut second_0_185 <|
  (goodG setting ((triangle 1).state 10 476 [377])).stop second_0_186
theorem tri_0_at_377 : TriangleDead 1 14 [377] 0 :=
  (goodT setting 1).cut tri_0_345 <|
  openT setting second_0_at_377_then
theorem second_0_at_378_then : SecondDead 1 [378] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [378])).cut second_0_187 <|
  (goodG setting ((triangle 1).state 10 476 [378])).cut second_0_188 <|
  (goodG setting ((triangle 1).state 10 476 [378])).stop second_0_189
theorem tri_0_at_378 : TriangleDead 1 14 [378] 0 :=
  (goodT setting 1).cut tri_0_346 <|
  openT setting second_0_at_378_then
theorem second_0_at_387_then : SecondDead 1 [387] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [387])).cut second_0_190 <|
  (goodG setting ((triangle 1).state 10 476 [387])).cut second_0_191 <|
  (goodG setting ((triangle 1).state 10 476 [387])).stop second_0_192
theorem tri_0_at_387 : TriangleDead 1 14 [387] 0 :=
  (goodT setting 1).cut tri_0_349 <|
  openT setting second_0_at_387_then
theorem tri_0_at_399 : TriangleDead 1 14 [399] 0 :=
  (goodT setting 1).cut tri_0_351 <|
  (goodT setting 1).stop tri_0_352
theorem second_0_at_401_then : SecondDead 1 [401] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [401])).cut second_0_193 <|
  (goodG setting ((triangle 1).state 10 476 [401])).cut second_0_194 <|
  (goodG setting ((triangle 1).state 10 476 [401])).stop second_0_195
theorem tri_0_at_401 : TriangleDead 1 14 [401] 0 :=
  (goodT setting 1).cut tri_0_354 <|
  openT setting second_0_at_401_then
theorem second_0_at_410_then : SecondDead 1 [410] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [410])).cut second_0_196 <|
  (goodG setting ((triangle 1).state 10 476 [410])).cut second_0_197 <|
  (goodG setting ((triangle 1).state 10 476 [410])).stop second_0_198
theorem tri_0_at_410 : TriangleDead 1 14 [410] 0 :=
  (goodT setting 1).cut tri_0_356 <|
  openT setting second_0_at_410_then
theorem second_0_at_413_then : SecondDead 1 [413] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [413])).cut second_0_199 <|
  (goodG setting ((triangle 1).state 10 476 [413])).cut second_0_200 <|
  (goodG setting ((triangle 1).state 10 476 [413])).stop second_0_201
theorem tri_0_at_413 : TriangleDead 1 14 [413] 0 :=
  (goodT setting 1).cut tri_0_358 <|
  openT setting second_0_at_413_then
theorem tri_0_at_414 : TriangleDead 1 14 [414] 0 :=
  (goodT setting 1).cut tri_0_359 <|
  (goodT setting 1).stop tri_0_360
theorem second_0_at_416_then : SecondDead 1 [416] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [416])).cut second_0_202 <|
  (goodG setting ((triangle 1).state 10 476 [416])).cut second_0_203 <|
  (goodG setting ((triangle 1).state 10 476 [416])).stop second_0_204
theorem tri_0_at_416 : TriangleDead 1 14 [416] 0 :=
  (goodT setting 1).cut tri_0_362 <|
  openT setting second_0_at_416_then
theorem second_0_at_428_then : SecondDead 1 [428] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [428])).cut second_0_205 <|
  (goodG setting ((triangle 1).state 10 476 [428])).cut second_0_206 <|
  (goodG setting ((triangle 1).state 10 476 [428])).stop second_0_207
theorem tri_0_at_428 : TriangleDead 1 14 [428] 0 :=
  (goodT setting 1).cut tri_0_366 <|
  openT setting second_0_at_428_then
theorem second_0_at_431_then : SecondDead 1 [431] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [431])).cut second_0_208 <|
  (goodG setting ((triangle 1).state 10 476 [431])).cut second_0_209 <|
  (goodG setting ((triangle 1).state 10 476 [431])).stop second_0_210
theorem tri_0_at_431 : TriangleDead 1 14 [431] 0 :=
  (goodT setting 1).cut tri_0_368 <|
  openT setting second_0_at_431_then
theorem second_0_at_444_then : SecondDead 1 [444] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [444])).cut second_0_211 <|
  (goodG setting ((triangle 1).state 10 476 [444])).cut second_0_212 <|
  (goodG setting ((triangle 1).state 10 476 [444])).stop second_0_213
theorem tri_0_at_444 : TriangleDead 1 14 [444] 0 :=
  (goodT setting 1).cut tri_0_370 <|
  openT setting second_0_at_444_then
theorem second_0_at_451_then : SecondDead 1 [451] 14 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [451])).cut second_0_214 <|
  (goodG setting ((triangle 1).state 10 476 [451])).cut second_0_215 <|
  (goodG setting ((triangle 1).state 10 476 [451])).stop second_0_216
theorem tri_0_at_451 : TriangleDead 1 14 [451] 0 :=
  (goodT setting 1).cut tri_0_372 <|
  openT setting second_0_at_451_then
theorem second_0_then_14 : SecondDead 1 [] 14 [14] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_218 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_219 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_220
theorem second_0_then_25 : SecondDead 1 [] 14 [25] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_222 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_223 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_224
theorem second_0_then_26 : SecondDead 1 [] 14 [26] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_225 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_226 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_227
theorem second_0_then_46 : SecondDead 1 [] 14 [46] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_230 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_231 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_232
theorem second_0_then_49 : SecondDead 1 [] 14 [49] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_234 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_235 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_236
theorem second_0_then_55 : SecondDead 1 [] 14 [55] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_238 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_239 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_240
theorem second_0_then_60 : SecondDead 1 [] 14 [60] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_242 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_243 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_244
theorem second_0_then_61 : SecondDead 1 [] 14 [61] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_245 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_246 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_247
theorem second_0_then_64 : SecondDead 1 [] 14 [64] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_250 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_251 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_252
theorem second_0_then_67 : SecondDead 1 [] 14 [67] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_254 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_255 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_256
theorem second_0_then_77 : SecondDead 1 [] 14 [77] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_258 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_259 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_260
theorem second_0_then_92 : SecondDead 1 [] 14 [92] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_264 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_265
theorem second_0_then_100 : SecondDead 1 [] 14 [100] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_267 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_268 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_269
theorem second_0_then_122 : SecondDead 1 [] 14 [122] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_275 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_276 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_277
theorem second_0_then_133 : SecondDead 1 [] 14 [133] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_280 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_281 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_282
theorem second_0_then_166 : SecondDead 1 [] 14 [166] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_287 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_288 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_289
theorem second_0_then_188 : SecondDead 1 [] 14 [188] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_295 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_296 <|
  (goodG setting ((triangle 1).state 10 476 [])).stop second_0_297
theorem rest_0_then : RestDead 1 [] 15 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_1 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_2 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_3 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_4 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_5 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_6 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_7 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_8 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_9 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_10 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_11 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_12 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_13 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_14 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_15 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_16 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_17 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_18 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_19 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_20 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_21 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_22 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_23 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_24 <|
  (goodG setting ((triangle 1).state 10 476 [])).rest rest_0_25 <|
  DeadR.none
theorem second_0_then : SecondDead 1 [] 15 [] 0 :=
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_217 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_14 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_221 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_25 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_26 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_228 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_229 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_46 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_233 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_49 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_237 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_55 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_241 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_60 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_61 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_248 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_249 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_64 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_253 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_67 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_257 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_77 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_261 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_262 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_263 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_92 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_266 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_100 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_270 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_271 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_272 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_273 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_274 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_122 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_278 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_279 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_133 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_283 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_284 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_285 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_286 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_166 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_290 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_291 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_292 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_293 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_294 <|
  (goodG setting ((triangle 1).state 10 476 [])).point (path := []) second_0_then_188 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_298 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_299 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_300 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_301 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_302 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_303 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_304 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_305 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_306 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_307 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_308 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_309 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_310 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_311 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_312 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_313 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_314 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_315 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_316 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_317 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_318 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_319 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_320 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_321 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_322 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_323 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_324 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_325 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_326 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_327 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_328 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_329 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_330 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_331 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_332 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_333 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_334 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_335 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_336 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_337 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_338 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_339 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_340 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_341 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_342 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_343 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_344 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_345 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_346 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_347 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_348 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_349 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_350 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_351 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_352 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_353 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_354 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_355 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_356 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_357 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_358 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_359 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_360 <|
  (goodG setting ((triangle 1).state 10 476 [])).cut second_0_361 <|
  openG rest_0_then
theorem tri_0 : TriangleDead 1 15 [] 0 :=
  (goodT setting 1).cut tri_0_1 <|
  (goodT setting 1).point (path := []) tri_0_at_14 <|
  (goodT setting 1).cut tri_0_8 <|
  (goodT setting 1).point (path := []) tri_0_at_25 <|
  (goodT setting 1).point (path := []) tri_0_at_26 <|
  (goodT setting 1).cut tri_0_21 <|
  (goodT setting 1).point (path := []) tri_0_at_33 <|
  (goodT setting 1).cut tri_0_26 <|
  (goodT setting 1).point (path := []) tri_0_at_36 <|
  (goodT setting 1).cut tri_0_34 <|
  (goodT setting 1).point (path := []) tri_0_at_46 <|
  (goodT setting 1).cut tri_0_39 <|
  (goodT setting 1).point (path := []) tri_0_at_49 <|
  (goodT setting 1).point (path := []) tri_0_at_50 <|
  (goodT setting 1).cut tri_0_51 <|
  (goodT setting 1).point (path := []) tri_0_at_55 <|
  (goodT setting 1).cut tri_0_56 <|
  (goodT setting 1).point (path := []) tri_0_at_60 <|
  (goodT setting 1).point (path := []) tri_0_at_61 <|
  (goodT setting 1).point (path := []) tri_0_at_62 <|
  (goodT setting 1).point (path := []) tri_0_at_63 <|
  (goodT setting 1).point (path := []) tri_0_at_64 <|
  (goodT setting 1).cut tri_0_78 <|
  (goodT setting 1).point (path := []) tri_0_at_67 <|
  (goodT setting 1).cut tri_0_85 <|
  (goodT setting 1).point (path := []) tri_0_at_76 <|
  (goodT setting 1).point (path := []) tri_0_at_77 <|
  (goodT setting 1).point (path := []) tri_0_at_78 <|
  (goodT setting 1).cut tri_0_98 <|
  (goodT setting 1).point (path := []) tri_0_at_90 <|
  (goodT setting 1).point (path := []) tri_0_at_91 <|
  (goodT setting 1).point (path := []) tri_0_at_92 <|
  (goodT setting 1).cut tri_0_109 <|
  (goodT setting 1).point (path := []) tri_0_at_99 <|
  (goodT setting 1).point (path := []) tri_0_at_100 <|
  (goodT setting 1).point (path := []) tri_0_at_101 <|
  (goodT setting 1).cut tri_0_123 <|
  (goodT setting 1).point (path := []) tri_0_at_110 <|
  (goodT setting 1).point (path := []) tri_0_at_111 <|
  (goodT setting 1).cut tri_0_131 <|
  (goodT setting 1).point (path := []) tri_0_at_116 <|
  (goodT setting 1).point (path := []) tri_0_at_117 <|
  (goodT setting 1).cut tri_0_139 <|
  (goodT setting 1).point (path := []) tri_0_at_122 <|
  (goodT setting 1).point (path := []) tri_0_at_123 <|
  (goodT setting 1).cut tri_0_147 <|
  (goodT setting 1).point (path := []) tri_0_at_130 <|
  (goodT setting 1).cut tri_0_152 <|
  (goodT setting 1).point (path := []) tri_0_at_133 <|
  (goodT setting 1).cut tri_0_156 <|
  (goodT setting 1).point (path := []) tri_0_at_157 <|
  (goodT setting 1).cut tri_0_161 <|
  (goodT setting 1).point (path := []) tri_0_at_160 <|
  (goodT setting 1).cut tri_0_165 <|
  (goodT setting 1).point (path := []) tri_0_at_164 <|
  (goodT setting 1).point (path := []) tri_0_at_165 <|
  (goodT setting 1).point (path := []) tri_0_at_166 <|
  (goodT setting 1).cut tri_0_176 <|
  (goodT setting 1).point (path := []) tri_0_at_170 <|
  (goodT setting 1).cut tri_0_182 <|
  (goodT setting 1).point (path := []) tri_0_at_182 <|
  (goodT setting 1).point (path := []) tri_0_at_183 <|
  (goodT setting 1).cut tri_0_190 <|
  (goodT setting 1).point (path := []) tri_0_at_186 <|
  (goodT setting 1).point (path := []) tri_0_at_187 <|
  (goodT setting 1).point (path := []) tri_0_at_188 <|
  (goodT setting 1).point (path := []) tri_0_at_189 <|
  (goodT setting 1).point (path := []) tri_0_at_190 <|
  (goodT setting 1).point (path := []) tri_0_at_191 <|
  (goodT setting 1).point (path := []) tri_0_at_192 <|
  (goodT setting 1).point (path := []) tri_0_at_193 <|
  (goodT setting 1).point (path := []) tri_0_at_194 <|
  (goodT setting 1).cut tri_0_217 <|
  (goodT setting 1).point (path := []) tri_0_at_199 <|
  (goodT setting 1).cut tri_0_221 <|
  (goodT setting 1).point (path := []) tri_0_at_204 <|
  (goodT setting 1).point (path := []) tri_0_at_205 <|
  (goodT setting 1).point (path := []) tri_0_at_206 <|
  (goodT setting 1).cut tri_0_231 <|
  (goodT setting 1).point (path := []) tri_0_at_209 <|
  (goodT setting 1).cut tri_0_235 <|
  (goodT setting 1).point (path := []) tri_0_at_214 <|
  (goodT setting 1).cut tri_0_238 <|
  (goodT setting 1).point (path := []) tri_0_at_218 <|
  (goodT setting 1).cut tri_0_241 <|
  (goodT setting 1).point (path := []) tri_0_at_225 <|
  (goodT setting 1).cut tri_0_245 <|
  (goodT setting 1).point (path := []) tri_0_at_228 <|
  (goodT setting 1).point (path := []) tri_0_at_229 <|
  (goodT setting 1).point (path := []) tri_0_at_230 <|
  (goodT setting 1).cut tri_0_254 <|
  (goodT setting 1).point (path := []) tri_0_at_233 <|
  (goodT setting 1).point (path := []) tri_0_at_234 <|
  (goodT setting 1).cut tri_0_260 <|
  (goodT setting 1).point (path := []) tri_0_at_243 <|
  (goodT setting 1).point (path := []) tri_0_at_244 <|
  (goodT setting 1).cut tri_0_266 <|
  (goodT setting 1).point (path := []) tri_0_at_247 <|
  (goodT setting 1).point (path := []) tri_0_at_248 <|
  (goodT setting 1).point (path := []) tri_0_at_249 <|
  (goodT setting 1).cut tri_0_275 <|
  (goodT setting 1).point (path := []) tri_0_at_252 <|
  (goodT setting 1).cut tri_0_279 <|
  (goodT setting 1).point (path := []) tri_0_at_259 <|
  (goodT setting 1).cut tri_0_282 <|
  (goodT setting 1).point (path := []) tri_0_at_263 <|
  (goodT setting 1).cut tri_0_285 <|
  (goodT setting 1).point (path := []) tri_0_at_268 <|
  (goodT setting 1).cut tri_0_288 <|
  (goodT setting 1).point (path := []) tri_0_at_271 <|
  (goodT setting 1).point (path := []) tri_0_at_272 <|
  (goodT setting 1).point (path := []) tri_0_at_273 <|
  (goodT setting 1).cut tri_0_295 <|
  (goodT setting 1).point (path := []) tri_0_at_278 <|
  (goodT setting 1).cut tri_0_298 <|
  (goodT setting 1).point (path := []) tri_0_at_283 <|
  (goodT setting 1).point (path := []) tri_0_at_284 <|
  (goodT setting 1).point (path := []) tri_0_at_285 <|
  (goodT setting 1).point (path := []) tri_0_at_286 <|
  (goodT setting 1).cut tri_0_307 <|
  (goodT setting 1).point (path := []) tri_0_at_288 <|
  (goodT setting 1).point (path := []) tri_0_at_289 <|
  (goodT setting 1).point (path := []) tri_0_at_290 <|
  (goodT setting 1).point (path := []) tri_0_at_291 <|
  (goodT setting 1).cut tri_0_314 <|
  (goodT setting 1).point (path := []) tri_0_at_294 <|
  (goodT setting 1).point (path := []) tri_0_at_295 <|
  (goodT setting 1).cut tri_0_319 <|
  (goodT setting 1).point (path := []) tri_0_at_311 <|
  (goodT setting 1).point (path := []) tri_0_at_312 <|
  (goodT setting 1).point (path := []) tri_0_at_313 <|
  (goodT setting 1).cut tri_0_325 <|
  (goodT setting 1).point (path := []) tri_0_at_317 <|
  (goodT setting 1).cut tri_0_328 <|
  (goodT setting 1).point (path := []) tri_0_at_344 <|
  (goodT setting 1).cut tri_0_330 <|
  (goodT setting 1).point (path := []) tri_0_at_347 <|
  (goodT setting 1).cut tri_0_333 <|
  (goodT setting 1).point (path := []) tri_0_at_354 <|
  (goodT setting 1).point (path := []) tri_0_at_355 <|
  (goodT setting 1).cut tri_0_337 <|
  (goodT setting 1).point (path := []) tri_0_at_360 <|
  (goodT setting 1).point (path := []) tri_0_at_361 <|
  (goodT setting 1).cut tri_0_341 <|
  (goodT setting 1).point (path := []) tri_0_at_366 <|
  (goodT setting 1).point (path := []) tri_0_at_367 <|
  (goodT setting 1).cut tri_0_344 <|
  (goodT setting 1).point (path := []) tri_0_at_377 <|
  (goodT setting 1).point (path := []) tri_0_at_378 <|
  (goodT setting 1).cut tri_0_347 <|
  (goodT setting 1).cut tri_0_348 <|
  (goodT setting 1).point (path := []) tri_0_at_387 <|
  (goodT setting 1).cut tri_0_350 <|
  (goodT setting 1).point (path := []) tri_0_at_399 <|
  (goodT setting 1).cut tri_0_353 <|
  (goodT setting 1).point (path := []) tri_0_at_401 <|
  (goodT setting 1).cut tri_0_355 <|
  (goodT setting 1).point (path := []) tri_0_at_410 <|
  (goodT setting 1).cut tri_0_357 <|
  (goodT setting 1).point (path := []) tri_0_at_413 <|
  (goodT setting 1).point (path := []) tri_0_at_414 <|
  (goodT setting 1).cut tri_0_361 <|
  (goodT setting 1).point (path := []) tri_0_at_416 <|
  (goodT setting 1).cut tri_0_363 <|
  (goodT setting 1).cut tri_0_364 <|
  (goodT setting 1).cut tri_0_365 <|
  (goodT setting 1).point (path := []) tri_0_at_428 <|
  (goodT setting 1).cut tri_0_367 <|
  (goodT setting 1).point (path := []) tri_0_at_431 <|
  (goodT setting 1).cut tri_0_369 <|
  (goodT setting 1).point (path := []) tri_0_at_444 <|
  (goodT setting 1).cut tri_0_371 <|
  (goodT setting 1).point (path := []) tri_0_at_451 <|
  (goodT setting 1).cut tri_0_373 <|
  (goodT setting 1).cut tri_0_374 <|
  openT setting second_0_then
theorem tri_1_at_3 : TriangleDead 87 14 [3] 0 :=
  (goodT setting 87).cut tri_1_2 <|
  (goodT setting 87).cut tri_1_3 <|
  (goodT setting 87).stop tri_1_4
theorem tri_1_at_11 : TriangleDead 87 14 [11] 0 :=
  (goodT setting 87).cut tri_1_6 <|
  (goodT setting 87).cut tri_1_7 <|
  (goodT setting 87).cut tri_1_8 <|
  (goodT setting 87).stop tri_1_9
theorem tri_1_at_17 : TriangleDead 87 14 [17] 0 :=
  (goodT setting 87).cut tri_1_11 <|
  (goodT setting 87).cut tri_1_12 <|
  (goodT setting 87).cut tri_1_13 <|
  (goodT setting 87).cut tri_1_14 <|
  (goodT setting 87).stop tri_1_15
theorem tri_1_at_24 : TriangleDead 87 14 [24] 0 :=
  (goodT setting 87).cut tri_1_17 <|
  (goodT setting 87).cut tri_1_18 <|
  (goodT setting 87).cut tri_1_19 <|
  (goodT setting 87).stop tri_1_20
theorem tri_1_at_25 : TriangleDead 87 14 [25] 0 :=
  (goodT setting 87).cut tri_1_21 <|
  (goodT setting 87).cut tri_1_22 <|
  (goodT setting 87).stop tri_1_23
theorem second_1_at_28_then : SecondDead 87 [28] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [28])).cut second_1_1 <|
  (goodG setting ((triangle 87).state 10 476 [28])).cut second_1_2 <|
  (goodG setting ((triangle 87).state 10 476 [28])).stop second_1_3
theorem tri_1_at_28 : TriangleDead 87 14 [28] 0 :=
  (goodT setting 87).cut tri_1_25 <|
  (goodT setting 87).cut tri_1_26 <|
  (goodT setting 87).cut tri_1_27 <|
  openT setting second_1_at_28_then
theorem tri_1_at_32 : TriangleDead 87 14 [32] 0 :=
  (goodT setting 87).cut tri_1_29 <|
  (goodT setting 87).cut tri_1_30 <|
  (goodT setting 87).cut tri_1_31 <|
  (goodT setting 87).stop tri_1_32
theorem tri_1_at_33 : TriangleDead 87 14 [33] 0 :=
  (goodT setting 87).cut tri_1_33 <|
  (goodT setting 87).cut tri_1_34 <|
  (goodT setting 87).stop tri_1_35
theorem tri_1_at_39 : TriangleDead 87 14 [39] 0 :=
  (goodT setting 87).cut tri_1_37 <|
  (goodT setting 87).cut tri_1_38 <|
  (goodT setting 87).cut tri_1_39 <|
  (goodT setting 87).stop tri_1_40
theorem tri_1_at_48 : TriangleDead 87 14 [48] 0 :=
  (goodT setting 87).cut tri_1_42 <|
  (goodT setting 87).cut tri_1_43 <|
  (goodT setting 87).cut tri_1_44 <|
  (goodT setting 87).cut tri_1_45 <|
  (goodT setting 87).stop tri_1_46
theorem tri_1_at_54 : TriangleDead 87 14 [54] 0 :=
  (goodT setting 87).cut tri_1_48 <|
  (goodT setting 87).cut tri_1_49 <|
  (goodT setting 87).cut tri_1_50 <|
  (goodT setting 87).stop tri_1_51
theorem tri_1_at_55 : TriangleDead 87 14 [55] 0 :=
  (goodT setting 87).cut tri_1_52 <|
  (goodT setting 87).cut tri_1_53 <|
  (goodT setting 87).cut tri_1_54 <|
  (goodT setting 87).stop tri_1_55
theorem tri_1_at_59 : TriangleDead 87 14 [59] 0 :=
  (goodT setting 87).cut tri_1_57 <|
  (goodT setting 87).cut tri_1_58 <|
  (goodT setting 87).stop tri_1_59
theorem tri_1_at_62 : TriangleDead 87 14 [62] 0 :=
  (goodT setting 87).cut tri_1_61 <|
  (goodT setting 87).cut tri_1_62 <|
  (goodT setting 87).stop tri_1_63
theorem second_1_at_63_then : SecondDead 87 [63] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [63])).cut second_1_4 <|
  (goodG setting ((triangle 87).state 10 476 [63])).cut second_1_5 <|
  (goodG setting ((triangle 87).state 10 476 [63])).cut second_1_6 <|
  (goodG setting ((triangle 87).state 10 476 [63])).stop second_1_7
theorem tri_1_at_63 : TriangleDead 87 14 [63] 0 :=
  (goodT setting 87).cut tri_1_64 <|
  (goodT setting 87).cut tri_1_65 <|
  (goodT setting 87).cut tri_1_66 <|
  (goodT setting 87).cut tri_1_67 <|
  openT setting second_1_at_63_then
theorem tri_1_at_70 : TriangleDead 87 14 [70] 0 :=
  (goodT setting 87).cut tri_1_69 <|
  (goodT setting 87).cut tri_1_70 <|
  (goodT setting 87).cut tri_1_71 <|
  (goodT setting 87).stop tri_1_72
theorem tri_1_at_76 : TriangleDead 87 14 [76] 0 :=
  (goodT setting 87).cut tri_1_74 <|
  (goodT setting 87).cut tri_1_75 <|
  (goodT setting 87).cut tri_1_76 <|
  (goodT setting 87).stop tri_1_77
theorem tri_1_at_84 : TriangleDead 87 14 [84] 0 :=
  (goodT setting 87).cut tri_1_79 <|
  (goodT setting 87).cut tri_1_80 <|
  (goodT setting 87).cut tri_1_81 <|
  (goodT setting 87).stop tri_1_82
theorem second_1_at_90_then : SecondDead 87 [90] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [90])).cut second_1_8 <|
  (goodG setting ((triangle 87).state 10 476 [90])).cut second_1_9 <|
  (goodG setting ((triangle 87).state 10 476 [90])).stop second_1_10
theorem tri_1_at_90 : TriangleDead 87 14 [90] 0 :=
  (goodT setting 87).cut tri_1_84 <|
  (goodT setting 87).cut tri_1_85 <|
  (goodT setting 87).cut tri_1_86 <|
  openT setting second_1_at_90_then
theorem second_1_at_98_then : SecondDead 87 [98] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [98])).cut second_1_11 <|
  (goodG setting ((triangle 87).state 10 476 [98])).cut second_1_12 <|
  (goodG setting ((triangle 87).state 10 476 [98])).stop second_1_13
theorem tri_1_at_98 : TriangleDead 87 14 [98] 0 :=
  (goodT setting 87).cut tri_1_88 <|
  (goodT setting 87).cut tri_1_89 <|
  (goodT setting 87).cut tri_1_90 <|
  openT setting second_1_at_98_then
theorem tri_1_at_100 : TriangleDead 87 14 [100] 0 :=
  (goodT setting 87).cut tri_1_92 <|
  (goodT setting 87).cut tri_1_93 <|
  (goodT setting 87).cut tri_1_94 <|
  (goodT setting 87).stop tri_1_95
theorem second_1_at_101_then : SecondDead 87 [101] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [101])).cut second_1_14 <|
  (goodG setting ((triangle 87).state 10 476 [101])).cut second_1_15 <|
  (goodG setting ((triangle 87).state 10 476 [101])).stop second_1_16
theorem tri_1_at_101 : TriangleDead 87 14 [101] 0 :=
  (goodT setting 87).cut tri_1_96 <|
  (goodT setting 87).cut tri_1_97 <|
  openT setting second_1_at_101_then
theorem second_1_at_109_then : SecondDead 87 [109] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [109])).cut second_1_17 <|
  (goodG setting ((triangle 87).state 10 476 [109])).cut second_1_18 <|
  (goodG setting ((triangle 87).state 10 476 [109])).stop second_1_19
theorem tri_1_at_109 : TriangleDead 87 14 [109] 0 :=
  (goodT setting 87).cut tri_1_99 <|
  (goodT setting 87).cut tri_1_100 <|
  (goodT setting 87).cut tri_1_101 <|
  openT setting second_1_at_109_then
theorem second_1_at_111_then : SecondDead 87 [111] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [111])).cut second_1_20 <|
  (goodG setting ((triangle 87).state 10 476 [111])).cut second_1_21 <|
  (goodG setting ((triangle 87).state 10 476 [111])).stop second_1_22
theorem tri_1_at_111 : TriangleDead 87 14 [111] 0 :=
  (goodT setting 87).cut tri_1_103 <|
  (goodT setting 87).cut tri_1_104 <|
  (goodT setting 87).cut tri_1_105 <|
  openT setting second_1_at_111_then
theorem tri_1_at_113 : TriangleDead 87 14 [113] 0 :=
  (goodT setting 87).cut tri_1_107 <|
  (goodT setting 87).cut tri_1_108 <|
  (goodT setting 87).stop tri_1_109
theorem tri_1_at_115 : TriangleDead 87 14 [115] 0 :=
  (goodT setting 87).cut tri_1_111 <|
  (goodT setting 87).cut tri_1_112 <|
  (goodT setting 87).stop tri_1_113
theorem tri_1_at_117 : TriangleDead 87 14 [117] 0 :=
  (goodT setting 87).cut tri_1_115 <|
  (goodT setting 87).cut tri_1_116 <|
  (goodT setting 87).cut tri_1_117 <|
  (goodT setting 87).stop tri_1_118
theorem tri_1_at_119 : TriangleDead 87 14 [119] 0 :=
  (goodT setting 87).cut tri_1_120 <|
  (goodT setting 87).cut tri_1_121 <|
  (goodT setting 87).stop tri_1_122
theorem tri_1_at_122 : TriangleDead 87 14 [122] 0 :=
  (goodT setting 87).cut tri_1_124 <|
  (goodT setting 87).cut tri_1_125 <|
  (goodT setting 87).cut tri_1_126 <|
  (goodT setting 87).stop tri_1_127
theorem tri_1_at_123 : TriangleDead 87 14 [123] 0 :=
  (goodT setting 87).cut tri_1_128 <|
  (goodT setting 87).cut tri_1_129 <|
  (goodT setting 87).stop tri_1_130
theorem second_1_at_130_then : SecondDead 87 [130] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [130])).cut second_1_23 <|
  (goodG setting ((triangle 87).state 10 476 [130])).cut second_1_24 <|
  (goodG setting ((triangle 87).state 10 476 [130])).stop second_1_25
theorem tri_1_at_130 : TriangleDead 87 14 [130] 0 :=
  (goodT setting 87).cut tri_1_132 <|
  (goodT setting 87).cut tri_1_133 <|
  (goodT setting 87).cut tri_1_134 <|
  openT setting second_1_at_130_then
theorem tri_1_at_132 : TriangleDead 87 14 [132] 0 :=
  (goodT setting 87).cut tri_1_136 <|
  (goodT setting 87).cut tri_1_137 <|
  (goodT setting 87).stop tri_1_138
theorem tri_1_at_133 : TriangleDead 87 14 [133] 0 :=
  (goodT setting 87).cut tri_1_139 <|
  (goodT setting 87).cut tri_1_140 <|
  (goodT setting 87).stop tri_1_141
theorem tri_1_at_142 : TriangleDead 87 14 [142] 0 :=
  (goodT setting 87).cut tri_1_143 <|
  (goodT setting 87).cut tri_1_144 <|
  (goodT setting 87).stop tri_1_145
theorem tri_1_at_147 : TriangleDead 87 14 [147] 0 :=
  (goodT setting 87).cut tri_1_147 <|
  (goodT setting 87).cut tri_1_148 <|
  (goodT setting 87).stop tri_1_149
theorem tri_1_at_150 : TriangleDead 87 14 [150] 0 :=
  (goodT setting 87).cut tri_1_151 <|
  (goodT setting 87).cut tri_1_152 <|
  (goodT setting 87).stop tri_1_153
theorem second_1_at_157_then : SecondDead 87 [157] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [157])).cut second_1_26 <|
  (goodG setting ((triangle 87).state 10 476 [157])).cut second_1_27 <|
  (goodG setting ((triangle 87).state 10 476 [157])).stop second_1_28
theorem tri_1_at_157 : TriangleDead 87 14 [157] 0 :=
  (goodT setting 87).cut tri_1_155 <|
  (goodT setting 87).cut tri_1_156 <|
  (goodT setting 87).cut tri_1_157 <|
  openT setting second_1_at_157_then
theorem tri_1_at_163 : TriangleDead 87 14 [163] 0 :=
  (goodT setting 87).cut tri_1_159 <|
  (goodT setting 87).cut tri_1_160 <|
  (goodT setting 87).stop tri_1_161
theorem tri_1_at_164 : TriangleDead 87 14 [164] 0 :=
  (goodT setting 87).cut tri_1_162 <|
  (goodT setting 87).cut tri_1_163 <|
  (goodT setting 87).stop tri_1_164
theorem second_1_at_165_then : SecondDead 87 [165] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [165])).cut second_1_29 <|
  (goodG setting ((triangle 87).state 10 476 [165])).cut second_1_30 <|
  (goodG setting ((triangle 87).state 10 476 [165])).stop second_1_31
theorem tri_1_at_165 : TriangleDead 87 14 [165] 0 :=
  (goodT setting 87).cut tri_1_165 <|
  (goodT setting 87).cut tri_1_166 <|
  openT setting second_1_at_165_then
theorem tri_1_at_169 : TriangleDead 87 14 [169] 0 :=
  (goodT setting 87).cut tri_1_168 <|
  (goodT setting 87).cut tri_1_169 <|
  (goodT setting 87).stop tri_1_170
theorem tri_1_at_177 : TriangleDead 87 14 [177] 0 :=
  (goodT setting 87).cut tri_1_172 <|
  (goodT setting 87).stop tri_1_173
theorem second_1_at_183_then : SecondDead 87 [183] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [183])).cut second_1_32 <|
  (goodG setting ((triangle 87).state 10 476 [183])).cut second_1_33 <|
  (goodG setting ((triangle 87).state 10 476 [183])).stop second_1_34
theorem tri_1_at_183 : TriangleDead 87 14 [183] 0 :=
  (goodT setting 87).cut tri_1_175 <|
  (goodT setting 87).cut tri_1_176 <|
  openT setting second_1_at_183_then
theorem tri_1_at_186 : TriangleDead 87 14 [186] 0 :=
  (goodT setting 87).cut tri_1_178 <|
  (goodT setting 87).cut tri_1_179 <|
  (goodT setting 87).stop tri_1_180
theorem tri_1_at_187 : TriangleDead 87 14 [187] 0 :=
  (goodT setting 87).cut tri_1_181 <|
  (goodT setting 87).cut tri_1_182 <|
  (goodT setting 87).stop tri_1_183
theorem tri_1_at_198 : TriangleDead 87 14 [198] 0 :=
  (goodT setting 87).cut tri_1_185 <|
  (goodT setting 87).stop tri_1_186
theorem tri_1_at_203 : TriangleDead 87 14 [203] 0 :=
  (goodT setting 87).cut tri_1_188 <|
  (goodT setting 87).cut tri_1_189 <|
  (goodT setting 87).stop tri_1_190
theorem second_1_at_204_then : SecondDead 87 [204] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [204])).cut second_1_35 <|
  (goodG setting ((triangle 87).state 10 476 [204])).cut second_1_36 <|
  (goodG setting ((triangle 87).state 10 476 [204])).cut second_1_37 <|
  (goodG setting ((triangle 87).state 10 476 [204])).stop second_1_38
theorem tri_1_at_204 : TriangleDead 87 14 [204] 0 :=
  (goodT setting 87).cut tri_1_191 <|
  (goodT setting 87).cut tri_1_192 <|
  (goodT setting 87).cut tri_1_193 <|
  openT setting second_1_at_204_then
theorem tri_1_at_206 : TriangleDead 87 14 [206] 0 :=
  (goodT setting 87).cut tri_1_195 <|
  (goodT setting 87).stop tri_1_196
theorem tri_1_at_208 : TriangleDead 87 14 [208] 0 :=
  (goodT setting 87).cut tri_1_198 <|
  (goodT setting 87).cut tri_1_199 <|
  (goodT setting 87).stop tri_1_200
theorem tri_1_at_209 : TriangleDead 87 14 [209] 0 :=
  (goodT setting 87).cut tri_1_201 <|
  (goodT setting 87).stop tri_1_202
theorem tri_1_at_217 : TriangleDead 87 14 [217] 0 :=
  (goodT setting 87).cut tri_1_204 <|
  (goodT setting 87).cut tri_1_205 <|
  (goodT setting 87).stop tri_1_206
theorem tri_1_at_229 : TriangleDead 87 14 [229] 0 :=
  (goodT setting 87).cut tri_1_208 <|
  (goodT setting 87).cut tri_1_209 <|
  (goodT setting 87).stop tri_1_210
theorem second_1_at_234_then : SecondDead 87 [234] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [234])).cut second_1_39 <|
  (goodG setting ((triangle 87).state 10 476 [234])).cut second_1_40 <|
  (goodG setting ((triangle 87).state 10 476 [234])).stop second_1_41
theorem tri_1_at_234 : TriangleDead 87 14 [234] 0 :=
  (goodT setting 87).cut tri_1_212 <|
  (goodT setting 87).cut tri_1_213 <|
  openT setting second_1_at_234_then
theorem tri_1_at_244 : TriangleDead 87 14 [244] 0 :=
  (goodT setting 87).cut tri_1_215 <|
  (goodT setting 87).stop tri_1_216
theorem tri_1_at_246 : TriangleDead 87 14 [246] 0 :=
  (goodT setting 87).cut tri_1_218 <|
  (goodT setting 87).stop tri_1_219
theorem tri_1_at_247 : TriangleDead 87 14 [247] 0 :=
  (goodT setting 87).cut tri_1_220 <|
  (goodT setting 87).cut tri_1_221 <|
  (goodT setting 87).stop tri_1_222
theorem tri_1_at_251 : TriangleDead 87 14 [251] 0 :=
  (goodT setting 87).cut tri_1_224 <|
  (goodT setting 87).stop tri_1_225
theorem tri_1_at_259 : TriangleDead 87 14 [259] 0 :=
  (goodT setting 87).cut tri_1_227 <|
  (goodT setting 87).cut tri_1_228 <|
  (goodT setting 87).stop tri_1_229
theorem tri_1_at_268 : TriangleDead 87 14 [268] 0 :=
  (goodT setting 87).cut tri_1_231 <|
  (goodT setting 87).stop tri_1_232
theorem second_1_at_270_then : SecondDead 87 [270] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [270])).cut second_1_42 <|
  (goodG setting ((triangle 87).state 10 476 [270])).cut second_1_43 <|
  (goodG setting ((triangle 87).state 10 476 [270])).stop second_1_44
theorem tri_1_at_270 : TriangleDead 87 14 [270] 0 :=
  (goodT setting 87).cut tri_1_234 <|
  openT setting second_1_at_270_then
theorem second_1_at_272_then : SecondDead 87 [272] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [272])).cut second_1_45 <|
  (goodG setting ((triangle 87).state 10 476 [272])).cut second_1_46 <|
  (goodG setting ((triangle 87).state 10 476 [272])).stop second_1_47
theorem tri_1_at_272 : TriangleDead 87 14 [272] 0 :=
  (goodT setting 87).cut tri_1_236 <|
  openT setting second_1_at_272_then
theorem tri_1_at_273 : TriangleDead 87 14 [273] 0 :=
  (goodT setting 87).cut tri_1_237 <|
  (goodT setting 87).stop tri_1_238
theorem second_1_at_275_then : SecondDead 87 [275] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [275])).cut second_1_48 <|
  (goodG setting ((triangle 87).state 10 476 [275])).cut second_1_49 <|
  (goodG setting ((triangle 87).state 10 476 [275])).stop second_1_50
theorem tri_1_at_275 : TriangleDead 87 14 [275] 0 :=
  (goodT setting 87).cut tri_1_240 <|
  openT setting second_1_at_275_then
theorem tri_1_at_277 : TriangleDead 87 14 [277] 0 :=
  (goodT setting 87).cut tri_1_242 <|
  (goodT setting 87).stop tri_1_243
theorem tri_1_at_278 : TriangleDead 87 14 [278] 0 :=
  (goodT setting 87).cut tri_1_244 <|
  (goodT setting 87).stop tri_1_245
theorem tri_1_at_285 : TriangleDead 87 14 [285] 0 :=
  (goodT setting 87).cut tri_1_247 <|
  (goodT setting 87).stop tri_1_248
theorem tri_1_at_286 : TriangleDead 87 14 [286] 0 :=
  (goodT setting 87).cut tri_1_249 <|
  (goodT setting 87).stop tri_1_250
theorem tri_1_at_290 : TriangleDead 87 14 [290] 0 :=
  (goodT setting 87).cut tri_1_252 <|
  (goodT setting 87).stop tri_1_253
theorem tri_1_at_291 : TriangleDead 87 14 [291] 0 :=
  (goodT setting 87).cut tri_1_254 <|
  (goodT setting 87).stop tri_1_255
theorem second_1_at_295_then : SecondDead 87 [295] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [295])).cut second_1_51 <|
  (goodG setting ((triangle 87).state 10 476 [295])).cut second_1_52 <|
  (goodG setting ((triangle 87).state 10 476 [295])).cut second_1_53 <|
  (goodG setting ((triangle 87).state 10 476 [295])).stop second_1_54
theorem tri_1_at_295 : TriangleDead 87 14 [295] 0 :=
  (goodT setting 87).cut tri_1_257 <|
  openT setting second_1_at_295_then
theorem second_1_at_304_then : SecondDead 87 [304] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [304])).cut second_1_55 <|
  (goodG setting ((triangle 87).state 10 476 [304])).cut second_1_56 <|
  (goodG setting ((triangle 87).state 10 476 [304])).stop second_1_57
theorem tri_1_at_304 : TriangleDead 87 14 [304] 0 :=
  (goodT setting 87).cut tri_1_259 <|
  openT setting second_1_at_304_then
theorem second_1_at_311_then : SecondDead 87 [311] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [311])).cut second_1_58 <|
  (goodG setting ((triangle 87).state 10 476 [311])).cut second_1_59 <|
  (goodG setting ((triangle 87).state 10 476 [311])).stop second_1_60
theorem tri_1_at_311 : TriangleDead 87 14 [311] 0 :=
  (goodT setting 87).cut tri_1_261 <|
  openT setting second_1_at_311_then
theorem tri_1_at_312 : TriangleDead 87 14 [312] 0 :=
  (goodT setting 87).cut tri_1_262 <|
  (goodT setting 87).stop tri_1_263
theorem tri_1_at_316 : TriangleDead 87 14 [316] 0 :=
  (goodT setting 87).cut tri_1_265 <|
  (goodT setting 87).stop tri_1_266
theorem tri_1_at_317 : TriangleDead 87 14 [317] 0 :=
  (goodT setting 87).cut tri_1_267 <|
  (goodT setting 87).stop tri_1_268
theorem second_1_at_319_then : SecondDead 87 [319] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [319])).cut second_1_61 <|
  (goodG setting ((triangle 87).state 10 476 [319])).cut second_1_62 <|
  (goodG setting ((triangle 87).state 10 476 [319])).stop second_1_63
theorem tri_1_at_319 : TriangleDead 87 14 [319] 0 :=
  (goodT setting 87).cut tri_1_270 <|
  openT setting second_1_at_319_then
theorem tri_1_at_334 : TriangleDead 87 14 [334] 0 :=
  (goodT setting 87).cut tri_1_272 <|
  (goodT setting 87).stop tri_1_273
theorem second_1_at_346_then : SecondDead 87 [346] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [346])).cut second_1_64 <|
  (goodG setting ((triangle 87).state 10 476 [346])).cut second_1_65 <|
  (goodG setting ((triangle 87).state 10 476 [346])).stop second_1_66
theorem tri_1_at_346 : TriangleDead 87 14 [346] 0 :=
  (goodT setting 87).cut tri_1_275 <|
  openT setting second_1_at_346_then
theorem second_1_at_355_then : SecondDead 87 [355] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [355])).cut second_1_67 <|
  (goodG setting ((triangle 87).state 10 476 [355])).cut second_1_68 <|
  (goodG setting ((triangle 87).state 10 476 [355])).stop second_1_69
theorem tri_1_at_355 : TriangleDead 87 14 [355] 0 :=
  (goodT setting 87).cut tri_1_277 <|
  openT setting second_1_at_355_then
theorem second_1_at_375_then : SecondDead 87 [375] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [375])).cut second_1_70 <|
  (goodG setting ((triangle 87).state 10 476 [375])).cut second_1_71 <|
  (goodG setting ((triangle 87).state 10 476 [375])).stop second_1_72
theorem tri_1_at_375 : TriangleDead 87 14 [375] 0 :=
  (goodT setting 87).cut tri_1_282 <|
  openT setting second_1_at_375_then
theorem tri_1_at_378 : TriangleDead 87 14 [378] 0 :=
  (goodT setting 87).cut tri_1_285 <|
  (goodT setting 87).stop tri_1_286
theorem second_1_at_380_then : SecondDead 87 [380] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [380])).cut second_1_73 <|
  (goodG setting ((triangle 87).state 10 476 [380])).cut second_1_74 <|
  (goodG setting ((triangle 87).state 10 476 [380])).stop second_1_75
theorem tri_1_at_380 : TriangleDead 87 14 [380] 0 :=
  (goodT setting 87).cut tri_1_288 <|
  openT setting second_1_at_380_then
theorem tri_1_at_386 : TriangleDead 87 14 [386] 0 :=
  (goodT setting 87).cut tri_1_290 <|
  (goodT setting 87).stop tri_1_291
theorem tri_1_at_394 : TriangleDead 87 14 [394] 0 :=
  (goodT setting 87).cut tri_1_293 <|
  (goodT setting 87).stop tri_1_294
theorem second_1_at_421_then : SecondDead 87 [421] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [421])).cut second_1_76 <|
  (goodG setting ((triangle 87).state 10 476 [421])).cut second_1_77 <|
  (goodG setting ((triangle 87).state 10 476 [421])).stop second_1_78
theorem tri_1_at_421 : TriangleDead 87 14 [421] 0 :=
  (goodT setting 87).cut tri_1_301 <|
  openT setting second_1_at_421_then
theorem second_1_at_440_then : SecondDead 87 [440] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [440])).cut second_1_79 <|
  (goodG setting ((triangle 87).state 10 476 [440])).cut second_1_80 <|
  (goodG setting ((triangle 87).state 10 476 [440])).stop second_1_81
theorem tri_1_at_440 : TriangleDead 87 14 [440] 0 :=
  (goodT setting 87).cut tri_1_305 <|
  openT setting second_1_at_440_then
theorem second_1_at_446_then : SecondDead 87 [446] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [446])).cut second_1_82 <|
  (goodG setting ((triangle 87).state 10 476 [446])).cut second_1_83 <|
  (goodG setting ((triangle 87).state 10 476 [446])).cut second_1_84 <|
  (goodG setting ((triangle 87).state 10 476 [446])).stop second_1_85
theorem tri_1_at_446 : TriangleDead 87 14 [446] 0 :=
  (goodT setting 87).cut tri_1_308 <|
  openT setting second_1_at_446_then
theorem second_1_at_448_then : SecondDead 87 [448] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [448])).cut second_1_86 <|
  (goodG setting ((triangle 87).state 10 476 [448])).cut second_1_87 <|
  (goodG setting ((triangle 87).state 10 476 [448])).stop second_1_88
theorem tri_1_at_448 : TriangleDead 87 14 [448] 0 :=
  (goodT setting 87).cut tri_1_310 <|
  openT setting second_1_at_448_then
theorem second_1_at_463_then : SecondDead 87 [463] 14 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [463])).cut second_1_89 <|
  (goodG setting ((triangle 87).state 10 476 [463])).cut second_1_90 <|
  (goodG setting ((triangle 87).state 10 476 [463])).stop second_1_91
theorem tri_1_at_463 : TriangleDead 87 14 [463] 0 :=
  (goodT setting 87).cut tri_1_315 <|
  openT setting second_1_at_463_then
theorem second_1_then_3 : SecondDead 87 [] 14 [3] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_93 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_94 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_95 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_96
theorem second_1_then_17 : SecondDead 87 [] 14 [17] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_98 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_99 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_100
theorem second_1_then_25 : SecondDead 87 [] 14 [25] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_102 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_103 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_104
theorem second_1_then_39 : SecondDead 87 [] 14 [39] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_109 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_110 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_111
theorem second_1_then_70 : SecondDead 87 [] 14 [70] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_119 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_120 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_121
theorem second_1_then_147 : SecondDead 87 [] 14 [147] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_140 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_141 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_142
theorem second_1_then_169 : SecondDead 87 [] 14 [169] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_147 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_148 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_149
theorem second_1_then_185 : SecondDead 87 [] 14 [185] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_152 <|
  (goodG setting ((triangle 87).state 10 476 [])).stop second_1_153
theorem rest_1_then : RestDead 87 [] 15 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_1 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_2 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_3 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_4 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_5 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_6 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_7 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_8 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_9 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_10 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_11 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_12 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_13 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_14 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_15 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_16 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_17 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_18 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_19 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_20 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_21 <|
  (goodG setting ((triangle 87).state 10 476 [])).rest rest_1_22 <|
  DeadR.none
theorem second_1_then : SecondDead 87 [] 15 [] 0 :=
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_92 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_3 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_97 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_17 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_101 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_25 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_105 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_106 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_107 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_108 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_39 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_112 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_113 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_114 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_115 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_116 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_117 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_118 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_70 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_122 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_123 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_124 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_125 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_126 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_127 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_128 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_129 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_130 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_131 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_132 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_133 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_134 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_135 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_136 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_137 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_138 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_139 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_147 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_143 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_144 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_145 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_146 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_169 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_150 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_151 <|
  (goodG setting ((triangle 87).state 10 476 [])).point (path := []) second_1_then_185 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_154 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_155 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_156 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_157 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_158 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_159 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_160 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_161 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_162 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_163 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_164 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_165 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_166 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_167 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_168 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_169 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_170 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_171 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_172 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_173 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_174 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_175 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_176 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_177 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_178 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_179 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_180 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_181 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_182 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_183 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_184 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_185 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_186 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_187 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_188 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_189 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_190 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_191 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_192 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_193 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_194 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_195 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_196 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_197 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_198 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_199 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_200 <|
  (goodG setting ((triangle 87).state 10 476 [])).cut second_1_201 <|
  openG rest_1_then
theorem tri_1 : TriangleDead 87 15 [] 0 :=
  (goodT setting 87).cut tri_1_1 <|
  (goodT setting 87).point (path := []) tri_1_at_3 <|
  (goodT setting 87).cut tri_1_5 <|
  (goodT setting 87).point (path := []) tri_1_at_11 <|
  (goodT setting 87).cut tri_1_10 <|
  (goodT setting 87).point (path := []) tri_1_at_17 <|
  (goodT setting 87).cut tri_1_16 <|
  (goodT setting 87).point (path := []) tri_1_at_24 <|
  (goodT setting 87).point (path := []) tri_1_at_25 <|
  (goodT setting 87).cut tri_1_24 <|
  (goodT setting 87).point (path := []) tri_1_at_28 <|
  (goodT setting 87).cut tri_1_28 <|
  (goodT setting 87).point (path := []) tri_1_at_32 <|
  (goodT setting 87).point (path := []) tri_1_at_33 <|
  (goodT setting 87).cut tri_1_36 <|
  (goodT setting 87).point (path := []) tri_1_at_39 <|
  (goodT setting 87).cut tri_1_41 <|
  (goodT setting 87).point (path := []) tri_1_at_48 <|
  (goodT setting 87).cut tri_1_47 <|
  (goodT setting 87).point (path := []) tri_1_at_54 <|
  (goodT setting 87).point (path := []) tri_1_at_55 <|
  (goodT setting 87).cut tri_1_56 <|
  (goodT setting 87).point (path := []) tri_1_at_59 <|
  (goodT setting 87).cut tri_1_60 <|
  (goodT setting 87).point (path := []) tri_1_at_62 <|
  (goodT setting 87).point (path := []) tri_1_at_63 <|
  (goodT setting 87).cut tri_1_68 <|
  (goodT setting 87).point (path := []) tri_1_at_70 <|
  (goodT setting 87).cut tri_1_73 <|
  (goodT setting 87).point (path := []) tri_1_at_76 <|
  (goodT setting 87).cut tri_1_78 <|
  (goodT setting 87).point (path := []) tri_1_at_84 <|
  (goodT setting 87).cut tri_1_83 <|
  (goodT setting 87).point (path := []) tri_1_at_90 <|
  (goodT setting 87).cut tri_1_87 <|
  (goodT setting 87).point (path := []) tri_1_at_98 <|
  (goodT setting 87).cut tri_1_91 <|
  (goodT setting 87).point (path := []) tri_1_at_100 <|
  (goodT setting 87).point (path := []) tri_1_at_101 <|
  (goodT setting 87).cut tri_1_98 <|
  (goodT setting 87).point (path := []) tri_1_at_109 <|
  (goodT setting 87).cut tri_1_102 <|
  (goodT setting 87).point (path := []) tri_1_at_111 <|
  (goodT setting 87).cut tri_1_106 <|
  (goodT setting 87).point (path := []) tri_1_at_113 <|
  (goodT setting 87).cut tri_1_110 <|
  (goodT setting 87).point (path := []) tri_1_at_115 <|
  (goodT setting 87).cut tri_1_114 <|
  (goodT setting 87).point (path := []) tri_1_at_117 <|
  (goodT setting 87).cut tri_1_119 <|
  (goodT setting 87).point (path := []) tri_1_at_119 <|
  (goodT setting 87).cut tri_1_123 <|
  (goodT setting 87).point (path := []) tri_1_at_122 <|
  (goodT setting 87).point (path := []) tri_1_at_123 <|
  (goodT setting 87).cut tri_1_131 <|
  (goodT setting 87).point (path := []) tri_1_at_130 <|
  (goodT setting 87).cut tri_1_135 <|
  (goodT setting 87).point (path := []) tri_1_at_132 <|
  (goodT setting 87).point (path := []) tri_1_at_133 <|
  (goodT setting 87).cut tri_1_142 <|
  (goodT setting 87).point (path := []) tri_1_at_142 <|
  (goodT setting 87).cut tri_1_146 <|
  (goodT setting 87).point (path := []) tri_1_at_147 <|
  (goodT setting 87).cut tri_1_150 <|
  (goodT setting 87).point (path := []) tri_1_at_150 <|
  (goodT setting 87).cut tri_1_154 <|
  (goodT setting 87).point (path := []) tri_1_at_157 <|
  (goodT setting 87).cut tri_1_158 <|
  (goodT setting 87).point (path := []) tri_1_at_163 <|
  (goodT setting 87).point (path := []) tri_1_at_164 <|
  (goodT setting 87).point (path := []) tri_1_at_165 <|
  (goodT setting 87).cut tri_1_167 <|
  (goodT setting 87).point (path := []) tri_1_at_169 <|
  (goodT setting 87).cut tri_1_171 <|
  (goodT setting 87).point (path := []) tri_1_at_177 <|
  (goodT setting 87).cut tri_1_174 <|
  (goodT setting 87).point (path := []) tri_1_at_183 <|
  (goodT setting 87).cut tri_1_177 <|
  (goodT setting 87).point (path := []) tri_1_at_186 <|
  (goodT setting 87).point (path := []) tri_1_at_187 <|
  (goodT setting 87).cut tri_1_184 <|
  (goodT setting 87).point (path := []) tri_1_at_198 <|
  (goodT setting 87).cut tri_1_187 <|
  (goodT setting 87).point (path := []) tri_1_at_203 <|
  (goodT setting 87).point (path := []) tri_1_at_204 <|
  (goodT setting 87).cut tri_1_194 <|
  (goodT setting 87).point (path := []) tri_1_at_206 <|
  (goodT setting 87).cut tri_1_197 <|
  (goodT setting 87).point (path := []) tri_1_at_208 <|
  (goodT setting 87).point (path := []) tri_1_at_209 <|
  (goodT setting 87).cut tri_1_203 <|
  (goodT setting 87).point (path := []) tri_1_at_217 <|
  (goodT setting 87).cut tri_1_207 <|
  (goodT setting 87).point (path := []) tri_1_at_229 <|
  (goodT setting 87).cut tri_1_211 <|
  (goodT setting 87).point (path := []) tri_1_at_234 <|
  (goodT setting 87).cut tri_1_214 <|
  (goodT setting 87).point (path := []) tri_1_at_244 <|
  (goodT setting 87).cut tri_1_217 <|
  (goodT setting 87).point (path := []) tri_1_at_246 <|
  (goodT setting 87).point (path := []) tri_1_at_247 <|
  (goodT setting 87).cut tri_1_223 <|
  (goodT setting 87).point (path := []) tri_1_at_251 <|
  (goodT setting 87).cut tri_1_226 <|
  (goodT setting 87).point (path := []) tri_1_at_259 <|
  (goodT setting 87).cut tri_1_230 <|
  (goodT setting 87).point (path := []) tri_1_at_268 <|
  (goodT setting 87).cut tri_1_233 <|
  (goodT setting 87).point (path := []) tri_1_at_270 <|
  (goodT setting 87).cut tri_1_235 <|
  (goodT setting 87).point (path := []) tri_1_at_272 <|
  (goodT setting 87).point (path := []) tri_1_at_273 <|
  (goodT setting 87).cut tri_1_239 <|
  (goodT setting 87).point (path := []) tri_1_at_275 <|
  (goodT setting 87).cut tri_1_241 <|
  (goodT setting 87).point (path := []) tri_1_at_277 <|
  (goodT setting 87).point (path := []) tri_1_at_278 <|
  (goodT setting 87).cut tri_1_246 <|
  (goodT setting 87).point (path := []) tri_1_at_285 <|
  (goodT setting 87).point (path := []) tri_1_at_286 <|
  (goodT setting 87).cut tri_1_251 <|
  (goodT setting 87).point (path := []) tri_1_at_290 <|
  (goodT setting 87).point (path := []) tri_1_at_291 <|
  (goodT setting 87).cut tri_1_256 <|
  (goodT setting 87).point (path := []) tri_1_at_295 <|
  (goodT setting 87).cut tri_1_258 <|
  (goodT setting 87).point (path := []) tri_1_at_304 <|
  (goodT setting 87).cut tri_1_260 <|
  (goodT setting 87).point (path := []) tri_1_at_311 <|
  (goodT setting 87).point (path := []) tri_1_at_312 <|
  (goodT setting 87).cut tri_1_264 <|
  (goodT setting 87).point (path := []) tri_1_at_316 <|
  (goodT setting 87).point (path := []) tri_1_at_317 <|
  (goodT setting 87).cut tri_1_269 <|
  (goodT setting 87).point (path := []) tri_1_at_319 <|
  (goodT setting 87).cut tri_1_271 <|
  (goodT setting 87).point (path := []) tri_1_at_334 <|
  (goodT setting 87).cut tri_1_274 <|
  (goodT setting 87).point (path := []) tri_1_at_346 <|
  (goodT setting 87).cut tri_1_276 <|
  (goodT setting 87).point (path := []) tri_1_at_355 <|
  (goodT setting 87).cut tri_1_278 <|
  (goodT setting 87).cut tri_1_279 <|
  (goodT setting 87).cut tri_1_280 <|
  (goodT setting 87).cut tri_1_281 <|
  (goodT setting 87).point (path := []) tri_1_at_375 <|
  (goodT setting 87).cut tri_1_283 <|
  (goodT setting 87).cut tri_1_284 <|
  (goodT setting 87).point (path := []) tri_1_at_378 <|
  (goodT setting 87).cut tri_1_287 <|
  (goodT setting 87).point (path := []) tri_1_at_380 <|
  (goodT setting 87).cut tri_1_289 <|
  (goodT setting 87).point (path := []) tri_1_at_386 <|
  (goodT setting 87).cut tri_1_292 <|
  (goodT setting 87).point (path := []) tri_1_at_394 <|
  (goodT setting 87).cut tri_1_295 <|
  (goodT setting 87).cut tri_1_296 <|
  (goodT setting 87).cut tri_1_297 <|
  (goodT setting 87).cut tri_1_298 <|
  (goodT setting 87).cut tri_1_299 <|
  (goodT setting 87).cut tri_1_300 <|
  (goodT setting 87).point (path := []) tri_1_at_421 <|
  (goodT setting 87).cut tri_1_302 <|
  (goodT setting 87).cut tri_1_303 <|
  (goodT setting 87).cut tri_1_304 <|
  (goodT setting 87).point (path := []) tri_1_at_440 <|
  (goodT setting 87).cut tri_1_306 <|
  (goodT setting 87).cut tri_1_307 <|
  (goodT setting 87).point (path := []) tri_1_at_446 <|
  (goodT setting 87).cut tri_1_309 <|
  (goodT setting 87).point (path := []) tri_1_at_448 <|
  (goodT setting 87).cut tri_1_311 <|
  (goodT setting 87).cut tri_1_312 <|
  (goodT setting 87).cut tri_1_313 <|
  (goodT setting 87).cut tri_1_314 <|
  (goodT setting 87).point (path := []) tri_1_at_463 <|
  (goodT setting 87).cut tri_1_316 <|
  (goodT setting 87).cut tri_1_317 <|
  openT setting second_1_then
theorem tri_2_at_3 : TriangleDead 160 14 [3] 0 :=
  (goodT setting 160).cut tri_2_2 <|
  (goodT setting 160).cut tri_2_3 <|
  (goodT setting 160).stop tri_2_4
theorem tri_2_at_13 : TriangleDead 160 14 [13] 0 :=
  (goodT setting 160).cut tri_2_6 <|
  (goodT setting 160).cut tri_2_7 <|
  (goodT setting 160).stop tri_2_8
theorem second_2_at_30_then : SecondDead 160 [30] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [30])).cut second_2_1 <|
  (goodG setting ((triangle 160).state 10 476 [30])).cut second_2_2 <|
  (goodG setting ((triangle 160).state 10 476 [30])).stop second_2_3
theorem tri_2_at_30 : TriangleDead 160 14 [30] 0 :=
  (goodT setting 160).cut tri_2_10 <|
  (goodT setting 160).cut tri_2_11 <|
  openT setting second_2_at_30_then
theorem tri_2_at_39 : TriangleDead 160 14 [39] 0 :=
  (goodT setting 160).cut tri_2_13 <|
  (goodT setting 160).cut tri_2_14 <|
  (goodT setting 160).stop tri_2_15
theorem tri_2_at_43 : TriangleDead 160 14 [43] 0 :=
  (goodT setting 160).cut tri_2_17 <|
  (goodT setting 160).cut tri_2_18 <|
  (goodT setting 160).stop tri_2_19
theorem tri_2_at_50 : TriangleDead 160 14 [50] 0 :=
  (goodT setting 160).cut tri_2_21 <|
  (goodT setting 160).cut tri_2_22 <|
  (goodT setting 160).stop tri_2_23
theorem tri_2_at_59 : TriangleDead 160 14 [59] 0 :=
  (goodT setting 160).cut tri_2_25 <|
  (goodT setting 160).stop tri_2_26
theorem tri_2_at_60 : TriangleDead 160 14 [60] 0 :=
  (goodT setting 160).cut tri_2_27 <|
  (goodT setting 160).cut tri_2_28 <|
  (goodT setting 160).stop tri_2_29
theorem tri_2_at_61 : TriangleDead 160 14 [61] 0 :=
  (goodT setting 160).cut tri_2_30 <|
  (goodT setting 160).cut tri_2_31 <|
  (goodT setting 160).stop tri_2_32
theorem tri_2_at_64 : TriangleDead 160 14 [64] 0 :=
  (goodT setting 160).cut tri_2_34 <|
  (goodT setting 160).cut tri_2_35 <|
  (goodT setting 160).stop tri_2_36
theorem tri_2_at_82 : TriangleDead 160 14 [82] 0 :=
  (goodT setting 160).cut tri_2_38 <|
  (goodT setting 160).cut tri_2_39 <|
  (goodT setting 160).stop tri_2_40
theorem tri_2_at_96 : TriangleDead 160 14 [96] 0 :=
  (goodT setting 160).cut tri_2_42 <|
  (goodT setting 160).cut tri_2_43 <|
  (goodT setting 160).stop tri_2_44
theorem tri_2_at_98 : TriangleDead 160 14 [98] 0 :=
  (goodT setting 160).cut tri_2_46 <|
  (goodT setting 160).stop tri_2_47
theorem tri_2_at_99 : TriangleDead 160 14 [99] 0 :=
  (goodT setting 160).cut tri_2_48 <|
  (goodT setting 160).cut tri_2_49 <|
  (goodT setting 160).stop tri_2_50
theorem tri_2_at_100 : TriangleDead 160 14 [100] 0 :=
  (goodT setting 160).cut tri_2_51 <|
  (goodT setting 160).cut tri_2_52 <|
  (goodT setting 160).stop tri_2_53
theorem tri_2_at_101 : TriangleDead 160 14 [101] 0 :=
  (goodT setting 160).cut tri_2_54 <|
  (goodT setting 160).cut tri_2_55 <|
  (goodT setting 160).stop tri_2_56
theorem tri_2_at_110 : TriangleDead 160 14 [110] 0 :=
  (goodT setting 160).cut tri_2_58 <|
  (goodT setting 160).cut tri_2_59 <|
  (goodT setting 160).stop tri_2_60
theorem second_2_at_111_then : SecondDead 160 [111] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [111])).cut second_2_4 <|
  (goodG setting ((triangle 160).state 10 476 [111])).cut second_2_5 <|
  (goodG setting ((triangle 160).state 10 476 [111])).stop second_2_6
theorem tri_2_at_111 : TriangleDead 160 14 [111] 0 :=
  (goodT setting 160).cut tri_2_61 <|
  (goodT setting 160).cut tri_2_62 <|
  openT setting second_2_at_111_then
theorem tri_2_at_121 : TriangleDead 160 14 [121] 0 :=
  (goodT setting 160).cut tri_2_64 <|
  (goodT setting 160).cut tri_2_65 <|
  (goodT setting 160).stop tri_2_66
theorem tri_2_at_147 : TriangleDead 160 14 [147] 0 :=
  (goodT setting 160).cut tri_2_68 <|
  (goodT setting 160).cut tri_2_69 <|
  (goodT setting 160).stop tri_2_70
theorem tri_2_at_157 : TriangleDead 160 14 [157] 0 :=
  (goodT setting 160).cut tri_2_72 <|
  (goodT setting 160).cut tri_2_73 <|
  (goodT setting 160).stop tri_2_74
theorem second_2_at_159_then : SecondDead 160 [159] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [159])).cut second_2_7 <|
  (goodG setting ((triangle 160).state 10 476 [159])).cut second_2_8 <|
  (goodG setting ((triangle 160).state 10 476 [159])).stop second_2_9
theorem tri_2_at_159 : TriangleDead 160 14 [159] 0 :=
  (goodT setting 160).cut tri_2_76 <|
  (goodT setting 160).cut tri_2_77 <|
  openT setting second_2_at_159_then
theorem tri_2_at_163 : TriangleDead 160 14 [163] 0 :=
  (goodT setting 160).cut tri_2_79 <|
  (goodT setting 160).cut tri_2_80 <|
  (goodT setting 160).stop tri_2_81
theorem tri_2_at_177 : TriangleDead 160 14 [177] 0 :=
  (goodT setting 160).cut tri_2_83 <|
  (goodT setting 160).stop tri_2_84
theorem tri_2_at_182 : TriangleDead 160 14 [182] 0 :=
  (goodT setting 160).cut tri_2_86 <|
  (goodT setting 160).cut tri_2_87 <|
  (goodT setting 160).stop tri_2_88
theorem tri_2_at_186 : TriangleDead 160 14 [186] 0 :=
  (goodT setting 160).cut tri_2_90 <|
  (goodT setting 160).stop tri_2_91
theorem tri_2_at_190 : TriangleDead 160 14 [190] 0 :=
  (goodT setting 160).cut tri_2_93 <|
  (goodT setting 160).stop tri_2_94
theorem tri_2_at_192 : TriangleDead 160 14 [192] 0 :=
  (goodT setting 160).cut tri_2_96 <|
  (goodT setting 160).stop tri_2_97
theorem tri_2_at_193 : TriangleDead 160 14 [193] 0 :=
  (goodT setting 160).cut tri_2_98 <|
  (goodT setting 160).stop tri_2_99
theorem second_2_at_203_then : SecondDead 160 [203] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [203])).cut second_2_10 <|
  (goodG setting ((triangle 160).state 10 476 [203])).cut second_2_11 <|
  (goodG setting ((triangle 160).state 10 476 [203])).stop second_2_12
theorem tri_2_at_203 : TriangleDead 160 14 [203] 0 :=
  (goodT setting 160).cut tri_2_101 <|
  (goodT setting 160).cut tri_2_102 <|
  openT setting second_2_at_203_then
theorem tri_2_at_205 : TriangleDead 160 14 [205] 0 :=
  (goodT setting 160).cut tri_2_104 <|
  (goodT setting 160).stop tri_2_105
theorem tri_2_at_206 : TriangleDead 160 14 [206] 0 :=
  (goodT setting 160).cut tri_2_106 <|
  (goodT setting 160).stop tri_2_107
theorem second_2_at_209_then : SecondDead 160 [209] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [209])).cut second_2_13 <|
  (goodG setting ((triangle 160).state 10 476 [209])).cut second_2_14 <|
  (goodG setting ((triangle 160).state 10 476 [209])).stop second_2_15
theorem tri_2_at_209 : TriangleDead 160 14 [209] 0 :=
  (goodT setting 160).cut tri_2_109 <|
  openT setting second_2_at_209_then
theorem tri_2_at_224 : TriangleDead 160 14 [224] 0 :=
  (goodT setting 160).cut tri_2_111 <|
  (goodT setting 160).stop tri_2_112
theorem tri_2_at_227 : TriangleDead 160 14 [227] 0 :=
  (goodT setting 160).cut tri_2_114 <|
  (goodT setting 160).cut tri_2_115 <|
  (goodT setting 160).stop tri_2_116
theorem tri_2_at_236 : TriangleDead 160 14 [236] 0 :=
  (goodT setting 160).cut tri_2_118 <|
  (goodT setting 160).stop tri_2_119
theorem tri_2_at_247 : TriangleDead 160 14 [247] 0 :=
  (goodT setting 160).cut tri_2_123 <|
  (goodT setting 160).stop tri_2_124
theorem second_2_at_275_then : SecondDead 160 [275] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [275])).cut second_2_16 <|
  (goodG setting ((triangle 160).state 10 476 [275])).cut second_2_17 <|
  (goodG setting ((triangle 160).state 10 476 [275])).stop second_2_18
theorem tri_2_at_275 : TriangleDead 160 14 [275] 0 :=
  (goodT setting 160).cut tri_2_133 <|
  openT setting second_2_at_275_then
theorem tri_2_at_277 : TriangleDead 160 14 [277] 0 :=
  (goodT setting 160).cut tri_2_135 <|
  (goodT setting 160).stop tri_2_136
theorem second_2_at_282_then : SecondDead 160 [282] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [282])).cut second_2_19 <|
  (goodG setting ((triangle 160).state 10 476 [282])).cut second_2_20 <|
  (goodG setting ((triangle 160).state 10 476 [282])).stop second_2_21
theorem tri_2_at_282 : TriangleDead 160 14 [282] 0 :=
  (goodT setting 160).cut tri_2_138 <|
  openT setting second_2_at_282_then
theorem tri_2_at_283 : TriangleDead 160 14 [283] 0 :=
  (goodT setting 160).cut tri_2_139 <|
  (goodT setting 160).stop tri_2_140
theorem tri_2_at_289 : TriangleDead 160 14 [289] 0 :=
  (goodT setting 160).cut tri_2_142 <|
  (goodT setting 160).stop tri_2_143
theorem tri_2_at_293 : TriangleDead 160 14 [293] 0 :=
  (goodT setting 160).cut tri_2_145 <|
  (goodT setting 160).stop tri_2_146
theorem tri_2_at_299 : TriangleDead 160 14 [299] 0 :=
  (goodT setting 160).cut tri_2_148 <|
  (goodT setting 160).stop tri_2_149
theorem tri_2_at_310 : TriangleDead 160 14 [310] 0 :=
  (goodT setting 160).cut tri_2_151 <|
  (goodT setting 160).stop tri_2_152
theorem second_2_at_319_then : SecondDead 160 [319] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [319])).cut second_2_22 <|
  (goodG setting ((triangle 160).state 10 476 [319])).cut second_2_23 <|
  (goodG setting ((triangle 160).state 10 476 [319])).stop second_2_24
theorem tri_2_at_319 : TriangleDead 160 14 [319] 0 :=
  (goodT setting 160).cut tri_2_155 <|
  openT setting second_2_at_319_then
theorem second_2_at_326_then : SecondDead 160 [326] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [326])).cut second_2_25 <|
  (goodG setting ((triangle 160).state 10 476 [326])).cut second_2_26 <|
  (goodG setting ((triangle 160).state 10 476 [326])).stop second_2_27
theorem tri_2_at_326 : TriangleDead 160 14 [326] 0 :=
  (goodT setting 160).cut tri_2_157 <|
  openT setting second_2_at_326_then
theorem second_2_at_377_then : SecondDead 160 [377] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [377])).cut second_2_28 <|
  (goodG setting ((triangle 160).state 10 476 [377])).cut second_2_29 <|
  (goodG setting ((triangle 160).state 10 476 [377])).stop second_2_30
theorem tri_2_at_377 : TriangleDead 160 14 [377] 0 :=
  (goodT setting 160).cut tri_2_167 <|
  openT setting second_2_at_377_then
theorem tri_2_at_378 : TriangleDead 160 14 [378] 0 :=
  (goodT setting 160).cut tri_2_168 <|
  (goodT setting 160).stop tri_2_169
theorem tri_2_at_384 : TriangleDead 160 14 [384] 0 :=
  (goodT setting 160).cut tri_2_171 <|
  (goodT setting 160).stop tri_2_172
theorem second_2_at_387_then : SecondDead 160 [387] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [387])).cut second_2_31 <|
  (goodG setting ((triangle 160).state 10 476 [387])).cut second_2_32 <|
  (goodG setting ((triangle 160).state 10 476 [387])).stop second_2_33
theorem tri_2_at_387 : TriangleDead 160 14 [387] 0 :=
  (goodT setting 160).cut tri_2_174 <|
  openT setting second_2_at_387_then
theorem second_2_at_412_then : SecondDead 160 [412] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [412])).cut second_2_34 <|
  (goodG setting ((triangle 160).state 10 476 [412])).cut second_2_35 <|
  (goodG setting ((triangle 160).state 10 476 [412])).stop second_2_36
theorem tri_2_at_412 : TriangleDead 160 14 [412] 0 :=
  (goodT setting 160).cut tri_2_181 <|
  openT setting second_2_at_412_then
theorem second_2_at_451_then : SecondDead 160 [451] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [451])).cut second_2_37 <|
  (goodG setting ((triangle 160).state 10 476 [451])).cut second_2_38 <|
  (goodG setting ((triangle 160).state 10 476 [451])).stop second_2_39
theorem tri_2_at_451 : TriangleDead 160 14 [451] 0 :=
  (goodT setting 160).cut tri_2_191 <|
  openT setting second_2_at_451_then
theorem second_2_then_3 : SecondDead 160 [] 14 [3] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_41 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_42 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_43
theorem second_2_then_28 : SecondDead 160 [] 14 [28] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_45 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_46 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_47
theorem second_2_then_59 : SecondDead 160 [] 14 [59] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_53 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_54 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_55
theorem second_2_then_61 : SecondDead 160 [] 14 [61] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_57 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_58 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_59
theorem second_2_then_76 : SecondDead 160 [] 14 [76] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_63 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_64 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_65
theorem second_2_then_130 : SecondDead 160 [] 14 [130] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_79 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_80 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_81
theorem second_2_then_188 : SecondDead 160 [] 14 [188] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_90 <|
  (goodG setting ((triangle 160).state 10 476 [])).stop second_2_91
theorem rest_2_then : RestDead 160 [] 15 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_1 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_2 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_3 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_4 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_5 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_6 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_7 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_8 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_9 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_10 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_11 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_12 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_13 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_14 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_15 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_16 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_17 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_18 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_19 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_20 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_21 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_22 <|
  (goodG setting ((triangle 160).state 10 476 [])).rest rest_2_23 <|
  DeadR.none
theorem second_2_then : SecondDead 160 [] 15 [] 0 :=
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_40 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_3 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_44 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_28 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_48 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_49 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_50 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_51 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_52 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_59 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_56 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_61 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_60 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_61 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_62 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_76 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_66 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_67 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_68 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_69 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_70 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_71 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_72 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_73 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_74 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_75 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_76 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_77 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_78 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_130 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_82 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_83 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_84 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_85 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_86 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_87 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_88 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_89 <|
  (goodG setting ((triangle 160).state 10 476 [])).point (path := []) second_2_then_188 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_92 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_93 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_94 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_95 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_96 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_97 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_98 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_99 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_100 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_101 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_102 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_103 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_104 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_105 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_106 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_107 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_108 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_109 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_110 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_111 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_112 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_113 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_114 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_115 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_116 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_117 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_118 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_119 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_120 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_121 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_122 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_123 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_124 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_125 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_126 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_127 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_128 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_129 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_130 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_131 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_132 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_133 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_134 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_135 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_136 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_137 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_138 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_139 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_140 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_141 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_142 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_143 <|
  (goodG setting ((triangle 160).state 10 476 [])).cut second_2_144 <|
  openG rest_2_then
theorem tri_2 : TriangleDead 160 15 [] 0 :=
  (goodT setting 160).cut tri_2_1 <|
  (goodT setting 160).point (path := []) tri_2_at_3 <|
  (goodT setting 160).cut tri_2_5 <|
  (goodT setting 160).point (path := []) tri_2_at_13 <|
  (goodT setting 160).cut tri_2_9 <|
  (goodT setting 160).point (path := []) tri_2_at_30 <|
  (goodT setting 160).cut tri_2_12 <|
  (goodT setting 160).point (path := []) tri_2_at_39 <|
  (goodT setting 160).cut tri_2_16 <|
  (goodT setting 160).point (path := []) tri_2_at_43 <|
  (goodT setting 160).cut tri_2_20 <|
  (goodT setting 160).point (path := []) tri_2_at_50 <|
  (goodT setting 160).cut tri_2_24 <|
  (goodT setting 160).point (path := []) tri_2_at_59 <|
  (goodT setting 160).point (path := []) tri_2_at_60 <|
  (goodT setting 160).point (path := []) tri_2_at_61 <|
  (goodT setting 160).cut tri_2_33 <|
  (goodT setting 160).point (path := []) tri_2_at_64 <|
  (goodT setting 160).cut tri_2_37 <|
  (goodT setting 160).point (path := []) tri_2_at_82 <|
  (goodT setting 160).cut tri_2_41 <|
  (goodT setting 160).point (path := []) tri_2_at_96 <|
  (goodT setting 160).cut tri_2_45 <|
  (goodT setting 160).point (path := []) tri_2_at_98 <|
  (goodT setting 160).point (path := []) tri_2_at_99 <|
  (goodT setting 160).point (path := []) tri_2_at_100 <|
  (goodT setting 160).point (path := []) tri_2_at_101 <|
  (goodT setting 160).cut tri_2_57 <|
  (goodT setting 160).point (path := []) tri_2_at_110 <|
  (goodT setting 160).point (path := []) tri_2_at_111 <|
  (goodT setting 160).cut tri_2_63 <|
  (goodT setting 160).point (path := []) tri_2_at_121 <|
  (goodT setting 160).cut tri_2_67 <|
  (goodT setting 160).point (path := []) tri_2_at_147 <|
  (goodT setting 160).cut tri_2_71 <|
  (goodT setting 160).point (path := []) tri_2_at_157 <|
  (goodT setting 160).cut tri_2_75 <|
  (goodT setting 160).point (path := []) tri_2_at_159 <|
  (goodT setting 160).cut tri_2_78 <|
  (goodT setting 160).point (path := []) tri_2_at_163 <|
  (goodT setting 160).cut tri_2_82 <|
  (goodT setting 160).point (path := []) tri_2_at_177 <|
  (goodT setting 160).cut tri_2_85 <|
  (goodT setting 160).point (path := []) tri_2_at_182 <|
  (goodT setting 160).cut tri_2_89 <|
  (goodT setting 160).point (path := []) tri_2_at_186 <|
  (goodT setting 160).cut tri_2_92 <|
  (goodT setting 160).point (path := []) tri_2_at_190 <|
  (goodT setting 160).cut tri_2_95 <|
  (goodT setting 160).point (path := []) tri_2_at_192 <|
  (goodT setting 160).point (path := []) tri_2_at_193 <|
  (goodT setting 160).cut tri_2_100 <|
  (goodT setting 160).point (path := []) tri_2_at_203 <|
  (goodT setting 160).cut tri_2_103 <|
  (goodT setting 160).point (path := []) tri_2_at_205 <|
  (goodT setting 160).point (path := []) tri_2_at_206 <|
  (goodT setting 160).cut tri_2_108 <|
  (goodT setting 160).point (path := []) tri_2_at_209 <|
  (goodT setting 160).cut tri_2_110 <|
  (goodT setting 160).point (path := []) tri_2_at_224 <|
  (goodT setting 160).cut tri_2_113 <|
  (goodT setting 160).point (path := []) tri_2_at_227 <|
  (goodT setting 160).cut tri_2_117 <|
  (goodT setting 160).point (path := []) tri_2_at_236 <|
  (goodT setting 160).cut tri_2_120 <|
  (goodT setting 160).cut tri_2_121 <|
  (goodT setting 160).cut tri_2_122 <|
  (goodT setting 160).point (path := []) tri_2_at_247 <|
  (goodT setting 160).cut tri_2_125 <|
  (goodT setting 160).cut tri_2_126 <|
  (goodT setting 160).cut tri_2_127 <|
  (goodT setting 160).cut tri_2_128 <|
  (goodT setting 160).cut tri_2_129 <|
  (goodT setting 160).cut tri_2_130 <|
  (goodT setting 160).cut tri_2_131 <|
  (goodT setting 160).cut tri_2_132 <|
  (goodT setting 160).point (path := []) tri_2_at_275 <|
  (goodT setting 160).cut tri_2_134 <|
  (goodT setting 160).point (path := []) tri_2_at_277 <|
  (goodT setting 160).cut tri_2_137 <|
  (goodT setting 160).point (path := []) tri_2_at_282 <|
  (goodT setting 160).point (path := []) tri_2_at_283 <|
  (goodT setting 160).cut tri_2_141 <|
  (goodT setting 160).point (path := []) tri_2_at_289 <|
  (goodT setting 160).cut tri_2_144 <|
  (goodT setting 160).point (path := []) tri_2_at_293 <|
  (goodT setting 160).cut tri_2_147 <|
  (goodT setting 160).point (path := []) tri_2_at_299 <|
  (goodT setting 160).cut tri_2_150 <|
  (goodT setting 160).point (path := []) tri_2_at_310 <|
  (goodT setting 160).cut tri_2_153 <|
  (goodT setting 160).cut tri_2_154 <|
  (goodT setting 160).point (path := []) tri_2_at_319 <|
  (goodT setting 160).cut tri_2_156 <|
  (goodT setting 160).point (path := []) tri_2_at_326 <|
  (goodT setting 160).cut tri_2_158 <|
  (goodT setting 160).cut tri_2_159 <|
  (goodT setting 160).cut tri_2_160 <|
  (goodT setting 160).cut tri_2_161 <|
  (goodT setting 160).cut tri_2_162 <|
  (goodT setting 160).cut tri_2_163 <|
  (goodT setting 160).cut tri_2_164 <|
  (goodT setting 160).cut tri_2_165 <|
  (goodT setting 160).cut tri_2_166 <|
  (goodT setting 160).point (path := []) tri_2_at_377 <|
  (goodT setting 160).point (path := []) tri_2_at_378 <|
  (goodT setting 160).cut tri_2_170 <|
  (goodT setting 160).point (path := []) tri_2_at_384 <|
  (goodT setting 160).cut tri_2_173 <|
  (goodT setting 160).point (path := []) tri_2_at_387 <|
  (goodT setting 160).cut tri_2_175 <|
  (goodT setting 160).cut tri_2_176 <|
  (goodT setting 160).cut tri_2_177 <|
  (goodT setting 160).cut tri_2_178 <|
  (goodT setting 160).cut tri_2_179 <|
  (goodT setting 160).cut tri_2_180 <|
  (goodT setting 160).point (path := []) tri_2_at_412 <|
  (goodT setting 160).cut tri_2_182 <|
  (goodT setting 160).cut tri_2_183 <|
  (goodT setting 160).cut tri_2_184 <|
  (goodT setting 160).cut tri_2_185 <|
  (goodT setting 160).cut tri_2_186 <|
  (goodT setting 160).cut tri_2_187 <|
  (goodT setting 160).cut tri_2_188 <|
  (goodT setting 160).cut tri_2_189 <|
  (goodT setting 160).cut tri_2_190 <|
  (goodT setting 160).point (path := []) tri_2_at_451 <|
  (goodT setting 160).cut tri_2_192 <|
  (goodT setting 160).cut tri_2_193 <|
  (goodT setting 160).cut tri_2_194 <|
  openT setting second_2_then
theorem tri_3_at_11 : TriangleDead 24 14 [11] 0 :=
  (goodT setting 24).cut tri_3_2 <|
  (goodT setting 24).cut tri_3_3 <|
  (goodT setting 24).stop tri_3_4
theorem tri_3_at_13 : TriangleDead 24 14 [13] 0 :=
  (goodT setting 24).cut tri_3_6 <|
  (goodT setting 24).cut tri_3_7 <|
  (goodT setting 24).stop tri_3_8
theorem tri_3_at_25 : TriangleDead 24 14 [25] 0 :=
  (goodT setting 24).cut tri_3_10 <|
  (goodT setting 24).stop tri_3_11
theorem tri_3_at_35 : TriangleDead 24 14 [35] 0 :=
  (goodT setting 24).cut tri_3_13 <|
  (goodT setting 24).cut tri_3_14 <|
  (goodT setting 24).stop tri_3_15
theorem tri_3_at_46 : TriangleDead 24 14 [46] 0 :=
  (goodT setting 24).cut tri_3_17 <|
  (goodT setting 24).cut tri_3_18 <|
  (goodT setting 24).stop tri_3_19
theorem tri_3_at_48 : TriangleDead 24 14 [48] 0 :=
  (goodT setting 24).cut tri_3_21 <|
  (goodT setting 24).cut tri_3_22 <|
  (goodT setting 24).stop tri_3_23
theorem tri_3_at_59 : TriangleDead 24 14 [59] 0 :=
  (goodT setting 24).cut tri_3_25 <|
  (goodT setting 24).stop tri_3_26
theorem tri_3_at_63 : TriangleDead 24 14 [63] 0 :=
  (goodT setting 24).cut tri_3_28 <|
  (goodT setting 24).stop tri_3_29
theorem tri_3_at_67 : TriangleDead 24 14 [67] 0 :=
  (goodT setting 24).cut tri_3_31 <|
  (goodT setting 24).cut tri_3_32 <|
  (goodT setting 24).stop tri_3_33
theorem tri_3_at_84 : TriangleDead 24 14 [84] 0 :=
  (goodT setting 24).cut tri_3_36 <|
  (goodT setting 24).stop tri_3_37
theorem tri_3_at_91 : TriangleDead 24 14 [91] 0 :=
  (goodT setting 24).cut tri_3_39 <|
  (goodT setting 24).stop tri_3_40
theorem tri_3_at_111 : TriangleDead 24 14 [111] 0 :=
  (goodT setting 24).cut tri_3_44 <|
  (goodT setting 24).stop tri_3_45
theorem tri_3_at_133 : TriangleDead 24 14 [133] 0 :=
  (goodT setting 24).cut tri_3_50 <|
  (goodT setting 24).stop tri_3_51
theorem tri_3_at_193 : TriangleDead 24 14 [193] 0 :=
  (goodT setting 24).cut tri_3_60 <|
  (goodT setting 24).stop tri_3_61
theorem tri_3_at_209 : TriangleDead 24 14 [209] 0 :=
  (goodT setting 24).cut tri_3_65 <|
  (goodT setting 24).stop tri_3_66
theorem tri_3_at_238 : TriangleDead 24 14 [238] 0 :=
  (goodT setting 24).cut tri_3_76 <|
  (goodT setting 24).stop tri_3_77
theorem tri_3_at_273 : TriangleDead 24 14 [273] 0 :=
  (goodT setting 24).cut tri_3_89 <|
  (goodT setting 24).stop tri_3_90
theorem tri_3_at_311 : TriangleDead 24 14 [311] 0 :=
  (goodT setting 24).cut tri_3_99 <|
  (goodT setting 24).stop tri_3_100
theorem second_3_at_378_then : SecondDead 24 [378] 14 [] 0 :=
  (goodG setting ((triangle 24).state 10 476 [378])).cut second_3_1 <|
  (goodG setting ((triangle 24).state 10 476 [378])).cut second_3_2 <|
  (goodG setting ((triangle 24).state 10 476 [378])).stop second_3_3
theorem tri_3_at_378 : TriangleDead 24 14 [378] 0 :=
  (goodT setting 24).cut tri_3_110 <|
  openT setting second_3_at_378_then
theorem tri_3_at_413 : TriangleDead 24 14 [413] 0 :=
  (goodT setting 24).cut tri_3_117 <|
  (goodT setting 24).stop tri_3_118
theorem second_3_then_35 : SecondDead 24 [] 14 [35] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_6 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_7 <|
  (goodG setting ((triangle 24).state 10 476 [])).stop second_3_8
theorem second_3_then_43 : SecondDead 24 [] 14 [43] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_10 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_11 <|
  (goodG setting ((triangle 24).state 10 476 [])).stop second_3_12
theorem second_3_then_49 : SecondDead 24 [] 14 [49] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_15 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_16 <|
  (goodG setting ((triangle 24).state 10 476 [])).stop second_3_17
theorem second_3_then_67 : SecondDead 24 [] 14 [67] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_23 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_24 <|
  (goodG setting ((triangle 24).state 10 476 [])).stop second_3_25
theorem rest_3_then : RestDead 24 [] 15 [] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_1 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_2 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_3 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_4 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_5 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_6 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_7 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_8 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_9 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_10 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_11 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_12 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_13 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_14 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_15 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_16 <|
  (goodG setting ((triangle 24).state 10 476 [])).rest rest_3_17 <|
  DeadR.none
theorem second_3_then : SecondDead 24 [] 15 [] 0 :=
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_4 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_5 <|
  (goodG setting ((triangle 24).state 10 476 [])).point (path := []) second_3_then_35 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_9 <|
  (goodG setting ((triangle 24).state 10 476 [])).point (path := []) second_3_then_43 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_13 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_14 <|
  (goodG setting ((triangle 24).state 10 476 [])).point (path := []) second_3_then_49 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_18 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_19 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_20 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_21 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_22 <|
  (goodG setting ((triangle 24).state 10 476 [])).point (path := []) second_3_then_67 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_26 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_27 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_28 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_29 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_30 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_31 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_32 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_33 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_34 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_35 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_36 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_37 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_38 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_39 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_40 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_41 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_42 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_43 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_44 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_45 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_46 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_47 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_48 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_49 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_50 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_51 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_52 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_53 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_54 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_55 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_56 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_57 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_58 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_59 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_60 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_61 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_62 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_63 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_64 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_65 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_66 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_67 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_68 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_69 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_70 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_71 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_72 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_73 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_74 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_75 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_76 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_77 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_78 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_79 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_80 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_81 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_82 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_83 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_84 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_85 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_86 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_87 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_88 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_89 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_90 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_91 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_92 <|
  (goodG setting ((triangle 24).state 10 476 [])).cut second_3_93 <|
  openG rest_3_then
theorem tri_3 : TriangleDead 24 15 [] 0 :=
  (goodT setting 24).cut tri_3_1 <|
  (goodT setting 24).point (path := []) tri_3_at_11 <|
  (goodT setting 24).cut tri_3_5 <|
  (goodT setting 24).point (path := []) tri_3_at_13 <|
  (goodT setting 24).cut tri_3_9 <|
  (goodT setting 24).point (path := []) tri_3_at_25 <|
  (goodT setting 24).cut tri_3_12 <|
  (goodT setting 24).point (path := []) tri_3_at_35 <|
  (goodT setting 24).cut tri_3_16 <|
  (goodT setting 24).point (path := []) tri_3_at_46 <|
  (goodT setting 24).cut tri_3_20 <|
  (goodT setting 24).point (path := []) tri_3_at_48 <|
  (goodT setting 24).cut tri_3_24 <|
  (goodT setting 24).point (path := []) tri_3_at_59 <|
  (goodT setting 24).cut tri_3_27 <|
  (goodT setting 24).point (path := []) tri_3_at_63 <|
  (goodT setting 24).cut tri_3_30 <|
  (goodT setting 24).point (path := []) tri_3_at_67 <|
  (goodT setting 24).cut tri_3_34 <|
  (goodT setting 24).cut tri_3_35 <|
  (goodT setting 24).point (path := []) tri_3_at_84 <|
  (goodT setting 24).cut tri_3_38 <|
  (goodT setting 24).point (path := []) tri_3_at_91 <|
  (goodT setting 24).cut tri_3_41 <|
  (goodT setting 24).cut tri_3_42 <|
  (goodT setting 24).cut tri_3_43 <|
  (goodT setting 24).point (path := []) tri_3_at_111 <|
  (goodT setting 24).cut tri_3_46 <|
  (goodT setting 24).cut tri_3_47 <|
  (goodT setting 24).cut tri_3_48 <|
  (goodT setting 24).cut tri_3_49 <|
  (goodT setting 24).point (path := []) tri_3_at_133 <|
  (goodT setting 24).cut tri_3_52 <|
  (goodT setting 24).cut tri_3_53 <|
  (goodT setting 24).cut tri_3_54 <|
  (goodT setting 24).cut tri_3_55 <|
  (goodT setting 24).cut tri_3_56 <|
  (goodT setting 24).cut tri_3_57 <|
  (goodT setting 24).cut tri_3_58 <|
  (goodT setting 24).cut tri_3_59 <|
  (goodT setting 24).point (path := []) tri_3_at_193 <|
  (goodT setting 24).cut tri_3_62 <|
  (goodT setting 24).cut tri_3_63 <|
  (goodT setting 24).cut tri_3_64 <|
  (goodT setting 24).point (path := []) tri_3_at_209 <|
  (goodT setting 24).cut tri_3_67 <|
  (goodT setting 24).cut tri_3_68 <|
  (goodT setting 24).cut tri_3_69 <|
  (goodT setting 24).cut tri_3_70 <|
  (goodT setting 24).cut tri_3_71 <|
  (goodT setting 24).cut tri_3_72 <|
  (goodT setting 24).cut tri_3_73 <|
  (goodT setting 24).cut tri_3_74 <|
  (goodT setting 24).cut tri_3_75 <|
  (goodT setting 24).point (path := []) tri_3_at_238 <|
  (goodT setting 24).cut tri_3_78 <|
  (goodT setting 24).cut tri_3_79 <|
  (goodT setting 24).cut tri_3_80 <|
  (goodT setting 24).cut tri_3_81 <|
  (goodT setting 24).cut tri_3_82 <|
  (goodT setting 24).cut tri_3_83 <|
  (goodT setting 24).cut tri_3_84 <|
  (goodT setting 24).cut tri_3_85 <|
  (goodT setting 24).cut tri_3_86 <|
  (goodT setting 24).cut tri_3_87 <|
  (goodT setting 24).cut tri_3_88 <|
  (goodT setting 24).point (path := []) tri_3_at_273 <|
  (goodT setting 24).cut tri_3_91 <|
  (goodT setting 24).cut tri_3_92 <|
  (goodT setting 24).cut tri_3_93 <|
  (goodT setting 24).cut tri_3_94 <|
  (goodT setting 24).cut tri_3_95 <|
  (goodT setting 24).cut tri_3_96 <|
  (goodT setting 24).cut tri_3_97 <|
  (goodT setting 24).cut tri_3_98 <|
  (goodT setting 24).point (path := []) tri_3_at_311 <|
  (goodT setting 24).cut tri_3_101 <|
  (goodT setting 24).cut tri_3_102 <|
  (goodT setting 24).cut tri_3_103 <|
  (goodT setting 24).cut tri_3_104 <|
  (goodT setting 24).cut tri_3_105 <|
  (goodT setting 24).cut tri_3_106 <|
  (goodT setting 24).cut tri_3_107 <|
  (goodT setting 24).cut tri_3_108 <|
  (goodT setting 24).cut tri_3_109 <|
  (goodT setting 24).point (path := []) tri_3_at_378 <|
  (goodT setting 24).cut tri_3_111 <|
  (goodT setting 24).cut tri_3_112 <|
  (goodT setting 24).cut tri_3_113 <|
  (goodT setting 24).cut tri_3_114 <|
  (goodT setting 24).cut tri_3_115 <|
  (goodT setting 24).cut tri_3_116 <|
  (goodT setting 24).point (path := []) tri_3_at_413 <|
  (goodT setting 24).cut tri_3_119 <|
  (goodT setting 24).cut tri_3_120 <|
  (goodT setting 24).cut tri_3_121 <|
  (goodT setting 24).cut tri_3_122 <|
  (goodT setting 24).cut tri_3_123 <|
  (goodT setting 24).cut tri_3_124 <|
  (goodT setting 24).cut tri_3_125 <|
  (goodT setting 24).cut tri_3_126 <|
  (goodT setting 24).cut tri_3_127 <|
  (goodT setting 24).cut tri_3_128 <|
  (goodT setting 24).cut tri_3_129 <|
  (goodT setting 24).cut tri_3_130 <|
  (goodT setting 24).cut tri_3_131 <|
  openT setting second_3_then
theorem tri_4_at_3 : TriangleDead 14 14 [3] 0 :=
  (goodT setting 14).cut tri_4_2 <|
  (goodT setting 14).stop tri_4_3
theorem tri_4_at_25 : TriangleDead 14 14 [25] 0 :=
  (goodT setting 14).cut tri_4_6 <|
  (goodT setting 14).stop tri_4_7
theorem second_4_then_17 : SecondDead 14 [] 14 [17] 0 :=
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_4 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_5 <|
  (goodG setting ((triangle 14).state 10 476 [])).stop second_4_6
theorem second_4_then_39 : SecondDead 14 [] 14 [39] 0 :=
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_11 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_12 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_13 <|
  (goodG setting ((triangle 14).state 10 476 [])).stop second_4_14
theorem rest_4_then : RestDead 14 [] 15 [] 0 :=
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_1 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_2 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_3 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_4 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_5 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_6 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_7 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_8 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_9 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_10 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_11 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_12 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_13 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_14 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_15 <|
  (goodG setting ((triangle 14).state 10 476 [])).rest rest_4_16 <|
  DeadR.none
theorem second_4_then : SecondDead 14 [] 15 [] 0 :=
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_1 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_2 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_3 <|
  (goodG setting ((triangle 14).state 10 476 [])).point (path := []) second_4_then_17 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_7 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_8 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_9 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_10 <|
  (goodG setting ((triangle 14).state 10 476 [])).point (path := []) second_4_then_39 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_15 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_16 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_17 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_18 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_19 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_20 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_21 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_22 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_23 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_24 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_25 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_26 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_27 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_28 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_29 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_30 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_31 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_32 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_33 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_34 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_35 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_36 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_37 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_38 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_39 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_40 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_41 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_42 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_43 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_44 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_45 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_46 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_47 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_48 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_49 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_50 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_51 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_52 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_53 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_54 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_55 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_56 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_57 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_58 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_59 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_60 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_61 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_62 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_63 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_64 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_65 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_66 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_67 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_68 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_69 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_70 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_71 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_72 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_73 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_74 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_75 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_76 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_77 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_78 <|
  (goodG setting ((triangle 14).state 10 476 [])).cut second_4_79 <|
  openG rest_4_then
theorem tri_4 : TriangleDead 14 15 [] 0 :=
  (goodT setting 14).cut tri_4_1 <|
  (goodT setting 14).point (path := []) tri_4_at_3 <|
  (goodT setting 14).cut tri_4_4 <|
  (goodT setting 14).cut tri_4_5 <|
  (goodT setting 14).point (path := []) tri_4_at_25 <|
  (goodT setting 14).cut tri_4_8 <|
  (goodT setting 14).cut tri_4_9 <|
  (goodT setting 14).cut tri_4_10 <|
  (goodT setting 14).cut tri_4_11 <|
  (goodT setting 14).cut tri_4_12 <|
  (goodT setting 14).cut tri_4_13 <|
  (goodT setting 14).cut tri_4_14 <|
  (goodT setting 14).cut tri_4_15 <|
  (goodT setting 14).cut tri_4_16 <|
  (goodT setting 14).cut tri_4_17 <|
  (goodT setting 14).cut tri_4_18 <|
  (goodT setting 14).cut tri_4_19 <|
  (goodT setting 14).cut tri_4_20 <|
  (goodT setting 14).cut tri_4_21 <|
  (goodT setting 14).cut tri_4_22 <|
  (goodT setting 14).cut tri_4_23 <|
  (goodT setting 14).cut tri_4_24 <|
  (goodT setting 14).cut tri_4_25 <|
  (goodT setting 14).cut tri_4_26 <|
  (goodT setting 14).cut tri_4_27 <|
  (goodT setting 14).cut tri_4_28 <|
  (goodT setting 14).cut tri_4_29 <|
  (goodT setting 14).cut tri_4_30 <|
  (goodT setting 14).cut tri_4_31 <|
  (goodT setting 14).cut tri_4_32 <|
  (goodT setting 14).cut tri_4_33 <|
  (goodT setting 14).cut tri_4_34 <|
  (goodT setting 14).cut tri_4_35 <|
  (goodT setting 14).cut tri_4_36 <|
  (goodT setting 14).cut tri_4_37 <|
  (goodT setting 14).cut tri_4_38 <|
  (goodT setting 14).cut tri_4_39 <|
  (goodT setting 14).cut tri_4_40 <|
  (goodT setting 14).cut tri_4_41 <|
  (goodT setting 14).cut tri_4_42 <|
  (goodT setting 14).cut tri_4_43 <|
  (goodT setting 14).cut tri_4_44 <|
  (goodT setting 14).cut tri_4_45 <|
  (goodT setting 14).cut tri_4_46 <|
  (goodT setting 14).cut tri_4_47 <|
  (goodT setting 14).cut tri_4_48 <|
  (goodT setting 14).cut tri_4_49 <|
  (goodT setting 14).cut tri_4_50 <|
  (goodT setting 14).cut tri_4_51 <|
  (goodT setting 14).cut tri_4_52 <|
  (goodT setting 14).cut tri_4_53 <|
  (goodT setting 14).cut tri_4_54 <|
  (goodT setting 14).cut tri_4_55 <|
  (goodT setting 14).cut tri_4_56 <|
  (goodT setting 14).cut tri_4_57 <|
  (goodT setting 14).cut tri_4_58 <|
  (goodT setting 14).cut tri_4_59 <|
  (goodT setting 14).cut tri_4_60 <|
  (goodT setting 14).cut tri_4_61 <|
  (goodT setting 14).cut tri_4_62 <|
  (goodT setting 14).cut tri_4_63 <|
  (goodT setting 14).cut tri_4_64 <|
  (goodT setting 14).cut tri_4_65 <|
  (goodT setting 14).cut tri_4_66 <|
  (goodT setting 14).cut tri_4_67 <|
  (goodT setting 14).cut tri_4_68 <|
  (goodT setting 14).cut tri_4_69 <|
  (goodT setting 14).cut tri_4_70 <|
  (goodT setting 14).cut tri_4_71 <|
  (goodT setting 14).cut tri_4_72 <|
  (goodT setting 14).cut tri_4_73 <|
  (goodT setting 14).cut tri_4_74 <|
  (goodT setting 14).cut tri_4_75 <|
  (goodT setting 14).cut tri_4_76 <|
  (goodT setting 14).cut tri_4_77 <|
  (goodT setting 14).cut tri_4_78 <|
  (goodT setting 14).cut tri_4_79 <|
  (goodT setting 14).cut tri_4_80 <|
  (goodT setting 14).cut tri_4_81 <|
  (goodT setting 14).cut tri_4_82 <|
  (goodT setting 14).cut tri_4_83 <|
  (goodT setting 14).cut tri_4_84 <|
  (goodT setting 14).cut tri_4_85 <|
  (goodT setting 14).cut tri_4_86 <|
  (goodT setting 14).cut tri_4_87 <|
  (goodT setting 14).cut tri_4_88 <|
  openT setting second_4_then
theorem second_5_then_11 : SecondDead 22 [] 14 [11] 0 :=
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_2 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_3 <|
  (goodG setting ((triangle 22).state 10 476 [])).stop second_5_4
theorem rest_5_then : RestDead 22 [] 15 [] 0 :=
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_1 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_2 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_3 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_4 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_5 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_6 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_7 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_8 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_9 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_10 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_11 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_12 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_13 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_14 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_15 <|
  (goodG setting ((triangle 22).state 10 476 [])).rest rest_5_16 <|
  DeadR.none
theorem second_5_then : SecondDead 22 [] 15 [] 0 :=
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_1 <|
  (goodG setting ((triangle 22).state 10 476 [])).point (path := []) second_5_then_11 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_5 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_6 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_7 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_8 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_9 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_10 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_11 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_12 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_13 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_14 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_15 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_16 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_17 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_18 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_19 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_20 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_21 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_22 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_23 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_24 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_25 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_26 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_27 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_28 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_29 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_30 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_31 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_32 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_33 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_34 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_35 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_36 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_37 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_38 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_39 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_40 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_41 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_42 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_43 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_44 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_45 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_46 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_47 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_48 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_49 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_50 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_51 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_52 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_53 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_54 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_55 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_56 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_57 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_58 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_59 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_60 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_61 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_62 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_63 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_64 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_65 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_66 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_67 <|
  (goodG setting ((triangle 22).state 10 476 [])).cut second_5_68 <|
  openG rest_5_then
theorem tri_5 : TriangleDead 22 15 [] 0 :=
  (goodT setting 22).cut tri_5_1 <|
  (goodT setting 22).cut tri_5_2 <|
  (goodT setting 22).cut tri_5_3 <|
  (goodT setting 22).cut tri_5_4 <|
  (goodT setting 22).cut tri_5_5 <|
  (goodT setting 22).cut tri_5_6 <|
  (goodT setting 22).cut tri_5_7 <|
  (goodT setting 22).cut tri_5_8 <|
  (goodT setting 22).cut tri_5_9 <|
  (goodT setting 22).cut tri_5_10 <|
  (goodT setting 22).cut tri_5_11 <|
  (goodT setting 22).cut tri_5_12 <|
  (goodT setting 22).cut tri_5_13 <|
  (goodT setting 22).cut tri_5_14 <|
  (goodT setting 22).cut tri_5_15 <|
  (goodT setting 22).cut tri_5_16 <|
  (goodT setting 22).cut tri_5_17 <|
  (goodT setting 22).cut tri_5_18 <|
  (goodT setting 22).cut tri_5_19 <|
  (goodT setting 22).cut tri_5_20 <|
  (goodT setting 22).cut tri_5_21 <|
  (goodT setting 22).cut tri_5_22 <|
  (goodT setting 22).cut tri_5_23 <|
  (goodT setting 22).cut tri_5_24 <|
  (goodT setting 22).cut tri_5_25 <|
  (goodT setting 22).cut tri_5_26 <|
  (goodT setting 22).cut tri_5_27 <|
  (goodT setting 22).cut tri_5_28 <|
  (goodT setting 22).cut tri_5_29 <|
  (goodT setting 22).cut tri_5_30 <|
  (goodT setting 22).cut tri_5_31 <|
  (goodT setting 22).cut tri_5_32 <|
  (goodT setting 22).cut tri_5_33 <|
  (goodT setting 22).cut tri_5_34 <|
  (goodT setting 22).cut tri_5_35 <|
  (goodT setting 22).cut tri_5_36 <|
  (goodT setting 22).cut tri_5_37 <|
  (goodT setting 22).cut tri_5_38 <|
  (goodT setting 22).cut tri_5_39 <|
  (goodT setting 22).cut tri_5_40 <|
  (goodT setting 22).cut tri_5_41 <|
  (goodT setting 22).cut tri_5_42 <|
  (goodT setting 22).cut tri_5_43 <|
  (goodT setting 22).cut tri_5_44 <|
  (goodT setting 22).cut tri_5_45 <|
  (goodT setting 22).cut tri_5_46 <|
  (goodT setting 22).cut tri_5_47 <|
  (goodT setting 22).cut tri_5_48 <|
  (goodT setting 22).cut tri_5_49 <|
  (goodT setting 22).cut tri_5_50 <|
  (goodT setting 22).cut tri_5_51 <|
  (goodT setting 22).cut tri_5_52 <|
  (goodT setting 22).cut tri_5_53 <|
  (goodT setting 22).cut tri_5_54 <|
  (goodT setting 22).cut tri_5_55 <|
  (goodT setting 22).cut tri_5_56 <|
  (goodT setting 22).cut tri_5_57 <|
  (goodT setting 22).cut tri_5_58 <|
  (goodT setting 22).cut tri_5_59 <|
  openT setting second_5_then
theorem second_6_then_24 : SecondDead 214 [] 14 [24] 0 :=
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_5 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_6 <|
  (goodG setting ((triangle 214).state 10 476 [])).stop second_6_7
theorem second_6_then_49 : SecondDead 214 [] 14 [49] 0 :=
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_13 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_14 <|
  (goodG setting ((triangle 214).state 10 476 [])).stop second_6_15
theorem rest_6_then : RestDead 214 [] 15 [] 0 :=
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_1 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_2 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_3 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_4 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_5 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_6 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_7 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_8 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_9 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_10 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_11 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_12 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_13 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_14 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_15 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_16 <|
  (goodG setting ((triangle 214).state 10 476 [])).rest rest_6_17 <|
  DeadR.none
theorem second_6_then : SecondDead 214 [] 15 [] 0 :=
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_1 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_2 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_3 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_4 <|
  (goodG setting ((triangle 214).state 10 476 [])).point (path := []) second_6_then_24 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_8 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_9 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_10 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_11 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_12 <|
  (goodG setting ((triangle 214).state 10 476 [])).point (path := []) second_6_then_49 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_16 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_17 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_18 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_19 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_20 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_21 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_22 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_23 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_24 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_25 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_26 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_27 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_28 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_29 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_30 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_31 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_32 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_33 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_34 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_35 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_36 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_37 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_38 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_39 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_40 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_41 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_42 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_43 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_44 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_45 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_46 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_47 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_48 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_49 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_50 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_51 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_52 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_53 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_54 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_55 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_56 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_57 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_58 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_59 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_60 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_61 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_62 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_63 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_64 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_65 <|
  (goodG setting ((triangle 214).state 10 476 [])).cut second_6_66 <|
  openG rest_6_then
theorem tri_6 : TriangleDead 214 15 [] 0 :=
  (goodT setting 214).cut tri_6_1 <|
  (goodT setting 214).cut tri_6_2 <|
  (goodT setting 214).cut tri_6_3 <|
  (goodT setting 214).cut tri_6_4 <|
  (goodT setting 214).cut tri_6_5 <|
  (goodT setting 214).cut tri_6_6 <|
  (goodT setting 214).cut tri_6_7 <|
  (goodT setting 214).cut tri_6_8 <|
  (goodT setting 214).cut tri_6_9 <|
  (goodT setting 214).cut tri_6_10 <|
  (goodT setting 214).cut tri_6_11 <|
  (goodT setting 214).cut tri_6_12 <|
  (goodT setting 214).cut tri_6_13 <|
  (goodT setting 214).cut tri_6_14 <|
  (goodT setting 214).cut tri_6_15 <|
  (goodT setting 214).cut tri_6_16 <|
  (goodT setting 214).cut tri_6_17 <|
  (goodT setting 214).cut tri_6_18 <|
  (goodT setting 214).cut tri_6_19 <|
  (goodT setting 214).cut tri_6_20 <|
  (goodT setting 214).cut tri_6_21 <|
  (goodT setting 214).cut tri_6_22 <|
  (goodT setting 214).cut tri_6_23 <|
  (goodT setting 214).cut tri_6_24 <|
  (goodT setting 214).cut tri_6_25 <|
  (goodT setting 214).cut tri_6_26 <|
  (goodT setting 214).cut tri_6_27 <|
  (goodT setting 214).cut tri_6_28 <|
  (goodT setting 214).cut tri_6_29 <|
  (goodT setting 214).cut tri_6_30 <|
  (goodT setting 214).cut tri_6_31 <|
  (goodT setting 214).cut tri_6_32 <|
  (goodT setting 214).cut tri_6_33 <|
  (goodT setting 214).cut tri_6_34 <|
  (goodT setting 214).cut tri_6_35 <|
  (goodT setting 214).cut tri_6_36 <|
  (goodT setting 214).cut tri_6_37 <|
  (goodT setting 214).cut tri_6_38 <|
  (goodT setting 214).cut tri_6_39 <|
  openT setting second_6_then
theorem rest_7_then : RestDead 76 [] 15 [] 0 :=
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_1 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_2 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_3 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_4 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_5 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_6 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_7 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_8 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_9 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_10 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_11 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_12 <|
  (goodG setting ((triangle 76).state 10 476 [])).rest rest_7_13 <|
  DeadR.none
theorem second_7_then : SecondDead 76 [] 15 [] 0 :=
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_1 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_2 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_3 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_4 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_5 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_6 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_7 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_8 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_9 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_10 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_11 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_12 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_13 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_14 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_15 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_16 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_17 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_18 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_19 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_20 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_21 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_22 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_23 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_24 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_25 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_26 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_27 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_28 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_29 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_30 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_31 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_32 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_33 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_34 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_35 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_36 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_37 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_38 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_39 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_40 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_41 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_42 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_43 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_44 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_45 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_46 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_47 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_48 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_49 <|
  (goodG setting ((triangle 76).state 10 476 [])).cut second_7_50 <|
  openG rest_7_then
theorem tri_7 : TriangleDead 76 15 [] 0 :=
  (goodT setting 76).cut tri_7_1 <|
  (goodT setting 76).cut tri_7_2 <|
  (goodT setting 76).cut tri_7_3 <|
  (goodT setting 76).cut tri_7_4 <|
  (goodT setting 76).cut tri_7_5 <|
  (goodT setting 76).cut tri_7_6 <|
  (goodT setting 76).cut tri_7_7 <|
  (goodT setting 76).cut tri_7_8 <|
  (goodT setting 76).cut tri_7_9 <|
  (goodT setting 76).cut tri_7_10 <|
  (goodT setting 76).cut tri_7_11 <|
  (goodT setting 76).cut tri_7_12 <|
  (goodT setting 76).cut tri_7_13 <|
  (goodT setting 76).cut tri_7_14 <|
  (goodT setting 76).cut tri_7_15 <|
  (goodT setting 76).cut tri_7_16 <|
  (goodT setting 76).cut tri_7_17 <|
  (goodT setting 76).cut tri_7_18 <|
  (goodT setting 76).cut tri_7_19 <|
  (goodT setting 76).cut tri_7_20 <|
  (goodT setting 76).cut tri_7_21 <|
  (goodT setting 76).cut tri_7_22 <|
  (goodT setting 76).cut tri_7_23 <|
  openT setting second_7_then
theorem rest_8_then : RestDead 11 [] 15 [] 0 :=
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_1 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_2 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_3 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_4 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_5 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_6 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_7 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_8 <|
  (goodG setting ((triangle 11).state 10 476 [])).rest rest_8_9 <|
  DeadR.none
theorem second_8_then : SecondDead 11 [] 15 [] 0 :=
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_1 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_2 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_3 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_4 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_5 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_6 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_7 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_8 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_9 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_10 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_11 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_12 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_13 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_14 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_15 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_16 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_17 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_18 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_19 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_20 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_21 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_22 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_23 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_24 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_25 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_26 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_27 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_28 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_29 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_30 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_31 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_32 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_33 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_34 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_35 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_36 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_37 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_38 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_39 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_40 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_41 <|
  (goodG setting ((triangle 11).state 10 476 [])).cut second_8_42 <|
  openG rest_8_then
theorem tri_8 : TriangleDead 11 15 [] 0 :=
  (goodT setting 11).cut tri_8_1 <|
  (goodT setting 11).cut tri_8_2 <|
  (goodT setting 11).cut tri_8_3 <|
  (goodT setting 11).cut tri_8_4 <|
  (goodT setting 11).cut tri_8_5 <|
  (goodT setting 11).cut tri_8_6 <|
  (goodT setting 11).cut tri_8_7 <|
  (goodT setting 11).cut tri_8_8 <|
  (goodT setting 11).cut tri_8_9 <|
  (goodT setting 11).cut tri_8_10 <|
  (goodT setting 11).cut tri_8_11 <|
  (goodT setting 11).cut tri_8_12 <|
  (goodT setting 11).cut tri_8_13 <|
  (goodT setting 11).cut tri_8_14 <|
  (goodT setting 11).cut tri_8_15 <|
  openT setting second_8_then
theorem rest_9_then : RestDead 164 [] 15 [] 0 :=
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_1 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_2 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_3 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_4 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_5 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_6 <|
  (goodG setting ((triangle 164).state 10 476 [])).rest rest_9_7 <|
  DeadR.none
theorem second_9_then : SecondDead 164 [] 15 [] 0 :=
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_1 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_2 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_3 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_4 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_5 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_6 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_7 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_8 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_9 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_10 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_11 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_12 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_13 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_14 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_15 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_16 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_17 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_18 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_19 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_20 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_21 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_22 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_23 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_24 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_25 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_26 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_27 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_28 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_29 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_30 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_31 <|
  (goodG setting ((triangle 164).state 10 476 [])).cut second_9_32 <|
  openG rest_9_then
theorem tri_9 : TriangleDead 164 15 [] 0 :=
  (goodT setting 164).cut tri_9_1 <|
  (goodT setting 164).cut tri_9_2 <|
  (goodT setting 164).cut tri_9_3 <|
  (goodT setting 164).cut tri_9_4 <|
  (goodT setting 164).cut tri_9_5 <|
  (goodT setting 164).cut tri_9_6 <|
  (goodT setting 164).cut tri_9_7 <|
  (goodT setting 164).cut tri_9_8 <|
  openT setting second_9_then
theorem rest_10_then : RestDead 33 [] 15 [] 0 :=
  (goodG setting ((triangle 33).state 10 476 [])).rest rest_10_1 <|
  (goodG setting ((triangle 33).state 10 476 [])).rest rest_10_2 <|
  (goodG setting ((triangle 33).state 10 476 [])).rest rest_10_3 <|
  (goodG setting ((triangle 33).state 10 476 [])).rest rest_10_4 <|
  (goodG setting ((triangle 33).state 10 476 [])).rest rest_10_5 <|
  DeadR.none
theorem second_10_then : SecondDead 33 [] 15 [] 0 :=
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_1 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_2 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_3 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_4 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_5 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_6 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_7 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_8 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_9 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_10 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_11 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_12 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_13 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_14 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_15 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_16 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_17 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_18 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_19 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_20 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_21 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_22 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_23 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_24 <|
  (goodG setting ((triangle 33).state 10 476 [])).cut second_10_25 <|
  openG rest_10_then
theorem tri_10 : TriangleDead 33 15 [] 0 :=
  (goodT setting 33).cut tri_10_1 <|
  (goodT setting 33).cut tri_10_2 <|
  (goodT setting 33).cut tri_10_3 <|
  (goodT setting 33).cut tri_10_4 <|
  (goodT setting 33).cut tri_10_5 <|
  openT setting second_10_then
theorem rest_11_then : RestDead 13 [] 15 [] 0 :=
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_1 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_2 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_3 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_4 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_5 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_6 <|
  (goodG setting ((triangle 13).state 10 476 [])).rest rest_11_7 <|
  DeadR.none
theorem second_11_then : SecondDead 13 [] 15 [] 0 :=
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_1 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_2 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_3 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_4 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_5 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_6 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_7 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_8 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_9 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_10 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_11 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_12 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_13 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_14 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_15 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_16 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_17 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_18 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_19 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_20 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_21 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_22 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_23 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_24 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_25 <|
  (goodG setting ((triangle 13).state 10 476 [])).cut second_11_26 <|
  openG rest_11_then
theorem tri_11 : TriangleDead 13 15 [] 0 :=
  (goodT setting 13).cut tri_11_1 <|
  (goodT setting 13).cut tri_11_2 <|
  (goodT setting 13).cut tri_11_3 <|
  (goodT setting 13).cut tri_11_4 <|
  openT setting second_11_then
theorem rest_12_then : RestDead 61 [] 15 [] 0 :=
  (goodG setting ((triangle 61).state 10 476 [])).rest rest_12_1 <|
  (goodG setting ((triangle 61).state 10 476 [])).rest rest_12_2 <|
  (goodG setting ((triangle 61).state 10 476 [])).rest rest_12_3 <|
  DeadR.none
theorem second_12_then : SecondDead 61 [] 15 [] 0 :=
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_1 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_2 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_3 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_4 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_5 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_6 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_7 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_8 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_9 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_10 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_11 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_12 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_13 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_14 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_15 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_16 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_17 <|
  (goodG setting ((triangle 61).state 10 476 [])).cut second_12_18 <|
  openG rest_12_then
theorem tri_12 : TriangleDead 61 15 [] 0 :=
  (goodT setting 61).cut tri_12_1 <|
  (goodT setting 61).cut tri_12_2 <|
  openT setting second_12_then
theorem rest_13_then : RestDead 90 [] 15 [] 0 :=
  (goodG setting ((triangle 90).state 10 476 [])).rest rest_13_1 <|
  (goodG setting ((triangle 90).state 10 476 [])).rest rest_13_2 <|
  (goodG setting ((triangle 90).state 10 476 [])).rest rest_13_3 <|
  (goodG setting ((triangle 90).state 10 476 [])).rest rest_13_4 <|
  DeadR.none
theorem second_13_then : SecondDead 90 [] 15 [] 0 :=
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_1 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_2 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_3 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_4 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_5 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_6 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_7 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_8 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_9 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_10 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_11 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_12 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_13 <|
  (goodG setting ((triangle 90).state 10 476 [])).cut second_13_14 <|
  openG rest_13_then
theorem tri_13 : TriangleDead 90 15 [] 0 :=
  (goodT setting 90).cut tri_13_1 <|
  (goodT setting 90).cut tri_13_2 <|
  openT setting second_13_then
theorem rest_14_then : RestDead 59 [] 15 [] 0 :=
  (goodG setting ((triangle 59).state 10 476 [])).rest rest_14_1 <|
  (goodG setting ((triangle 59).state 10 476 [])).rest rest_14_2 <|
  (goodG setting ((triangle 59).state 10 476 [])).rest rest_14_3 <|
  DeadR.none
theorem second_14_then : SecondDead 59 [] 15 [] 0 :=
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_1 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_2 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_3 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_4 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_5 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_6 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_7 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_8 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_9 <|
  (goodG setting ((triangle 59).state 10 476 [])).cut second_14_10 <|
  openG rest_14_then
theorem tri_14 : TriangleDead 59 15 [] 0 :=
  (goodT setting 59).cut tri_14_1 <|
  openT setting second_14_then
theorem rest_15_then : RestDead 77 [] 15 [] 0 :=
  (goodG setting ((triangle 77).state 10 476 [])).rest rest_15_1 <|
  (goodG setting ((triangle 77).state 10 476 [])).rest rest_15_2 <|
  DeadR.none
theorem second_15_then : SecondDead 77 [] 15 [] 0 :=
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_1 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_2 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_3 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_4 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_5 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_6 <|
  (goodG setting ((triangle 77).state 10 476 [])).cut second_15_7 <|
  openG rest_15_then
theorem tri_15 : TriangleDead 77 15 [] 0 :=
  (goodT setting 77).cut tri_15_1 <|
  openT setting second_15_then
theorem rest_16_then : RestDead 139 [] 15 [] 0 :=
  (goodG setting ((triangle 139).state 10 476 [])).rest rest_16_1 <|
  (goodG setting ((triangle 139).state 10 476 [])).rest rest_16_2 <|
  DeadR.none
theorem second_16_then : SecondDead 139 [] 15 [] 0 :=
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_1 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_2 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_3 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_4 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_5 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_6 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_7 <|
  (goodG setting ((triangle 139).state 10 476 [])).cut second_16_8 <|
  openG rest_16_then
theorem tri_16 : TriangleDead 139 15 [] 0 :=
  (goodT setting 139).cut tri_16_1 <|
  openT setting second_16_then
theorem second_17_then : SecondDead 39 [] 15 [] 0 :=
  (goodG setting ((triangle 39).state 10 476 [])).cut second_17_1 <|
  (goodG setting ((triangle 39).state 10 476 [])).cut second_17_2 <|
  (goodG setting ((triangle 39).state 10 476 [])).cut second_17_3 <|
  (goodG setting ((triangle 39).state 10 476 [])).cut second_17_4 <|
  (goodG setting ((triangle 39).state 10 476 [])).cut second_17_5 <|
  (goodG setting ((triangle 39).state 10 476 [])).stop second_17_6
theorem tri_17 : TriangleDead 39 15 [] 0 :=
  (goodT setting 39).cut tri_17_1 <|
  openT setting second_17_then
theorem second_18_then : SecondDead 17 [] 15 [] 0 :=
  (goodG setting ((triangle 17).state 10 476 [])).cut second_18_1 <|
  (goodG setting ((triangle 17).state 10 476 [])).cut second_18_2 <|
  (goodG setting ((triangle 17).state 10 476 [])).cut second_18_3 <|
  (goodG setting ((triangle 17).state 10 476 [])).cut second_18_4 <|
  (goodG setting ((triangle 17).state 10 476 [])).stop second_18_5
theorem tri_18 : TriangleDead 17 15 [] 0 :=
  (goodT setting 17).cut tri_18_1 <|
  openT setting second_18_then
theorem second_19_then : SecondDead 50 [] 15 [] 0 :=
  (goodG setting ((triangle 50).state 10 476 [])).cut second_19_1 <|
  (goodG setting ((triangle 50).state 10 476 [])).cut second_19_2 <|
  (goodG setting ((triangle 50).state 10 476 [])).cut second_19_3 <|
  (goodG setting ((triangle 50).state 10 476 [])).stop second_19_4
theorem tri_19 : TriangleDead 50 15 [] 0 :=
  (goodT setting 50).cut tri_19_1 <|
  openT setting second_19_then
theorem second_20_then : SecondDead 70 [] 15 [] 0 :=
  (goodG setting ((triangle 70).state 10 476 [])).cut second_20_1 <|
  (goodG setting ((triangle 70).state 10 476 [])).cut second_20_2 <|
  (goodG setting ((triangle 70).state 10 476 [])).cut second_20_3 <|
  (goodG setting ((triangle 70).state 10 476 [])).stop second_20_4
theorem tri_20 : TriangleDead 70 15 [] 0 :=
  (goodT setting 70).cut tri_20_1 <|
  openT setting second_20_then
theorem tri_21 : TriangleDead 3 15 [] 0 :=
  (goodT setting 3).cut tri_21_1 <|
  (goodT setting 3).stop tri_21_2
theorem tri_22 : TriangleDead 177 15 [] 0 :=
  (goodT setting 177).cut tri_22_1 <|
  (goodT setting 177).stop tri_22_2
theorem tri_23 : TriangleDead 32 15 [] 0 :=
  (goodT setting 32).cut tri_23_1 <|
  (goodT setting 32).stop tri_23_2
theorem tri_24 : TriangleDead 111 15 [] 0 :=
  (goodT setting 111).cut tri_24_1 <|
  (goodT setting 111).stop tri_24_2
theorem tri_25 : TriangleDead 187 15 [] 0 :=
  (goodT setting 187).cut tri_25_1 <|
  (goodT setting 187).stop tri_25_2
theorem tri_26 : TriangleDead 60 15 [] 0 :=
  (goodT setting 60).cut tri_26_1 <|
  (goodT setting 60).stop tri_26_2
theorem tri_27 : TriangleDead 26 15 [] 0 :=
  (goodT setting 26).cut tri_27_1 <|
  (goodT setting 26).stop tri_27_2
theorem tri_28 : TriangleDead 150 15 [] 0 :=
  (goodT setting 150).cut tri_28_1 <|
  (goodT setting 150).stop tri_28_2
theorem tri_29 : TriangleDead 62 15 [] 0 :=
  (goodT setting 62).cut tri_29_1 <|
  (goodT setting 62).stop tri_29_2
theorem tri_30 : TriangleDead 45 15 [] 0 :=
  (goodT setting 45).cut tri_30_1 <|
  (goodT setting 45).stop tri_30_2
theorem tri_31 : TriangleDead 19 15 [] 0 :=
  (goodT setting 19).cut tri_31_1 <|
  (goodT setting 19).stop tri_31_2
theorem tri_32 : TriangleDead 36 15 [] 0 :=
  (goodT setting 36).cut tri_32_1 <|
  (goodT setting 36).stop tri_32_2
theorem tri_33 : TriangleDead 25 15 [] 0 :=
  (goodT setting 25).cut tri_33_1 <|
  (goodT setting 25).stop tri_33_2
theorem tri_34 : TriangleDead 92 15 [] 0 :=
  (goodT setting 92).cut tri_34_1 <|
  (goodT setting 92).stop tri_34_2
theorem tri_35 : TriangleDead 204 15 [] 0 :=
  (goodT setting 204).cut tri_35_1 <|
  (goodT setting 204).stop tri_35_2
theorem tri_36 : TriangleDead 157 15 [] 0 :=
  (goodT setting 157).cut tri_36_1 <|
  (goodT setting 157).stop tri_36_2
theorem tri_37 : TriangleDead 30 15 [] 0 :=
  (goodT setting 30).cut tri_37_1 <|
  (goodT setting 30).stop tri_37_2
theorem tri_38 : TriangleDead 28 15 [] 0 :=
  (goodT setting 28).cut tri_38_1 <|
  (goodT setting 28).stop tri_38_2
theorem tri_39 : TriangleDead 63 15 [] 0 :=
  (goodT setting 63).cut tri_39_1 <|
  (goodT setting 63).stop tri_39_2
theorem two_0 : TwoDead 1 12 [] 0 :=
  (goodA setting 0 7 1).cut two_0_1 <|
  (goodA setting 0 7 1).cut two_0_2 <|
  (goodA setting 0 7 1).cut two_0_3 <|
  (goodA setting 0 7 1).cut two_0_4 <|
  (goodA setting 0 7 1).cut two_0_5 <|
  (goodA setting 0 7 1).cut two_0_6 <|
  (goodA setting 0 7 1).cut two_0_7 <|
  (goodA setting 0 7 1).cut two_0_8 <|
  (goodA setting 0 7 1).cut two_0_9 <|
  (goodA setting 0 7 1).stop two_0_10
theorem two_1 : TwoDead 87 12 [] 0 :=
  (goodA setting 0 7 87).cut two_1_1 <|
  (goodA setting 0 7 87).cut two_1_2 <|
  (goodA setting 0 7 87).cut two_1_3 <|
  (goodA setting 0 7 87).cut two_1_4 <|
  (goodA setting 0 7 87).cut two_1_5 <|
  (goodA setting 0 7 87).cut two_1_6 <|
  (goodA setting 0 7 87).cut two_1_7 <|
  (goodA setting 0 7 87).cut two_1_8 <|
  (goodA setting 0 7 87).stop two_1_9
theorem two_2 : TwoDead 160 12 [] 0 :=
  (goodA setting 0 7 160).cut two_2_1 <|
  (goodA setting 0 7 160).cut two_2_2 <|
  (goodA setting 0 7 160).cut two_2_3 <|
  (goodA setting 0 7 160).cut two_2_4 <|
  (goodA setting 0 7 160).stop two_2_5
theorem two_3 : TwoDead 24 12 [] 0 :=
  (goodA setting 0 7 24).cut two_3_1 <|
  (goodA setting 0 7 24).cut two_3_2 <|
  (goodA setting 0 7 24).cut two_3_3 <|
  (goodA setting 0 7 24).cut two_3_4 <|
  (goodA setting 0 7 24).stop two_3_5
theorem two_4 : TwoDead 14 12 [] 0 :=
  (goodA setting 0 7 14).cut two_4_1 <|
  (goodA setting 0 7 14).cut two_4_2 <|
  (goodA setting 0 7 14).cut two_4_3 <|
  (goodA setting 0 7 14).stop two_4_4
theorem two_5 : TwoDead 22 12 [] 0 :=
  (goodA setting 0 7 22).cut two_5_1 <|
  (goodA setting 0 7 22).cut two_5_2 <|
  (goodA setting 0 7 22).stop two_5_3
theorem two_6 : TwoDead 214 12 [] 0 :=
  (goodA setting 0 7 214).cut two_6_1 <|
  (goodA setting 0 7 214).stop two_6_2
theorem two_7 : TwoDead 76 12 [] 0 :=
  (goodA setting 0 7 76).cut two_7_1 <|
  (goodA setting 0 7 76).stop two_7_2
theorem two_8 : TwoDead 11 12 [] 0 :=
  (goodA setting 0 7 11).cut two_8_1 <|
  (goodA setting 0 7 11).stop two_8_2
theorem two_9 : TwoDead 164 12 [] 0 :=
  (goodA setting 0 7 164).cut two_9_1 <|
  (goodA setting 0 7 164).stop two_9_2
theorem two_10 : TwoDead 33 12 [] 0 :=
  (goodA setting 0 7 33).cut two_10_1 <|
  (goodA setting 0 7 33).stop two_10_2
theorem two_11 : TwoDead 13 12 [] 0 :=
  (goodA setting 0 7 13).cut two_11_1 <|
  (goodA setting 0 7 13).stop two_11_2
theorem two_12 : TwoDead 61 12 [] 0 :=
  (goodA setting 0 7 61).cut two_12_1 <|
  (goodA setting 0 7 61).stop two_12_2
theorem two_13 : TwoDead 90 12 [] 0 :=
  (goodA setting 0 7 90).cut two_13_1 <|
  (goodA setting 0 7 90).stop two_13_2
theorem two_14 : TwoDead 59 12 [] 0 :=
  (goodA setting 0 7 59).cut two_14_1 <|
  (goodA setting 0 7 59).stop two_14_2
theorem two_15 : TwoDead 77 12 [] 0 :=
  (goodA setting 0 7 77).cut two_15_1 <|
  (goodA setting 0 7 77).stop two_15_2
theorem two_16 : TwoDead 139 12 [] 0 :=
  (goodA setting 0 7 139).cut two_16_1 <|
  (goodA setting 0 7 139).stop two_16_2
theorem two_17 : TwoDead 39 12 [] 0 :=
  (goodA setting 0 7 39).cut two_17_1 <|
  (goodA setting 0 7 39).stop two_17_2
theorem two_18 : TwoDead 17 12 [] 0 :=
  (goodA setting 0 7 17).cut two_18_1 <|
  (goodA setting 0 7 17).stop two_18_2
theorem two_19 : TwoDead 50 12 [] 0 :=
  (goodA setting 0 7 50).cut two_19_1 <|
  (goodA setting 0 7 50).stop two_19_2
theorem two_20 : TwoDead 70 12 [] 0 :=
  (goodA setting 0 7 70).cut two_20_1 <|
  (goodA setting 0 7 70).stop two_20_2
theorem two_21 : TwoDead 3 12 [] 0 :=
  (goodA setting 0 7 3).cut two_21_1 <|
  (goodA setting 0 7 3).stop two_21_2
theorem two_22 : TwoDead 177 12 [] 0 :=
  (goodA setting 0 7 177).cut two_22_1 <|
  (goodA setting 0 7 177).stop two_22_2
theorem two_23 : TwoDead 32 12 [] 0 :=
  (goodA setting 0 7 32).cut two_23_1 <|
  (goodA setting 0 7 32).stop two_23_2
theorem two_24 : TwoDead 111 12 [] 0 :=
  (goodA setting 0 7 111).cut two_24_1 <|
  (goodA setting 0 7 111).stop two_24_2
theorem two_25 : TwoDead 187 12 [] 0 :=
  (goodA setting 0 7 187).cut two_25_1 <|
  (goodA setting 0 7 187).stop two_25_2
theorem two_26 : TwoDead 60 12 [] 0 :=
  (goodA setting 0 7 60).cut two_26_1 <|
  (goodA setting 0 7 60).stop two_26_2
theorem two_27 : TwoDead 26 12 [] 0 :=
  (goodA setting 0 7 26).cut two_27_1 <|
  (goodA setting 0 7 26).stop two_27_2
theorem two_28 : TwoDead 150 12 [] 0 :=
  (goodA setting 0 7 150).cut two_28_1 <|
  (goodA setting 0 7 150).stop two_28_2
theorem two_29 : TwoDead 62 12 [] 0 :=
  (goodA setting 0 7 62).cut two_29_1 <|
  (goodA setting 0 7 62).stop two_29_2
theorem two_30 : TwoDead 45 12 [] 0 :=
  (goodA setting 0 7 45).cut two_30_1 <|
  (goodA setting 0 7 45).stop two_30_2
theorem two_31 : TwoDead 19 12 [] 0 :=
  (goodA setting 0 7 19).cut two_31_1 <|
  (goodA setting 0 7 19).stop two_31_2
theorem two_32 : TwoDead 36 12 [] 0 :=
  (goodA setting 0 7 36).cut two_32_1 <|
  (goodA setting 0 7 36).stop two_32_2
theorem two_33 : TwoDead 25 12 [] 0 :=
  (goodA setting 0 7 25).cut two_33_1 <|
  (goodA setting 0 7 25).stop two_33_2
theorem two_34 : TwoDead 92 12 [] 0 :=
  (goodA setting 0 7 92).cut two_34_1 <|
  (goodA setting 0 7 92).stop two_34_2
theorem two_35 : TwoDead 204 12 [] 0 :=
  (goodA setting 0 7 204).cut two_35_1 <|
  (goodA setting 0 7 204).stop two_35_2
theorem two_36 : TwoDead 157 12 [] 0 :=
  (goodA setting 0 7 157).cut two_36_1 <|
  (goodA setting 0 7 157).stop two_36_2
theorem two_37 : TwoDead 30 12 [] 0 :=
  (goodA setting 0 7 30).cut two_37_1 <|
  (goodA setting 0 7 30).stop two_37_2
theorem two_38 : TwoDead 28 12 [] 0 :=
  (goodA setting 0 7 28).cut two_38_1 <|
  (goodA setting 0 7 28).stop two_38_2
theorem two_39 : TwoDead 63 12 [] 0 :=
  (goodA setting 0 7 63).cut two_39_1 <|
  (goodA setting 0 7 63).stop two_39_2
theorem three_0 : ThreeDead 1 13 [] 0 :=
  (goodA setting 1 10 1).cut three_0_1 <|
  (goodA setting 1 10 1).cut three_0_2 <|
  (goodA setting 1 10 1).cut three_0_3 <|
  (goodA setting 1 10 1).cut three_0_4 <|
  (goodA setting 1 10 1).cut three_0_5 <|
  (goodA setting 1 10 1).cut three_0_6 <|
  (goodA setting 1 10 1).cut three_0_7 <|
  (goodA setting 1 10 1).cut three_0_8 <|
  (goodA setting 1 10 1).cut three_0_9 <|
  (goodA setting 1 10 1).cut three_0_10 <|
  (goodA setting 1 10 1).cut three_0_11 <|
  (goodA setting 1 10 1).cut three_0_12 <|
  (goodA setting 1 10 1).cut three_0_13 <|
  (goodA setting 1 10 1).cut three_0_14 <|
  (goodA setting 1 10 1).cut three_0_15 <|
  (goodA setting 1 10 1).cut three_0_16 <|
  (goodA setting 1 10 1).cut three_0_17 <|
  (goodA setting 1 10 1).cut three_0_18 <|
  (goodA setting 1 10 1).cut three_0_19 <|
  (goodA setting 1 10 1).cut three_0_20 <|
  (goodA setting 1 10 1).cut three_0_21 <|
  (goodA setting 1 10 1).cut three_0_22 <|
  (goodA setting 1 10 1).cut three_0_23 <|
  (goodA setting 1 10 1).cut three_0_24 <|
  (goodA setting 1 10 1).cut three_0_25 <|
  (goodA setting 1 10 1).cut three_0_26 <|
  (goodA setting 1 10 1).cut three_0_27 <|
  (goodA setting 1 10 1).cut three_0_28 <|
  (goodA setting 1 10 1).cut three_0_29 <|
  (goodA setting 1 10 1).cut three_0_30 <|
  (goodA setting 1 10 1).cut three_0_31 <|
  (goodA setting 1 10 1).cut three_0_32 <|
  (goodA setting 1 10 1).cut three_0_33 <|
  (goodA setting 1 10 1).cut three_0_34 <|
  (goodA setting 1 10 1).cut three_0_35 <|
  (goodA setting 1 10 1).cut three_0_36 <|
  (goodA setting 1 10 1).cut three_0_37 <|
  (goodA setting 1 10 1).cut three_0_38 <|
  (goodA setting 1 10 1).cut three_0_39 <|
  (goodA setting 1 10 1).cut three_0_40 <|
  (goodA setting 1 10 1).cut three_0_41 <|
  (goodA setting 1 10 1).cut three_0_42 <|
  (goodA setting 1 10 1).cut three_0_43 <|
  (goodA setting 1 10 1).cut three_0_44 <|
  (goodA setting 1 10 1).cut three_0_45 <|
  (goodA setting 1 10 1).cut three_0_46 <|
  (goodA setting 1 10 1).cut three_0_47 <|
  (goodA setting 1 10 1).cut three_0_48 <|
  (goodA setting 1 10 1).cut three_0_49 <|
  (goodA setting 1 10 1).stop three_0_50
theorem three_1 : ThreeDead 87 13 [] 0 :=
  (goodA setting 1 10 87).cut three_1_1 <|
  (goodA setting 1 10 87).cut three_1_2 <|
  (goodA setting 1 10 87).cut three_1_3 <|
  (goodA setting 1 10 87).cut three_1_4 <|
  (goodA setting 1 10 87).cut three_1_5 <|
  (goodA setting 1 10 87).cut three_1_6 <|
  (goodA setting 1 10 87).cut three_1_7 <|
  (goodA setting 1 10 87).cut three_1_8 <|
  (goodA setting 1 10 87).cut three_1_9 <|
  (goodA setting 1 10 87).cut three_1_10 <|
  (goodA setting 1 10 87).cut three_1_11 <|
  (goodA setting 1 10 87).cut three_1_12 <|
  (goodA setting 1 10 87).cut three_1_13 <|
  (goodA setting 1 10 87).cut three_1_14 <|
  (goodA setting 1 10 87).cut three_1_15 <|
  (goodA setting 1 10 87).cut three_1_16 <|
  (goodA setting 1 10 87).cut three_1_17 <|
  (goodA setting 1 10 87).cut three_1_18 <|
  (goodA setting 1 10 87).cut three_1_19 <|
  (goodA setting 1 10 87).cut three_1_20 <|
  (goodA setting 1 10 87).cut three_1_21 <|
  (goodA setting 1 10 87).cut three_1_22 <|
  (goodA setting 1 10 87).cut three_1_23 <|
  (goodA setting 1 10 87).cut three_1_24 <|
  (goodA setting 1 10 87).cut three_1_25 <|
  (goodA setting 1 10 87).cut three_1_26 <|
  (goodA setting 1 10 87).cut three_1_27 <|
  (goodA setting 1 10 87).cut three_1_28 <|
  (goodA setting 1 10 87).cut three_1_29 <|
  (goodA setting 1 10 87).cut three_1_30 <|
  (goodA setting 1 10 87).cut three_1_31 <|
  (goodA setting 1 10 87).cut three_1_32 <|
  (goodA setting 1 10 87).cut three_1_33 <|
  (goodA setting 1 10 87).cut three_1_34 <|
  (goodA setting 1 10 87).cut three_1_35 <|
  (goodA setting 1 10 87).cut three_1_36 <|
  (goodA setting 1 10 87).cut three_1_37 <|
  (goodA setting 1 10 87).cut three_1_38 <|
  (goodA setting 1 10 87).cut three_1_39 <|
  (goodA setting 1 10 87).cut three_1_40 <|
  (goodA setting 1 10 87).cut three_1_41 <|
  (goodA setting 1 10 87).cut three_1_42 <|
  (goodA setting 1 10 87).cut three_1_43 <|
  (goodA setting 1 10 87).cut three_1_44 <|
  (goodA setting 1 10 87).stop three_1_45
theorem three_2 : ThreeDead 160 13 [] 0 :=
  (goodA setting 1 10 160).cut three_2_1 <|
  (goodA setting 1 10 160).cut three_2_2 <|
  (goodA setting 1 10 160).cut three_2_3 <|
  (goodA setting 1 10 160).cut three_2_4 <|
  (goodA setting 1 10 160).cut three_2_5 <|
  (goodA setting 1 10 160).cut three_2_6 <|
  (goodA setting 1 10 160).cut three_2_7 <|
  (goodA setting 1 10 160).cut three_2_8 <|
  (goodA setting 1 10 160).cut three_2_9 <|
  (goodA setting 1 10 160).cut three_2_10 <|
  (goodA setting 1 10 160).cut three_2_11 <|
  (goodA setting 1 10 160).cut three_2_12 <|
  (goodA setting 1 10 160).cut three_2_13 <|
  (goodA setting 1 10 160).cut three_2_14 <|
  (goodA setting 1 10 160).cut three_2_15 <|
  (goodA setting 1 10 160).cut three_2_16 <|
  (goodA setting 1 10 160).cut three_2_17 <|
  (goodA setting 1 10 160).cut three_2_18 <|
  (goodA setting 1 10 160).cut three_2_19 <|
  (goodA setting 1 10 160).cut three_2_20 <|
  (goodA setting 1 10 160).cut three_2_21 <|
  (goodA setting 1 10 160).cut three_2_22 <|
  (goodA setting 1 10 160).cut three_2_23 <|
  (goodA setting 1 10 160).cut three_2_24 <|
  (goodA setting 1 10 160).cut three_2_25 <|
  (goodA setting 1 10 160).cut three_2_26 <|
  (goodA setting 1 10 160).cut three_2_27 <|
  (goodA setting 1 10 160).cut three_2_28 <|
  (goodA setting 1 10 160).cut three_2_29 <|
  (goodA setting 1 10 160).stop three_2_30
theorem three_3 : ThreeDead 24 13 [] 0 :=
  (goodA setting 1 10 24).cut three_3_1 <|
  (goodA setting 1 10 24).cut three_3_2 <|
  (goodA setting 1 10 24).cut three_3_3 <|
  (goodA setting 1 10 24).cut three_3_4 <|
  (goodA setting 1 10 24).cut three_3_5 <|
  (goodA setting 1 10 24).cut three_3_6 <|
  (goodA setting 1 10 24).cut three_3_7 <|
  (goodA setting 1 10 24).cut three_3_8 <|
  (goodA setting 1 10 24).cut three_3_9 <|
  (goodA setting 1 10 24).cut three_3_10 <|
  (goodA setting 1 10 24).cut three_3_11 <|
  (goodA setting 1 10 24).cut three_3_12 <|
  (goodA setting 1 10 24).cut three_3_13 <|
  (goodA setting 1 10 24).cut three_3_14 <|
  (goodA setting 1 10 24).cut three_3_15 <|
  (goodA setting 1 10 24).cut three_3_16 <|
  (goodA setting 1 10 24).cut three_3_17 <|
  (goodA setting 1 10 24).cut three_3_18 <|
  (goodA setting 1 10 24).cut three_3_19 <|
  (goodA setting 1 10 24).cut three_3_20 <|
  (goodA setting 1 10 24).cut three_3_21 <|
  (goodA setting 1 10 24).cut three_3_22 <|
  (goodA setting 1 10 24).cut three_3_23 <|
  (goodA setting 1 10 24).cut three_3_24 <|
  (goodA setting 1 10 24).cut three_3_25 <|
  (goodA setting 1 10 24).cut three_3_26 <|
  (goodA setting 1 10 24).cut three_3_27 <|
  (goodA setting 1 10 24).stop three_3_28
theorem three_4 : ThreeDead 14 13 [] 0 :=
  (goodA setting 1 10 14).cut three_4_1 <|
  (goodA setting 1 10 14).cut three_4_2 <|
  (goodA setting 1 10 14).cut three_4_3 <|
  (goodA setting 1 10 14).cut three_4_4 <|
  (goodA setting 1 10 14).cut three_4_5 <|
  (goodA setting 1 10 14).cut three_4_6 <|
  (goodA setting 1 10 14).cut three_4_7 <|
  (goodA setting 1 10 14).cut three_4_8 <|
  (goodA setting 1 10 14).cut three_4_9 <|
  (goodA setting 1 10 14).cut three_4_10 <|
  (goodA setting 1 10 14).cut three_4_11 <|
  (goodA setting 1 10 14).cut three_4_12 <|
  (goodA setting 1 10 14).cut three_4_13 <|
  (goodA setting 1 10 14).cut three_4_14 <|
  (goodA setting 1 10 14).cut three_4_15 <|
  (goodA setting 1 10 14).cut three_4_16 <|
  (goodA setting 1 10 14).cut three_4_17 <|
  (goodA setting 1 10 14).cut three_4_18 <|
  (goodA setting 1 10 14).cut three_4_19 <|
  (goodA setting 1 10 14).cut three_4_20 <|
  (goodA setting 1 10 14).cut three_4_21 <|
  (goodA setting 1 10 14).cut three_4_22 <|
  (goodA setting 1 10 14).cut three_4_23 <|
  (goodA setting 1 10 14).cut three_4_24 <|
  (goodA setting 1 10 14).cut three_4_25 <|
  (goodA setting 1 10 14).cut three_4_26 <|
  (goodA setting 1 10 14).stop three_4_27
theorem three_5 : ThreeDead 22 13 [] 0 :=
  (goodA setting 1 10 22).cut three_5_1 <|
  (goodA setting 1 10 22).cut three_5_2 <|
  (goodA setting 1 10 22).cut three_5_3 <|
  (goodA setting 1 10 22).cut three_5_4 <|
  (goodA setting 1 10 22).cut three_5_5 <|
  (goodA setting 1 10 22).cut three_5_6 <|
  (goodA setting 1 10 22).cut three_5_7 <|
  (goodA setting 1 10 22).cut three_5_8 <|
  (goodA setting 1 10 22).cut three_5_9 <|
  (goodA setting 1 10 22).cut three_5_10 <|
  (goodA setting 1 10 22).cut three_5_11 <|
  (goodA setting 1 10 22).cut three_5_12 <|
  (goodA setting 1 10 22).cut three_5_13 <|
  (goodA setting 1 10 22).stop three_5_14
theorem three_6 : ThreeDead 214 13 [] 0 :=
  (goodA setting 1 10 214).cut three_6_1 <|
  (goodA setting 1 10 214).cut three_6_2 <|
  (goodA setting 1 10 214).cut three_6_3 <|
  (goodA setting 1 10 214).cut three_6_4 <|
  (goodA setting 1 10 214).cut three_6_5 <|
  (goodA setting 1 10 214).cut three_6_6 <|
  (goodA setting 1 10 214).cut three_6_7 <|
  (goodA setting 1 10 214).cut three_6_8 <|
  (goodA setting 1 10 214).stop three_6_9
theorem three_7 : ThreeDead 76 13 [] 0 :=
  (goodA setting 1 10 76).cut three_7_1 <|
  (goodA setting 1 10 76).cut three_7_2 <|
  (goodA setting 1 10 76).cut three_7_3 <|
  (goodA setting 1 10 76).cut three_7_4 <|
  (goodA setting 1 10 76).cut three_7_5 <|
  (goodA setting 1 10 76).cut three_7_6 <|
  (goodA setting 1 10 76).cut three_7_7 <|
  (goodA setting 1 10 76).stop three_7_8
theorem three_8 : ThreeDead 11 13 [] 0 :=
  (goodA setting 1 10 11).cut three_8_1 <|
  (goodA setting 1 10 11).cut three_8_2 <|
  (goodA setting 1 10 11).cut three_8_3 <|
  (goodA setting 1 10 11).cut three_8_4 <|
  (goodA setting 1 10 11).cut three_8_5 <|
  (goodA setting 1 10 11).stop three_8_6
theorem three_9 : ThreeDead 164 13 [] 0 :=
  (goodA setting 1 10 164).cut three_9_1 <|
  (goodA setting 1 10 164).cut three_9_2 <|
  (goodA setting 1 10 164).cut three_9_3 <|
  (goodA setting 1 10 164).cut three_9_4 <|
  (goodA setting 1 10 164).cut three_9_5 <|
  (goodA setting 1 10 164).stop three_9_6
theorem three_10 : ThreeDead 33 13 [] 0 :=
  (goodA setting 1 10 33).cut three_10_1 <|
  (goodA setting 1 10 33).cut three_10_2 <|
  (goodA setting 1 10 33).cut three_10_3 <|
  (goodA setting 1 10 33).cut three_10_4 <|
  (goodA setting 1 10 33).stop three_10_5
theorem three_11 : ThreeDead 13 13 [] 0 :=
  (goodA setting 1 10 13).cut three_11_1 <|
  (goodA setting 1 10 13).cut three_11_2 <|
  (goodA setting 1 10 13).stop three_11_3
theorem three_12 : ThreeDead 61 13 [] 0 :=
  (goodA setting 1 10 61).cut three_12_1 <|
  (goodA setting 1 10 61).cut three_12_2 <|
  (goodA setting 1 10 61).stop three_12_3
theorem three_13 : ThreeDead 90 13 [] 0 :=
  (goodA setting 1 10 90).cut three_13_1 <|
  (goodA setting 1 10 90).stop three_13_2
theorem three_14 : ThreeDead 59 13 [] 0 :=
  (goodA setting 1 10 59).cut three_14_1 <|
  (goodA setting 1 10 59).stop three_14_2
theorem three_15 : ThreeDead 77 13 [] 0 :=
  (goodA setting 1 10 77).cut three_15_1 <|
  (goodA setting 1 10 77).stop three_15_2
theorem three_16 : ThreeDead 139 13 [] 0 :=
  (goodA setting 1 10 139).cut three_16_1 <|
  (goodA setting 1 10 139).stop three_16_2
theorem three_17 : ThreeDead 39 13 [] 0 :=
  (goodA setting 1 10 39).cut three_17_1 <|
  (goodA setting 1 10 39).stop three_17_2
theorem three_18 : ThreeDead 17 13 [] 0 :=
  (goodA setting 1 10 17).cut three_18_1 <|
  (goodA setting 1 10 17).stop three_18_2
theorem three_19 : ThreeDead 50 13 [] 0 :=
  (goodA setting 1 10 50).cut three_19_1 <|
  (goodA setting 1 10 50).stop three_19_2
theorem three_20 : ThreeDead 70 13 [] 0 :=
  (goodA setting 1 10 70).cut three_20_1 <|
  (goodA setting 1 10 70).stop three_20_2
theorem three_21 : ThreeDead 3 13 [] 0 :=
  (goodA setting 1 10 3).cut three_21_1 <|
  (goodA setting 1 10 3).stop three_21_2
theorem three_22 : ThreeDead 177 13 [] 0 :=
  (goodA setting 1 10 177).cut three_22_1 <|
  (goodA setting 1 10 177).stop three_22_2
theorem three_23 : ThreeDead 32 13 [] 0 :=
  (goodA setting 1 10 32).cut three_23_1 <|
  (goodA setting 1 10 32).stop three_23_2
theorem three_24 : ThreeDead 111 13 [] 0 :=
  (goodA setting 1 10 111).cut three_24_1 <|
  (goodA setting 1 10 111).stop three_24_2
theorem three_25 : ThreeDead 187 13 [] 0 :=
  (goodA setting 1 10 187).cut three_25_1 <|
  (goodA setting 1 10 187).stop three_25_2
theorem three_26 : ThreeDead 60 13 [] 0 :=
  (goodA setting 1 10 60).cut three_26_1 <|
  (goodA setting 1 10 60).stop three_26_2
theorem three_27 : ThreeDead 26 13 [] 0 :=
  (goodA setting 1 10 26).cut three_27_1 <|
  (goodA setting 1 10 26).stop three_27_2
theorem three_28 : ThreeDead 150 13 [] 0 :=
  (goodA setting 1 10 150).cut three_28_1 <|
  (goodA setting 1 10 150).stop three_28_2
theorem three_29 : ThreeDead 62 13 [] 0 :=
  (goodA setting 1 10 62).cut three_29_1 <|
  (goodA setting 1 10 62).stop three_29_2
theorem three_30 : ThreeDead 45 13 [] 0 :=
  (goodA setting 1 10 45).cut three_30_1 <|
  (goodA setting 1 10 45).stop three_30_2
theorem three_31 : ThreeDead 19 13 [] 0 :=
  (goodA setting 1 10 19).cut three_31_1 <|
  (goodA setting 1 10 19).stop three_31_2
theorem three_32 : ThreeDead 36 13 [] 0 :=
  (goodA setting 1 10 36).cut three_32_1 <|
  (goodA setting 1 10 36).stop three_32_2
theorem three_33 : ThreeDead 25 13 [] 0 :=
  (goodA setting 1 10 25).cut three_33_1 <|
  (goodA setting 1 10 25).stop three_33_2
theorem three_34 : ThreeDead 92 13 [] 0 :=
  (goodA setting 1 10 92).cut three_34_1 <|
  (goodA setting 1 10 92).stop three_34_2
theorem three_35 : ThreeDead 204 13 [] 0 :=
  (goodA setting 1 10 204).cut three_35_1 <|
  (goodA setting 1 10 204).stop three_35_2
theorem three_36 : ThreeDead 157 13 [] 0 :=
  (goodA setting 1 10 157).cut three_36_1 <|
  (goodA setting 1 10 157).stop three_36_2
theorem three_37 : ThreeDead 30 13 [] 0 :=
  (goodA setting 1 10 30).cut three_37_1 <|
  (goodA setting 1 10 30).stop three_37_2
theorem three_38 : ThreeDead 28 13 [] 0 :=
  (goodA setting 1 10 28).cut three_38_1 <|
  (goodA setting 1 10 28).stop three_38_2
theorem three_39 : ThreeDead 63 13 [] 0 :=
  (goodA setting 1 10 63).cut three_39_1 <|
  (goodA setting 1 10 63).stop three_39_2
theorem four_0_at_14 : FourDead 1 13 [14] 0 :=
  (goodA setting 2 12 1).cut four_0_2 <|
  (goodA setting 2 12 1).cut four_0_3 <|
  (goodA setting 2 12 1).stop four_0_4
theorem four_0_at_25 : FourDead 1 13 [25] 0 :=
  (goodA setting 2 12 1).cut four_0_6 <|
  (goodA setting 2 12 1).cut four_0_7 <|
  (goodA setting 2 12 1).cut four_0_8 <|
  (goodA setting 2 12 1).stop four_0_9
theorem four_0_at_36 : FourDead 1 13 [36] 0 :=
  (goodA setting 2 12 1).cut four_0_12 <|
  (goodA setting 2 12 1).cut four_0_13 <|
  (goodA setting 2 12 1).cut four_0_14 <|
  (goodA setting 2 12 1).stop four_0_15
theorem four_0_at_50 : FourDead 1 13 [50] 0 :=
  (goodA setting 2 12 1).cut four_0_18 <|
  (goodA setting 2 12 1).cut four_0_19 <|
  (goodA setting 2 12 1).stop four_0_20
theorem four_0_at_62 : FourDead 1 13 [62] 0 :=
  (goodA setting 2 12 1).cut four_0_24 <|
  (goodA setting 2 12 1).cut four_0_25 <|
  (goodA setting 2 12 1).stop four_0_26
theorem four_0_at_170 : FourDead 1 13 [170] 0 :=
  (goodA setting 2 12 1).cut four_0_52 <|
  (goodA setting 2 12 1).cut four_0_53 <|
  (goodA setting 2 12 1).cut four_0_54 <|
  (goodA setting 2 12 1).stop four_0_55
theorem four_0 : FourDead 1 14 [] 0 :=
  (goodA setting 2 12 1).cut four_0_1 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_14 <|
  (goodA setting 2 12 1).cut four_0_5 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_25 <|
  (goodA setting 2 12 1).cut four_0_10 <|
  (goodA setting 2 12 1).cut four_0_11 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_36 <|
  (goodA setting 2 12 1).cut four_0_16 <|
  (goodA setting 2 12 1).cut four_0_17 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_50 <|
  (goodA setting 2 12 1).cut four_0_21 <|
  (goodA setting 2 12 1).cut four_0_22 <|
  (goodA setting 2 12 1).cut four_0_23 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_62 <|
  (goodA setting 2 12 1).cut four_0_27 <|
  (goodA setting 2 12 1).cut four_0_28 <|
  (goodA setting 2 12 1).cut four_0_29 <|
  (goodA setting 2 12 1).cut four_0_30 <|
  (goodA setting 2 12 1).cut four_0_31 <|
  (goodA setting 2 12 1).cut four_0_32 <|
  (goodA setting 2 12 1).cut four_0_33 <|
  (goodA setting 2 12 1).cut four_0_34 <|
  (goodA setting 2 12 1).cut four_0_35 <|
  (goodA setting 2 12 1).cut four_0_36 <|
  (goodA setting 2 12 1).cut four_0_37 <|
  (goodA setting 2 12 1).cut four_0_38 <|
  (goodA setting 2 12 1).cut four_0_39 <|
  (goodA setting 2 12 1).cut four_0_40 <|
  (goodA setting 2 12 1).cut four_0_41 <|
  (goodA setting 2 12 1).cut four_0_42 <|
  (goodA setting 2 12 1).cut four_0_43 <|
  (goodA setting 2 12 1).cut four_0_44 <|
  (goodA setting 2 12 1).cut four_0_45 <|
  (goodA setting 2 12 1).cut four_0_46 <|
  (goodA setting 2 12 1).cut four_0_47 <|
  (goodA setting 2 12 1).cut four_0_48 <|
  (goodA setting 2 12 1).cut four_0_49 <|
  (goodA setting 2 12 1).cut four_0_50 <|
  (goodA setting 2 12 1).cut four_0_51 <|
  (goodA setting 2 12 1).point (path := []) four_0_at_170 <|
  (goodA setting 2 12 1).cut four_0_56 <|
  (goodA setting 2 12 1).cut four_0_57 <|
  (goodA setting 2 12 1).cut four_0_58 <|
  (goodA setting 2 12 1).cut four_0_59 <|
  (goodA setting 2 12 1).cut four_0_60 <|
  (goodA setting 2 12 1).cut four_0_61 <|
  (goodA setting 2 12 1).cut four_0_62 <|
  (goodA setting 2 12 1).cut four_0_63 <|
  (goodA setting 2 12 1).cut four_0_64 <|
  (goodA setting 2 12 1).cut four_0_65 <|
  (goodA setting 2 12 1).cut four_0_66 <|
  (goodA setting 2 12 1).cut four_0_67 <|
  (goodA setting 2 12 1).cut four_0_68 <|
  (goodA setting 2 12 1).cut four_0_69 <|
  (goodA setting 2 12 1).cut four_0_70 <|
  (goodA setting 2 12 1).cut four_0_71 <|
  (goodA setting 2 12 1).cut four_0_72 <|
  (goodA setting 2 12 1).cut four_0_73 <|
  (goodA setting 2 12 1).cut four_0_74 <|
  (goodA setting 2 12 1).cut four_0_75 <|
  (goodA setting 2 12 1).cut four_0_76 <|
  (goodA setting 2 12 1).cut four_0_77 <|
  (goodA setting 2 12 1).cut four_0_78 <|
  (goodA setting 2 12 1).cut four_0_79 <|
  (goodA setting 2 12 1).cut four_0_80 <|
  (goodA setting 2 12 1).cut four_0_81 <|
  (goodA setting 2 12 1).cut four_0_82 <|
  (goodA setting 2 12 1).cut four_0_83 <|
  (goodA setting 2 12 1).cut four_0_84 <|
  (goodA setting 2 12 1).cut four_0_85 <|
  (goodA setting 2 12 1).cut four_0_86 <|
  (goodA setting 2 12 1).cut four_0_87 <|
  (goodA setting 2 12 1).cut four_0_88 <|
  (goodA setting 2 12 1).cut four_0_89 <|
  (goodA setting 2 12 1).cut four_0_90 <|
  (goodA setting 2 12 1).cut four_0_91 <|
  (goodA setting 2 12 1).cut four_0_92 <|
  (goodA setting 2 12 1).cut four_0_93 <|
  (goodA setting 2 12 1).cut four_0_94 <|
  (goodA setting 2 12 1).cut four_0_95 <|
  (goodA setting 2 12 1).cut four_0_96 <|
  (goodA setting 2 12 1).cut four_0_97 <|
  (goodA setting 2 12 1).stop four_0_98
theorem four_1_at_24 : FourDead 87 13 [24] 0 :=
  (goodA setting 2 12 87).cut four_1_4 <|
  (goodA setting 2 12 87).cut four_1_5 <|
  (goodA setting 2 12 87).stop four_1_6
theorem four_1_at_28 : FourDead 87 13 [28] 0 :=
  (goodA setting 2 12 87).cut four_1_8 <|
  (goodA setting 2 12 87).cut four_1_9 <|
  (goodA setting 2 12 87).stop four_1_10
theorem four_1_at_32 : FourDead 87 13 [32] 0 :=
  (goodA setting 2 12 87).cut four_1_12 <|
  (goodA setting 2 12 87).cut four_1_13 <|
  (goodA setting 2 12 87).stop four_1_14
theorem four_1_at_55 : FourDead 87 13 [55] 0 :=
  (goodA setting 2 12 87).cut four_1_19 <|
  (goodA setting 2 12 87).cut four_1_20 <|
  (goodA setting 2 12 87).stop four_1_21
theorem four_1_at_63 : FourDead 87 13 [63] 0 :=
  (goodA setting 2 12 87).cut four_1_24 <|
  (goodA setting 2 12 87).cut four_1_25 <|
  (goodA setting 2 12 87).cut four_1_26 <|
  (goodA setting 2 12 87).stop four_1_27
theorem four_1_at_76 : FourDead 87 13 [76] 0 :=
  (goodA setting 2 12 87).cut four_1_29 <|
  (goodA setting 2 12 87).cut four_1_30 <|
  (goodA setting 2 12 87).stop four_1_31
theorem four_1_at_98 : FourDead 87 13 [98] 0 :=
  (goodA setting 2 12 87).cut four_1_34 <|
  (goodA setting 2 12 87).cut four_1_35 <|
  (goodA setting 2 12 87).stop four_1_36
theorem four_1_at_111 : FourDead 87 13 [111] 0 :=
  (goodA setting 2 12 87).cut four_1_40 <|
  (goodA setting 2 12 87).cut four_1_41 <|
  (goodA setting 2 12 87).stop four_1_42
theorem four_1 : FourDead 87 14 [] 0 :=
  (goodA setting 2 12 87).cut four_1_1 <|
  (goodA setting 2 12 87).cut four_1_2 <|
  (goodA setting 2 12 87).cut four_1_3 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_24 <|
  (goodA setting 2 12 87).cut four_1_7 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_28 <|
  (goodA setting 2 12 87).cut four_1_11 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_32 <|
  (goodA setting 2 12 87).cut four_1_15 <|
  (goodA setting 2 12 87).cut four_1_16 <|
  (goodA setting 2 12 87).cut four_1_17 <|
  (goodA setting 2 12 87).cut four_1_18 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_55 <|
  (goodA setting 2 12 87).cut four_1_22 <|
  (goodA setting 2 12 87).cut four_1_23 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_63 <|
  (goodA setting 2 12 87).cut four_1_28 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_76 <|
  (goodA setting 2 12 87).cut four_1_32 <|
  (goodA setting 2 12 87).cut four_1_33 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_98 <|
  (goodA setting 2 12 87).cut four_1_37 <|
  (goodA setting 2 12 87).cut four_1_38 <|
  (goodA setting 2 12 87).cut four_1_39 <|
  (goodA setting 2 12 87).point (path := []) four_1_at_111 <|
  (goodA setting 2 12 87).cut four_1_43 <|
  (goodA setting 2 12 87).cut four_1_44 <|
  (goodA setting 2 12 87).cut four_1_45 <|
  (goodA setting 2 12 87).cut four_1_46 <|
  (goodA setting 2 12 87).cut four_1_47 <|
  (goodA setting 2 12 87).cut four_1_48 <|
  (goodA setting 2 12 87).cut four_1_49 <|
  (goodA setting 2 12 87).cut four_1_50 <|
  (goodA setting 2 12 87).cut four_1_51 <|
  (goodA setting 2 12 87).cut four_1_52 <|
  (goodA setting 2 12 87).cut four_1_53 <|
  (goodA setting 2 12 87).cut four_1_54 <|
  (goodA setting 2 12 87).cut four_1_55 <|
  (goodA setting 2 12 87).cut four_1_56 <|
  (goodA setting 2 12 87).cut four_1_57 <|
  (goodA setting 2 12 87).cut four_1_58 <|
  (goodA setting 2 12 87).cut four_1_59 <|
  (goodA setting 2 12 87).cut four_1_60 <|
  (goodA setting 2 12 87).cut four_1_61 <|
  (goodA setting 2 12 87).cut four_1_62 <|
  (goodA setting 2 12 87).cut four_1_63 <|
  (goodA setting 2 12 87).cut four_1_64 <|
  (goodA setting 2 12 87).cut four_1_65 <|
  (goodA setting 2 12 87).cut four_1_66 <|
  (goodA setting 2 12 87).cut four_1_67 <|
  (goodA setting 2 12 87).cut four_1_68 <|
  (goodA setting 2 12 87).cut four_1_69 <|
  (goodA setting 2 12 87).cut four_1_70 <|
  (goodA setting 2 12 87).cut four_1_71 <|
  (goodA setting 2 12 87).cut four_1_72 <|
  (goodA setting 2 12 87).cut four_1_73 <|
  (goodA setting 2 12 87).cut four_1_74 <|
  (goodA setting 2 12 87).cut four_1_75 <|
  (goodA setting 2 12 87).cut four_1_76 <|
  (goodA setting 2 12 87).cut four_1_77 <|
  (goodA setting 2 12 87).cut four_1_78 <|
  (goodA setting 2 12 87).cut four_1_79 <|
  (goodA setting 2 12 87).cut four_1_80 <|
  (goodA setting 2 12 87).cut four_1_81 <|
  (goodA setting 2 12 87).cut four_1_82 <|
  (goodA setting 2 12 87).cut four_1_83 <|
  (goodA setting 2 12 87).cut four_1_84 <|
  (goodA setting 2 12 87).cut four_1_85 <|
  (goodA setting 2 12 87).cut four_1_86 <|
  (goodA setting 2 12 87).cut four_1_87 <|
  (goodA setting 2 12 87).cut four_1_88 <|
  (goodA setting 2 12 87).cut four_1_89 <|
  (goodA setting 2 12 87).cut four_1_90 <|
  (goodA setting 2 12 87).cut four_1_91 <|
  (goodA setting 2 12 87).stop four_1_92
theorem four_2_at_111 : FourDead 160 13 [111] 0 :=
  (goodA setting 2 12 160).cut four_2_20 <|
  (goodA setting 2 12 160).cut four_2_21 <|
  (goodA setting 2 12 160).stop four_2_22
theorem four_2_at_159 : FourDead 160 13 [159] 0 :=
  (goodA setting 2 12 160).cut four_2_27 <|
  (goodA setting 2 12 160).cut four_2_28 <|
  (goodA setting 2 12 160).stop four_2_29
theorem four_2 : FourDead 160 14 [] 0 :=
  (goodA setting 2 12 160).cut four_2_1 <|
  (goodA setting 2 12 160).cut four_2_2 <|
  (goodA setting 2 12 160).cut four_2_3 <|
  (goodA setting 2 12 160).cut four_2_4 <|
  (goodA setting 2 12 160).cut four_2_5 <|
  (goodA setting 2 12 160).cut four_2_6 <|
  (goodA setting 2 12 160).cut four_2_7 <|
  (goodA setting 2 12 160).cut four_2_8 <|
  (goodA setting 2 12 160).cut four_2_9 <|
  (goodA setting 2 12 160).cut four_2_10 <|
  (goodA setting 2 12 160).cut four_2_11 <|
  (goodA setting 2 12 160).cut four_2_12 <|
  (goodA setting 2 12 160).cut four_2_13 <|
  (goodA setting 2 12 160).cut four_2_14 <|
  (goodA setting 2 12 160).cut four_2_15 <|
  (goodA setting 2 12 160).cut four_2_16 <|
  (goodA setting 2 12 160).cut four_2_17 <|
  (goodA setting 2 12 160).cut four_2_18 <|
  (goodA setting 2 12 160).cut four_2_19 <|
  (goodA setting 2 12 160).point (path := []) four_2_at_111 <|
  (goodA setting 2 12 160).cut four_2_23 <|
  (goodA setting 2 12 160).cut four_2_24 <|
  (goodA setting 2 12 160).cut four_2_25 <|
  (goodA setting 2 12 160).cut four_2_26 <|
  (goodA setting 2 12 160).point (path := []) four_2_at_159 <|
  (goodA setting 2 12 160).cut four_2_30 <|
  (goodA setting 2 12 160).cut four_2_31 <|
  (goodA setting 2 12 160).cut four_2_32 <|
  (goodA setting 2 12 160).cut four_2_33 <|
  (goodA setting 2 12 160).cut four_2_34 <|
  (goodA setting 2 12 160).cut four_2_35 <|
  (goodA setting 2 12 160).cut four_2_36 <|
  (goodA setting 2 12 160).cut four_2_37 <|
  (goodA setting 2 12 160).cut four_2_38 <|
  (goodA setting 2 12 160).cut four_2_39 <|
  (goodA setting 2 12 160).cut four_2_40 <|
  (goodA setting 2 12 160).cut four_2_41 <|
  (goodA setting 2 12 160).cut four_2_42 <|
  (goodA setting 2 12 160).cut four_2_43 <|
  (goodA setting 2 12 160).cut four_2_44 <|
  (goodA setting 2 12 160).cut four_2_45 <|
  (goodA setting 2 12 160).cut four_2_46 <|
  (goodA setting 2 12 160).cut four_2_47 <|
  (goodA setting 2 12 160).cut four_2_48 <|
  (goodA setting 2 12 160).cut four_2_49 <|
  (goodA setting 2 12 160).cut four_2_50 <|
  (goodA setting 2 12 160).cut four_2_51 <|
  (goodA setting 2 12 160).cut four_2_52 <|
  (goodA setting 2 12 160).cut four_2_53 <|
  (goodA setting 2 12 160).cut four_2_54 <|
  (goodA setting 2 12 160).cut four_2_55 <|
  (goodA setting 2 12 160).cut four_2_56 <|
  (goodA setting 2 12 160).cut four_2_57 <|
  (goodA setting 2 12 160).cut four_2_58 <|
  (goodA setting 2 12 160).cut four_2_59 <|
  (goodA setting 2 12 160).cut four_2_60 <|
  (goodA setting 2 12 160).cut four_2_61 <|
  (goodA setting 2 12 160).cut four_2_62 <|
  (goodA setting 2 12 160).stop four_2_63
theorem four_3_at_13 : FourDead 24 13 [13] 0 :=
  (goodA setting 2 12 24).cut four_3_2 <|
  (goodA setting 2 12 24).cut four_3_3 <|
  (goodA setting 2 12 24).stop four_3_4
theorem four_3_at_84 : FourDead 24 13 [84] 0 :=
  (goodA setting 2 12 24).cut four_3_17 <|
  (goodA setting 2 12 24).cut four_3_18 <|
  (goodA setting 2 12 24).stop four_3_19
theorem four_3 : FourDead 24 14 [] 0 :=
  (goodA setting 2 12 24).cut four_3_1 <|
  (goodA setting 2 12 24).point (path := []) four_3_at_13 <|
  (goodA setting 2 12 24).cut four_3_5 <|
  (goodA setting 2 12 24).cut four_3_6 <|
  (goodA setting 2 12 24).cut four_3_7 <|
  (goodA setting 2 12 24).cut four_3_8 <|
  (goodA setting 2 12 24).cut four_3_9 <|
  (goodA setting 2 12 24).cut four_3_10 <|
  (goodA setting 2 12 24).cut four_3_11 <|
  (goodA setting 2 12 24).cut four_3_12 <|
  (goodA setting 2 12 24).cut four_3_13 <|
  (goodA setting 2 12 24).cut four_3_14 <|
  (goodA setting 2 12 24).cut four_3_15 <|
  (goodA setting 2 12 24).cut four_3_16 <|
  (goodA setting 2 12 24).point (path := []) four_3_at_84 <|
  (goodA setting 2 12 24).cut four_3_20 <|
  (goodA setting 2 12 24).cut four_3_21 <|
  (goodA setting 2 12 24).cut four_3_22 <|
  (goodA setting 2 12 24).cut four_3_23 <|
  (goodA setting 2 12 24).cut four_3_24 <|
  (goodA setting 2 12 24).cut four_3_25 <|
  (goodA setting 2 12 24).cut four_3_26 <|
  (goodA setting 2 12 24).cut four_3_27 <|
  (goodA setting 2 12 24).cut four_3_28 <|
  (goodA setting 2 12 24).cut four_3_29 <|
  (goodA setting 2 12 24).cut four_3_30 <|
  (goodA setting 2 12 24).cut four_3_31 <|
  (goodA setting 2 12 24).cut four_3_32 <|
  (goodA setting 2 12 24).cut four_3_33 <|
  (goodA setting 2 12 24).cut four_3_34 <|
  (goodA setting 2 12 24).cut four_3_35 <|
  (goodA setting 2 12 24).cut four_3_36 <|
  (goodA setting 2 12 24).cut four_3_37 <|
  (goodA setting 2 12 24).cut four_3_38 <|
  (goodA setting 2 12 24).cut four_3_39 <|
  (goodA setting 2 12 24).cut four_3_40 <|
  (goodA setting 2 12 24).cut four_3_41 <|
  (goodA setting 2 12 24).cut four_3_42 <|
  (goodA setting 2 12 24).cut four_3_43 <|
  (goodA setting 2 12 24).cut four_3_44 <|
  (goodA setting 2 12 24).cut four_3_45 <|
  (goodA setting 2 12 24).cut four_3_46 <|
  (goodA setting 2 12 24).cut four_3_47 <|
  (goodA setting 2 12 24).cut four_3_48 <|
  (goodA setting 2 12 24).cut four_3_49 <|
  (goodA setting 2 12 24).cut four_3_50 <|
  (goodA setting 2 12 24).cut four_3_51 <|
  (goodA setting 2 12 24).cut four_3_52 <|
  (goodA setting 2 12 24).cut four_3_53 <|
  (goodA setting 2 12 24).cut four_3_54 <|
  (goodA setting 2 12 24).cut four_3_55 <|
  (goodA setting 2 12 24).cut four_3_56 <|
  (goodA setting 2 12 24).cut four_3_57 <|
  (goodA setting 2 12 24).cut four_3_58 <|
  (goodA setting 2 12 24).cut four_3_59 <|
  (goodA setting 2 12 24).cut four_3_60 <|
  (goodA setting 2 12 24).cut four_3_61 <|
  (goodA setting 2 12 24).cut four_3_62 <|
  (goodA setting 2 12 24).stop four_3_63
theorem four_4_at_3 : FourDead 14 13 [3] 0 :=
  (goodA setting 2 12 14).cut four_4_2 <|
  (goodA setting 2 12 14).cut four_4_3 <|
  (goodA setting 2 12 14).cut four_4_4 <|
  (goodA setting 2 12 14).stop four_4_5
theorem four_4_at_11 : FourDead 14 13 [11] 0 :=
  (goodA setting 2 12 14).cut four_4_7 <|
  (goodA setting 2 12 14).cut four_4_8 <|
  (goodA setting 2 12 14).stop four_4_9
theorem four_4_at_25 : FourDead 14 13 [25] 0 :=
  (goodA setting 2 12 14).cut four_4_11 <|
  (goodA setting 2 12 14).cut four_4_12 <|
  (goodA setting 2 12 14).stop four_4_13
theorem four_4_at_62 : FourDead 14 13 [62] 0 :=
  (goodA setting 2 12 14).cut four_4_21 <|
  (goodA setting 2 12 14).cut four_4_22 <|
  (goodA setting 2 12 14).stop four_4_23
theorem four_4_at_101 : FourDead 14 13 [101] 0 :=
  (goodA setting 2 12 14).cut four_4_35 <|
  (goodA setting 2 12 14).cut four_4_36 <|
  (goodA setting 2 12 14).stop four_4_37
theorem four_4 : FourDead 14 14 [] 0 :=
  (goodA setting 2 12 14).cut four_4_1 <|
  (goodA setting 2 12 14).point (path := []) four_4_at_3 <|
  (goodA setting 2 12 14).cut four_4_6 <|
  (goodA setting 2 12 14).point (path := []) four_4_at_11 <|
  (goodA setting 2 12 14).cut four_4_10 <|
  (goodA setting 2 12 14).point (path := []) four_4_at_25 <|
  (goodA setting 2 12 14).cut four_4_14 <|
  (goodA setting 2 12 14).cut four_4_15 <|
  (goodA setting 2 12 14).cut four_4_16 <|
  (goodA setting 2 12 14).cut four_4_17 <|
  (goodA setting 2 12 14).cut four_4_18 <|
  (goodA setting 2 12 14).cut four_4_19 <|
  (goodA setting 2 12 14).cut four_4_20 <|
  (goodA setting 2 12 14).point (path := []) four_4_at_62 <|
  (goodA setting 2 12 14).cut four_4_24 <|
  (goodA setting 2 12 14).cut four_4_25 <|
  (goodA setting 2 12 14).cut four_4_26 <|
  (goodA setting 2 12 14).cut four_4_27 <|
  (goodA setting 2 12 14).cut four_4_28 <|
  (goodA setting 2 12 14).cut four_4_29 <|
  (goodA setting 2 12 14).cut four_4_30 <|
  (goodA setting 2 12 14).cut four_4_31 <|
  (goodA setting 2 12 14).cut four_4_32 <|
  (goodA setting 2 12 14).cut four_4_33 <|
  (goodA setting 2 12 14).cut four_4_34 <|
  (goodA setting 2 12 14).point (path := []) four_4_at_101 <|
  (goodA setting 2 12 14).cut four_4_38 <|
  (goodA setting 2 12 14).cut four_4_39 <|
  (goodA setting 2 12 14).cut four_4_40 <|
  (goodA setting 2 12 14).cut four_4_41 <|
  (goodA setting 2 12 14).cut four_4_42 <|
  (goodA setting 2 12 14).cut four_4_43 <|
  (goodA setting 2 12 14).cut four_4_44 <|
  (goodA setting 2 12 14).cut four_4_45 <|
  (goodA setting 2 12 14).cut four_4_46 <|
  (goodA setting 2 12 14).cut four_4_47 <|
  (goodA setting 2 12 14).cut four_4_48 <|
  (goodA setting 2 12 14).cut four_4_49 <|
  (goodA setting 2 12 14).cut four_4_50 <|
  (goodA setting 2 12 14).cut four_4_51 <|
  (goodA setting 2 12 14).cut four_4_52 <|
  (goodA setting 2 12 14).cut four_4_53 <|
  (goodA setting 2 12 14).cut four_4_54 <|
  (goodA setting 2 12 14).cut four_4_55 <|
  (goodA setting 2 12 14).cut four_4_56 <|
  (goodA setting 2 12 14).cut four_4_57 <|
  (goodA setting 2 12 14).cut four_4_58 <|
  (goodA setting 2 12 14).cut four_4_59 <|
  (goodA setting 2 12 14).cut four_4_60 <|
  (goodA setting 2 12 14).cut four_4_61 <|
  (goodA setting 2 12 14).cut four_4_62 <|
  (goodA setting 2 12 14).cut four_4_63 <|
  (goodA setting 2 12 14).cut four_4_64 <|
  (goodA setting 2 12 14).cut four_4_65 <|
  (goodA setting 2 12 14).cut four_4_66 <|
  (goodA setting 2 12 14).cut four_4_67 <|
  (goodA setting 2 12 14).cut four_4_68 <|
  (goodA setting 2 12 14).cut four_4_69 <|
  (goodA setting 2 12 14).cut four_4_70 <|
  (goodA setting 2 12 14).cut four_4_71 <|
  (goodA setting 2 12 14).cut four_4_72 <|
  (goodA setting 2 12 14).stop four_4_73
theorem four_5 : FourDead 22 14 [] 0 :=
  (goodA setting 2 12 22).cut four_5_1 <|
  (goodA setting 2 12 22).cut four_5_2 <|
  (goodA setting 2 12 22).cut four_5_3 <|
  (goodA setting 2 12 22).cut four_5_4 <|
  (goodA setting 2 12 22).cut four_5_5 <|
  (goodA setting 2 12 22).cut four_5_6 <|
  (goodA setting 2 12 22).cut four_5_7 <|
  (goodA setting 2 12 22).cut four_5_8 <|
  (goodA setting 2 12 22).cut four_5_9 <|
  (goodA setting 2 12 22).cut four_5_10 <|
  (goodA setting 2 12 22).cut four_5_11 <|
  (goodA setting 2 12 22).cut four_5_12 <|
  (goodA setting 2 12 22).cut four_5_13 <|
  (goodA setting 2 12 22).cut four_5_14 <|
  (goodA setting 2 12 22).cut four_5_15 <|
  (goodA setting 2 12 22).cut four_5_16 <|
  (goodA setting 2 12 22).cut four_5_17 <|
  (goodA setting 2 12 22).cut four_5_18 <|
  (goodA setting 2 12 22).cut four_5_19 <|
  (goodA setting 2 12 22).cut four_5_20 <|
  (goodA setting 2 12 22).cut four_5_21 <|
  (goodA setting 2 12 22).cut four_5_22 <|
  (goodA setting 2 12 22).cut four_5_23 <|
  (goodA setting 2 12 22).cut four_5_24 <|
  (goodA setting 2 12 22).cut four_5_25 <|
  (goodA setting 2 12 22).cut four_5_26 <|
  (goodA setting 2 12 22).cut four_5_27 <|
  (goodA setting 2 12 22).cut four_5_28 <|
  (goodA setting 2 12 22).cut four_5_29 <|
  (goodA setting 2 12 22).cut four_5_30 <|
  (goodA setting 2 12 22).cut four_5_31 <|
  (goodA setting 2 12 22).cut four_5_32 <|
  (goodA setting 2 12 22).cut four_5_33 <|
  (goodA setting 2 12 22).cut four_5_34 <|
  (goodA setting 2 12 22).cut four_5_35 <|
  (goodA setting 2 12 22).cut four_5_36 <|
  (goodA setting 2 12 22).cut four_5_37 <|
  (goodA setting 2 12 22).cut four_5_38 <|
  (goodA setting 2 12 22).cut four_5_39 <|
  (goodA setting 2 12 22).cut four_5_40 <|
  (goodA setting 2 12 22).cut four_5_41 <|
  (goodA setting 2 12 22).cut four_5_42 <|
  (goodA setting 2 12 22).cut four_5_43 <|
  (goodA setting 2 12 22).cut four_5_44 <|
  (goodA setting 2 12 22).cut four_5_45 <|
  (goodA setting 2 12 22).stop four_5_46
theorem four_6_at_45 : FourDead 214 13 [45] 0 :=
  (goodA setting 2 12 214).cut four_6_5 <|
  (goodA setting 2 12 214).cut four_6_6 <|
  (goodA setting 2 12 214).stop four_6_7
theorem four_6 : FourDead 214 14 [] 0 :=
  (goodA setting 2 12 214).cut four_6_1 <|
  (goodA setting 2 12 214).cut four_6_2 <|
  (goodA setting 2 12 214).cut four_6_3 <|
  (goodA setting 2 12 214).cut four_6_4 <|
  (goodA setting 2 12 214).point (path := []) four_6_at_45 <|
  (goodA setting 2 12 214).cut four_6_8 <|
  (goodA setting 2 12 214).cut four_6_9 <|
  (goodA setting 2 12 214).cut four_6_10 <|
  (goodA setting 2 12 214).cut four_6_11 <|
  (goodA setting 2 12 214).cut four_6_12 <|
  (goodA setting 2 12 214).cut four_6_13 <|
  (goodA setting 2 12 214).cut four_6_14 <|
  (goodA setting 2 12 214).cut four_6_15 <|
  (goodA setting 2 12 214).cut four_6_16 <|
  (goodA setting 2 12 214).cut four_6_17 <|
  (goodA setting 2 12 214).cut four_6_18 <|
  (goodA setting 2 12 214).cut four_6_19 <|
  (goodA setting 2 12 214).cut four_6_20 <|
  (goodA setting 2 12 214).cut four_6_21 <|
  (goodA setting 2 12 214).cut four_6_22 <|
  (goodA setting 2 12 214).cut four_6_23 <|
  (goodA setting 2 12 214).cut four_6_24 <|
  (goodA setting 2 12 214).cut four_6_25 <|
  (goodA setting 2 12 214).cut four_6_26 <|
  (goodA setting 2 12 214).cut four_6_27 <|
  (goodA setting 2 12 214).cut four_6_28 <|
  (goodA setting 2 12 214).cut four_6_29 <|
  (goodA setting 2 12 214).cut four_6_30 <|
  (goodA setting 2 12 214).cut four_6_31 <|
  (goodA setting 2 12 214).cut four_6_32 <|
  (goodA setting 2 12 214).cut four_6_33 <|
  (goodA setting 2 12 214).cut four_6_34 <|
  (goodA setting 2 12 214).cut four_6_35 <|
  (goodA setting 2 12 214).cut four_6_36 <|
  (goodA setting 2 12 214).cut four_6_37 <|
  (goodA setting 2 12 214).stop four_6_38
theorem four_7 : FourDead 76 14 [] 0 :=
  (goodA setting 2 12 76).cut four_7_1 <|
  (goodA setting 2 12 76).cut four_7_2 <|
  (goodA setting 2 12 76).cut four_7_3 <|
  (goodA setting 2 12 76).cut four_7_4 <|
  (goodA setting 2 12 76).cut four_7_5 <|
  (goodA setting 2 12 76).cut four_7_6 <|
  (goodA setting 2 12 76).cut four_7_7 <|
  (goodA setting 2 12 76).cut four_7_8 <|
  (goodA setting 2 12 76).cut four_7_9 <|
  (goodA setting 2 12 76).cut four_7_10 <|
  (goodA setting 2 12 76).cut four_7_11 <|
  (goodA setting 2 12 76).cut four_7_12 <|
  (goodA setting 2 12 76).cut four_7_13 <|
  (goodA setting 2 12 76).cut four_7_14 <|
  (goodA setting 2 12 76).cut four_7_15 <|
  (goodA setting 2 12 76).cut four_7_16 <|
  (goodA setting 2 12 76).cut four_7_17 <|
  (goodA setting 2 12 76).cut four_7_18 <|
  (goodA setting 2 12 76).cut four_7_19 <|
  (goodA setting 2 12 76).cut four_7_20 <|
  (goodA setting 2 12 76).cut four_7_21 <|
  (goodA setting 2 12 76).cut four_7_22 <|
  (goodA setting 2 12 76).cut four_7_23 <|
  (goodA setting 2 12 76).cut four_7_24 <|
  (goodA setting 2 12 76).cut four_7_25 <|
  (goodA setting 2 12 76).cut four_7_26 <|
  (goodA setting 2 12 76).cut four_7_27 <|
  (goodA setting 2 12 76).cut four_7_28 <|
  (goodA setting 2 12 76).cut four_7_29 <|
  (goodA setting 2 12 76).stop four_7_30
theorem four_8 : FourDead 11 14 [] 0 :=
  (goodA setting 2 12 11).cut four_8_1 <|
  (goodA setting 2 12 11).cut four_8_2 <|
  (goodA setting 2 12 11).cut four_8_3 <|
  (goodA setting 2 12 11).cut four_8_4 <|
  (goodA setting 2 12 11).cut four_8_5 <|
  (goodA setting 2 12 11).cut four_8_6 <|
  (goodA setting 2 12 11).cut four_8_7 <|
  (goodA setting 2 12 11).cut four_8_8 <|
  (goodA setting 2 12 11).cut four_8_9 <|
  (goodA setting 2 12 11).cut four_8_10 <|
  (goodA setting 2 12 11).cut four_8_11 <|
  (goodA setting 2 12 11).cut four_8_12 <|
  (goodA setting 2 12 11).cut four_8_13 <|
  (goodA setting 2 12 11).cut four_8_14 <|
  (goodA setting 2 12 11).cut four_8_15 <|
  (goodA setting 2 12 11).cut four_8_16 <|
  (goodA setting 2 12 11).cut four_8_17 <|
  (goodA setting 2 12 11).cut four_8_18 <|
  (goodA setting 2 12 11).cut four_8_19 <|
  (goodA setting 2 12 11).cut four_8_20 <|
  (goodA setting 2 12 11).cut four_8_21 <|
  (goodA setting 2 12 11).cut four_8_22 <|
  (goodA setting 2 12 11).cut four_8_23 <|
  (goodA setting 2 12 11).stop four_8_24
theorem four_9 : FourDead 164 14 [] 0 :=
  (goodA setting 2 12 164).cut four_9_1 <|
  (goodA setting 2 12 164).cut four_9_2 <|
  (goodA setting 2 12 164).cut four_9_3 <|
  (goodA setting 2 12 164).cut four_9_4 <|
  (goodA setting 2 12 164).cut four_9_5 <|
  (goodA setting 2 12 164).cut four_9_6 <|
  (goodA setting 2 12 164).cut four_9_7 <|
  (goodA setting 2 12 164).cut four_9_8 <|
  (goodA setting 2 12 164).cut four_9_9 <|
  (goodA setting 2 12 164).cut four_9_10 <|
  (goodA setting 2 12 164).cut four_9_11 <|
  (goodA setting 2 12 164).cut four_9_12 <|
  (goodA setting 2 12 164).cut four_9_13 <|
  (goodA setting 2 12 164).cut four_9_14 <|
  (goodA setting 2 12 164).cut four_9_15 <|
  (goodA setting 2 12 164).cut four_9_16 <|
  (goodA setting 2 12 164).cut four_9_17 <|
  (goodA setting 2 12 164).cut four_9_18 <|
  (goodA setting 2 12 164).cut four_9_19 <|
  (goodA setting 2 12 164).cut four_9_20 <|
  (goodA setting 2 12 164).cut four_9_21 <|
  (goodA setting 2 12 164).cut four_9_22 <|
  (goodA setting 2 12 164).cut four_9_23 <|
  (goodA setting 2 12 164).cut four_9_24 <|
  (goodA setting 2 12 164).cut four_9_25 <|
  (goodA setting 2 12 164).cut four_9_26 <|
  (goodA setting 2 12 164).cut four_9_27 <|
  (goodA setting 2 12 164).stop four_9_28
theorem four_10 : FourDead 33 14 [] 0 :=
  (goodA setting 2 12 33).cut four_10_1 <|
  (goodA setting 2 12 33).cut four_10_2 <|
  (goodA setting 2 12 33).cut four_10_3 <|
  (goodA setting 2 12 33).cut four_10_4 <|
  (goodA setting 2 12 33).cut four_10_5 <|
  (goodA setting 2 12 33).cut four_10_6 <|
  (goodA setting 2 12 33).cut four_10_7 <|
  (goodA setting 2 12 33).cut four_10_8 <|
  (goodA setting 2 12 33).cut four_10_9 <|
  (goodA setting 2 12 33).cut four_10_10 <|
  (goodA setting 2 12 33).cut four_10_11 <|
  (goodA setting 2 12 33).cut four_10_12 <|
  (goodA setting 2 12 33).cut four_10_13 <|
  (goodA setting 2 12 33).cut four_10_14 <|
  (goodA setting 2 12 33).cut four_10_15 <|
  (goodA setting 2 12 33).cut four_10_16 <|
  (goodA setting 2 12 33).cut four_10_17 <|
  (goodA setting 2 12 33).cut four_10_18 <|
  (goodA setting 2 12 33).cut four_10_19 <|
  (goodA setting 2 12 33).cut four_10_20 <|
  (goodA setting 2 12 33).cut four_10_21 <|
  (goodA setting 2 12 33).cut four_10_22 <|
  (goodA setting 2 12 33).stop four_10_23
theorem four_11 : FourDead 13 14 [] 0 :=
  (goodA setting 2 12 13).cut four_11_1 <|
  (goodA setting 2 12 13).cut four_11_2 <|
  (goodA setting 2 12 13).cut four_11_3 <|
  (goodA setting 2 12 13).cut four_11_4 <|
  (goodA setting 2 12 13).cut four_11_5 <|
  (goodA setting 2 12 13).cut four_11_6 <|
  (goodA setting 2 12 13).cut four_11_7 <|
  (goodA setting 2 12 13).cut four_11_8 <|
  (goodA setting 2 12 13).cut four_11_9 <|
  (goodA setting 2 12 13).cut four_11_10 <|
  (goodA setting 2 12 13).cut four_11_11 <|
  (goodA setting 2 12 13).cut four_11_12 <|
  (goodA setting 2 12 13).cut four_11_13 <|
  (goodA setting 2 12 13).stop four_11_14
theorem four_12 : FourDead 61 14 [] 0 :=
  (goodA setting 2 12 61).cut four_12_1 <|
  (goodA setting 2 12 61).cut four_12_2 <|
  (goodA setting 2 12 61).cut four_12_3 <|
  (goodA setting 2 12 61).cut four_12_4 <|
  (goodA setting 2 12 61).cut four_12_5 <|
  (goodA setting 2 12 61).cut four_12_6 <|
  (goodA setting 2 12 61).cut four_12_7 <|
  (goodA setting 2 12 61).cut four_12_8 <|
  (goodA setting 2 12 61).cut four_12_9 <|
  (goodA setting 2 12 61).stop four_12_10
theorem four_13 : FourDead 90 14 [] 0 :=
  (goodA setting 2 12 90).cut four_13_1 <|
  (goodA setting 2 12 90).cut four_13_2 <|
  (goodA setting 2 12 90).cut four_13_3 <|
  (goodA setting 2 12 90).cut four_13_4 <|
  (goodA setting 2 12 90).cut four_13_5 <|
  (goodA setting 2 12 90).cut four_13_6 <|
  (goodA setting 2 12 90).cut four_13_7 <|
  (goodA setting 2 12 90).cut four_13_8 <|
  (goodA setting 2 12 90).cut four_13_9 <|
  (goodA setting 2 12 90).cut four_13_10 <|
  (goodA setting 2 12 90).stop four_13_11
theorem four_14 : FourDead 59 14 [] 0 :=
  (goodA setting 2 12 59).cut four_14_1 <|
  (goodA setting 2 12 59).cut four_14_2 <|
  (goodA setting 2 12 59).cut four_14_3 <|
  (goodA setting 2 12 59).cut four_14_4 <|
  (goodA setting 2 12 59).cut four_14_5 <|
  (goodA setting 2 12 59).cut four_14_6 <|
  (goodA setting 2 12 59).cut four_14_7 <|
  (goodA setting 2 12 59).cut four_14_8 <|
  (goodA setting 2 12 59).stop four_14_9
theorem four_15 : FourDead 77 14 [] 0 :=
  (goodA setting 2 12 77).cut four_15_1 <|
  (goodA setting 2 12 77).cut four_15_2 <|
  (goodA setting 2 12 77).cut four_15_3 <|
  (goodA setting 2 12 77).cut four_15_4 <|
  (goodA setting 2 12 77).cut four_15_5 <|
  (goodA setting 2 12 77).cut four_15_6 <|
  (goodA setting 2 12 77).cut four_15_7 <|
  (goodA setting 2 12 77).cut four_15_8 <|
  (goodA setting 2 12 77).stop four_15_9
theorem four_16 : FourDead 139 14 [] 0 :=
  (goodA setting 2 12 139).cut four_16_1 <|
  (goodA setting 2 12 139).cut four_16_2 <|
  (goodA setting 2 12 139).cut four_16_3 <|
  (goodA setting 2 12 139).stop four_16_4
theorem four_17 : FourDead 39 14 [] 0 :=
  (goodA setting 2 12 39).cut four_17_1 <|
  (goodA setting 2 12 39).cut four_17_2 <|
  (goodA setting 2 12 39).cut four_17_3 <|
  (goodA setting 2 12 39).stop four_17_4
theorem four_18 : FourDead 17 14 [] 0 :=
  (goodA setting 2 12 17).cut four_18_1 <|
  (goodA setting 2 12 17).cut four_18_2 <|
  (goodA setting 2 12 17).stop four_18_3
theorem four_19 : FourDead 50 14 [] 0 :=
  (goodA setting 2 12 50).cut four_19_1 <|
  (goodA setting 2 12 50).cut four_19_2 <|
  (goodA setting 2 12 50).cut four_19_3 <|
  (goodA setting 2 12 50).cut four_19_4 <|
  (goodA setting 2 12 50).stop four_19_5
theorem four_20 : FourDead 70 14 [] 0 :=
  (goodA setting 2 12 70).cut four_20_1 <|
  (goodA setting 2 12 70).stop four_20_2
theorem four_21 : FourDead 3 14 [] 0 :=
  (goodA setting 2 12 3).cut four_21_1 <|
  (goodA setting 2 12 3).stop four_21_2
theorem four_22 : FourDead 177 14 [] 0 :=
  (goodA setting 2 12 177).cut four_22_1 <|
  (goodA setting 2 12 177).stop four_22_2
theorem four_23 : FourDead 32 14 [] 0 :=
  (goodA setting 2 12 32).cut four_23_1 <|
  (goodA setting 2 12 32).stop four_23_2
theorem four_24 : FourDead 111 14 [] 0 :=
  (goodA setting 2 12 111).cut four_24_1 <|
  (goodA setting 2 12 111).stop four_24_2
theorem four_25 : FourDead 187 14 [] 0 :=
  (goodA setting 2 12 187).cut four_25_1 <|
  (goodA setting 2 12 187).stop four_25_2
theorem four_26 : FourDead 60 14 [] 0 :=
  (goodA setting 2 12 60).cut four_26_1 <|
  (goodA setting 2 12 60).stop four_26_2
theorem four_27 : FourDead 26 14 [] 0 :=
  (goodA setting 2 12 26).cut four_27_1 <|
  (goodA setting 2 12 26).stop four_27_2
theorem four_28 : FourDead 150 14 [] 0 :=
  (goodA setting 2 12 150).cut four_28_1 <|
  (goodA setting 2 12 150).stop four_28_2
theorem four_29 : FourDead 62 14 [] 0 :=
  (goodA setting 2 12 62).cut four_29_1 <|
  (goodA setting 2 12 62).stop four_29_2
theorem four_30 : FourDead 45 14 [] 0 :=
  (goodA setting 2 12 45).cut four_30_1 <|
  (goodA setting 2 12 45).stop four_30_2
theorem four_31 : FourDead 19 14 [] 0 :=
  (goodA setting 2 12 19).cut four_31_1 <|
  (goodA setting 2 12 19).stop four_31_2
theorem four_32 : FourDead 36 14 [] 0 :=
  (goodA setting 2 12 36).cut four_32_1 <|
  (goodA setting 2 12 36).stop four_32_2
theorem four_33 : FourDead 25 14 [] 0 :=
  (goodA setting 2 12 25).cut four_33_1 <|
  (goodA setting 2 12 25).stop four_33_2
theorem four_34 : FourDead 92 14 [] 0 :=
  (goodA setting 2 12 92).cut four_34_1 <|
  (goodA setting 2 12 92).stop four_34_2
theorem four_35 : FourDead 204 14 [] 0 :=
  (goodA setting 2 12 204).cut four_35_1 <|
  (goodA setting 2 12 204).stop four_35_2
theorem four_36 : FourDead 157 14 [] 0 :=
  (goodA setting 2 12 157).cut four_36_1 <|
  (goodA setting 2 12 157).stop four_36_2
theorem four_37 : FourDead 30 14 [] 0 :=
  (goodA setting 2 12 30).cut four_37_1 <|
  (goodA setting 2 12 30).stop four_37_2
theorem four_38 : FourDead 28 14 [] 0 :=
  (goodA setting 2 12 28).cut four_38_1 <|
  (goodA setting 2 12 28).stop four_38_2
theorem four_39 : FourDead 63 14 [] 0 :=
  (goodA setting 2 12 63).cut four_39_1 <|
  (goodA setting 2 12 63).stop four_39_2
theorem clique_0_at_1 : CliqueDead 9 [1] 0 :=
  (goodK setting).cut clique_0_2 <|
  (goodK setting).cut clique_0_3 <|
  (goodK setting).stop clique_0_4
theorem clique_0_at_11 : CliqueDead 9 [11] 0 :=
  (goodK setting).cut clique_0_6 <|
  (goodK setting).cut clique_0_7 <|
  (goodK setting).stop clique_0_8
theorem clique_0_at_13 : CliqueDead 9 [13] 0 :=
  (goodK setting).cut clique_0_10 <|
  (goodK setting).cut clique_0_11 <|
  (goodK setting).stop clique_0_12
theorem clique_0_at_24 : CliqueDead 9 [24] 0 :=
  (goodK setting).cut clique_0_17 <|
  (goodK setting).cut clique_0_18 <|
  (goodK setting).stop clique_0_19
theorem clique_0_at_35 : CliqueDead 9 [35] 0 :=
  (goodK setting).cut clique_0_26 <|
  (goodK setting).cut clique_0_27 <|
  (goodK setting).stop clique_0_28
theorem clique_0 : CliqueDead 10 [] 0 :=
  (goodK setting).cut clique_0_1 <|
  (goodK setting).point (path := []) clique_0_at_1 <|
  (goodK setting).cut clique_0_5 <|
  (goodK setting).point (path := []) clique_0_at_11 <|
  (goodK setting).cut clique_0_9 <|
  (goodK setting).point (path := []) clique_0_at_13 <|
  (goodK setting).cut clique_0_13 <|
  (goodK setting).cut clique_0_14 <|
  (goodK setting).cut clique_0_15 <|
  (goodK setting).cut clique_0_16 <|
  (goodK setting).point (path := []) clique_0_at_24 <|
  (goodK setting).cut clique_0_20 <|
  (goodK setting).cut clique_0_21 <|
  (goodK setting).cut clique_0_22 <|
  (goodK setting).cut clique_0_23 <|
  (goodK setting).cut clique_0_24 <|
  (goodK setting).cut clique_0_25 <|
  (goodK setting).point (path := []) clique_0_at_35 <|
  (goodK setting).cut clique_0_29 <|
  (goodK setting).cut clique_0_30 <|
  (goodK setting).cut clique_0_31 <|
  (goodK setting).cut clique_0_32 <|
  (goodK setting).cut clique_0_33 <|
  (goodK setting).cut clique_0_34 <|
  (goodK setting).cut clique_0_35 <|
  (goodK setting).cut clique_0_36 <|
  (goodK setting).cut clique_0_37 <|
  (goodK setting).cut clique_0_38 <|
  (goodK setting).cut clique_0_39 <|
  (goodK setting).cut clique_0_40 <|
  (goodK setting).cut clique_0_41 <|
  (goodK setting).cut clique_0_42 <|
  (goodK setting).cut clique_0_43 <|
  (goodK setting).cut clique_0_44 <|
  (goodK setting).cut clique_0_45 <|
  (goodK setting).cut clique_0_46 <|
  (goodK setting).cut clique_0_47 <|
  (goodK setting).cut clique_0_48 <|
  (goodK setting).cut clique_0_49 <|
  (goodK setting).cut clique_0_50 <|
  (goodK setting).cut clique_0_51 <|
  (goodK setting).cut clique_0_52 <|
  (goodK setting).cut clique_0_53 <|
  (goodK setting).cut clique_0_54 <|
  (goodK setting).cut clique_0_55 <|
  (goodK setting).cut clique_0_56 <|
  (goodK setting).cut clique_0_57 <|
  (goodK setting).cut clique_0_58 <|
  (goodK setting).cut clique_0_59 <|
  (goodK setting).cut clique_0_60 <|
  (goodK setting).cut clique_0_61 <|
  (goodK setting).cut clique_0_62 <|
  (goodK setting).cut clique_0_63 <|
  (goodK setting).cut clique_0_64 <|
  (goodK setting).cut clique_0_65 <|
  (goodK setting).cut clique_0_66 <|
  (goodK setting).cut clique_0_67 <|
  (goodK setting).cut clique_0_68 <|
  (goodK setting).cut clique_0_69 <|
  (goodK setting).cut clique_0_70 <|
  (goodK setting).cut clique_0_71 <|
  (goodK setting).cut clique_0_72 <|
  (goodK setting).cut clique_0_73 <|
  (goodK setting).cut clique_0_74 <|
  (goodK setting).cut clique_0_75 <|
  (goodK setting).stop clique_0_76
theorem pair_0 : PairDead 203 0 :=
  setting.pairs_cut pair_0_1 <|
  setting.pairs_cut pair_0_2 <|
  setting.pairs_cut pair_0_3 <|
  setting.pairs_cut pair_0_4 <|
  DeadP.none
theorem pair_1 : PairDead 91 0 :=
  setting.pairs_cut pair_1_1 <|
  setting.pairs_cut pair_1_2 <|
  setting.pairs_cut pair_1_3 <|
  setting.pairs_cut pair_1_4 <|
  setting.pairs_cut pair_1_5 <|
  DeadP.none
theorem pair_2 : PairDead 92 0 :=
  setting.pairs_cut pair_2_1 <|
  setting.pairs_cut pair_2_2 <|
  setting.pairs_cut pair_2_3 <|
  setting.pairs_cut pair_2_4 <|
  setting.pairs_cut pair_2_5 <|
  DeadP.none
theorem pair_3 : PairDead 204 0 :=
  setting.pairs_cut pair_3_1 <|
  setting.pairs_cut pair_3_2 <|
  setting.pairs_cut pair_3_3 <|
  setting.pairs_cut pair_3_4 <|
  setting.pairs_cut pair_3_5 <|
  DeadP.none
theorem pair_4 : PairDead 28 0 :=
  setting.pairs_cut pair_4_1 <|
  setting.pairs_cut pair_4_2 <|
  setting.pairs_cut pair_4_3 <|
  setting.pairs_cut pair_4_4 <|
  setting.pairs_cut pair_4_5 <|
  DeadP.none
theorem pair_5 : PairDead 36 0 :=
  setting.pairs_cut pair_5_1 <|
  setting.pairs_cut pair_5_2 <|
  setting.pairs_cut pair_5_3 <|
  setting.pairs_cut pair_5_4 <|
  setting.pairs_cut pair_5_5 <|
  DeadP.none
theorem pair_6 : PairDead 163 0 :=
  setting.pairs_cut pair_6_1 <|
  setting.pairs_cut pair_6_2 <|
  setting.pairs_cut pair_6_3 <|
  setting.pairs_cut pair_6_4 <|
  setting.pairs_cut pair_6_5 <|
  DeadP.none
theorem pair_7 : PairDead 132 0 :=
  setting.pairs_cut pair_7_1 <|
  setting.pairs_cut pair_7_2 <|
  setting.pairs_cut pair_7_3 <|
  setting.pairs_cut pair_7_4 <|
  setting.pairs_cut pair_7_5 <|
  DeadP.none
theorem pair_8 : PairDead 119 0 :=
  setting.pairs_cut pair_8_1 <|
  setting.pairs_cut pair_8_2 <|
  setting.pairs_cut pair_8_3 <|
  setting.pairs_cut pair_8_4 <|
  setting.pairs_cut pair_8_5 <|
  DeadP.none
theorem pair_9 : PairDead 113 0 :=
  setting.pairs_cut pair_9_1 <|
  setting.pairs_cut pair_9_2 <|
  setting.pairs_cut pair_9_3 <|
  setting.pairs_cut pair_9_4 <|
  setting.pairs_cut pair_9_5 <|
  DeadP.none
theorem pair_10 : PairDead 157 0 :=
  setting.pairs_cut pair_10_1 <|
  setting.pairs_cut pair_10_2 <|
  setting.pairs_cut pair_10_3 <|
  setting.pairs_cut pair_10_4 <|
  setting.pairs_cut pair_10_5 <|
  DeadP.none
theorem pair_11 : PairDead 206 0 :=
  setting.pairs_cut pair_11_1 <|
  setting.pairs_cut pair_11_2 <|
  setting.pairs_cut pair_11_3 <|
  setting.pairs_cut pair_11_4 <|
  setting.pairs_cut pair_11_5 <|
  DeadP.none
theorem pair_12 : PairDead 198 0 :=
  setting.pairs_cut pair_12_1 <|
  setting.pairs_cut pair_12_2 <|
  setting.pairs_cut pair_12_3 <|
  setting.pairs_cut pair_12_4 <|
  setting.pairs_cut pair_12_5 <|
  DeadP.none
theorem pair_13 : PairDead 201 0 :=
  setting.pairs_cut pair_13_1 <|
  setting.pairs_cut pair_13_2 <|
  setting.pairs_cut pair_13_3 <|
  setting.pairs_cut pair_13_4 <|
  setting.pairs_cut pair_13_5 <|
  DeadP.none
theorem pair_14 : PairDead 55 0 :=
  setting.pairs_cut pair_14_1 <|
  setting.pairs_cut pair_14_2 <|
  setting.pairs_cut pair_14_3 <|
  setting.pairs_cut pair_14_4 <|
  setting.pairs_cut pair_14_5 <|
  DeadP.none
theorem pair_15 : PairDead 101 0 :=
  setting.pairs_cut pair_15_1 <|
  setting.pairs_cut pair_15_2 <|
  setting.pairs_cut pair_15_3 <|
  setting.pairs_cut pair_15_4 <|
  setting.pairs_cut pair_15_5 <|
  DeadP.none
theorem pair_16 : PairDead 82 0 :=
  setting.pairs_cut pair_16_1 <|
  setting.pairs_cut pair_16_2 <|
  setting.pairs_cut pair_16_3 <|
  setting.pairs_cut pair_16_4 <|
  setting.pairs_cut pair_16_5 <|
  DeadP.none
theorem pair_17 : PairDead 191 0 :=
  setting.pairs_cut pair_17_1 <|
  setting.pairs_cut pair_17_2 <|
  setting.pairs_cut pair_17_3 <|
  setting.pairs_cut pair_17_4 <|
  setting.pairs_cut pair_17_5 <|
  DeadP.none
theorem pair_18 : PairDead 98 0 :=
  setting.pairs_cut pair_18_1 <|
  setting.pairs_cut pair_18_2 <|
  setting.pairs_cut pair_18_3 <|
  setting.pairs_cut pair_18_4 <|
  setting.pairs_cut pair_18_5 <|
  DeadP.none
theorem pair_19 : PairDead 75 0 :=
  setting.pairs_cut pair_19_1 <|
  setting.pairs_cut pair_19_2 <|
  setting.pairs_cut pair_19_3 <|
  setting.pairs_cut pair_19_4 <|
  setting.pairs_cut pair_19_5 <|
  DeadP.none
theorem pair_20 : PairDead 30 0 :=
  setting.pairs_cut pair_20_1 <|
  setting.pairs_cut pair_20_2 <|
  setting.pairs_cut pair_20_3 <|
  setting.pairs_cut pair_20_4 <|
  setting.pairs_cut pair_20_5 <|
  DeadP.none
theorem pair_21 : PairDead 45 0 :=
  setting.pairs_cut pair_21_1 <|
  setting.pairs_cut pair_21_2 <|
  setting.pairs_cut pair_21_3 <|
  setting.pairs_cut pair_21_4 <|
  setting.pairs_cut pair_21_5 <|
  DeadP.none
theorem pair_22 : PairDead 62 0 :=
  setting.pairs_cut pair_22_1 <|
  setting.pairs_cut pair_22_2 <|
  setting.pairs_cut pair_22_3 <|
  setting.pairs_cut pair_22_4 <|
  setting.pairs_cut pair_22_5 <|
  DeadP.none
theorem pair_23 : PairDead 84 0 :=
  setting.pairs_cut pair_23_1 <|
  setting.pairs_cut pair_23_2 <|
  setting.pairs_cut pair_23_3 <|
  setting.pairs_cut pair_23_4 <|
  setting.pairs_cut pair_23_5 <|
  DeadP.none
theorem pair_24 : PairDead 187 0 :=
  setting.pairs_cut pair_24_1 <|
  setting.pairs_cut pair_24_2 <|
  setting.pairs_cut pair_24_3 <|
  setting.pairs_cut pair_24_4 <|
  setting.pairs_cut pair_24_5 <|
  DeadP.none
theorem pair_25 : PairDead 194 0 :=
  setting.pairs_cut pair_25_1 <|
  setting.pairs_cut pair_25_2 <|
  setting.pairs_cut pair_25_3 <|
  setting.pairs_cut pair_25_4 <|
  setting.pairs_cut pair_25_5 <|
  DeadP.none
theorem pair_26 : PairDead 170 0 :=
  setting.pairs_cut pair_26_1 <|
  setting.pairs_cut pair_26_2 <|
  setting.pairs_cut pair_26_3 <|
  setting.pairs_cut pair_26_4 <|
  setting.pairs_cut pair_26_5 <|
  DeadP.none
theorem pair_27 : PairDead 186 0 :=
  setting.pairs_cut pair_27_1 <|
  setting.pairs_cut pair_27_2 <|
  setting.pairs_cut pair_27_3 <|
  setting.pairs_cut pair_27_4 <|
  setting.pairs_cut pair_27_5 <|
  DeadP.none
theorem pair_28 : PairDead 54 0 :=
  setting.pairs_cut pair_28_1 <|
  setting.pairs_cut pair_28_2 <|
  setting.pairs_cut pair_28_3 <|
  setting.pairs_cut pair_28_4 <|
  setting.pairs_cut pair_28_5 <|
  DeadP.none
theorem pair_29 : PairDead 190 0 :=
  setting.pairs_cut pair_29_1 <|
  setting.pairs_cut pair_29_2 <|
  setting.pairs_cut pair_29_3 <|
  setting.pairs_cut pair_29_4 <|
  setting.pairs_cut pair_29_5 <|
  DeadP.none
theorem pair_30 : PairDead 236 0 :=
  setting.pairs_cut pair_30_1 <|
  setting.pairs_cut pair_30_2 <|
  setting.pairs_cut pair_30_3 <|
  setting.pairs_cut pair_30_4 <|
  setting.pairs_cut pair_30_5 <|
  DeadP.none
theorem pair_31 : PairDead 165 0 :=
  setting.pairs_cut pair_31_1 <|
  setting.pairs_cut pair_31_2 <|
  setting.pairs_cut pair_31_3 <|
  setting.pairs_cut pair_31_4 <|
  setting.pairs_cut pair_31_5 <|
  DeadP.none
theorem pair_32 : PairDead 19 0 :=
  setting.pairs_cut pair_32_1 <|
  setting.pairs_cut pair_32_2 <|
  setting.pairs_cut pair_32_3 <|
  setting.pairs_cut pair_32_4 <|
  setting.pairs_cut pair_32_5 <|
  DeadP.none
theorem pair_33 : PairDead 63 0 :=
  setting.pairs_cut pair_33_1 <|
  setting.pairs_cut pair_33_2 <|
  setting.pairs_cut pair_33_3 <|
  setting.pairs_cut pair_33_4 <|
  setting.pairs_cut pair_33_5 <|
  DeadP.none
theorem pair_34 : PairDead 181 0 :=
  setting.pairs_cut pair_34_1 <|
  setting.pairs_cut pair_34_2 <|
  setting.pairs_cut pair_34_3 <|
  setting.pairs_cut pair_34_4 <|
  setting.pairs_cut pair_34_5 <|
  DeadP.none
theorem pair_35 : PairDead 150 0 :=
  setting.pairs_cut pair_35_1 <|
  setting.pairs_cut pair_35_2 <|
  setting.pairs_cut pair_35_3 <|
  setting.pairs_cut pair_35_4 <|
  setting.pairs_cut pair_35_5 <|
  DeadP.none
theorem pair_36 : PairDead 225 0 :=
  setting.pairs_cut pair_36_1 <|
  setting.pairs_cut pair_36_2 <|
  setting.pairs_cut pair_36_3 <|
  setting.pairs_cut pair_36_4 <|
  setting.pairs_cut pair_36_5 <|
  DeadP.none
theorem pair_37 : PairDead 89 0 :=
  setting.pairs_cut pair_37_1 <|
  setting.pairs_cut pair_37_2 <|
  setting.pairs_cut pair_37_3 <|
  setting.pairs_cut pair_37_4 <|
  setting.pairs_cut pair_37_5 <|
  DeadP.none
theorem pair_38 : PairDead 234 0 :=
  setting.pairs_cut pair_38_1 <|
  setting.pairs_cut pair_38_2 <|
  setting.pairs_cut pair_38_3 <|
  setting.pairs_cut pair_38_4 <|
  setting.pairs_cut pair_38_5 <|
  DeadP.none
theorem pair_39 : PairDead 111 0 :=
  setting.pairs_cut pair_39_1 <|
  setting.pairs_cut pair_39_2 <|
  setting.pairs_cut pair_39_3 <|
  setting.pairs_cut pair_39_4 <|
  setting.pairs_cut pair_39_5 <|
  DeadP.none
theorem pair_40 : PairDead 66 0 :=
  setting.pairs_cut pair_40_1 <|
  setting.pairs_cut pair_40_2 <|
  setting.pairs_cut pair_40_3 <|
  setting.pairs_cut pair_40_4 <|
  setting.pairs_cut pair_40_5 <|
  DeadP.none
theorem pair_41 : PairDead 192 0 :=
  setting.pairs_cut pair_41_1 <|
  setting.pairs_cut pair_41_2 <|
  setting.pairs_cut pair_41_3 <|
  setting.pairs_cut pair_41_4 <|
  DeadP.none
theorem pair_42 : PairDead 116 0 :=
  setting.pairs_cut pair_42_1 <|
  setting.pairs_cut pair_42_2 <|
  setting.pairs_cut pair_42_3 <|
  setting.pairs_cut pair_42_4 <|
  DeadP.none
theorem pair_43 : PairDead 26 0 :=
  setting.pairs_cut pair_43_1 <|
  setting.pairs_cut pair_43_2 <|
  setting.pairs_cut pair_43_3 <|
  setting.pairs_cut pair_43_4 <|
  setting.pairs_cut pair_43_5 <|
  DeadP.none
theorem pair_44 : PairDead 90 0 :=
  setting.pairs_cut pair_44_1 <|
  setting.pairs_cut pair_44_2 <|
  setting.pairs_cut pair_44_3 <|
  setting.pairs_cut pair_44_4 <|
  setting.pairs_cut pair_44_5 <|
  DeadP.none
theorem pair_45 : PairDead 96 0 :=
  setting.pairs_cut pair_45_1 <|
  setting.pairs_cut pair_45_2 <|
  setting.pairs_cut pair_45_3 <|
  setting.pairs_cut pair_45_4 <|
  DeadP.none
theorem pair_46 : PairDead 213 0 :=
  setting.pairs_cut pair_46_1 <|
  setting.pairs_cut pair_46_2 <|
  setting.pairs_cut pair_46_3 <|
  setting.pairs_cut pair_46_4 <|
  DeadP.none
theorem pair_47 : PairDead 78 0 :=
  setting.pairs_cut pair_47_1 <|
  setting.pairs_cut pair_47_2 <|
  setting.pairs_cut pair_47_3 <|
  setting.pairs_cut pair_47_4 <|
  DeadP.none
theorem pair_48 : PairDead 100 0 :=
  setting.pairs_cut pair_48_1 <|
  setting.pairs_cut pair_48_2 <|
  setting.pairs_cut pair_48_3 <|
  setting.pairs_cut pair_48_4 <|
  setting.pairs_cut pair_48_5 <|
  DeadP.none
theorem pair_49 : PairDead 233 0 :=
  setting.pairs_cut pair_49_1 <|
  setting.pairs_cut pair_49_2 <|
  setting.pairs_cut pair_49_3 <|
  setting.pairs_cut pair_49_4 <|
  DeadP.none
theorem pair_50 : PairDead 156 0 :=
  setting.pairs_cut pair_50_1 <|
  setting.pairs_cut pair_50_2 <|
  setting.pairs_cut pair_50_3 <|
  setting.pairs_cut pair_50_4 <|
  DeadP.none
theorem pair_51 : PairDead 32 0 :=
  setting.pairs_cut pair_51_1 <|
  setting.pairs_cut pair_51_2 <|
  setting.pairs_cut pair_51_3 <|
  setting.pairs_cut pair_51_4 <|
  DeadP.none
theorem pair_52 : PairDead 48 0 :=
  setting.pairs_cut pair_52_1 <|
  setting.pairs_cut pair_52_2 <|
  setting.pairs_cut pair_52_3 <|
  setting.pairs_cut pair_52_4 <|
  DeadP.none
theorem pair_53 : PairDead 189 0 :=
  setting.pairs_cut pair_53_1 <|
  setting.pairs_cut pair_53_2 <|
  setting.pairs_cut pair_53_3 <|
  setting.pairs_cut pair_53_4 <|
  DeadP.none
theorem pair_54 : PairDead 238 0 :=
  setting.pairs_cut pair_54_1 <|
  setting.pairs_cut pair_54_2 <|
  setting.pairs_cut pair_54_3 <|
  setting.pairs_cut pair_54_4 <|
  setting.pairs_cut pair_54_5 <|
  DeadP.none
theorem pair_55 : PairDead 193 0 :=
  setting.pairs_cut pair_55_1 <|
  setting.pairs_cut pair_55_2 <|
  setting.pairs_cut pair_55_3 <|
  setting.pairs_cut pair_55_4 <|
  DeadP.none
theorem pair_56 : PairDead 183 0 :=
  setting.pairs_cut pair_56_1 <|
  setting.pairs_cut pair_56_2 <|
  setting.pairs_cut pair_56_3 <|
  setting.pairs_cut pair_56_4 <|
  DeadP.none
theorem pair_57 : PairDead 64 0 :=
  setting.pairs_cut pair_57_1 <|
  setting.pairs_cut pair_57_2 <|
  setting.pairs_cut pair_57_3 <|
  setting.pairs_cut pair_57_4 <|
  DeadP.none
theorem pair_58 : PairDead 209 0 :=
  setting.pairs_cut pair_58_1 <|
  setting.pairs_cut pair_58_2 <|
  setting.pairs_cut pair_58_3 <|
  setting.pairs_cut pair_58_4 <|
  DeadP.none
theorem pair_59 : PairDead 77 0 :=
  setting.pairs_cut pair_59_1 <|
  setting.pairs_cut pair_59_2 <|
  setting.pairs_cut pair_59_3 <|
  setting.pairs_cut pair_59_4 <|
  DeadP.none
theorem pair_60 : PairDead 13 0 :=
  setting.pairs_cut pair_60_1 <|
  setting.pairs_cut pair_60_2 <|
  setting.pairs_cut pair_60_3 <|
  setting.pairs_cut pair_60_4 <|
  DeadP.none
theorem pair_61 : PairDead 25 0 :=
  setting.pairs_cut pair_61_1 <|
  setting.pairs_cut pair_61_2 <|
  setting.pairs_cut pair_61_3 <|
  setting.pairs_cut pair_61_4 <|
  DeadP.none
theorem pair_62 : PairDead 115 0 :=
  setting.pairs_cut pair_62_1 <|
  setting.pairs_cut pair_62_2 <|
  setting.pairs_cut pair_62_3 <|
  setting.pairs_cut pair_62_4 <|
  DeadP.none
theorem pair_63 : PairDead 230 0 :=
  setting.pairs_cut pair_63_1 <|
  setting.pairs_cut pair_63_2 <|
  setting.pairs_cut pair_63_3 <|
  setting.pairs_cut pair_63_4 <|
  DeadP.none
theorem pair_64 : PairDead 177 0 :=
  setting.pairs_cut pair_64_1 <|
  setting.pairs_cut pair_64_2 <|
  setting.pairs_cut pair_64_3 <|
  setting.pairs_cut pair_64_4 <|
  DeadP.none
theorem pair_65 : PairDead 59 0 :=
  setting.pairs_cut pair_65_1 <|
  setting.pairs_cut pair_65_2 <|
  setting.pairs_cut pair_65_3 <|
  DeadP.none
theorem pair_66 : PairDead 17 0 :=
  setting.pairs_cut pair_66_1 <|
  setting.pairs_cut pair_66_2 <|
  setting.pairs_cut pair_66_3 <|
  DeadP.none
theorem pair_67 : PairDead 76 0 :=
  setting.pairs_cut pair_67_1 <|
  setting.pairs_cut pair_67_2 <|
  setting.pairs_cut pair_67_3 <|
  DeadP.none
theorem pair_68 : PairDead 232 0 :=
  setting.pairs_cut pair_68_1 <|
  setting.pairs_cut pair_68_2 <|
  setting.pairs_cut pair_68_3 <|
  DeadP.none
theorem pair_69 : PairDead 164 0 :=
  setting.pairs_cut pair_69_1 <|
  setting.pairs_cut pair_69_2 <|
  setting.pairs_cut pair_69_3 <|
  DeadP.none
theorem pair_70 : PairDead 159 0 :=
  setting.pairs_cut pair_70_1 <|
  setting.pairs_cut pair_70_2 <|
  setting.pairs_cut pair_70_3 <|
  DeadP.none
theorem pair_71 : PairDead 39 0 :=
  setting.pairs_cut pair_71_1 <|
  setting.pairs_cut pair_71_2 <|
  setting.pairs_cut pair_71_3 <|
  DeadP.none
theorem pair_72 : PairDead 109 0 :=
  setting.pairs_cut pair_72_1 <|
  setting.pairs_cut pair_72_2 <|
  setting.pairs_cut pair_72_3 <|
  DeadP.none
theorem pair_73 : PairDead 3 0 :=
  setting.pairs_cut pair_73_1 <|
  setting.pairs_cut pair_73_2 <|
  setting.pairs_cut pair_73_3 <|
  DeadP.none
theorem pair_74 : PairDead 14 0 :=
  setting.pairs_cut pair_74_1 <|
  setting.pairs_cut pair_74_2 <|
  setting.pairs_cut pair_74_3 <|
  DeadP.none
theorem pair_75 : PairDead 121 0 :=
  setting.pairs_cut pair_75_1 <|
  setting.pairs_cut pair_75_2 <|
  setting.pairs_cut pair_75_3 <|
  DeadP.none
theorem pair_76 : PairDead 214 0 :=
  setting.pairs_cut pair_76_1 <|
  setting.pairs_cut pair_76_2 <|
  setting.pairs_cut pair_76_3 <|
  DeadP.none
theorem pair_77 : PairDead 185 0 :=
  setting.pairs_cut pair_77_1 <|
  setting.pairs_cut pair_77_2 <|
  setting.pairs_cut pair_77_3 <|
  DeadP.none
theorem pair_78 : PairDead 217 0 :=
  setting.pairs_cut pair_78_1 <|
  setting.pairs_cut pair_78_2 <|
  setting.pairs_cut pair_78_3 <|
  DeadP.none
theorem pair_79 : PairDead 110 0 :=
  setting.pairs_cut pair_79_1 <|
  setting.pairs_cut pair_79_2 <|
  setting.pairs_cut pair_79_3 <|
  DeadP.none
theorem pair_80 : PairDead 99 0 :=
  setting.pairs_cut pair_80_1 <|
  setting.pairs_cut pair_80_2 <|
  setting.pairs_cut pair_80_3 <|
  DeadP.none
theorem pair_81 : PairDead 218 0 :=
  setting.pairs_cut pair_81_1 <|
  setting.pairs_cut pair_81_2 <|
  setting.pairs_cut pair_81_3 <|
  DeadP.none
theorem pair_82 : PairDead 60 0 :=
  setting.pairs_cut pair_82_1 <|
  setting.pairs_cut pair_82_2 <|
  setting.pairs_cut pair_82_3 <|
  DeadP.none
theorem pair_83 : PairDead 67 0 :=
  setting.pairs_cut pair_83_1 <|
  setting.pairs_cut pair_83_2 <|
  setting.pairs_cut pair_83_3 <|
  DeadP.none
theorem pair_84 : PairDead 122 0 :=
  setting.pairs_cut pair_84_1 <|
  setting.pairs_cut pair_84_2 <|
  setting.pairs_cut pair_84_3 <|
  DeadP.none
theorem pair_85 : PairDead 33 0 :=
  setting.pairs_cut pair_85_1 <|
  setting.pairs_cut pair_85_2 <|
  setting.pairs_cut pair_85_3 <|
  DeadP.none
theorem pair_86 : PairDead 133 0 :=
  setting.pairs_cut pair_86_1 <|
  setting.pairs_cut pair_86_2 <|
  setting.pairs_cut pair_86_3 <|
  DeadP.none
theorem pair_87 : PairDead 228 0 :=
  setting.pairs_cut pair_87_1 <|
  setting.pairs_cut pair_87_2 <|
  setting.pairs_cut pair_87_3 <|
  DeadP.none
theorem pair_88 : PairDead 224 0 :=
  setting.pairs_cut pair_88_1 <|
  setting.pairs_cut pair_88_2 <|
  DeadP.none
theorem pair_89 : PairDead 139 0 :=
  setting.pairs_cut pair_89_1 <|
  setting.pairs_cut pair_89_2 <|
  DeadP.none
theorem pair_90 : PairDead 129 0 :=
  setting.pairs_cut pair_90_1 <|
  setting.pairs_cut pair_90_2 <|
  DeadP.none
theorem pair_91 : PairDead 142 0 :=
  setting.pairs_cut pair_91_1 <|
  setting.pairs_cut pair_91_2 <|
  DeadP.none
theorem pair_92 : PairDead 130 0 :=
  setting.pairs_cut pair_92_1 <|
  setting.pairs_cut pair_92_2 <|
  DeadP.none
theorem pair_93 : PairDead 61 0 :=
  setting.pairs_cut pair_93_1 <|
  setting.pairs_cut pair_93_2 <|
  DeadP.none
theorem pair_94 : PairDead 46 0 :=
  setting.pairs_cut pair_94_1 <|
  setting.pairs_cut pair_94_2 <|
  DeadP.none
theorem pair_95 : PairDead 50 0 :=
  setting.pairs_cut pair_95_1 <|
  setting.pairs_cut pair_95_2 <|
  DeadP.none
theorem pair_96 : PairDead 70 0 :=
  setting.pairs_cut pair_96_1 <|
  setting.pairs_cut pair_96_2 <|
  DeadP.none
theorem pair_97 : PairDead 166 0 :=
  setting.pairs_cut pair_97_1 <|
  setting.pairs_cut pair_97_2 <|
  DeadP.none
theorem pair_98 : PairDead 35 0 :=
  setting.pairs_cut pair_98_1 <|
  setting.pairs_cut pair_98_2 <|
  DeadP.none
theorem pair_99 : PairDead 123 0 :=
  setting.pairs_cut pair_99_1 <|
  setting.pairs_cut pair_99_2 <|
  DeadP.none
theorem pair_100 : PairDead 160 0 :=
  setting.pairs_cut pair_100_1 <|
  setting.pairs_cut pair_100_2 <|
  DeadP.none
theorem pair_101 : PairDead 172 0 :=
  setting.pairs_cut pair_101_1 <|
  setting.pairs_cut pair_101_2 <|
  DeadP.none
theorem pair_102 : PairDead 147 0 :=
  setting.pairs_cut pair_102_1 <|
  setting.pairs_cut pair_102_2 <|
  DeadP.none
theorem pair_103 : PairDead 205 0 :=
  setting.pairs_cut pair_103_1 <|
  setting.pairs_cut pair_103_2 <|
  DeadP.none
theorem pair_104 : PairDead 1 0 :=
  setting.pairs_cut pair_104_1 <|
  setting.pairs_cut pair_104_2 <|
  DeadP.none
theorem pair_105 : PairDead 199 0 :=
  setting.pairs_cut pair_105_1 <|
  setting.pairs_cut pair_105_2 <|
  DeadP.none
theorem pair_106 : PairDead 11 0 :=
  setting.pairs_cut pair_106_1 <|
  setting.pairs_cut pair_106_2 <|
  DeadP.none
theorem pair_107 : PairDead 87 0 :=
  setting.pairs_cut pair_107_1 <|
  setting.pairs_cut pair_107_2 <|
  DeadP.none
theorem pair_108 : PairDead 208 0 :=
  setting.pairs_cut pair_108_1 <|
  setting.pairs_cut pair_108_2 <|
  DeadP.none
theorem pair_109 : PairDead 117 0 :=
  setting.pairs_cut pair_109_1 <|
  setting.pairs_cut pair_109_2 <|
  DeadP.none
theorem pair_110 : PairDead 22 0 :=
  setting.pairs_cut pair_110_1 <|
  setting.pairs_cut pair_110_2 <|
  DeadP.none
theorem pair_111 : PairDead 182 0 :=
  setting.pairs_cut pair_111_1 <|
  DeadP.none
theorem pair_112 : PairDead 227 0 :=
  setting.pairs_cut pair_112_1 <|
  DeadP.none
theorem pair_113 : PairDead 43 0 :=
  setting.pairs_cut pair_113_1 <|
  DeadP.none
theorem pair_114 : PairDead 49 0 :=
  setting.pairs_cut pair_114_1 <|
  DeadP.none
theorem pair_115 : PairDead 169 0 :=
  setting.pairs_cut pair_115_1 <|
  DeadP.none
theorem pair_116 : PairDead 188 0 :=
  setting.pairs_cut pair_116_1 <|
  DeadP.none
theorem pair_117 : PairDead 229 0 :=
  setting.pairs_cut pair_117_1 <|
  DeadP.none
theorem pair_118 : PairDead 24 0 :=
  setting.pairs_cut pair_118_1 <|
  DeadP.none

theorem triangles : ∀ r ∈ reps, TriangleDead r 15 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨tri_0, List.forall_mem_cons.2 ⟨tri_1, List.forall_mem_cons.2 ⟨tri_2, List.forall_mem_cons.2 ⟨tri_3, List.forall_mem_cons.2 ⟨tri_4, List.forall_mem_cons.2 ⟨tri_5, List.forall_mem_cons.2 ⟨tri_6, List.forall_mem_cons.2 ⟨tri_7, List.forall_mem_cons.2 ⟨tri_8, List.forall_mem_cons.2 ⟨tri_9, List.forall_mem_cons.2 ⟨tri_10, List.forall_mem_cons.2 ⟨tri_11, List.forall_mem_cons.2 ⟨tri_12, List.forall_mem_cons.2 ⟨tri_13, List.forall_mem_cons.2 ⟨tri_14, List.forall_mem_cons.2 ⟨tri_15, List.forall_mem_cons.2 ⟨tri_16, List.forall_mem_cons.2 ⟨tri_17, List.forall_mem_cons.2 ⟨tri_18, List.forall_mem_cons.2 ⟨tri_19, List.forall_mem_cons.2 ⟨tri_20, List.forall_mem_cons.2 ⟨tri_21, List.forall_mem_cons.2 ⟨tri_22, List.forall_mem_cons.2 ⟨tri_23, List.forall_mem_cons.2 ⟨tri_24, List.forall_mem_cons.2 ⟨tri_25, List.forall_mem_cons.2 ⟨tri_26, List.forall_mem_cons.2 ⟨tri_27, List.forall_mem_cons.2 ⟨tri_28, List.forall_mem_cons.2 ⟨tri_29, List.forall_mem_cons.2 ⟨tri_30, List.forall_mem_cons.2 ⟨tri_31, List.forall_mem_cons.2 ⟨tri_32, List.forall_mem_cons.2 ⟨tri_33, List.forall_mem_cons.2 ⟨tri_34, List.forall_mem_cons.2 ⟨tri_35, List.forall_mem_cons.2 ⟨tri_36, List.forall_mem_cons.2 ⟨tri_37, List.forall_mem_cons.2 ⟨tri_38, List.forall_mem_cons.2 ⟨tri_39, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem twos : ∀ r ∈ reps, TwoDead r 12 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨two_0, List.forall_mem_cons.2 ⟨two_1, List.forall_mem_cons.2 ⟨two_2, List.forall_mem_cons.2 ⟨two_3, List.forall_mem_cons.2 ⟨two_4, List.forall_mem_cons.2 ⟨two_5, List.forall_mem_cons.2 ⟨two_6, List.forall_mem_cons.2 ⟨two_7, List.forall_mem_cons.2 ⟨two_8, List.forall_mem_cons.2 ⟨two_9, List.forall_mem_cons.2 ⟨two_10, List.forall_mem_cons.2 ⟨two_11, List.forall_mem_cons.2 ⟨two_12, List.forall_mem_cons.2 ⟨two_13, List.forall_mem_cons.2 ⟨two_14, List.forall_mem_cons.2 ⟨two_15, List.forall_mem_cons.2 ⟨two_16, List.forall_mem_cons.2 ⟨two_17, List.forall_mem_cons.2 ⟨two_18, List.forall_mem_cons.2 ⟨two_19, List.forall_mem_cons.2 ⟨two_20, List.forall_mem_cons.2 ⟨two_21, List.forall_mem_cons.2 ⟨two_22, List.forall_mem_cons.2 ⟨two_23, List.forall_mem_cons.2 ⟨two_24, List.forall_mem_cons.2 ⟨two_25, List.forall_mem_cons.2 ⟨two_26, List.forall_mem_cons.2 ⟨two_27, List.forall_mem_cons.2 ⟨two_28, List.forall_mem_cons.2 ⟨two_29, List.forall_mem_cons.2 ⟨two_30, List.forall_mem_cons.2 ⟨two_31, List.forall_mem_cons.2 ⟨two_32, List.forall_mem_cons.2 ⟨two_33, List.forall_mem_cons.2 ⟨two_34, List.forall_mem_cons.2 ⟨two_35, List.forall_mem_cons.2 ⟨two_36, List.forall_mem_cons.2 ⟨two_37, List.forall_mem_cons.2 ⟨two_38, List.forall_mem_cons.2 ⟨two_39, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem threes : ∀ r ∈ reps, ThreeDead r 13 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨three_0, List.forall_mem_cons.2 ⟨three_1, List.forall_mem_cons.2 ⟨three_2, List.forall_mem_cons.2 ⟨three_3, List.forall_mem_cons.2 ⟨three_4, List.forall_mem_cons.2 ⟨three_5, List.forall_mem_cons.2 ⟨three_6, List.forall_mem_cons.2 ⟨three_7, List.forall_mem_cons.2 ⟨three_8, List.forall_mem_cons.2 ⟨three_9, List.forall_mem_cons.2 ⟨three_10, List.forall_mem_cons.2 ⟨three_11, List.forall_mem_cons.2 ⟨three_12, List.forall_mem_cons.2 ⟨three_13, List.forall_mem_cons.2 ⟨three_14, List.forall_mem_cons.2 ⟨three_15, List.forall_mem_cons.2 ⟨three_16, List.forall_mem_cons.2 ⟨three_17, List.forall_mem_cons.2 ⟨three_18, List.forall_mem_cons.2 ⟨three_19, List.forall_mem_cons.2 ⟨three_20, List.forall_mem_cons.2 ⟨three_21, List.forall_mem_cons.2 ⟨three_22, List.forall_mem_cons.2 ⟨three_23, List.forall_mem_cons.2 ⟨three_24, List.forall_mem_cons.2 ⟨three_25, List.forall_mem_cons.2 ⟨three_26, List.forall_mem_cons.2 ⟨three_27, List.forall_mem_cons.2 ⟨three_28, List.forall_mem_cons.2 ⟨three_29, List.forall_mem_cons.2 ⟨three_30, List.forall_mem_cons.2 ⟨three_31, List.forall_mem_cons.2 ⟨three_32, List.forall_mem_cons.2 ⟨three_33, List.forall_mem_cons.2 ⟨three_34, List.forall_mem_cons.2 ⟨three_35, List.forall_mem_cons.2 ⟨three_36, List.forall_mem_cons.2 ⟨three_37, List.forall_mem_cons.2 ⟨three_38, List.forall_mem_cons.2 ⟨three_39, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem fours : ∀ r ∈ reps, FourDead r 14 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨four_0, List.forall_mem_cons.2 ⟨four_1, List.forall_mem_cons.2 ⟨four_2, List.forall_mem_cons.2 ⟨four_3, List.forall_mem_cons.2 ⟨four_4, List.forall_mem_cons.2 ⟨four_5, List.forall_mem_cons.2 ⟨four_6, List.forall_mem_cons.2 ⟨four_7, List.forall_mem_cons.2 ⟨four_8, List.forall_mem_cons.2 ⟨four_9, List.forall_mem_cons.2 ⟨four_10, List.forall_mem_cons.2 ⟨four_11, List.forall_mem_cons.2 ⟨four_12, List.forall_mem_cons.2 ⟨four_13, List.forall_mem_cons.2 ⟨four_14, List.forall_mem_cons.2 ⟨four_15, List.forall_mem_cons.2 ⟨four_16, List.forall_mem_cons.2 ⟨four_17, List.forall_mem_cons.2 ⟨four_18, List.forall_mem_cons.2 ⟨four_19, List.forall_mem_cons.2 ⟨four_20, List.forall_mem_cons.2 ⟨four_21, List.forall_mem_cons.2 ⟨four_22, List.forall_mem_cons.2 ⟨four_23, List.forall_mem_cons.2 ⟨four_24, List.forall_mem_cons.2 ⟨four_25, List.forall_mem_cons.2 ⟨four_26, List.forall_mem_cons.2 ⟨four_27, List.forall_mem_cons.2 ⟨four_28, List.forall_mem_cons.2 ⟨four_29, List.forall_mem_cons.2 ⟨four_30, List.forall_mem_cons.2 ⟨four_31, List.forall_mem_cons.2 ⟨four_32, List.forall_mem_cons.2 ⟨four_33, List.forall_mem_cons.2 ⟨four_34, List.forall_mem_cons.2 ⟨four_35, List.forall_mem_cons.2 ⟨four_36, List.forall_mem_cons.2 ⟨four_37, List.forall_mem_cons.2 ⟨four_38, List.forall_mem_cons.2 ⟨four_39, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem all_pairs : ∀ r ∈ reps2, PairDead r 0 := by
  unfold reps2
  exact List.forall_mem_cons.2 ⟨pair_0, List.forall_mem_cons.2 ⟨pair_1, List.forall_mem_cons.2 ⟨pair_2, List.forall_mem_cons.2 ⟨pair_3, List.forall_mem_cons.2 ⟨pair_4, List.forall_mem_cons.2 ⟨pair_5, List.forall_mem_cons.2 ⟨pair_6, List.forall_mem_cons.2 ⟨pair_7, List.forall_mem_cons.2 ⟨pair_8, List.forall_mem_cons.2 ⟨pair_9, List.forall_mem_cons.2 ⟨pair_10, List.forall_mem_cons.2 ⟨pair_11, List.forall_mem_cons.2 ⟨pair_12, List.forall_mem_cons.2 ⟨pair_13, List.forall_mem_cons.2 ⟨pair_14, List.forall_mem_cons.2 ⟨pair_15, List.forall_mem_cons.2 ⟨pair_16, List.forall_mem_cons.2 ⟨pair_17, List.forall_mem_cons.2 ⟨pair_18, List.forall_mem_cons.2 ⟨pair_19, List.forall_mem_cons.2 ⟨pair_20, List.forall_mem_cons.2 ⟨pair_21, List.forall_mem_cons.2 ⟨pair_22, List.forall_mem_cons.2 ⟨pair_23, List.forall_mem_cons.2 ⟨pair_24, List.forall_mem_cons.2 ⟨pair_25, List.forall_mem_cons.2 ⟨pair_26, List.forall_mem_cons.2 ⟨pair_27, List.forall_mem_cons.2 ⟨pair_28, List.forall_mem_cons.2 ⟨pair_29, List.forall_mem_cons.2 ⟨pair_30, List.forall_mem_cons.2 ⟨pair_31, List.forall_mem_cons.2 ⟨pair_32, List.forall_mem_cons.2 ⟨pair_33, List.forall_mem_cons.2 ⟨pair_34, List.forall_mem_cons.2 ⟨pair_35, List.forall_mem_cons.2 ⟨pair_36, List.forall_mem_cons.2 ⟨pair_37, List.forall_mem_cons.2 ⟨pair_38, List.forall_mem_cons.2 ⟨pair_39, List.forall_mem_cons.2 ⟨pair_40, List.forall_mem_cons.2 ⟨pair_41, List.forall_mem_cons.2 ⟨pair_42, List.forall_mem_cons.2 ⟨pair_43, List.forall_mem_cons.2 ⟨pair_44, List.forall_mem_cons.2 ⟨pair_45, List.forall_mem_cons.2 ⟨pair_46, List.forall_mem_cons.2 ⟨pair_47, List.forall_mem_cons.2 ⟨pair_48, List.forall_mem_cons.2 ⟨pair_49, List.forall_mem_cons.2 ⟨pair_50, List.forall_mem_cons.2 ⟨pair_51, List.forall_mem_cons.2 ⟨pair_52, List.forall_mem_cons.2 ⟨pair_53, List.forall_mem_cons.2 ⟨pair_54, List.forall_mem_cons.2 ⟨pair_55, List.forall_mem_cons.2 ⟨pair_56, List.forall_mem_cons.2 ⟨pair_57, List.forall_mem_cons.2 ⟨pair_58, List.forall_mem_cons.2 ⟨pair_59, List.forall_mem_cons.2 ⟨pair_60, List.forall_mem_cons.2 ⟨pair_61, List.forall_mem_cons.2 ⟨pair_62, List.forall_mem_cons.2 ⟨pair_63, List.forall_mem_cons.2 ⟨pair_64, List.forall_mem_cons.2 ⟨pair_65, List.forall_mem_cons.2 ⟨pair_66, List.forall_mem_cons.2 ⟨pair_67, List.forall_mem_cons.2 ⟨pair_68, List.forall_mem_cons.2 ⟨pair_69, List.forall_mem_cons.2 ⟨pair_70, List.forall_mem_cons.2 ⟨pair_71, List.forall_mem_cons.2 ⟨pair_72, List.forall_mem_cons.2 ⟨pair_73, List.forall_mem_cons.2 ⟨pair_74, List.forall_mem_cons.2 ⟨pair_75, List.forall_mem_cons.2 ⟨pair_76, List.forall_mem_cons.2 ⟨pair_77, List.forall_mem_cons.2 ⟨pair_78, List.forall_mem_cons.2 ⟨pair_79, List.forall_mem_cons.2 ⟨pair_80, List.forall_mem_cons.2 ⟨pair_81, List.forall_mem_cons.2 ⟨pair_82, List.forall_mem_cons.2 ⟨pair_83, List.forall_mem_cons.2 ⟨pair_84, List.forall_mem_cons.2 ⟨pair_85, List.forall_mem_cons.2 ⟨pair_86, List.forall_mem_cons.2 ⟨pair_87, List.forall_mem_cons.2 ⟨pair_88, List.forall_mem_cons.2 ⟨pair_89, List.forall_mem_cons.2 ⟨pair_90, List.forall_mem_cons.2 ⟨pair_91, List.forall_mem_cons.2 ⟨pair_92, List.forall_mem_cons.2 ⟨pair_93, List.forall_mem_cons.2 ⟨pair_94, List.forall_mem_cons.2 ⟨pair_95, List.forall_mem_cons.2 ⟨pair_96, List.forall_mem_cons.2 ⟨pair_97, List.forall_mem_cons.2 ⟨pair_98, List.forall_mem_cons.2 ⟨pair_99, List.forall_mem_cons.2 ⟨pair_100, List.forall_mem_cons.2 ⟨pair_101, List.forall_mem_cons.2 ⟨pair_102, List.forall_mem_cons.2 ⟨pair_103, List.forall_mem_cons.2 ⟨pair_104, List.forall_mem_cons.2 ⟨pair_105, List.forall_mem_cons.2 ⟨pair_106, List.forall_mem_cons.2 ⟨pair_107, List.forall_mem_cons.2 ⟨pair_108, List.forall_mem_cons.2 ⟨pair_109, List.forall_mem_cons.2 ⟨pair_110, List.forall_mem_cons.2 ⟨pair_111, List.forall_mem_cons.2 ⟨pair_112, List.forall_mem_cons.2 ⟨pair_113, List.forall_mem_cons.2 ⟨pair_114, List.forall_mem_cons.2 ⟨pair_115, List.forall_mem_cons.2 ⟨pair_116, List.forall_mem_cons.2 ⟨pair_117, List.forall_mem_cons.2 ⟨pair_118, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every clique has at most 12 points. -/
theorem w12 : CliqueLe 953 sq 12 := clique_jobs setting (by decide) clique_0
/-- c ≤ 18 -/
theorem c18 : ClusterLe 953 sq 18 := cluster_jobs setting w12 (by decide) (by decide) reps_ok triangles reps2_ok all_pairs
/-- e ≤ 12 -/
theorem e12 (x : W 953) (H : Finset (W 953)) (nb : ∀ y ∈ H, (base 953 sq).Adj x y) (mu : Multi (base 953 sq) H) :
    H.card ≤ parts (base 953 sq) H + 12 :=
  excess_jobs setting w12 c18 (by decide) reps_ok (fun s hs => match s, hs with
    | 0, _ => twos | 1, _ => threes | 2, _ => fours
    | s+3, hs => absurd hs (by omega)) x H nb (Or.inl (by decide)) mu

end Copies.Q953

#print axioms Copies.Q953.w12
#print axioms Copies.Q953.c18
#print axioms Copies.Q953.e12
