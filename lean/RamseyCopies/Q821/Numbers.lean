/- q = 821: every clique has at most 13 points, every induced disjoint union of cliques at most 17 points,
   and the excess of a neighbourhood without the antipode is at most 11. -/
import RamseyCopies.Q821.S01
import RamseyCopies.Q821.S02
import RamseyCopies.Q821.S03
import RamseyCopies.Q821.S04
import RamseyCopies.Q821.S05
import RamseyCopies.Q821.S06
import RamseyCopies.Q821.S07
import RamseyCopies.Q821.S08
import RamseyCopies.Q821.S09
import RamseyCopies.Q821.S10
import RamseyCopies.Q821.S11
import RamseyCopies.Q821.S12
import RamseyCopies.Q821.S13
import RamseyCopies.Q821.S14
import RamseyCopies.Q821.S15
import RamseyCopies.Q821.S16
import RamseyCopies.Q821.S17
import RamseyCopies.Q821.S18
import RamseyCopies.Q821.S19
import RamseyCopies.Q821.S20
import RamseyCopies.Q821.S21
import RamseyCopies.Q821.S22
import RamseyCopies.Q821.S23
import RamseyCopies.Q821.S24
import RamseyCopies.Q821.S25
import RamseyCopies.Q821.S26
import RamseyCopies.Q821.S27
import RamseyCopies.Q821.S28
import RamseyCopies.Q821.S29
import RamseyCopies.Q821.S30
import RamseyCopies.Q821.S31
import RamseyCopies.Q821.S32
import RamseyCopies.Q821.S33
import RamseyCopies.Q821.S34
import RamseyCopies.Q821.S35
import RamseyCopies.Q821.S36
import RamseyCopies.Q821.S37
import RamseyCopies.Q821.S38
import RamseyCopies.Q821.S39
import RamseyCopies.Q821.S40
import RamseyCopies.Q821.S41
import RamseyCopies.Q821.S42
import RamseyCopies.Q821.S43
import RamseyCopies.Q821.S44
import RamseyCopies.Q821.S45
import RamseyCopies.Q821.S46
import RamseyCopies.Q821.S47
import RamseyCopies.Q821.S48

namespace Copies.Q821
open Copies.Double Copies.Search Copies.Wheel Finset

theorem tri_0_at_3 : TriangleDead 135 13 [3] 0 :=
  (goodT setting 135).cut tri_0_2 <|
  (goodT setting 135).cut tri_0_3 <|
  (goodT setting 135).cut tri_0_4 <|
  (goodT setting 135).stop tri_0_5
theorem tri_0_at_7 : TriangleDead 135 13 [7] 0 :=
  (goodT setting 135).cut tri_0_7 <|
  (goodT setting 135).cut tri_0_8 <|
  (goodT setting 135).cut tri_0_9 <|
  (goodT setting 135).cut tri_0_10 <|
  (goodT setting 135).stop tri_0_11
theorem tri_0_at_8 : TriangleDead 135 13 [8] 0 :=
  (goodT setting 135).cut tri_0_12 <|
  (goodT setting 135).cut tri_0_13 <|
  (goodT setting 135).stop tri_0_14
theorem tri_0_at_14 : TriangleDead 135 13 [14] 0 :=
  (goodT setting 135).cut tri_0_16 <|
  (goodT setting 135).cut tri_0_17 <|
  (goodT setting 135).stop tri_0_18
theorem tri_0_at_17 : TriangleDead 135 13 [17] 0 :=
  (goodT setting 135).cut tri_0_20 <|
  (goodT setting 135).cut tri_0_21 <|
  (goodT setting 135).cut tri_0_22 <|
  (goodT setting 135).cut tri_0_23 <|
  (goodT setting 135).stop tri_0_24
theorem tri_0_at_20 : TriangleDead 135 13 [20] 0 :=
  (goodT setting 135).cut tri_0_26 <|
  (goodT setting 135).cut tri_0_27 <|
  (goodT setting 135).cut tri_0_28 <|
  (goodT setting 135).cut tri_0_29 <|
  (goodT setting 135).stop tri_0_30
theorem tri_0_at_21 : TriangleDead 135 13 [21] 0 :=
  (goodT setting 135).cut tri_0_31 <|
  (goodT setting 135).cut tri_0_32 <|
  (goodT setting 135).stop tri_0_33
theorem tri_0_at_22 : TriangleDead 135 13 [22] 0 :=
  (goodT setting 135).cut tri_0_34 <|
  (goodT setting 135).cut tri_0_35 <|
  (goodT setting 135).cut tri_0_36 <|
  (goodT setting 135).stop tri_0_37
theorem tri_0_at_31 : TriangleDead 135 13 [31] 0 :=
  (goodT setting 135).cut tri_0_39 <|
  (goodT setting 135).cut tri_0_40 <|
  (goodT setting 135).cut tri_0_41 <|
  (goodT setting 135).stop tri_0_42
theorem tri_0_at_37 : TriangleDead 135 13 [37] 0 :=
  (goodT setting 135).cut tri_0_44 <|
  (goodT setting 135).cut tri_0_45 <|
  (goodT setting 135).cut tri_0_46 <|
  (goodT setting 135).stop tri_0_47
theorem tri_0_at_38 : TriangleDead 135 13 [38] 0 :=
  (goodT setting 135).cut tri_0_48 <|
  (goodT setting 135).cut tri_0_49 <|
  (goodT setting 135).stop tri_0_50
theorem tri_0_at_39 : TriangleDead 135 13 [39] 0 :=
  (goodT setting 135).cut tri_0_51 <|
  (goodT setting 135).cut tri_0_52 <|
  (goodT setting 135).stop tri_0_53
theorem tri_0_at_46 : TriangleDead 135 13 [46] 0 :=
  (goodT setting 135).cut tri_0_55 <|
  (goodT setting 135).cut tri_0_56 <|
  (goodT setting 135).stop tri_0_57
theorem tri_0_at_49 : TriangleDead 135 13 [49] 0 :=
  (goodT setting 135).cut tri_0_59 <|
  (goodT setting 135).cut tri_0_60 <|
  (goodT setting 135).cut tri_0_61 <|
  (goodT setting 135).stop tri_0_62
theorem tri_0_at_51 : TriangleDead 135 13 [51] 0 :=
  (goodT setting 135).cut tri_0_64 <|
  (goodT setting 135).cut tri_0_65 <|
  (goodT setting 135).cut tri_0_66 <|
  (goodT setting 135).stop tri_0_67
theorem tri_0_at_53 : TriangleDead 135 13 [53] 0 :=
  (goodT setting 135).cut tri_0_69 <|
  (goodT setting 135).cut tri_0_70 <|
  (goodT setting 135).cut tri_0_71 <|
  (goodT setting 135).stop tri_0_72
theorem tri_0_at_60 : TriangleDead 135 13 [60] 0 :=
  (goodT setting 135).cut tri_0_74 <|
  (goodT setting 135).cut tri_0_75 <|
  (goodT setting 135).stop tri_0_76
theorem tri_0_at_64 : TriangleDead 135 13 [64] 0 :=
  (goodT setting 135).cut tri_0_78 <|
  (goodT setting 135).cut tri_0_79 <|
  (goodT setting 135).cut tri_0_80 <|
  (goodT setting 135).stop tri_0_81
theorem tri_0_at_71 : TriangleDead 135 13 [71] 0 :=
  (goodT setting 135).cut tri_0_83 <|
  (goodT setting 135).cut tri_0_84 <|
  (goodT setting 135).cut tri_0_85 <|
  (goodT setting 135).stop tri_0_86
theorem tri_0_at_75 : TriangleDead 135 13 [75] 0 :=
  (goodT setting 135).cut tri_0_88 <|
  (goodT setting 135).cut tri_0_89 <|
  (goodT setting 135).cut tri_0_90 <|
  (goodT setting 135).cut tri_0_91 <|
  (goodT setting 135).stop tri_0_92
theorem tri_0_at_82 : TriangleDead 135 13 [82] 0 :=
  (goodT setting 135).cut tri_0_94 <|
  (goodT setting 135).cut tri_0_95 <|
  (goodT setting 135).cut tri_0_96 <|
  (goodT setting 135).stop tri_0_97
theorem tri_0_at_84 : TriangleDead 135 13 [84] 0 :=
  (goodT setting 135).cut tri_0_99 <|
  (goodT setting 135).cut tri_0_100 <|
  (goodT setting 135).stop tri_0_101
theorem tri_0_at_86 : TriangleDead 135 13 [86] 0 :=
  (goodT setting 135).cut tri_0_103 <|
  (goodT setting 135).stop tri_0_104
theorem second_0_at_89_then : SecondDead 135 [89] 13 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [89])).cut second_0_1 <|
  (goodG setting ((triangle 135).state 10 410 [89])).cut second_0_2 <|
  (goodG setting ((triangle 135).state 10 410 [89])).stop second_0_3
theorem tri_0_at_89 : TriangleDead 135 13 [89] 0 :=
  (goodT setting 135).cut tri_0_106 <|
  (goodT setting 135).cut tri_0_107 <|
  (goodT setting 135).cut tri_0_108 <|
  openT setting second_0_at_89_then
theorem tri_0_at_96 : TriangleDead 135 13 [96] 0 :=
  (goodT setting 135).cut tri_0_110 <|
  (goodT setting 135).cut tri_0_111 <|
  (goodT setting 135).stop tri_0_112
theorem tri_0_at_97 : TriangleDead 135 13 [97] 0 :=
  (goodT setting 135).cut tri_0_113 <|
  (goodT setting 135).cut tri_0_114 <|
  (goodT setting 135).stop tri_0_115
theorem tri_0_at_98 : TriangleDead 135 13 [98] 0 :=
  (goodT setting 135).cut tri_0_116 <|
  (goodT setting 135).cut tri_0_117 <|
  (goodT setting 135).stop tri_0_118
theorem second_0_at_104_then : SecondDead 135 [104] 13 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [104])).cut second_0_4 <|
  (goodG setting ((triangle 135).state 10 410 [104])).cut second_0_5 <|
  (goodG setting ((triangle 135).state 10 410 [104])).stop second_0_6
theorem tri_0_at_104 : TriangleDead 135 13 [104] 0 :=
  (goodT setting 135).cut tri_0_120 <|
  (goodT setting 135).cut tri_0_121 <|
  openT setting second_0_at_104_then
theorem tri_0_at_113 : TriangleDead 135 13 [113] 0 :=
  (goodT setting 135).cut tri_0_123 <|
  (goodT setting 135).cut tri_0_124 <|
  (goodT setting 135).cut tri_0_125 <|
  (goodT setting 135).stop tri_0_126
theorem tri_0_at_114 : TriangleDead 135 13 [114] 0 :=
  (goodT setting 135).cut tri_0_127 <|
  (goodT setting 135).cut tri_0_128 <|
  (goodT setting 135).stop tri_0_129
theorem tri_0_at_115 : TriangleDead 135 13 [115] 0 :=
  (goodT setting 135).cut tri_0_130 <|
  (goodT setting 135).cut tri_0_131 <|
  (goodT setting 135).stop tri_0_132
theorem tri_0_at_118 : TriangleDead 135 13 [118] 0 :=
  (goodT setting 135).cut tri_0_134 <|
  (goodT setting 135).cut tri_0_135 <|
  (goodT setting 135).stop tri_0_136
theorem tri_0_at_121 : TriangleDead 135 13 [121] 0 :=
  (goodT setting 135).cut tri_0_138 <|
  (goodT setting 135).cut tri_0_139 <|
  (goodT setting 135).stop tri_0_140
theorem tri_0_at_127 : TriangleDead 135 13 [127] 0 :=
  (goodT setting 135).cut tri_0_142 <|
  (goodT setting 135).stop tri_0_143
theorem tri_0_at_128 : TriangleDead 135 13 [128] 0 :=
  (goodT setting 135).cut tri_0_144 <|
  (goodT setting 135).cut tri_0_145 <|
  (goodT setting 135).stop tri_0_146
theorem tri_0_at_132 : TriangleDead 135 13 [132] 0 :=
  (goodT setting 135).cut tri_0_148 <|
  (goodT setting 135).cut tri_0_149 <|
  (goodT setting 135).stop tri_0_150
theorem tri_0_at_139 : TriangleDead 135 13 [139] 0 :=
  (goodT setting 135).cut tri_0_152 <|
  (goodT setting 135).stop tri_0_153
theorem tri_0_at_149 : TriangleDead 135 13 [149] 0 :=
  (goodT setting 135).cut tri_0_155 <|
  (goodT setting 135).cut tri_0_156 <|
  (goodT setting 135).stop tri_0_157
theorem tri_0_at_150 : TriangleDead 135 13 [150] 0 :=
  (goodT setting 135).cut tri_0_158 <|
  (goodT setting 135).cut tri_0_159 <|
  (goodT setting 135).stop tri_0_160
theorem tri_0_at_151 : TriangleDead 135 13 [151] 0 :=
  (goodT setting 135).cut tri_0_161 <|
  (goodT setting 135).stop tri_0_162
theorem tri_0_at_152 : TriangleDead 135 13 [152] 0 :=
  (goodT setting 135).cut tri_0_163 <|
  (goodT setting 135).stop tri_0_164
theorem tri_0_at_155 : TriangleDead 135 13 [155] 0 :=
  (goodT setting 135).cut tri_0_166 <|
  (goodT setting 135).cut tri_0_167 <|
  (goodT setting 135).stop tri_0_168
theorem tri_0_at_156 : TriangleDead 135 13 [156] 0 :=
  (goodT setting 135).cut tri_0_169 <|
  (goodT setting 135).cut tri_0_170 <|
  (goodT setting 135).stop tri_0_171
theorem tri_0_at_160 : TriangleDead 135 13 [160] 0 :=
  (goodT setting 135).cut tri_0_173 <|
  (goodT setting 135).cut tri_0_174 <|
  (goodT setting 135).stop tri_0_175
theorem tri_0_at_162 : TriangleDead 135 13 [162] 0 :=
  (goodT setting 135).cut tri_0_177 <|
  (goodT setting 135).stop tri_0_178
theorem tri_0_at_165 : TriangleDead 135 13 [165] 0 :=
  (goodT setting 135).cut tri_0_180 <|
  (goodT setting 135).stop tri_0_181
theorem tri_0_at_166 : TriangleDead 135 13 [166] 0 :=
  (goodT setting 135).cut tri_0_182 <|
  (goodT setting 135).cut tri_0_183 <|
  (goodT setting 135).stop tri_0_184
theorem tri_0_at_169 : TriangleDead 135 13 [169] 0 :=
  (goodT setting 135).cut tri_0_186 <|
  (goodT setting 135).cut tri_0_187 <|
  (goodT setting 135).stop tri_0_188
theorem tri_0_at_175 : TriangleDead 135 13 [175] 0 :=
  (goodT setting 135).cut tri_0_190 <|
  (goodT setting 135).stop tri_0_191
theorem second_0_at_181_then : SecondDead 135 [181] 13 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [181])).cut second_0_7 <|
  (goodG setting ((triangle 135).state 10 410 [181])).cut second_0_8 <|
  (goodG setting ((triangle 135).state 10 410 [181])).stop second_0_9
theorem tri_0_at_181 : TriangleDead 135 13 [181] 0 :=
  (goodT setting 135).cut tri_0_193 <|
  (goodT setting 135).cut tri_0_194 <|
  openT setting second_0_at_181_then
theorem tri_0_at_188 : TriangleDead 135 13 [188] 0 :=
  (goodT setting 135).cut tri_0_196 <|
  (goodT setting 135).stop tri_0_197
theorem tri_0_at_201 : TriangleDead 135 13 [201] 0 :=
  (goodT setting 135).cut tri_0_199 <|
  (goodT setting 135).stop tri_0_200
theorem second_0_at_206_then : SecondDead 135 [206] 13 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [206])).cut second_0_10 <|
  (goodG setting ((triangle 135).state 10 410 [206])).cut second_0_11 <|
  (goodG setting ((triangle 135).state 10 410 [206])).stop second_0_12
theorem tri_0_at_206 : TriangleDead 135 13 [206] 0 :=
  (goodT setting 135).cut tri_0_202 <|
  (goodT setting 135).cut tri_0_203 <|
  openT setting second_0_at_206_then
theorem tri_0_at_209 : TriangleDead 135 13 [209] 0 :=
  (goodT setting 135).cut tri_0_205 <|
  (goodT setting 135).cut tri_0_206 <|
  (goodT setting 135).stop tri_0_207
theorem tri_0_at_213 : TriangleDead 135 13 [213] 0 :=
  (goodT setting 135).cut tri_0_209 <|
  (goodT setting 135).stop tri_0_210
theorem tri_0_at_233 : TriangleDead 135 13 [233] 0 :=
  (goodT setting 135).cut tri_0_212 <|
  (goodT setting 135).stop tri_0_213
theorem tri_0_at_234 : TriangleDead 135 13 [234] 0 :=
  (goodT setting 135).cut tri_0_214 <|
  (goodT setting 135).cut tri_0_215 <|
  (goodT setting 135).stop tri_0_216
theorem tri_0_at_241 : TriangleDead 135 13 [241] 0 :=
  (goodT setting 135).cut tri_0_218 <|
  (goodT setting 135).stop tri_0_219
theorem tri_0_at_242 : TriangleDead 135 13 [242] 0 :=
  (goodT setting 135).cut tri_0_220 <|
  (goodT setting 135).stop tri_0_221
theorem tri_0_at_250 : TriangleDead 135 13 [250] 0 :=
  (goodT setting 135).cut tri_0_223 <|
  (goodT setting 135).stop tri_0_224
theorem tri_0_at_259 : TriangleDead 135 13 [259] 0 :=
  (goodT setting 135).cut tri_0_226 <|
  (goodT setting 135).stop tri_0_227
theorem tri_0_at_261 : TriangleDead 135 13 [261] 0 :=
  (goodT setting 135).cut tri_0_229 <|
  (goodT setting 135).stop tri_0_230
theorem second_0_at_263_then : SecondDead 135 [263] 13 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [263])).cut second_0_13 <|
  (goodG setting ((triangle 135).state 10 410 [263])).cut second_0_14 <|
  (goodG setting ((triangle 135).state 10 410 [263])).stop second_0_15
theorem tri_0_at_263 : TriangleDead 135 13 [263] 0 :=
  (goodT setting 135).cut tri_0_232 <|
  openT setting second_0_at_263_then
theorem tri_0_at_295 : TriangleDead 135 13 [295] 0 :=
  (goodT setting 135).cut tri_0_237 <|
  (goodT setting 135).stop tri_0_238
theorem tri_0_at_306 : TriangleDead 135 13 [306] 0 :=
  (goodT setting 135).cut tri_0_242 <|
  (goodT setting 135).stop tri_0_243
theorem tri_0_at_321 : TriangleDead 135 13 [321] 0 :=
  (goodT setting 135).cut tri_0_246 <|
  (goodT setting 135).stop tri_0_247
theorem rest_0_then : RestDead 135 [] 14 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_1 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_2 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_3 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_4 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_5 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_6 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_7 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_8 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_9 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_10 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_11 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_12 <|
  (goodG setting ((triangle 135).state 10 410 [])).rest rest_0_13 <|
  DeadR.none
theorem second_0_then : SecondDead 135 [] 14 [] 0 :=
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_16 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_17 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_18 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_19 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_20 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_21 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_22 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_23 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_24 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_25 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_26 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_27 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_28 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_29 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_30 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_31 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_32 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_33 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_34 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_35 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_36 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_37 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_38 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_39 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_40 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_41 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_42 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_43 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_44 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_45 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_46 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_47 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_48 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_49 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_50 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_51 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_52 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_53 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_54 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_55 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_56 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_57 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_58 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_59 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_60 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_61 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_62 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_63 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_64 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_65 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_66 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_67 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_68 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_69 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_70 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_71 <|
  (goodG setting ((triangle 135).state 10 410 [])).cut second_0_72 <|
  openG rest_0_then
theorem tri_0 : TriangleDead 135 14 [] 0 :=
  (goodT setting 135).cut tri_0_1 <|
  (goodT setting 135).point (path := []) tri_0_at_3 <|
  (goodT setting 135).cut tri_0_6 <|
  (goodT setting 135).point (path := []) tri_0_at_7 <|
  (goodT setting 135).point (path := []) tri_0_at_8 <|
  (goodT setting 135).cut tri_0_15 <|
  (goodT setting 135).point (path := []) tri_0_at_14 <|
  (goodT setting 135).cut tri_0_19 <|
  (goodT setting 135).point (path := []) tri_0_at_17 <|
  (goodT setting 135).cut tri_0_25 <|
  (goodT setting 135).point (path := []) tri_0_at_20 <|
  (goodT setting 135).point (path := []) tri_0_at_21 <|
  (goodT setting 135).point (path := []) tri_0_at_22 <|
  (goodT setting 135).cut tri_0_38 <|
  (goodT setting 135).point (path := []) tri_0_at_31 <|
  (goodT setting 135).cut tri_0_43 <|
  (goodT setting 135).point (path := []) tri_0_at_37 <|
  (goodT setting 135).point (path := []) tri_0_at_38 <|
  (goodT setting 135).point (path := []) tri_0_at_39 <|
  (goodT setting 135).cut tri_0_54 <|
  (goodT setting 135).point (path := []) tri_0_at_46 <|
  (goodT setting 135).cut tri_0_58 <|
  (goodT setting 135).point (path := []) tri_0_at_49 <|
  (goodT setting 135).cut tri_0_63 <|
  (goodT setting 135).point (path := []) tri_0_at_51 <|
  (goodT setting 135).cut tri_0_68 <|
  (goodT setting 135).point (path := []) tri_0_at_53 <|
  (goodT setting 135).cut tri_0_73 <|
  (goodT setting 135).point (path := []) tri_0_at_60 <|
  (goodT setting 135).cut tri_0_77 <|
  (goodT setting 135).point (path := []) tri_0_at_64 <|
  (goodT setting 135).cut tri_0_82 <|
  (goodT setting 135).point (path := []) tri_0_at_71 <|
  (goodT setting 135).cut tri_0_87 <|
  (goodT setting 135).point (path := []) tri_0_at_75 <|
  (goodT setting 135).cut tri_0_93 <|
  (goodT setting 135).point (path := []) tri_0_at_82 <|
  (goodT setting 135).cut tri_0_98 <|
  (goodT setting 135).point (path := []) tri_0_at_84 <|
  (goodT setting 135).cut tri_0_102 <|
  (goodT setting 135).point (path := []) tri_0_at_86 <|
  (goodT setting 135).cut tri_0_105 <|
  (goodT setting 135).point (path := []) tri_0_at_89 <|
  (goodT setting 135).cut tri_0_109 <|
  (goodT setting 135).point (path := []) tri_0_at_96 <|
  (goodT setting 135).point (path := []) tri_0_at_97 <|
  (goodT setting 135).point (path := []) tri_0_at_98 <|
  (goodT setting 135).cut tri_0_119 <|
  (goodT setting 135).point (path := []) tri_0_at_104 <|
  (goodT setting 135).cut tri_0_122 <|
  (goodT setting 135).point (path := []) tri_0_at_113 <|
  (goodT setting 135).point (path := []) tri_0_at_114 <|
  (goodT setting 135).point (path := []) tri_0_at_115 <|
  (goodT setting 135).cut tri_0_133 <|
  (goodT setting 135).point (path := []) tri_0_at_118 <|
  (goodT setting 135).cut tri_0_137 <|
  (goodT setting 135).point (path := []) tri_0_at_121 <|
  (goodT setting 135).cut tri_0_141 <|
  (goodT setting 135).point (path := []) tri_0_at_127 <|
  (goodT setting 135).point (path := []) tri_0_at_128 <|
  (goodT setting 135).cut tri_0_147 <|
  (goodT setting 135).point (path := []) tri_0_at_132 <|
  (goodT setting 135).cut tri_0_151 <|
  (goodT setting 135).point (path := []) tri_0_at_139 <|
  (goodT setting 135).cut tri_0_154 <|
  (goodT setting 135).point (path := []) tri_0_at_149 <|
  (goodT setting 135).point (path := []) tri_0_at_150 <|
  (goodT setting 135).point (path := []) tri_0_at_151 <|
  (goodT setting 135).point (path := []) tri_0_at_152 <|
  (goodT setting 135).cut tri_0_165 <|
  (goodT setting 135).point (path := []) tri_0_at_155 <|
  (goodT setting 135).point (path := []) tri_0_at_156 <|
  (goodT setting 135).cut tri_0_172 <|
  (goodT setting 135).point (path := []) tri_0_at_160 <|
  (goodT setting 135).cut tri_0_176 <|
  (goodT setting 135).point (path := []) tri_0_at_162 <|
  (goodT setting 135).cut tri_0_179 <|
  (goodT setting 135).point (path := []) tri_0_at_165 <|
  (goodT setting 135).point (path := []) tri_0_at_166 <|
  (goodT setting 135).cut tri_0_185 <|
  (goodT setting 135).point (path := []) tri_0_at_169 <|
  (goodT setting 135).cut tri_0_189 <|
  (goodT setting 135).point (path := []) tri_0_at_175 <|
  (goodT setting 135).cut tri_0_192 <|
  (goodT setting 135).point (path := []) tri_0_at_181 <|
  (goodT setting 135).cut tri_0_195 <|
  (goodT setting 135).point (path := []) tri_0_at_188 <|
  (goodT setting 135).cut tri_0_198 <|
  (goodT setting 135).point (path := []) tri_0_at_201 <|
  (goodT setting 135).cut tri_0_201 <|
  (goodT setting 135).point (path := []) tri_0_at_206 <|
  (goodT setting 135).cut tri_0_204 <|
  (goodT setting 135).point (path := []) tri_0_at_209 <|
  (goodT setting 135).cut tri_0_208 <|
  (goodT setting 135).point (path := []) tri_0_at_213 <|
  (goodT setting 135).cut tri_0_211 <|
  (goodT setting 135).point (path := []) tri_0_at_233 <|
  (goodT setting 135).point (path := []) tri_0_at_234 <|
  (goodT setting 135).cut tri_0_217 <|
  (goodT setting 135).point (path := []) tri_0_at_241 <|
  (goodT setting 135).point (path := []) tri_0_at_242 <|
  (goodT setting 135).cut tri_0_222 <|
  (goodT setting 135).point (path := []) tri_0_at_250 <|
  (goodT setting 135).cut tri_0_225 <|
  (goodT setting 135).point (path := []) tri_0_at_259 <|
  (goodT setting 135).cut tri_0_228 <|
  (goodT setting 135).point (path := []) tri_0_at_261 <|
  (goodT setting 135).cut tri_0_231 <|
  (goodT setting 135).point (path := []) tri_0_at_263 <|
  (goodT setting 135).cut tri_0_233 <|
  (goodT setting 135).cut tri_0_234 <|
  (goodT setting 135).cut tri_0_235 <|
  (goodT setting 135).cut tri_0_236 <|
  (goodT setting 135).point (path := []) tri_0_at_295 <|
  (goodT setting 135).cut tri_0_239 <|
  (goodT setting 135).cut tri_0_240 <|
  (goodT setting 135).cut tri_0_241 <|
  (goodT setting 135).point (path := []) tri_0_at_306 <|
  (goodT setting 135).cut tri_0_244 <|
  (goodT setting 135).cut tri_0_245 <|
  (goodT setting 135).point (path := []) tri_0_at_321 <|
  (goodT setting 135).cut tri_0_248 <|
  (goodT setting 135).cut tri_0_249 <|
  (goodT setting 135).cut tri_0_250 <|
  (goodT setting 135).cut tri_0_251 <|
  (goodT setting 135).cut tri_0_252 <|
  (goodT setting 135).cut tri_0_253 <|
  (goodT setting 135).cut tri_0_254 <|
  (goodT setting 135).cut tri_0_255 <|
  (goodT setting 135).cut tri_0_256 <|
  (goodT setting 135).cut tri_0_257 <|
  (goodT setting 135).cut tri_0_258 <|
  (goodT setting 135).cut tri_0_259 <|
  (goodT setting 135).cut tri_0_260 <|
  (goodT setting 135).cut tri_0_261 <|
  (goodT setting 135).cut tri_0_262 <|
  (goodT setting 135).cut tri_0_263 <|
  (goodT setting 135).cut tri_0_264 <|
  (goodT setting 135).cut tri_0_265 <|
  (goodT setting 135).cut tri_0_266 <|
  (goodT setting 135).cut tri_0_267 <|
  (goodT setting 135).cut tri_0_268 <|
  (goodT setting 135).cut tri_0_269 <|
  (goodT setting 135).cut tri_0_270 <|
  openT setting second_0_then
theorem tri_1_at_8 : TriangleDead 59 13 [8] 0 :=
  (goodT setting 59).cut tri_1_2 <|
  (goodT setting 59).cut tri_1_3 <|
  (goodT setting 59).stop tri_1_4
theorem tri_1_at_12 : TriangleDead 59 13 [12] 0 :=
  (goodT setting 59).cut tri_1_6 <|
  (goodT setting 59).cut tri_1_7 <|
  (goodT setting 59).stop tri_1_8
theorem tri_1_at_15 : TriangleDead 59 13 [15] 0 :=
  (goodT setting 59).cut tri_1_10 <|
  (goodT setting 59).cut tri_1_11 <|
  (goodT setting 59).cut tri_1_12 <|
  (goodT setting 59).stop tri_1_13
theorem tri_1_at_16 : TriangleDead 59 13 [16] 0 :=
  (goodT setting 59).cut tri_1_14 <|
  (goodT setting 59).cut tri_1_15 <|
  (goodT setting 59).stop tri_1_16
theorem tri_1_at_19 : TriangleDead 59 13 [19] 0 :=
  (goodT setting 59).cut tri_1_18 <|
  (goodT setting 59).cut tri_1_19 <|
  (goodT setting 59).stop tri_1_20
theorem tri_1_at_20 : TriangleDead 59 13 [20] 0 :=
  (goodT setting 59).cut tri_1_21 <|
  (goodT setting 59).cut tri_1_22 <|
  (goodT setting 59).stop tri_1_23
theorem tri_1_at_21 : TriangleDead 59 13 [21] 0 :=
  (goodT setting 59).cut tri_1_24 <|
  (goodT setting 59).cut tri_1_25 <|
  (goodT setting 59).stop tri_1_26
theorem tri_1_at_22 : TriangleDead 59 13 [22] 0 :=
  (goodT setting 59).cut tri_1_27 <|
  (goodT setting 59).cut tri_1_28 <|
  (goodT setting 59).stop tri_1_29
theorem tri_1_at_25 : TriangleDead 59 13 [25] 0 :=
  (goodT setting 59).cut tri_1_31 <|
  (goodT setting 59).cut tri_1_32 <|
  (goodT setting 59).stop tri_1_33
theorem tri_1_at_34 : TriangleDead 59 13 [34] 0 :=
  (goodT setting 59).cut tri_1_35 <|
  (goodT setting 59).cut tri_1_36 <|
  (goodT setting 59).stop tri_1_37
theorem tri_1_at_37 : TriangleDead 59 13 [37] 0 :=
  (goodT setting 59).cut tri_1_39 <|
  (goodT setting 59).cut tri_1_40 <|
  (goodT setting 59).stop tri_1_41
theorem tri_1_at_38 : TriangleDead 59 13 [38] 0 :=
  (goodT setting 59).cut tri_1_42 <|
  (goodT setting 59).cut tri_1_43 <|
  (goodT setting 59).stop tri_1_44
theorem tri_1_at_39 : TriangleDead 59 13 [39] 0 :=
  (goodT setting 59).cut tri_1_45 <|
  (goodT setting 59).cut tri_1_46 <|
  (goodT setting 59).stop tri_1_47
theorem tri_1_at_40 : TriangleDead 59 13 [40] 0 :=
  (goodT setting 59).cut tri_1_48 <|
  (goodT setting 59).cut tri_1_49 <|
  (goodT setting 59).stop tri_1_50
theorem tri_1_at_44 : TriangleDead 59 13 [44] 0 :=
  (goodT setting 59).cut tri_1_52 <|
  (goodT setting 59).cut tri_1_53 <|
  (goodT setting 59).stop tri_1_54
theorem tri_1_at_66 : TriangleDead 59 13 [66] 0 :=
  (goodT setting 59).cut tri_1_57 <|
  (goodT setting 59).stop tri_1_58
theorem tri_1_at_74 : TriangleDead 59 13 [74] 0 :=
  (goodT setting 59).cut tri_1_61 <|
  (goodT setting 59).cut tri_1_62 <|
  (goodT setting 59).stop tri_1_63
theorem tri_1_at_78 : TriangleDead 59 13 [78] 0 :=
  (goodT setting 59).cut tri_1_65 <|
  (goodT setting 59).cut tri_1_66 <|
  (goodT setting 59).stop tri_1_67
theorem tri_1_at_80 : TriangleDead 59 13 [80] 0 :=
  (goodT setting 59).cut tri_1_69 <|
  (goodT setting 59).stop tri_1_70
theorem tri_1_at_81 : TriangleDead 59 13 [81] 0 :=
  (goodT setting 59).cut tri_1_71 <|
  (goodT setting 59).cut tri_1_72 <|
  (goodT setting 59).stop tri_1_73
theorem tri_1_at_84 : TriangleDead 59 13 [84] 0 :=
  (goodT setting 59).cut tri_1_75 <|
  (goodT setting 59).cut tri_1_76 <|
  (goodT setting 59).stop tri_1_77
theorem tri_1_at_96 : TriangleDead 59 13 [96] 0 :=
  (goodT setting 59).cut tri_1_80 <|
  (goodT setting 59).stop tri_1_81
theorem tri_1_at_97 : TriangleDead 59 13 [97] 0 :=
  (goodT setting 59).cut tri_1_82 <|
  (goodT setting 59).stop tri_1_83
theorem tri_1_at_106 : TriangleDead 59 13 [106] 0 :=
  (goodT setting 59).cut tri_1_86 <|
  (goodT setting 59).cut tri_1_87 <|
  (goodT setting 59).stop tri_1_88
theorem tri_1_at_118 : TriangleDead 59 13 [118] 0 :=
  (goodT setting 59).cut tri_1_90 <|
  (goodT setting 59).cut tri_1_91 <|
  (goodT setting 59).stop tri_1_92
theorem tri_1_at_127 : TriangleDead 59 13 [127] 0 :=
  (goodT setting 59).cut tri_1_94 <|
  (goodT setting 59).stop tri_1_95
theorem tri_1_at_130 : TriangleDead 59 13 [130] 0 :=
  (goodT setting 59).cut tri_1_97 <|
  (goodT setting 59).stop tri_1_98
theorem tri_1_at_132 : TriangleDead 59 13 [132] 0 :=
  (goodT setting 59).cut tri_1_100 <|
  (goodT setting 59).stop tri_1_101
theorem tri_1_at_141 : TriangleDead 59 13 [141] 0 :=
  (goodT setting 59).cut tri_1_103 <|
  (goodT setting 59).stop tri_1_104
theorem tri_1_at_177 : TriangleDead 59 13 [177] 0 :=
  (goodT setting 59).cut tri_1_109 <|
  (goodT setting 59).stop tri_1_110
theorem tri_1_at_183 : TriangleDead 59 13 [183] 0 :=
  (goodT setting 59).cut tri_1_112 <|
  (goodT setting 59).stop tri_1_113
theorem tri_1_at_185 : TriangleDead 59 13 [185] 0 :=
  (goodT setting 59).cut tri_1_115 <|
  (goodT setting 59).cut tri_1_116 <|
  (goodT setting 59).stop tri_1_117
theorem tri_1_at_255 : TriangleDead 59 13 [255] 0 :=
  (goodT setting 59).cut tri_1_135 <|
  (goodT setting 59).stop tri_1_136
theorem second_1_then_47 : SecondDead 59 [] 13 [47] 0 :=
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_14 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_15 <|
  (goodG setting ((triangle 59).state 10 410 [])).stop second_1_16
theorem rest_1_then : RestDead 59 [] 14 [] 0 :=
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_1 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_2 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_3 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_4 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_5 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_6 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_7 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_8 <|
  (goodG setting ((triangle 59).state 10 410 [])).rest rest_1_9 <|
  DeadR.none
theorem second_1_then : SecondDead 59 [] 14 [] 0 :=
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_1 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_2 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_3 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_4 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_5 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_6 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_7 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_8 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_9 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_10 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_11 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_12 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_13 <|
  (goodG setting ((triangle 59).state 10 410 [])).point (path := []) second_1_then_47 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_17 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_18 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_19 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_20 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_21 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_22 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_23 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_24 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_25 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_26 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_27 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_28 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_29 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_30 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_31 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_32 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_33 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_34 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_35 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_36 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_37 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_38 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_39 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_40 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_41 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_42 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_43 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_44 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_45 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_46 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_47 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_48 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_49 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_50 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_51 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_52 <|
  (goodG setting ((triangle 59).state 10 410 [])).cut second_1_53 <|
  openG rest_1_then
theorem tri_1 : TriangleDead 59 14 [] 0 :=
  (goodT setting 59).cut tri_1_1 <|
  (goodT setting 59).point (path := []) tri_1_at_8 <|
  (goodT setting 59).cut tri_1_5 <|
  (goodT setting 59).point (path := []) tri_1_at_12 <|
  (goodT setting 59).cut tri_1_9 <|
  (goodT setting 59).point (path := []) tri_1_at_15 <|
  (goodT setting 59).point (path := []) tri_1_at_16 <|
  (goodT setting 59).cut tri_1_17 <|
  (goodT setting 59).point (path := []) tri_1_at_19 <|
  (goodT setting 59).point (path := []) tri_1_at_20 <|
  (goodT setting 59).point (path := []) tri_1_at_21 <|
  (goodT setting 59).point (path := []) tri_1_at_22 <|
  (goodT setting 59).cut tri_1_30 <|
  (goodT setting 59).point (path := []) tri_1_at_25 <|
  (goodT setting 59).cut tri_1_34 <|
  (goodT setting 59).point (path := []) tri_1_at_34 <|
  (goodT setting 59).cut tri_1_38 <|
  (goodT setting 59).point (path := []) tri_1_at_37 <|
  (goodT setting 59).point (path := []) tri_1_at_38 <|
  (goodT setting 59).point (path := []) tri_1_at_39 <|
  (goodT setting 59).point (path := []) tri_1_at_40 <|
  (goodT setting 59).cut tri_1_51 <|
  (goodT setting 59).point (path := []) tri_1_at_44 <|
  (goodT setting 59).cut tri_1_55 <|
  (goodT setting 59).cut tri_1_56 <|
  (goodT setting 59).point (path := []) tri_1_at_66 <|
  (goodT setting 59).cut tri_1_59 <|
  (goodT setting 59).cut tri_1_60 <|
  (goodT setting 59).point (path := []) tri_1_at_74 <|
  (goodT setting 59).cut tri_1_64 <|
  (goodT setting 59).point (path := []) tri_1_at_78 <|
  (goodT setting 59).cut tri_1_68 <|
  (goodT setting 59).point (path := []) tri_1_at_80 <|
  (goodT setting 59).point (path := []) tri_1_at_81 <|
  (goodT setting 59).cut tri_1_74 <|
  (goodT setting 59).point (path := []) tri_1_at_84 <|
  (goodT setting 59).cut tri_1_78 <|
  (goodT setting 59).cut tri_1_79 <|
  (goodT setting 59).point (path := []) tri_1_at_96 <|
  (goodT setting 59).point (path := []) tri_1_at_97 <|
  (goodT setting 59).cut tri_1_84 <|
  (goodT setting 59).cut tri_1_85 <|
  (goodT setting 59).point (path := []) tri_1_at_106 <|
  (goodT setting 59).cut tri_1_89 <|
  (goodT setting 59).point (path := []) tri_1_at_118 <|
  (goodT setting 59).cut tri_1_93 <|
  (goodT setting 59).point (path := []) tri_1_at_127 <|
  (goodT setting 59).cut tri_1_96 <|
  (goodT setting 59).point (path := []) tri_1_at_130 <|
  (goodT setting 59).cut tri_1_99 <|
  (goodT setting 59).point (path := []) tri_1_at_132 <|
  (goodT setting 59).cut tri_1_102 <|
  (goodT setting 59).point (path := []) tri_1_at_141 <|
  (goodT setting 59).cut tri_1_105 <|
  (goodT setting 59).cut tri_1_106 <|
  (goodT setting 59).cut tri_1_107 <|
  (goodT setting 59).cut tri_1_108 <|
  (goodT setting 59).point (path := []) tri_1_at_177 <|
  (goodT setting 59).cut tri_1_111 <|
  (goodT setting 59).point (path := []) tri_1_at_183 <|
  (goodT setting 59).cut tri_1_114 <|
  (goodT setting 59).point (path := []) tri_1_at_185 <|
  (goodT setting 59).cut tri_1_118 <|
  (goodT setting 59).cut tri_1_119 <|
  (goodT setting 59).cut tri_1_120 <|
  (goodT setting 59).cut tri_1_121 <|
  (goodT setting 59).cut tri_1_122 <|
  (goodT setting 59).cut tri_1_123 <|
  (goodT setting 59).cut tri_1_124 <|
  (goodT setting 59).cut tri_1_125 <|
  (goodT setting 59).cut tri_1_126 <|
  (goodT setting 59).cut tri_1_127 <|
  (goodT setting 59).cut tri_1_128 <|
  (goodT setting 59).cut tri_1_129 <|
  (goodT setting 59).cut tri_1_130 <|
  (goodT setting 59).cut tri_1_131 <|
  (goodT setting 59).cut tri_1_132 <|
  (goodT setting 59).cut tri_1_133 <|
  (goodT setting 59).cut tri_1_134 <|
  (goodT setting 59).point (path := []) tri_1_at_255 <|
  (goodT setting 59).cut tri_1_137 <|
  (goodT setting 59).cut tri_1_138 <|
  (goodT setting 59).cut tri_1_139 <|
  (goodT setting 59).cut tri_1_140 <|
  (goodT setting 59).cut tri_1_141 <|
  (goodT setting 59).cut tri_1_142 <|
  (goodT setting 59).cut tri_1_143 <|
  (goodT setting 59).cut tri_1_144 <|
  (goodT setting 59).cut tri_1_145 <|
  (goodT setting 59).cut tri_1_146 <|
  (goodT setting 59).cut tri_1_147 <|
  (goodT setting 59).cut tri_1_148 <|
  (goodT setting 59).cut tri_1_149 <|
  (goodT setting 59).cut tri_1_150 <|
  (goodT setting 59).cut tri_1_151 <|
  (goodT setting 59).cut tri_1_152 <|
  (goodT setting 59).cut tri_1_153 <|
  (goodT setting 59).cut tri_1_154 <|
  (goodT setting 59).cut tri_1_155 <|
  (goodT setting 59).cut tri_1_156 <|
  (goodT setting 59).cut tri_1_157 <|
  (goodT setting 59).cut tri_1_158 <|
  (goodT setting 59).cut tri_1_159 <|
  (goodT setting 59).cut tri_1_160 <|
  (goodT setting 59).cut tri_1_161 <|
  (goodT setting 59).cut tri_1_162 <|
  (goodT setting 59).cut tri_1_163 <|
  (goodT setting 59).cut tri_1_164 <|
  (goodT setting 59).cut tri_1_165 <|
  (goodT setting 59).cut tri_1_166 <|
  (goodT setting 59).cut tri_1_167 <|
  (goodT setting 59).cut tri_1_168 <|
  (goodT setting 59).cut tri_1_169 <|
  (goodT setting 59).cut tri_1_170 <|
  (goodT setting 59).cut tri_1_171 <|
  (goodT setting 59).cut tri_1_172 <|
  openT setting second_1_then
theorem tri_2_at_16 : TriangleDead 31 13 [16] 0 :=
  (goodT setting 31).cut tri_2_4 <|
  (goodT setting 31).cut tri_2_5 <|
  (goodT setting 31).stop tri_2_6
theorem tri_2_at_84 : TriangleDead 31 13 [84] 0 :=
  (goodT setting 31).cut tri_2_23 <|
  (goodT setting 31).stop tri_2_24
theorem tri_2_at_166 : TriangleDead 31 13 [166] 0 :=
  (goodT setting 31).cut tri_2_37 <|
  (goodT setting 31).stop tri_2_38
theorem tri_2_at_175 : TriangleDead 31 13 [175] 0 :=
  (goodT setting 31).cut tri_2_40 <|
  (goodT setting 31).stop tri_2_41
theorem tri_2_at_177 : TriangleDead 31 13 [177] 0 :=
  (goodT setting 31).cut tri_2_43 <|
  (goodT setting 31).stop tri_2_44
theorem tri_2_at_245 : TriangleDead 31 13 [245] 0 :=
  (goodT setting 31).cut tri_2_58 <|
  (goodT setting 31).stop tri_2_59
theorem tri_2_at_297 : TriangleDead 31 13 [297] 0 :=
  (goodT setting 31).cut tri_2_71 <|
  (goodT setting 31).stop tri_2_72
theorem second_2_at_306_then : SecondDead 31 [306] 13 [] 0 :=
  (goodG setting ((triangle 31).state 10 410 [306])).cut second_2_1 <|
  (goodG setting ((triangle 31).state 10 410 [306])).cut second_2_2 <|
  (goodG setting ((triangle 31).state 10 410 [306])).stop second_2_3
theorem tri_2_at_306 : TriangleDead 31 13 [306] 0 :=
  (goodT setting 31).cut tri_2_74 <|
  openT setting second_2_at_306_then
theorem rest_2_then : RestDead 31 [] 14 [] 0 :=
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_1 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_2 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_3 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_4 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_5 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_6 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_7 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_8 <|
  (goodG setting ((triangle 31).state 10 410 [])).rest rest_2_9 <|
  DeadR.none
theorem second_2_then : SecondDead 31 [] 14 [] 0 :=
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_4 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_5 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_6 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_7 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_8 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_9 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_10 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_11 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_12 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_13 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_14 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_15 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_16 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_17 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_18 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_19 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_20 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_21 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_22 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_23 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_24 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_25 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_26 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_27 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_28 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_29 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_30 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_31 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_32 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_33 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_34 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_35 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_36 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_37 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_38 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_39 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_40 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_41 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_42 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_43 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_44 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_45 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_46 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_47 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_48 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_49 <|
  (goodG setting ((triangle 31).state 10 410 [])).cut second_2_50 <|
  openG rest_2_then
theorem tri_2 : TriangleDead 31 14 [] 0 :=
  (goodT setting 31).cut tri_2_1 <|
  (goodT setting 31).cut tri_2_2 <|
  (goodT setting 31).cut tri_2_3 <|
  (goodT setting 31).point (path := []) tri_2_at_16 <|
  (goodT setting 31).cut tri_2_7 <|
  (goodT setting 31).cut tri_2_8 <|
  (goodT setting 31).cut tri_2_9 <|
  (goodT setting 31).cut tri_2_10 <|
  (goodT setting 31).cut tri_2_11 <|
  (goodT setting 31).cut tri_2_12 <|
  (goodT setting 31).cut tri_2_13 <|
  (goodT setting 31).cut tri_2_14 <|
  (goodT setting 31).cut tri_2_15 <|
  (goodT setting 31).cut tri_2_16 <|
  (goodT setting 31).cut tri_2_17 <|
  (goodT setting 31).cut tri_2_18 <|
  (goodT setting 31).cut tri_2_19 <|
  (goodT setting 31).cut tri_2_20 <|
  (goodT setting 31).cut tri_2_21 <|
  (goodT setting 31).cut tri_2_22 <|
  (goodT setting 31).point (path := []) tri_2_at_84 <|
  (goodT setting 31).cut tri_2_25 <|
  (goodT setting 31).cut tri_2_26 <|
  (goodT setting 31).cut tri_2_27 <|
  (goodT setting 31).cut tri_2_28 <|
  (goodT setting 31).cut tri_2_29 <|
  (goodT setting 31).cut tri_2_30 <|
  (goodT setting 31).cut tri_2_31 <|
  (goodT setting 31).cut tri_2_32 <|
  (goodT setting 31).cut tri_2_33 <|
  (goodT setting 31).cut tri_2_34 <|
  (goodT setting 31).cut tri_2_35 <|
  (goodT setting 31).cut tri_2_36 <|
  (goodT setting 31).point (path := []) tri_2_at_166 <|
  (goodT setting 31).cut tri_2_39 <|
  (goodT setting 31).point (path := []) tri_2_at_175 <|
  (goodT setting 31).cut tri_2_42 <|
  (goodT setting 31).point (path := []) tri_2_at_177 <|
  (goodT setting 31).cut tri_2_45 <|
  (goodT setting 31).cut tri_2_46 <|
  (goodT setting 31).cut tri_2_47 <|
  (goodT setting 31).cut tri_2_48 <|
  (goodT setting 31).cut tri_2_49 <|
  (goodT setting 31).cut tri_2_50 <|
  (goodT setting 31).cut tri_2_51 <|
  (goodT setting 31).cut tri_2_52 <|
  (goodT setting 31).cut tri_2_53 <|
  (goodT setting 31).cut tri_2_54 <|
  (goodT setting 31).cut tri_2_55 <|
  (goodT setting 31).cut tri_2_56 <|
  (goodT setting 31).cut tri_2_57 <|
  (goodT setting 31).point (path := []) tri_2_at_245 <|
  (goodT setting 31).cut tri_2_60 <|
  (goodT setting 31).cut tri_2_61 <|
  (goodT setting 31).cut tri_2_62 <|
  (goodT setting 31).cut tri_2_63 <|
  (goodT setting 31).cut tri_2_64 <|
  (goodT setting 31).cut tri_2_65 <|
  (goodT setting 31).cut tri_2_66 <|
  (goodT setting 31).cut tri_2_67 <|
  (goodT setting 31).cut tri_2_68 <|
  (goodT setting 31).cut tri_2_69 <|
  (goodT setting 31).cut tri_2_70 <|
  (goodT setting 31).point (path := []) tri_2_at_297 <|
  (goodT setting 31).cut tri_2_73 <|
  (goodT setting 31).point (path := []) tri_2_at_306 <|
  (goodT setting 31).cut tri_2_75 <|
  (goodT setting 31).cut tri_2_76 <|
  (goodT setting 31).cut tri_2_77 <|
  (goodT setting 31).cut tri_2_78 <|
  (goodT setting 31).cut tri_2_79 <|
  (goodT setting 31).cut tri_2_80 <|
  (goodT setting 31).cut tri_2_81 <|
  (goodT setting 31).cut tri_2_82 <|
  (goodT setting 31).cut tri_2_83 <|
  (goodT setting 31).cut tri_2_84 <|
  (goodT setting 31).cut tri_2_85 <|
  (goodT setting 31).cut tri_2_86 <|
  (goodT setting 31).cut tri_2_87 <|
  (goodT setting 31).cut tri_2_88 <|
  (goodT setting 31).cut tri_2_89 <|
  (goodT setting 31).cut tri_2_90 <|
  (goodT setting 31).cut tri_2_91 <|
  (goodT setting 31).cut tri_2_92 <|
  openT setting second_2_then
theorem tri_3_at_254 : TriangleDead 34 13 [254] 0 :=
  (goodT setting 34).cut tri_3_40 <|
  (goodT setting 34).stop tri_3_41
theorem rest_3_then : RestDead 34 [] 14 [] 0 :=
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_1 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_2 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_3 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_4 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_5 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_6 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_7 <|
  (goodG setting ((triangle 34).state 10 410 [])).rest rest_3_8 <|
  DeadR.none
theorem second_3_then : SecondDead 34 [] 14 [] 0 :=
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_1 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_2 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_3 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_4 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_5 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_6 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_7 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_8 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_9 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_10 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_11 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_12 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_13 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_14 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_15 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_16 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_17 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_18 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_19 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_20 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_21 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_22 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_23 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_24 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_25 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_26 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_27 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_28 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_29 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_30 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_31 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_32 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_33 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_34 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_35 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_36 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_37 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_38 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_39 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_40 <|
  (goodG setting ((triangle 34).state 10 410 [])).cut second_3_41 <|
  openG rest_3_then
theorem tri_3 : TriangleDead 34 14 [] 0 :=
  (goodT setting 34).cut tri_3_1 <|
  (goodT setting 34).cut tri_3_2 <|
  (goodT setting 34).cut tri_3_3 <|
  (goodT setting 34).cut tri_3_4 <|
  (goodT setting 34).cut tri_3_5 <|
  (goodT setting 34).cut tri_3_6 <|
  (goodT setting 34).cut tri_3_7 <|
  (goodT setting 34).cut tri_3_8 <|
  (goodT setting 34).cut tri_3_9 <|
  (goodT setting 34).cut tri_3_10 <|
  (goodT setting 34).cut tri_3_11 <|
  (goodT setting 34).cut tri_3_12 <|
  (goodT setting 34).cut tri_3_13 <|
  (goodT setting 34).cut tri_3_14 <|
  (goodT setting 34).cut tri_3_15 <|
  (goodT setting 34).cut tri_3_16 <|
  (goodT setting 34).cut tri_3_17 <|
  (goodT setting 34).cut tri_3_18 <|
  (goodT setting 34).cut tri_3_19 <|
  (goodT setting 34).cut tri_3_20 <|
  (goodT setting 34).cut tri_3_21 <|
  (goodT setting 34).cut tri_3_22 <|
  (goodT setting 34).cut tri_3_23 <|
  (goodT setting 34).cut tri_3_24 <|
  (goodT setting 34).cut tri_3_25 <|
  (goodT setting 34).cut tri_3_26 <|
  (goodT setting 34).cut tri_3_27 <|
  (goodT setting 34).cut tri_3_28 <|
  (goodT setting 34).cut tri_3_29 <|
  (goodT setting 34).cut tri_3_30 <|
  (goodT setting 34).cut tri_3_31 <|
  (goodT setting 34).cut tri_3_32 <|
  (goodT setting 34).cut tri_3_33 <|
  (goodT setting 34).cut tri_3_34 <|
  (goodT setting 34).cut tri_3_35 <|
  (goodT setting 34).cut tri_3_36 <|
  (goodT setting 34).cut tri_3_37 <|
  (goodT setting 34).cut tri_3_38 <|
  (goodT setting 34).cut tri_3_39 <|
  (goodT setting 34).point (path := []) tri_3_at_254 <|
  (goodT setting 34).cut tri_3_42 <|
  (goodT setting 34).cut tri_3_43 <|
  (goodT setting 34).cut tri_3_44 <|
  (goodT setting 34).cut tri_3_45 <|
  (goodT setting 34).cut tri_3_46 <|
  (goodT setting 34).cut tri_3_47 <|
  (goodT setting 34).cut tri_3_48 <|
  (goodT setting 34).cut tri_3_49 <|
  (goodT setting 34).cut tri_3_50 <|
  (goodT setting 34).cut tri_3_51 <|
  (goodT setting 34).cut tri_3_52 <|
  (goodT setting 34).cut tri_3_53 <|
  (goodT setting 34).cut tri_3_54 <|
  (goodT setting 34).cut tri_3_55 <|
  (goodT setting 34).cut tri_3_56 <|
  (goodT setting 34).cut tri_3_57 <|
  (goodT setting 34).cut tri_3_58 <|
  (goodT setting 34).cut tri_3_59 <|
  openT setting second_3_then
theorem rest_4_then : RestDead 15 [] 14 [] 0 :=
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_1 <|
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_2 <|
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_3 <|
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_4 <|
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_5 <|
  (goodG setting ((triangle 15).state 10 410 [])).rest rest_4_6 <|
  DeadR.none
theorem second_4_then : SecondDead 15 [] 14 [] 0 :=
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_1 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_2 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_3 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_4 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_5 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_6 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_7 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_8 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_9 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_10 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_11 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_12 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_13 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_14 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_15 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_16 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_17 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_18 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_19 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_20 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_21 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_22 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_23 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_24 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_25 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_26 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_27 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_28 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_29 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_30 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_31 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_32 <|
  (goodG setting ((triangle 15).state 10 410 [])).cut second_4_33 <|
  openG rest_4_then
theorem tri_4 : TriangleDead 15 14 [] 0 :=
  (goodT setting 15).cut tri_4_1 <|
  (goodT setting 15).cut tri_4_2 <|
  (goodT setting 15).cut tri_4_3 <|
  (goodT setting 15).cut tri_4_4 <|
  (goodT setting 15).cut tri_4_5 <|
  (goodT setting 15).cut tri_4_6 <|
  (goodT setting 15).cut tri_4_7 <|
  (goodT setting 15).cut tri_4_8 <|
  (goodT setting 15).cut tri_4_9 <|
  (goodT setting 15).cut tri_4_10 <|
  (goodT setting 15).cut tri_4_11 <|
  (goodT setting 15).cut tri_4_12 <|
  (goodT setting 15).cut tri_4_13 <|
  (goodT setting 15).cut tri_4_14 <|
  (goodT setting 15).cut tri_4_15 <|
  (goodT setting 15).cut tri_4_16 <|
  (goodT setting 15).cut tri_4_17 <|
  (goodT setting 15).cut tri_4_18 <|
  (goodT setting 15).cut tri_4_19 <|
  (goodT setting 15).cut tri_4_20 <|
  (goodT setting 15).cut tri_4_21 <|
  (goodT setting 15).cut tri_4_22 <|
  (goodT setting 15).cut tri_4_23 <|
  (goodT setting 15).cut tri_4_24 <|
  (goodT setting 15).cut tri_4_25 <|
  (goodT setting 15).cut tri_4_26 <|
  (goodT setting 15).cut tri_4_27 <|
  (goodT setting 15).cut tri_4_28 <|
  (goodT setting 15).cut tri_4_29 <|
  (goodT setting 15).cut tri_4_30 <|
  (goodT setting 15).cut tri_4_31 <|
  (goodT setting 15).cut tri_4_32 <|
  (goodT setting 15).cut tri_4_33 <|
  (goodT setting 15).cut tri_4_34 <|
  openT setting second_4_then
theorem rest_5_then : RestDead 17 [] 14 [] 0 :=
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_1 <|
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_2 <|
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_3 <|
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_4 <|
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_5 <|
  (goodG setting ((triangle 17).state 10 410 [])).rest rest_5_6 <|
  DeadR.none
theorem second_5_then : SecondDead 17 [] 14 [] 0 :=
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_1 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_2 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_3 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_4 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_5 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_6 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_7 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_8 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_9 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_10 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_11 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_12 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_13 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_14 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_15 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_16 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_17 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_18 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_19 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_20 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_21 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_22 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_23 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_24 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_25 <|
  (goodG setting ((triangle 17).state 10 410 [])).cut second_5_26 <|
  openG rest_5_then
theorem tri_5 : TriangleDead 17 14 [] 0 :=
  (goodT setting 17).cut tri_5_1 <|
  (goodT setting 17).cut tri_5_2 <|
  (goodT setting 17).cut tri_5_3 <|
  (goodT setting 17).cut tri_5_4 <|
  (goodT setting 17).cut tri_5_5 <|
  (goodT setting 17).cut tri_5_6 <|
  (goodT setting 17).cut tri_5_7 <|
  (goodT setting 17).cut tri_5_8 <|
  (goodT setting 17).cut tri_5_9 <|
  (goodT setting 17).cut tri_5_10 <|
  (goodT setting 17).cut tri_5_11 <|
  (goodT setting 17).cut tri_5_12 <|
  (goodT setting 17).cut tri_5_13 <|
  (goodT setting 17).cut tri_5_14 <|
  (goodT setting 17).cut tri_5_15 <|
  (goodT setting 17).cut tri_5_16 <|
  (goodT setting 17).cut tri_5_17 <|
  (goodT setting 17).cut tri_5_18 <|
  (goodT setting 17).cut tri_5_19 <|
  (goodT setting 17).cut tri_5_20 <|
  openT setting second_5_then
theorem rest_6_then : RestDead 126 [] 14 [] 0 :=
  (goodG setting ((triangle 126).state 10 410 [])).rest rest_6_1 <|
  (goodG setting ((triangle 126).state 10 410 [])).rest rest_6_2 <|
  DeadR.none
theorem second_6_then : SecondDead 126 [] 14 [] 0 :=
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_1 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_2 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_3 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_4 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_5 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_6 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_7 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_8 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_9 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_10 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_11 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_12 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_13 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_14 <|
  (goodG setting ((triangle 126).state 10 410 [])).cut second_6_15 <|
  openG rest_6_then
theorem tri_6 : TriangleDead 126 14 [] 0 :=
  (goodT setting 126).cut tri_6_1 <|
  (goodT setting 126).cut tri_6_2 <|
  (goodT setting 126).cut tri_6_3 <|
  (goodT setting 126).cut tri_6_4 <|
  (goodT setting 126).cut tri_6_5 <|
  (goodT setting 126).cut tri_6_6 <|
  (goodT setting 126).cut tri_6_7 <|
  (goodT setting 126).cut tri_6_8 <|
  (goodT setting 126).cut tri_6_9 <|
  (goodT setting 126).cut tri_6_10 <|
  (goodT setting 126).cut tri_6_11 <|
  (goodT setting 126).cut tri_6_12 <|
  openT setting second_6_then
theorem rest_7_then : RestDead 37 [] 14 [] 0 :=
  (goodG setting ((triangle 37).state 10 410 [])).rest rest_7_1 <|
  (goodG setting ((triangle 37).state 10 410 [])).rest rest_7_2 <|
  (goodG setting ((triangle 37).state 10 410 [])).rest rest_7_3 <|
  (goodG setting ((triangle 37).state 10 410 [])).rest rest_7_4 <|
  DeadR.none
theorem second_7_then : SecondDead 37 [] 14 [] 0 :=
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_1 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_2 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_3 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_4 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_5 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_6 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_7 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_8 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_9 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_10 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_11 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_12 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_13 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_14 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_15 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_16 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_17 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_18 <|
  (goodG setting ((triangle 37).state 10 410 [])).cut second_7_19 <|
  openG rest_7_then
theorem tri_7 : TriangleDead 37 14 [] 0 :=
  (goodT setting 37).cut tri_7_1 <|
  (goodT setting 37).cut tri_7_2 <|
  (goodT setting 37).cut tri_7_3 <|
  (goodT setting 37).cut tri_7_4 <|
  (goodT setting 37).cut tri_7_5 <|
  (goodT setting 37).cut tri_7_6 <|
  (goodT setting 37).cut tri_7_7 <|
  (goodT setting 37).cut tri_7_8 <|
  openT setting second_7_then
theorem rest_8_then : RestDead 25 [] 14 [] 0 :=
  (goodG setting ((triangle 25).state 10 410 [])).rest rest_8_1 <|
  (goodG setting ((triangle 25).state 10 410 [])).rest rest_8_2 <|
  (goodG setting ((triangle 25).state 10 410 [])).rest rest_8_3 <|
  (goodG setting ((triangle 25).state 10 410 [])).rest rest_8_4 <|
  DeadR.none
theorem second_8_then : SecondDead 25 [] 14 [] 0 :=
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_1 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_2 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_3 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_4 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_5 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_6 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_7 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_8 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_9 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_10 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_11 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_12 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_13 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_14 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_15 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_16 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_17 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_18 <|
  (goodG setting ((triangle 25).state 10 410 [])).cut second_8_19 <|
  openG rest_8_then
theorem tri_8 : TriangleDead 25 14 [] 0 :=
  (goodT setting 25).cut tri_8_1 <|
  (goodT setting 25).cut tri_8_2 <|
  (goodT setting 25).cut tri_8_3 <|
  (goodT setting 25).cut tri_8_4 <|
  openT setting second_8_then
theorem rest_9_then : RestDead 14 [] 14 [] 0 :=
  (goodG setting ((triangle 14).state 10 410 [])).rest rest_9_1 <|
  (goodG setting ((triangle 14).state 10 410 [])).rest rest_9_2 <|
  (goodG setting ((triangle 14).state 10 410 [])).rest rest_9_3 <|
  DeadR.none
theorem second_9_then : SecondDead 14 [] 14 [] 0 :=
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_1 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_2 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_3 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_4 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_5 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_6 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_7 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_8 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_9 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_10 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_11 <|
  (goodG setting ((triangle 14).state 10 410 [])).cut second_9_12 <|
  openG rest_9_then
theorem tri_9 : TriangleDead 14 14 [] 0 :=
  (goodT setting 14).cut tri_9_1 <|
  (goodT setting 14).cut tri_9_2 <|
  (goodT setting 14).cut tri_9_3 <|
  openT setting second_9_then
theorem rest_10_then : RestDead 7 [] 14 [] 0 :=
  (goodG setting ((triangle 7).state 10 410 [])).rest rest_10_1 <|
  (goodG setting ((triangle 7).state 10 410 [])).rest rest_10_2 <|
  (goodG setting ((triangle 7).state 10 410 [])).rest rest_10_3 <|
  DeadR.none
theorem second_10_then : SecondDead 7 [] 14 [] 0 :=
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_1 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_2 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_3 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_4 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_5 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_6 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_7 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_8 <|
  (goodG setting ((triangle 7).state 10 410 [])).cut second_10_9 <|
  openG rest_10_then
theorem tri_10 : TriangleDead 7 14 [] 0 :=
  (goodT setting 7).cut tri_10_1 <|
  (goodT setting 7).cut tri_10_2 <|
  openT setting second_10_then
theorem second_11_then : SecondDead 38 [] 14 [] 0 :=
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_1 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_2 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_3 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_4 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_5 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_6 <|
  (goodG setting ((triangle 38).state 10 410 [])).cut second_11_7 <|
  (goodG setting ((triangle 38).state 10 410 [])).stop second_11_8
theorem tri_11 : TriangleDead 38 14 [] 0 :=
  (goodT setting 38).cut tri_11_1 <|
  openT setting second_11_then
theorem rest_12_then : RestDead 89 [] 14 [] 0 :=
  (goodG setting ((triangle 89).state 10 410 [])).rest rest_12_1 <|
  (goodG setting ((triangle 89).state 10 410 [])).rest rest_12_2 <|
  DeadR.none
theorem second_12_then : SecondDead 89 [] 14 [] 0 :=
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_1 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_2 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_3 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_4 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_5 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_6 <|
  (goodG setting ((triangle 89).state 10 410 [])).cut second_12_7 <|
  openG rest_12_then
theorem tri_12 : TriangleDead 89 14 [] 0 :=
  (goodT setting 89).cut tri_12_1 <|
  openT setting second_12_then
theorem second_13_then : SecondDead 8 [] 14 [] 0 :=
  (goodG setting ((triangle 8).state 10 410 [])).cut second_13_1 <|
  (goodG setting ((triangle 8).state 10 410 [])).cut second_13_2 <|
  (goodG setting ((triangle 8).state 10 410 [])).cut second_13_3 <|
  (goodG setting ((triangle 8).state 10 410 [])).cut second_13_4 <|
  (goodG setting ((triangle 8).state 10 410 [])).stop second_13_5
theorem tri_13 : TriangleDead 8 14 [] 0 :=
  (goodT setting 8).cut tri_13_1 <|
  openT setting second_13_then
theorem second_14_then : SecondDead 60 [] 14 [] 0 :=
  (goodG setting ((triangle 60).state 10 410 [])).cut second_14_1 <|
  (goodG setting ((triangle 60).state 10 410 [])).cut second_14_2 <|
  (goodG setting ((triangle 60).state 10 410 [])).cut second_14_3 <|
  (goodG setting ((triangle 60).state 10 410 [])).cut second_14_4 <|
  (goodG setting ((triangle 60).state 10 410 [])).stop second_14_5
theorem tri_14 : TriangleDead 60 14 [] 0 :=
  (goodT setting 60).cut tri_14_1 <|
  openT setting second_14_then
theorem second_15_then : SecondDead 64 [] 14 [] 0 :=
  (goodG setting ((triangle 64).state 10 410 [])).cut second_15_1 <|
  (goodG setting ((triangle 64).state 10 410 [])).cut second_15_2 <|
  (goodG setting ((triangle 64).state 10 410 [])).cut second_15_3 <|
  (goodG setting ((triangle 64).state 10 410 [])).stop second_15_4
theorem tri_15 : TriangleDead 64 14 [] 0 :=
  (goodT setting 64).cut tri_15_1 <|
  openT setting second_15_then
theorem second_16_then : SecondDead 160 [] 14 [] 0 :=
  (goodG setting ((triangle 160).state 10 410 [])).cut second_16_1 <|
  (goodG setting ((triangle 160).state 10 410 [])).cut second_16_2 <|
  (goodG setting ((triangle 160).state 10 410 [])).stop second_16_3
theorem tri_16 : TriangleDead 160 14 [] 0 :=
  (goodT setting 160).cut tri_16_1 <|
  openT setting second_16_then
theorem tri_17 : TriangleDead 127 14 [] 0 :=
  (goodT setting 127).cut tri_17_1 <|
  (goodT setting 127).stop tri_17_2
theorem second_18_then : SecondDead 30 [] 14 [] 0 :=
  (goodG setting ((triangle 30).state 10 410 [])).cut second_18_1 <|
  (goodG setting ((triangle 30).state 10 410 [])).cut second_18_2 <|
  (goodG setting ((triangle 30).state 10 410 [])).stop second_18_3
theorem tri_18 : TriangleDead 30 14 [] 0 :=
  (goodT setting 30).cut tri_18_1 <|
  openT setting second_18_then
theorem tri_19 : TriangleDead 141 14 [] 0 :=
  (goodT setting 141).cut tri_19_1 <|
  (goodT setting 141).stop tri_19_2
theorem tri_20 : TriangleDead 82 14 [] 0 :=
  (goodT setting 82).cut tri_20_1 <|
  (goodT setting 82).stop tri_20_2
theorem tri_21 : TriangleDead 98 14 [] 0 :=
  (goodT setting 98).cut tri_21_1 <|
  (goodT setting 98).stop tri_21_2
theorem tri_22 : TriangleDead 20 14 [] 0 :=
  (goodT setting 20).cut tri_22_1 <|
  (goodT setting 20).stop tri_22_2
theorem tri_23 : TriangleDead 51 14 [] 0 :=
  (goodT setting 51).cut tri_23_1 <|
  (goodT setting 51).stop tri_23_2
theorem tri_24 : TriangleDead 183 14 [] 0 :=
  (goodT setting 183).cut tri_24_1 <|
  (goodT setting 183).stop tri_24_2
theorem tri_25 : TriangleDead 19 14 [] 0 :=
  (goodT setting 19).cut tri_25_1 <|
  (goodT setting 19).stop tri_25_2
theorem tri_26 : TriangleDead 3 14 [] 0 :=
  (goodT setting 3).cut tri_26_1 <|
  (goodT setting 3).stop tri_26_2
theorem tri_27 : TriangleDead 104 14 [] 0 :=
  (goodT setting 104).cut tri_27_1 <|
  (goodT setting 104).stop tri_27_2
theorem tri_28 : TriangleDead 53 14 [] 0 :=
  (goodT setting 53).cut tri_28_1 <|
  (goodT setting 53).stop tri_28_2
theorem tri_29 : TriangleDead 12 14 [] 0 :=
  (goodT setting 12).cut tri_29_1 <|
  (goodT setting 12).stop tri_29_2
theorem tri_30 : TriangleDead 97 14 [] 0 :=
  (goodT setting 97).cut tri_30_1 <|
  (goodT setting 97).stop tri_30_2
theorem tri_31 : TriangleDead 39 14 [] 0 :=
  (goodT setting 39).cut tri_31_1 <|
  (goodT setting 39).stop tri_31_2
theorem tri_32 : TriangleDead 4 14 [] 0 :=
  (goodT setting 4).cut tri_32_1 <|
  (goodT setting 4).stop tri_32_2
theorem tri_33 : TriangleDead 16 14 [] 0 :=
  (goodT setting 16).cut tri_33_1 <|
  (goodT setting 16).stop tri_33_2
theorem two_0 : TwoDead 135 11 [] 0 :=
  (goodA setting 0 7 135).cut two_0_1 <|
  (goodA setting 0 7 135).cut two_0_2 <|
  (goodA setting 0 7 135).cut two_0_3 <|
  (goodA setting 0 7 135).cut two_0_4 <|
  (goodA setting 0 7 135).cut two_0_5 <|
  (goodA setting 0 7 135).cut two_0_6 <|
  (goodA setting 0 7 135).cut two_0_7 <|
  (goodA setting 0 7 135).cut two_0_8 <|
  (goodA setting 0 7 135).stop two_0_9
theorem two_1 : TwoDead 59 11 [] 0 :=
  (goodA setting 0 7 59).cut two_1_1 <|
  (goodA setting 0 7 59).cut two_1_2 <|
  (goodA setting 0 7 59).cut two_1_3 <|
  (goodA setting 0 7 59).cut two_1_4 <|
  (goodA setting 0 7 59).cut two_1_5 <|
  (goodA setting 0 7 59).cut two_1_6 <|
  (goodA setting 0 7 59).cut two_1_7 <|
  (goodA setting 0 7 59).stop two_1_8
theorem two_2 : TwoDead 31 11 [] 0 :=
  (goodA setting 0 7 31).cut two_2_1 <|
  (goodA setting 0 7 31).cut two_2_2 <|
  (goodA setting 0 7 31).cut two_2_3 <|
  (goodA setting 0 7 31).stop two_2_4
theorem two_3 : TwoDead 34 11 [] 0 :=
  (goodA setting 0 7 34).cut two_3_1 <|
  (goodA setting 0 7 34).cut two_3_2 <|
  (goodA setting 0 7 34).cut two_3_3 <|
  (goodA setting 0 7 34).stop two_3_4
theorem two_4 : TwoDead 15 11 [] 0 :=
  (goodA setting 0 7 15).cut two_4_1 <|
  (goodA setting 0 7 15).stop two_4_2
theorem two_5 : TwoDead 17 11 [] 0 :=
  (goodA setting 0 7 17).cut two_5_1 <|
  (goodA setting 0 7 17).stop two_5_2
theorem two_6 : TwoDead 126 11 [] 0 :=
  (goodA setting 0 7 126).cut two_6_1 <|
  (goodA setting 0 7 126).cut two_6_2 <|
  (goodA setting 0 7 126).stop two_6_3
theorem two_7 : TwoDead 37 11 [] 0 :=
  (goodA setting 0 7 37).cut two_7_1 <|
  (goodA setting 0 7 37).stop two_7_2
theorem two_8 : TwoDead 25 11 [] 0 :=
  (goodA setting 0 7 25).cut two_8_1 <|
  (goodA setting 0 7 25).stop two_8_2
theorem two_9 : TwoDead 14 11 [] 0 :=
  (goodA setting 0 7 14).cut two_9_1 <|
  (goodA setting 0 7 14).stop two_9_2
theorem two_10 : TwoDead 7 11 [] 0 :=
  (goodA setting 0 7 7).cut two_10_1 <|
  (goodA setting 0 7 7).stop two_10_2
theorem two_11 : TwoDead 38 11 [] 0 :=
  (goodA setting 0 7 38).cut two_11_1 <|
  (goodA setting 0 7 38).stop two_11_2
theorem two_12 : TwoDead 89 11 [] 0 :=
  (goodA setting 0 7 89).cut two_12_1 <|
  (goodA setting 0 7 89).stop two_12_2
theorem two_13 : TwoDead 8 11 [] 0 :=
  (goodA setting 0 7 8).cut two_13_1 <|
  (goodA setting 0 7 8).stop two_13_2
theorem two_14 : TwoDead 60 11 [] 0 :=
  (goodA setting 0 7 60).cut two_14_1 <|
  (goodA setting 0 7 60).stop two_14_2
theorem two_15 : TwoDead 64 11 [] 0 :=
  (goodA setting 0 7 64).cut two_15_1 <|
  (goodA setting 0 7 64).stop two_15_2
theorem two_16 : TwoDead 160 11 [] 0 :=
  (goodA setting 0 7 160).cut two_16_1 <|
  (goodA setting 0 7 160).stop two_16_2
theorem two_17 : TwoDead 127 11 [] 0 :=
  (goodA setting 0 7 127).cut two_17_1 <|
  (goodA setting 0 7 127).stop two_17_2
theorem two_18 : TwoDead 30 11 [] 0 :=
  (goodA setting 0 7 30).cut two_18_1 <|
  (goodA setting 0 7 30).stop two_18_2
theorem two_19 : TwoDead 141 11 [] 0 :=
  (goodA setting 0 7 141).cut two_19_1 <|
  (goodA setting 0 7 141).stop two_19_2
theorem two_20 : TwoDead 82 11 [] 0 :=
  (goodA setting 0 7 82).cut two_20_1 <|
  (goodA setting 0 7 82).stop two_20_2
theorem two_21 : TwoDead 98 11 [] 0 :=
  (goodA setting 0 7 98).cut two_21_1 <|
  (goodA setting 0 7 98).stop two_21_2
theorem two_22 : TwoDead 20 11 [] 0 :=
  (goodA setting 0 7 20).cut two_22_1 <|
  (goodA setting 0 7 20).stop two_22_2
theorem two_23 : TwoDead 51 11 [] 0 :=
  (goodA setting 0 7 51).cut two_23_1 <|
  (goodA setting 0 7 51).stop two_23_2
theorem two_24 : TwoDead 183 11 [] 0 :=
  (goodA setting 0 7 183).cut two_24_1 <|
  (goodA setting 0 7 183).stop two_24_2
theorem two_25 : TwoDead 19 11 [] 0 :=
  (goodA setting 0 7 19).cut two_25_1 <|
  (goodA setting 0 7 19).stop two_25_2
theorem two_26 : TwoDead 3 11 [] 0 :=
  (goodA setting 0 7 3).cut two_26_1 <|
  (goodA setting 0 7 3).stop two_26_2
theorem two_27 : TwoDead 104 11 [] 0 :=
  (goodA setting 0 7 104).cut two_27_1 <|
  (goodA setting 0 7 104).stop two_27_2
theorem two_28 : TwoDead 53 11 [] 0 :=
  (goodA setting 0 7 53).cut two_28_1 <|
  (goodA setting 0 7 53).stop two_28_2
theorem two_29 : TwoDead 12 11 [] 0 :=
  (goodA setting 0 7 12).cut two_29_1 <|
  (goodA setting 0 7 12).stop two_29_2
theorem two_30 : TwoDead 97 11 [] 0 :=
  (goodA setting 0 7 97).cut two_30_1 <|
  (goodA setting 0 7 97).stop two_30_2
theorem two_31 : TwoDead 39 11 [] 0 :=
  (goodA setting 0 7 39).cut two_31_1 <|
  (goodA setting 0 7 39).stop two_31_2
theorem two_32 : TwoDead 4 11 [] 0 :=
  (goodA setting 0 7 4).cut two_32_1 <|
  (goodA setting 0 7 4).stop two_32_2
theorem two_33 : TwoDead 16 11 [] 0 :=
  (goodA setting 0 7 16).cut two_33_1 <|
  (goodA setting 0 7 16).stop two_33_2
theorem three_0 : ThreeDead 135 12 [] 0 :=
  (goodA setting 1 10 135).cut three_0_1 <|
  (goodA setting 1 10 135).cut three_0_2 <|
  (goodA setting 1 10 135).cut three_0_3 <|
  (goodA setting 1 10 135).cut three_0_4 <|
  (goodA setting 1 10 135).cut three_0_5 <|
  (goodA setting 1 10 135).cut three_0_6 <|
  (goodA setting 1 10 135).cut three_0_7 <|
  (goodA setting 1 10 135).cut three_0_8 <|
  (goodA setting 1 10 135).cut three_0_9 <|
  (goodA setting 1 10 135).cut three_0_10 <|
  (goodA setting 1 10 135).cut three_0_11 <|
  (goodA setting 1 10 135).cut three_0_12 <|
  (goodA setting 1 10 135).cut three_0_13 <|
  (goodA setting 1 10 135).cut three_0_14 <|
  (goodA setting 1 10 135).cut three_0_15 <|
  (goodA setting 1 10 135).cut three_0_16 <|
  (goodA setting 1 10 135).cut three_0_17 <|
  (goodA setting 1 10 135).cut three_0_18 <|
  (goodA setting 1 10 135).cut three_0_19 <|
  (goodA setting 1 10 135).cut three_0_20 <|
  (goodA setting 1 10 135).cut three_0_21 <|
  (goodA setting 1 10 135).cut three_0_22 <|
  (goodA setting 1 10 135).cut three_0_23 <|
  (goodA setting 1 10 135).cut three_0_24 <|
  (goodA setting 1 10 135).cut three_0_25 <|
  (goodA setting 1 10 135).cut three_0_26 <|
  (goodA setting 1 10 135).cut three_0_27 <|
  (goodA setting 1 10 135).cut three_0_28 <|
  (goodA setting 1 10 135).cut three_0_29 <|
  (goodA setting 1 10 135).cut three_0_30 <|
  (goodA setting 1 10 135).cut three_0_31 <|
  (goodA setting 1 10 135).cut three_0_32 <|
  (goodA setting 1 10 135).cut three_0_33 <|
  (goodA setting 1 10 135).cut three_0_34 <|
  (goodA setting 1 10 135).cut three_0_35 <|
  (goodA setting 1 10 135).cut three_0_36 <|
  (goodA setting 1 10 135).cut three_0_37 <|
  (goodA setting 1 10 135).cut three_0_38 <|
  (goodA setting 1 10 135).cut three_0_39 <|
  (goodA setting 1 10 135).cut three_0_40 <|
  (goodA setting 1 10 135).cut three_0_41 <|
  (goodA setting 1 10 135).cut three_0_42 <|
  (goodA setting 1 10 135).cut three_0_43 <|
  (goodA setting 1 10 135).cut three_0_44 <|
  (goodA setting 1 10 135).cut three_0_45 <|
  (goodA setting 1 10 135).cut three_0_46 <|
  (goodA setting 1 10 135).cut three_0_47 <|
  (goodA setting 1 10 135).cut three_0_48 <|
  (goodA setting 1 10 135).cut three_0_49 <|
  (goodA setting 1 10 135).cut three_0_50 <|
  (goodA setting 1 10 135).cut three_0_51 <|
  (goodA setting 1 10 135).cut three_0_52 <|
  (goodA setting 1 10 135).cut three_0_53 <|
  (goodA setting 1 10 135).cut three_0_54 <|
  (goodA setting 1 10 135).cut three_0_55 <|
  (goodA setting 1 10 135).cut three_0_56 <|
  (goodA setting 1 10 135).cut three_0_57 <|
  (goodA setting 1 10 135).cut three_0_58 <|
  (goodA setting 1 10 135).stop three_0_59
theorem three_1 : ThreeDead 59 12 [] 0 :=
  (goodA setting 1 10 59).cut three_1_1 <|
  (goodA setting 1 10 59).cut three_1_2 <|
  (goodA setting 1 10 59).cut three_1_3 <|
  (goodA setting 1 10 59).cut three_1_4 <|
  (goodA setting 1 10 59).cut three_1_5 <|
  (goodA setting 1 10 59).cut three_1_6 <|
  (goodA setting 1 10 59).cut three_1_7 <|
  (goodA setting 1 10 59).cut three_1_8 <|
  (goodA setting 1 10 59).cut three_1_9 <|
  (goodA setting 1 10 59).cut three_1_10 <|
  (goodA setting 1 10 59).cut three_1_11 <|
  (goodA setting 1 10 59).cut three_1_12 <|
  (goodA setting 1 10 59).cut three_1_13 <|
  (goodA setting 1 10 59).cut three_1_14 <|
  (goodA setting 1 10 59).cut three_1_15 <|
  (goodA setting 1 10 59).cut three_1_16 <|
  (goodA setting 1 10 59).cut three_1_17 <|
  (goodA setting 1 10 59).cut three_1_18 <|
  (goodA setting 1 10 59).cut three_1_19 <|
  (goodA setting 1 10 59).cut three_1_20 <|
  (goodA setting 1 10 59).cut three_1_21 <|
  (goodA setting 1 10 59).cut three_1_22 <|
  (goodA setting 1 10 59).cut three_1_23 <|
  (goodA setting 1 10 59).cut three_1_24 <|
  (goodA setting 1 10 59).cut three_1_25 <|
  (goodA setting 1 10 59).cut three_1_26 <|
  (goodA setting 1 10 59).cut three_1_27 <|
  (goodA setting 1 10 59).cut three_1_28 <|
  (goodA setting 1 10 59).cut three_1_29 <|
  (goodA setting 1 10 59).cut three_1_30 <|
  (goodA setting 1 10 59).cut three_1_31 <|
  (goodA setting 1 10 59).cut three_1_32 <|
  (goodA setting 1 10 59).cut three_1_33 <|
  (goodA setting 1 10 59).cut three_1_34 <|
  (goodA setting 1 10 59).cut three_1_35 <|
  (goodA setting 1 10 59).cut three_1_36 <|
  (goodA setting 1 10 59).cut three_1_37 <|
  (goodA setting 1 10 59).cut three_1_38 <|
  (goodA setting 1 10 59).cut three_1_39 <|
  (goodA setting 1 10 59).cut three_1_40 <|
  (goodA setting 1 10 59).cut three_1_41 <|
  (goodA setting 1 10 59).cut three_1_42 <|
  (goodA setting 1 10 59).cut three_1_43 <|
  (goodA setting 1 10 59).cut three_1_44 <|
  (goodA setting 1 10 59).cut three_1_45 <|
  (goodA setting 1 10 59).cut three_1_46 <|
  (goodA setting 1 10 59).cut three_1_47 <|
  (goodA setting 1 10 59).cut three_1_48 <|
  (goodA setting 1 10 59).cut three_1_49 <|
  (goodA setting 1 10 59).stop three_1_50
theorem three_2 : ThreeDead 31 12 [] 0 :=
  (goodA setting 1 10 31).cut three_2_1 <|
  (goodA setting 1 10 31).cut three_2_2 <|
  (goodA setting 1 10 31).cut three_2_3 <|
  (goodA setting 1 10 31).cut three_2_4 <|
  (goodA setting 1 10 31).cut three_2_5 <|
  (goodA setting 1 10 31).cut three_2_6 <|
  (goodA setting 1 10 31).cut three_2_7 <|
  (goodA setting 1 10 31).cut three_2_8 <|
  (goodA setting 1 10 31).cut three_2_9 <|
  (goodA setting 1 10 31).cut three_2_10 <|
  (goodA setting 1 10 31).cut three_2_11 <|
  (goodA setting 1 10 31).cut three_2_12 <|
  (goodA setting 1 10 31).cut three_2_13 <|
  (goodA setting 1 10 31).cut three_2_14 <|
  (goodA setting 1 10 31).cut three_2_15 <|
  (goodA setting 1 10 31).cut three_2_16 <|
  (goodA setting 1 10 31).cut three_2_17 <|
  (goodA setting 1 10 31).cut three_2_18 <|
  (goodA setting 1 10 31).cut three_2_19 <|
  (goodA setting 1 10 31).cut three_2_20 <|
  (goodA setting 1 10 31).cut three_2_21 <|
  (goodA setting 1 10 31).cut three_2_22 <|
  (goodA setting 1 10 31).cut three_2_23 <|
  (goodA setting 1 10 31).cut three_2_24 <|
  (goodA setting 1 10 31).cut three_2_25 <|
  (goodA setting 1 10 31).cut three_2_26 <|
  (goodA setting 1 10 31).cut three_2_27 <|
  (goodA setting 1 10 31).cut three_2_28 <|
  (goodA setting 1 10 31).cut three_2_29 <|
  (goodA setting 1 10 31).cut three_2_30 <|
  (goodA setting 1 10 31).cut three_2_31 <|
  (goodA setting 1 10 31).cut three_2_32 <|
  (goodA setting 1 10 31).cut three_2_33 <|
  (goodA setting 1 10 31).cut three_2_34 <|
  (goodA setting 1 10 31).cut three_2_35 <|
  (goodA setting 1 10 31).cut three_2_36 <|
  (goodA setting 1 10 31).stop three_2_37
theorem three_3 : ThreeDead 34 12 [] 0 :=
  (goodA setting 1 10 34).cut three_3_1 <|
  (goodA setting 1 10 34).cut three_3_2 <|
  (goodA setting 1 10 34).cut three_3_3 <|
  (goodA setting 1 10 34).cut three_3_4 <|
  (goodA setting 1 10 34).cut three_3_5 <|
  (goodA setting 1 10 34).cut three_3_6 <|
  (goodA setting 1 10 34).cut three_3_7 <|
  (goodA setting 1 10 34).cut three_3_8 <|
  (goodA setting 1 10 34).cut three_3_9 <|
  (goodA setting 1 10 34).cut three_3_10 <|
  (goodA setting 1 10 34).cut three_3_11 <|
  (goodA setting 1 10 34).cut three_3_12 <|
  (goodA setting 1 10 34).cut three_3_13 <|
  (goodA setting 1 10 34).cut three_3_14 <|
  (goodA setting 1 10 34).cut three_3_15 <|
  (goodA setting 1 10 34).cut three_3_16 <|
  (goodA setting 1 10 34).cut three_3_17 <|
  (goodA setting 1 10 34).cut three_3_18 <|
  (goodA setting 1 10 34).cut three_3_19 <|
  (goodA setting 1 10 34).cut three_3_20 <|
  (goodA setting 1 10 34).cut three_3_21 <|
  (goodA setting 1 10 34).cut three_3_22 <|
  (goodA setting 1 10 34).cut three_3_23 <|
  (goodA setting 1 10 34).cut three_3_24 <|
  (goodA setting 1 10 34).cut three_3_25 <|
  (goodA setting 1 10 34).stop three_3_26
theorem three_4 : ThreeDead 15 12 [] 0 :=
  (goodA setting 1 10 15).cut three_4_1 <|
  (goodA setting 1 10 15).cut three_4_2 <|
  (goodA setting 1 10 15).cut three_4_3 <|
  (goodA setting 1 10 15).cut three_4_4 <|
  (goodA setting 1 10 15).cut three_4_5 <|
  (goodA setting 1 10 15).cut three_4_6 <|
  (goodA setting 1 10 15).cut three_4_7 <|
  (goodA setting 1 10 15).cut three_4_8 <|
  (goodA setting 1 10 15).cut three_4_9 <|
  (goodA setting 1 10 15).cut three_4_10 <|
  (goodA setting 1 10 15).cut three_4_11 <|
  (goodA setting 1 10 15).cut three_4_12 <|
  (goodA setting 1 10 15).cut three_4_13 <|
  (goodA setting 1 10 15).cut three_4_14 <|
  (goodA setting 1 10 15).cut three_4_15 <|
  (goodA setting 1 10 15).cut three_4_16 <|
  (goodA setting 1 10 15).cut three_4_17 <|
  (goodA setting 1 10 15).cut three_4_18 <|
  (goodA setting 1 10 15).cut three_4_19 <|
  (goodA setting 1 10 15).cut three_4_20 <|
  (goodA setting 1 10 15).cut three_4_21 <|
  (goodA setting 1 10 15).stop three_4_22
theorem three_5 : ThreeDead 17 12 [] 0 :=
  (goodA setting 1 10 17).cut three_5_1 <|
  (goodA setting 1 10 17).cut three_5_2 <|
  (goodA setting 1 10 17).cut three_5_3 <|
  (goodA setting 1 10 17).cut three_5_4 <|
  (goodA setting 1 10 17).cut three_5_5 <|
  (goodA setting 1 10 17).cut three_5_6 <|
  (goodA setting 1 10 17).cut three_5_7 <|
  (goodA setting 1 10 17).cut three_5_8 <|
  (goodA setting 1 10 17).cut three_5_9 <|
  (goodA setting 1 10 17).cut three_5_10 <|
  (goodA setting 1 10 17).cut three_5_11 <|
  (goodA setting 1 10 17).cut three_5_12 <|
  (goodA setting 1 10 17).cut three_5_13 <|
  (goodA setting 1 10 17).cut three_5_14 <|
  (goodA setting 1 10 17).cut three_5_15 <|
  (goodA setting 1 10 17).cut three_5_16 <|
  (goodA setting 1 10 17).cut three_5_17 <|
  (goodA setting 1 10 17).cut three_5_18 <|
  (goodA setting 1 10 17).cut three_5_19 <|
  (goodA setting 1 10 17).cut three_5_20 <|
  (goodA setting 1 10 17).cut three_5_21 <|
  (goodA setting 1 10 17).cut three_5_22 <|
  (goodA setting 1 10 17).cut three_5_23 <|
  (goodA setting 1 10 17).stop three_5_24
theorem three_6 : ThreeDead 126 12 [] 0 :=
  (goodA setting 1 10 126).cut three_6_1 <|
  (goodA setting 1 10 126).cut three_6_2 <|
  (goodA setting 1 10 126).cut three_6_3 <|
  (goodA setting 1 10 126).cut three_6_4 <|
  (goodA setting 1 10 126).cut three_6_5 <|
  (goodA setting 1 10 126).cut three_6_6 <|
  (goodA setting 1 10 126).cut three_6_7 <|
  (goodA setting 1 10 126).cut three_6_8 <|
  (goodA setting 1 10 126).cut three_6_9 <|
  (goodA setting 1 10 126).cut three_6_10 <|
  (goodA setting 1 10 126).cut three_6_11 <|
  (goodA setting 1 10 126).cut three_6_12 <|
  (goodA setting 1 10 126).cut three_6_13 <|
  (goodA setting 1 10 126).cut three_6_14 <|
  (goodA setting 1 10 126).cut three_6_15 <|
  (goodA setting 1 10 126).cut three_6_16 <|
  (goodA setting 1 10 126).cut three_6_17 <|
  (goodA setting 1 10 126).cut three_6_18 <|
  (goodA setting 1 10 126).cut three_6_19 <|
  (goodA setting 1 10 126).cut three_6_20 <|
  (goodA setting 1 10 126).cut three_6_21 <|
  (goodA setting 1 10 126).cut three_6_22 <|
  (goodA setting 1 10 126).cut three_6_23 <|
  (goodA setting 1 10 126).cut three_6_24 <|
  (goodA setting 1 10 126).stop three_6_25
theorem three_7 : ThreeDead 37 12 [] 0 :=
  (goodA setting 1 10 37).cut three_7_1 <|
  (goodA setting 1 10 37).cut three_7_2 <|
  (goodA setting 1 10 37).cut three_7_3 <|
  (goodA setting 1 10 37).cut three_7_4 <|
  (goodA setting 1 10 37).cut three_7_5 <|
  (goodA setting 1 10 37).cut three_7_6 <|
  (goodA setting 1 10 37).cut three_7_7 <|
  (goodA setting 1 10 37).cut three_7_8 <|
  (goodA setting 1 10 37).stop three_7_9
theorem three_8 : ThreeDead 25 12 [] 0 :=
  (goodA setting 1 10 25).cut three_8_1 <|
  (goodA setting 1 10 25).cut three_8_2 <|
  (goodA setting 1 10 25).cut three_8_3 <|
  (goodA setting 1 10 25).cut three_8_4 <|
  (goodA setting 1 10 25).stop three_8_5
theorem three_9 : ThreeDead 14 12 [] 0 :=
  (goodA setting 1 10 14).cut three_9_1 <|
  (goodA setting 1 10 14).cut three_9_2 <|
  (goodA setting 1 10 14).cut three_9_3 <|
  (goodA setting 1 10 14).cut three_9_4 <|
  (goodA setting 1 10 14).cut three_9_5 <|
  (goodA setting 1 10 14).cut three_9_6 <|
  (goodA setting 1 10 14).stop three_9_7
theorem three_10 : ThreeDead 7 12 [] 0 :=
  (goodA setting 1 10 7).cut three_10_1 <|
  (goodA setting 1 10 7).cut three_10_2 <|
  (goodA setting 1 10 7).cut three_10_3 <|
  (goodA setting 1 10 7).cut three_10_4 <|
  (goodA setting 1 10 7).cut three_10_5 <|
  (goodA setting 1 10 7).cut three_10_6 <|
  (goodA setting 1 10 7).stop three_10_7
theorem three_11 : ThreeDead 38 12 [] 0 :=
  (goodA setting 1 10 38).cut three_11_1 <|
  (goodA setting 1 10 38).cut three_11_2 <|
  (goodA setting 1 10 38).cut three_11_3 <|
  (goodA setting 1 10 38).stop three_11_4
theorem three_12 : ThreeDead 89 12 [] 0 :=
  (goodA setting 1 10 89).cut three_12_1 <|
  (goodA setting 1 10 89).cut three_12_2 <|
  (goodA setting 1 10 89).stop three_12_3
theorem three_13 : ThreeDead 8 12 [] 0 :=
  (goodA setting 1 10 8).cut three_13_1 <|
  (goodA setting 1 10 8).cut three_13_2 <|
  (goodA setting 1 10 8).cut three_13_3 <|
  (goodA setting 1 10 8).cut three_13_4 <|
  (goodA setting 1 10 8).stop three_13_5
theorem three_14 : ThreeDead 60 12 [] 0 :=
  (goodA setting 1 10 60).cut three_14_1 <|
  (goodA setting 1 10 60).stop three_14_2
theorem three_15 : ThreeDead 64 12 [] 0 :=
  (goodA setting 1 10 64).cut three_15_1 <|
  (goodA setting 1 10 64).stop three_15_2
theorem three_16 : ThreeDead 160 12 [] 0 :=
  (goodA setting 1 10 160).cut three_16_1 <|
  (goodA setting 1 10 160).cut three_16_2 <|
  (goodA setting 1 10 160).stop three_16_3
theorem three_17 : ThreeDead 127 12 [] 0 :=
  (goodA setting 1 10 127).cut three_17_1 <|
  (goodA setting 1 10 127).cut three_17_2 <|
  (goodA setting 1 10 127).stop three_17_3
theorem three_18 : ThreeDead 30 12 [] 0 :=
  (goodA setting 1 10 30).cut three_18_1 <|
  (goodA setting 1 10 30).stop three_18_2
theorem three_19 : ThreeDead 141 12 [] 0 :=
  (goodA setting 1 10 141).cut three_19_1 <|
  (goodA setting 1 10 141).stop three_19_2
theorem three_20 : ThreeDead 82 12 [] 0 :=
  (goodA setting 1 10 82).cut three_20_1 <|
  (goodA setting 1 10 82).stop three_20_2
theorem three_21 : ThreeDead 98 12 [] 0 :=
  (goodA setting 1 10 98).cut three_21_1 <|
  (goodA setting 1 10 98).stop three_21_2
theorem three_22 : ThreeDead 20 12 [] 0 :=
  (goodA setting 1 10 20).cut three_22_1 <|
  (goodA setting 1 10 20).stop three_22_2
theorem three_23 : ThreeDead 51 12 [] 0 :=
  (goodA setting 1 10 51).cut three_23_1 <|
  (goodA setting 1 10 51).stop three_23_2
theorem three_24 : ThreeDead 183 12 [] 0 :=
  (goodA setting 1 10 183).cut three_24_1 <|
  (goodA setting 1 10 183).stop three_24_2
theorem three_25 : ThreeDead 19 12 [] 0 :=
  (goodA setting 1 10 19).cut three_25_1 <|
  (goodA setting 1 10 19).stop three_25_2
theorem three_26 : ThreeDead 3 12 [] 0 :=
  (goodA setting 1 10 3).cut three_26_1 <|
  (goodA setting 1 10 3).stop three_26_2
theorem three_27 : ThreeDead 104 12 [] 0 :=
  (goodA setting 1 10 104).cut three_27_1 <|
  (goodA setting 1 10 104).stop three_27_2
theorem three_28 : ThreeDead 53 12 [] 0 :=
  (goodA setting 1 10 53).cut three_28_1 <|
  (goodA setting 1 10 53).stop three_28_2
theorem three_29 : ThreeDead 12 12 [] 0 :=
  (goodA setting 1 10 12).cut three_29_1 <|
  (goodA setting 1 10 12).stop three_29_2
theorem three_30 : ThreeDead 97 12 [] 0 :=
  (goodA setting 1 10 97).cut three_30_1 <|
  (goodA setting 1 10 97).stop three_30_2
theorem three_31 : ThreeDead 39 12 [] 0 :=
  (goodA setting 1 10 39).cut three_31_1 <|
  (goodA setting 1 10 39).stop three_31_2
theorem three_32 : ThreeDead 4 12 [] 0 :=
  (goodA setting 1 10 4).cut three_32_1 <|
  (goodA setting 1 10 4).stop three_32_2
theorem three_33 : ThreeDead 16 12 [] 0 :=
  (goodA setting 1 10 16).cut three_33_1 <|
  (goodA setting 1 10 16).stop three_33_2
theorem four_0 : FourDead 135 13 [] 0 :=
  (goodA setting 2 12 135).cut four_0_1 <|
  (goodA setting 2 12 135).cut four_0_2 <|
  (goodA setting 2 12 135).cut four_0_3 <|
  (goodA setting 2 12 135).cut four_0_4 <|
  (goodA setting 2 12 135).cut four_0_5 <|
  (goodA setting 2 12 135).cut four_0_6 <|
  (goodA setting 2 12 135).cut four_0_7 <|
  (goodA setting 2 12 135).cut four_0_8 <|
  (goodA setting 2 12 135).cut four_0_9 <|
  (goodA setting 2 12 135).cut four_0_10 <|
  (goodA setting 2 12 135).cut four_0_11 <|
  (goodA setting 2 12 135).cut four_0_12 <|
  (goodA setting 2 12 135).cut four_0_13 <|
  (goodA setting 2 12 135).cut four_0_14 <|
  (goodA setting 2 12 135).cut four_0_15 <|
  (goodA setting 2 12 135).cut four_0_16 <|
  (goodA setting 2 12 135).cut four_0_17 <|
  (goodA setting 2 12 135).cut four_0_18 <|
  (goodA setting 2 12 135).cut four_0_19 <|
  (goodA setting 2 12 135).cut four_0_20 <|
  (goodA setting 2 12 135).cut four_0_21 <|
  (goodA setting 2 12 135).cut four_0_22 <|
  (goodA setting 2 12 135).cut four_0_23 <|
  (goodA setting 2 12 135).cut four_0_24 <|
  (goodA setting 2 12 135).cut four_0_25 <|
  (goodA setting 2 12 135).cut four_0_26 <|
  (goodA setting 2 12 135).cut four_0_27 <|
  (goodA setting 2 12 135).cut four_0_28 <|
  (goodA setting 2 12 135).cut four_0_29 <|
  (goodA setting 2 12 135).cut four_0_30 <|
  (goodA setting 2 12 135).cut four_0_31 <|
  (goodA setting 2 12 135).cut four_0_32 <|
  (goodA setting 2 12 135).cut four_0_33 <|
  (goodA setting 2 12 135).cut four_0_34 <|
  (goodA setting 2 12 135).cut four_0_35 <|
  (goodA setting 2 12 135).cut four_0_36 <|
  (goodA setting 2 12 135).cut four_0_37 <|
  (goodA setting 2 12 135).cut four_0_38 <|
  (goodA setting 2 12 135).cut four_0_39 <|
  (goodA setting 2 12 135).cut four_0_40 <|
  (goodA setting 2 12 135).cut four_0_41 <|
  (goodA setting 2 12 135).cut four_0_42 <|
  (goodA setting 2 12 135).cut four_0_43 <|
  (goodA setting 2 12 135).cut four_0_44 <|
  (goodA setting 2 12 135).cut four_0_45 <|
  (goodA setting 2 12 135).cut four_0_46 <|
  (goodA setting 2 12 135).cut four_0_47 <|
  (goodA setting 2 12 135).cut four_0_48 <|
  (goodA setting 2 12 135).cut four_0_49 <|
  (goodA setting 2 12 135).cut four_0_50 <|
  (goodA setting 2 12 135).cut four_0_51 <|
  (goodA setting 2 12 135).cut four_0_52 <|
  (goodA setting 2 12 135).cut four_0_53 <|
  (goodA setting 2 12 135).cut four_0_54 <|
  (goodA setting 2 12 135).cut four_0_55 <|
  (goodA setting 2 12 135).cut four_0_56 <|
  (goodA setting 2 12 135).cut four_0_57 <|
  (goodA setting 2 12 135).cut four_0_58 <|
  (goodA setting 2 12 135).cut four_0_59 <|
  (goodA setting 2 12 135).cut four_0_60 <|
  (goodA setting 2 12 135).cut four_0_61 <|
  (goodA setting 2 12 135).cut four_0_62 <|
  (goodA setting 2 12 135).cut four_0_63 <|
  (goodA setting 2 12 135).cut four_0_64 <|
  (goodA setting 2 12 135).cut four_0_65 <|
  (goodA setting 2 12 135).cut four_0_66 <|
  (goodA setting 2 12 135).cut four_0_67 <|
  (goodA setting 2 12 135).cut four_0_68 <|
  (goodA setting 2 12 135).cut four_0_69 <|
  (goodA setting 2 12 135).cut four_0_70 <|
  (goodA setting 2 12 135).cut four_0_71 <|
  (goodA setting 2 12 135).cut four_0_72 <|
  (goodA setting 2 12 135).cut four_0_73 <|
  (goodA setting 2 12 135).cut four_0_74 <|
  (goodA setting 2 12 135).cut four_0_75 <|
  (goodA setting 2 12 135).stop four_0_76
theorem four_1 : FourDead 59 13 [] 0 :=
  (goodA setting 2 12 59).cut four_1_1 <|
  (goodA setting 2 12 59).cut four_1_2 <|
  (goodA setting 2 12 59).cut four_1_3 <|
  (goodA setting 2 12 59).cut four_1_4 <|
  (goodA setting 2 12 59).cut four_1_5 <|
  (goodA setting 2 12 59).cut four_1_6 <|
  (goodA setting 2 12 59).cut four_1_7 <|
  (goodA setting 2 12 59).cut four_1_8 <|
  (goodA setting 2 12 59).cut four_1_9 <|
  (goodA setting 2 12 59).cut four_1_10 <|
  (goodA setting 2 12 59).cut four_1_11 <|
  (goodA setting 2 12 59).cut four_1_12 <|
  (goodA setting 2 12 59).cut four_1_13 <|
  (goodA setting 2 12 59).cut four_1_14 <|
  (goodA setting 2 12 59).cut four_1_15 <|
  (goodA setting 2 12 59).cut four_1_16 <|
  (goodA setting 2 12 59).cut four_1_17 <|
  (goodA setting 2 12 59).cut four_1_18 <|
  (goodA setting 2 12 59).cut four_1_19 <|
  (goodA setting 2 12 59).cut four_1_20 <|
  (goodA setting 2 12 59).cut four_1_21 <|
  (goodA setting 2 12 59).cut four_1_22 <|
  (goodA setting 2 12 59).cut four_1_23 <|
  (goodA setting 2 12 59).cut four_1_24 <|
  (goodA setting 2 12 59).cut four_1_25 <|
  (goodA setting 2 12 59).cut four_1_26 <|
  (goodA setting 2 12 59).cut four_1_27 <|
  (goodA setting 2 12 59).cut four_1_28 <|
  (goodA setting 2 12 59).cut four_1_29 <|
  (goodA setting 2 12 59).cut four_1_30 <|
  (goodA setting 2 12 59).cut four_1_31 <|
  (goodA setting 2 12 59).cut four_1_32 <|
  (goodA setting 2 12 59).cut four_1_33 <|
  (goodA setting 2 12 59).cut four_1_34 <|
  (goodA setting 2 12 59).cut four_1_35 <|
  (goodA setting 2 12 59).cut four_1_36 <|
  (goodA setting 2 12 59).cut four_1_37 <|
  (goodA setting 2 12 59).cut four_1_38 <|
  (goodA setting 2 12 59).cut four_1_39 <|
  (goodA setting 2 12 59).cut four_1_40 <|
  (goodA setting 2 12 59).cut four_1_41 <|
  (goodA setting 2 12 59).cut four_1_42 <|
  (goodA setting 2 12 59).cut four_1_43 <|
  (goodA setting 2 12 59).cut four_1_44 <|
  (goodA setting 2 12 59).cut four_1_45 <|
  (goodA setting 2 12 59).cut four_1_46 <|
  (goodA setting 2 12 59).cut four_1_47 <|
  (goodA setting 2 12 59).cut four_1_48 <|
  (goodA setting 2 12 59).cut four_1_49 <|
  (goodA setting 2 12 59).cut four_1_50 <|
  (goodA setting 2 12 59).cut four_1_51 <|
  (goodA setting 2 12 59).cut four_1_52 <|
  (goodA setting 2 12 59).cut four_1_53 <|
  (goodA setting 2 12 59).cut four_1_54 <|
  (goodA setting 2 12 59).cut four_1_55 <|
  (goodA setting 2 12 59).cut four_1_56 <|
  (goodA setting 2 12 59).cut four_1_57 <|
  (goodA setting 2 12 59).cut four_1_58 <|
  (goodA setting 2 12 59).cut four_1_59 <|
  (goodA setting 2 12 59).cut four_1_60 <|
  (goodA setting 2 12 59).cut four_1_61 <|
  (goodA setting 2 12 59).cut four_1_62 <|
  (goodA setting 2 12 59).cut four_1_63 <|
  (goodA setting 2 12 59).cut four_1_64 <|
  (goodA setting 2 12 59).cut four_1_65 <|
  (goodA setting 2 12 59).cut four_1_66 <|
  (goodA setting 2 12 59).cut four_1_67 <|
  (goodA setting 2 12 59).stop four_1_68
theorem four_2 : FourDead 31 13 [] 0 :=
  (goodA setting 2 12 31).cut four_2_1 <|
  (goodA setting 2 12 31).cut four_2_2 <|
  (goodA setting 2 12 31).cut four_2_3 <|
  (goodA setting 2 12 31).cut four_2_4 <|
  (goodA setting 2 12 31).cut four_2_5 <|
  (goodA setting 2 12 31).cut four_2_6 <|
  (goodA setting 2 12 31).cut four_2_7 <|
  (goodA setting 2 12 31).cut four_2_8 <|
  (goodA setting 2 12 31).cut four_2_9 <|
  (goodA setting 2 12 31).cut four_2_10 <|
  (goodA setting 2 12 31).cut four_2_11 <|
  (goodA setting 2 12 31).cut four_2_12 <|
  (goodA setting 2 12 31).cut four_2_13 <|
  (goodA setting 2 12 31).cut four_2_14 <|
  (goodA setting 2 12 31).cut four_2_15 <|
  (goodA setting 2 12 31).cut four_2_16 <|
  (goodA setting 2 12 31).cut four_2_17 <|
  (goodA setting 2 12 31).cut four_2_18 <|
  (goodA setting 2 12 31).cut four_2_19 <|
  (goodA setting 2 12 31).cut four_2_20 <|
  (goodA setting 2 12 31).cut four_2_21 <|
  (goodA setting 2 12 31).cut four_2_22 <|
  (goodA setting 2 12 31).cut four_2_23 <|
  (goodA setting 2 12 31).cut four_2_24 <|
  (goodA setting 2 12 31).cut four_2_25 <|
  (goodA setting 2 12 31).cut four_2_26 <|
  (goodA setting 2 12 31).cut four_2_27 <|
  (goodA setting 2 12 31).cut four_2_28 <|
  (goodA setting 2 12 31).cut four_2_29 <|
  (goodA setting 2 12 31).cut four_2_30 <|
  (goodA setting 2 12 31).cut four_2_31 <|
  (goodA setting 2 12 31).cut four_2_32 <|
  (goodA setting 2 12 31).cut four_2_33 <|
  (goodA setting 2 12 31).cut four_2_34 <|
  (goodA setting 2 12 31).cut four_2_35 <|
  (goodA setting 2 12 31).cut four_2_36 <|
  (goodA setting 2 12 31).cut four_2_37 <|
  (goodA setting 2 12 31).cut four_2_38 <|
  (goodA setting 2 12 31).cut four_2_39 <|
  (goodA setting 2 12 31).cut four_2_40 <|
  (goodA setting 2 12 31).cut four_2_41 <|
  (goodA setting 2 12 31).cut four_2_42 <|
  (goodA setting 2 12 31).cut four_2_43 <|
  (goodA setting 2 12 31).cut four_2_44 <|
  (goodA setting 2 12 31).cut four_2_45 <|
  (goodA setting 2 12 31).cut four_2_46 <|
  (goodA setting 2 12 31).cut four_2_47 <|
  (goodA setting 2 12 31).cut four_2_48 <|
  (goodA setting 2 12 31).cut four_2_49 <|
  (goodA setting 2 12 31).cut four_2_50 <|
  (goodA setting 2 12 31).cut four_2_51 <|
  (goodA setting 2 12 31).cut four_2_52 <|
  (goodA setting 2 12 31).cut four_2_53 <|
  (goodA setting 2 12 31).cut four_2_54 <|
  (goodA setting 2 12 31).cut four_2_55 <|
  (goodA setting 2 12 31).cut four_2_56 <|
  (goodA setting 2 12 31).stop four_2_57
theorem four_3 : FourDead 34 13 [] 0 :=
  (goodA setting 2 12 34).cut four_3_1 <|
  (goodA setting 2 12 34).cut four_3_2 <|
  (goodA setting 2 12 34).cut four_3_3 <|
  (goodA setting 2 12 34).cut four_3_4 <|
  (goodA setting 2 12 34).cut four_3_5 <|
  (goodA setting 2 12 34).cut four_3_6 <|
  (goodA setting 2 12 34).cut four_3_7 <|
  (goodA setting 2 12 34).cut four_3_8 <|
  (goodA setting 2 12 34).cut four_3_9 <|
  (goodA setting 2 12 34).cut four_3_10 <|
  (goodA setting 2 12 34).cut four_3_11 <|
  (goodA setting 2 12 34).cut four_3_12 <|
  (goodA setting 2 12 34).cut four_3_13 <|
  (goodA setting 2 12 34).cut four_3_14 <|
  (goodA setting 2 12 34).cut four_3_15 <|
  (goodA setting 2 12 34).cut four_3_16 <|
  (goodA setting 2 12 34).cut four_3_17 <|
  (goodA setting 2 12 34).cut four_3_18 <|
  (goodA setting 2 12 34).cut four_3_19 <|
  (goodA setting 2 12 34).cut four_3_20 <|
  (goodA setting 2 12 34).cut four_3_21 <|
  (goodA setting 2 12 34).cut four_3_22 <|
  (goodA setting 2 12 34).cut four_3_23 <|
  (goodA setting 2 12 34).cut four_3_24 <|
  (goodA setting 2 12 34).cut four_3_25 <|
  (goodA setting 2 12 34).cut four_3_26 <|
  (goodA setting 2 12 34).cut four_3_27 <|
  (goodA setting 2 12 34).cut four_3_28 <|
  (goodA setting 2 12 34).cut four_3_29 <|
  (goodA setting 2 12 34).cut four_3_30 <|
  (goodA setting 2 12 34).cut four_3_31 <|
  (goodA setting 2 12 34).cut four_3_32 <|
  (goodA setting 2 12 34).cut four_3_33 <|
  (goodA setting 2 12 34).cut four_3_34 <|
  (goodA setting 2 12 34).cut four_3_35 <|
  (goodA setting 2 12 34).cut four_3_36 <|
  (goodA setting 2 12 34).cut four_3_37 <|
  (goodA setting 2 12 34).cut four_3_38 <|
  (goodA setting 2 12 34).cut four_3_39 <|
  (goodA setting 2 12 34).cut four_3_40 <|
  (goodA setting 2 12 34).cut four_3_41 <|
  (goodA setting 2 12 34).cut four_3_42 <|
  (goodA setting 2 12 34).cut four_3_43 <|
  (goodA setting 2 12 34).cut four_3_44 <|
  (goodA setting 2 12 34).cut four_3_45 <|
  (goodA setting 2 12 34).cut four_3_46 <|
  (goodA setting 2 12 34).cut four_3_47 <|
  (goodA setting 2 12 34).cut four_3_48 <|
  (goodA setting 2 12 34).stop four_3_49
theorem four_4 : FourDead 15 13 [] 0 :=
  (goodA setting 2 12 15).cut four_4_1 <|
  (goodA setting 2 12 15).cut four_4_2 <|
  (goodA setting 2 12 15).cut four_4_3 <|
  (goodA setting 2 12 15).cut four_4_4 <|
  (goodA setting 2 12 15).cut four_4_5 <|
  (goodA setting 2 12 15).cut four_4_6 <|
  (goodA setting 2 12 15).cut four_4_7 <|
  (goodA setting 2 12 15).cut four_4_8 <|
  (goodA setting 2 12 15).cut four_4_9 <|
  (goodA setting 2 12 15).cut four_4_10 <|
  (goodA setting 2 12 15).cut four_4_11 <|
  (goodA setting 2 12 15).cut four_4_12 <|
  (goodA setting 2 12 15).cut four_4_13 <|
  (goodA setting 2 12 15).cut four_4_14 <|
  (goodA setting 2 12 15).cut four_4_15 <|
  (goodA setting 2 12 15).cut four_4_16 <|
  (goodA setting 2 12 15).cut four_4_17 <|
  (goodA setting 2 12 15).cut four_4_18 <|
  (goodA setting 2 12 15).cut four_4_19 <|
  (goodA setting 2 12 15).cut four_4_20 <|
  (goodA setting 2 12 15).cut four_4_21 <|
  (goodA setting 2 12 15).cut four_4_22 <|
  (goodA setting 2 12 15).cut four_4_23 <|
  (goodA setting 2 12 15).cut four_4_24 <|
  (goodA setting 2 12 15).cut four_4_25 <|
  (goodA setting 2 12 15).cut four_4_26 <|
  (goodA setting 2 12 15).cut four_4_27 <|
  (goodA setting 2 12 15).cut four_4_28 <|
  (goodA setting 2 12 15).cut four_4_29 <|
  (goodA setting 2 12 15).cut four_4_30 <|
  (goodA setting 2 12 15).cut four_4_31 <|
  (goodA setting 2 12 15).cut four_4_32 <|
  (goodA setting 2 12 15).cut four_4_33 <|
  (goodA setting 2 12 15).cut four_4_34 <|
  (goodA setting 2 12 15).cut four_4_35 <|
  (goodA setting 2 12 15).cut four_4_36 <|
  (goodA setting 2 12 15).cut four_4_37 <|
  (goodA setting 2 12 15).cut four_4_38 <|
  (goodA setting 2 12 15).cut four_4_39 <|
  (goodA setting 2 12 15).cut four_4_40 <|
  (goodA setting 2 12 15).stop four_4_41
theorem four_5 : FourDead 17 13 [] 0 :=
  (goodA setting 2 12 17).cut four_5_1 <|
  (goodA setting 2 12 17).cut four_5_2 <|
  (goodA setting 2 12 17).cut four_5_3 <|
  (goodA setting 2 12 17).cut four_5_4 <|
  (goodA setting 2 12 17).cut four_5_5 <|
  (goodA setting 2 12 17).cut four_5_6 <|
  (goodA setting 2 12 17).cut four_5_7 <|
  (goodA setting 2 12 17).cut four_5_8 <|
  (goodA setting 2 12 17).cut four_5_9 <|
  (goodA setting 2 12 17).cut four_5_10 <|
  (goodA setting 2 12 17).cut four_5_11 <|
  (goodA setting 2 12 17).cut four_5_12 <|
  (goodA setting 2 12 17).cut four_5_13 <|
  (goodA setting 2 12 17).cut four_5_14 <|
  (goodA setting 2 12 17).cut four_5_15 <|
  (goodA setting 2 12 17).cut four_5_16 <|
  (goodA setting 2 12 17).cut four_5_17 <|
  (goodA setting 2 12 17).cut four_5_18 <|
  (goodA setting 2 12 17).cut four_5_19 <|
  (goodA setting 2 12 17).cut four_5_20 <|
  (goodA setting 2 12 17).cut four_5_21 <|
  (goodA setting 2 12 17).cut four_5_22 <|
  (goodA setting 2 12 17).cut four_5_23 <|
  (goodA setting 2 12 17).cut four_5_24 <|
  (goodA setting 2 12 17).cut four_5_25 <|
  (goodA setting 2 12 17).cut four_5_26 <|
  (goodA setting 2 12 17).cut four_5_27 <|
  (goodA setting 2 12 17).cut four_5_28 <|
  (goodA setting 2 12 17).cut four_5_29 <|
  (goodA setting 2 12 17).cut four_5_30 <|
  (goodA setting 2 12 17).cut four_5_31 <|
  (goodA setting 2 12 17).cut four_5_32 <|
  (goodA setting 2 12 17).cut four_5_33 <|
  (goodA setting 2 12 17).cut four_5_34 <|
  (goodA setting 2 12 17).cut four_5_35 <|
  (goodA setting 2 12 17).cut four_5_36 <|
  (goodA setting 2 12 17).cut four_5_37 <|
  (goodA setting 2 12 17).cut four_5_38 <|
  (goodA setting 2 12 17).cut four_5_39 <|
  (goodA setting 2 12 17).cut four_5_40 <|
  (goodA setting 2 12 17).cut four_5_41 <|
  (goodA setting 2 12 17).cut four_5_42 <|
  (goodA setting 2 12 17).cut four_5_43 <|
  (goodA setting 2 12 17).cut four_5_44 <|
  (goodA setting 2 12 17).cut four_5_45 <|
  (goodA setting 2 12 17).cut four_5_46 <|
  (goodA setting 2 12 17).cut four_5_47 <|
  (goodA setting 2 12 17).cut four_5_48 <|
  (goodA setting 2 12 17).cut four_5_49 <|
  (goodA setting 2 12 17).cut four_5_50 <|
  (goodA setting 2 12 17).cut four_5_51 <|
  (goodA setting 2 12 17).cut four_5_52 <|
  (goodA setting 2 12 17).cut four_5_53 <|
  (goodA setting 2 12 17).stop four_5_54
theorem four_6 : FourDead 126 13 [] 0 :=
  (goodA setting 2 12 126).cut four_6_1 <|
  (goodA setting 2 12 126).cut four_6_2 <|
  (goodA setting 2 12 126).cut four_6_3 <|
  (goodA setting 2 12 126).cut four_6_4 <|
  (goodA setting 2 12 126).cut four_6_5 <|
  (goodA setting 2 12 126).cut four_6_6 <|
  (goodA setting 2 12 126).cut four_6_7 <|
  (goodA setting 2 12 126).cut four_6_8 <|
  (goodA setting 2 12 126).cut four_6_9 <|
  (goodA setting 2 12 126).cut four_6_10 <|
  (goodA setting 2 12 126).cut four_6_11 <|
  (goodA setting 2 12 126).cut four_6_12 <|
  (goodA setting 2 12 126).cut four_6_13 <|
  (goodA setting 2 12 126).cut four_6_14 <|
  (goodA setting 2 12 126).cut four_6_15 <|
  (goodA setting 2 12 126).cut four_6_16 <|
  (goodA setting 2 12 126).cut four_6_17 <|
  (goodA setting 2 12 126).cut four_6_18 <|
  (goodA setting 2 12 126).cut four_6_19 <|
  (goodA setting 2 12 126).cut four_6_20 <|
  (goodA setting 2 12 126).cut four_6_21 <|
  (goodA setting 2 12 126).cut four_6_22 <|
  (goodA setting 2 12 126).cut four_6_23 <|
  (goodA setting 2 12 126).cut four_6_24 <|
  (goodA setting 2 12 126).cut four_6_25 <|
  (goodA setting 2 12 126).cut four_6_26 <|
  (goodA setting 2 12 126).cut four_6_27 <|
  (goodA setting 2 12 126).cut four_6_28 <|
  (goodA setting 2 12 126).cut four_6_29 <|
  (goodA setting 2 12 126).cut four_6_30 <|
  (goodA setting 2 12 126).cut four_6_31 <|
  (goodA setting 2 12 126).cut four_6_32 <|
  (goodA setting 2 12 126).cut four_6_33 <|
  (goodA setting 2 12 126).cut four_6_34 <|
  (goodA setting 2 12 126).cut four_6_35 <|
  (goodA setting 2 12 126).cut four_6_36 <|
  (goodA setting 2 12 126).cut four_6_37 <|
  (goodA setting 2 12 126).cut four_6_38 <|
  (goodA setting 2 12 126).cut four_6_39 <|
  (goodA setting 2 12 126).cut four_6_40 <|
  (goodA setting 2 12 126).cut four_6_41 <|
  (goodA setting 2 12 126).cut four_6_42 <|
  (goodA setting 2 12 126).cut four_6_43 <|
  (goodA setting 2 12 126).cut four_6_44 <|
  (goodA setting 2 12 126).stop four_6_45
theorem four_7 : FourDead 37 13 [] 0 :=
  (goodA setting 2 12 37).cut four_7_1 <|
  (goodA setting 2 12 37).cut four_7_2 <|
  (goodA setting 2 12 37).cut four_7_3 <|
  (goodA setting 2 12 37).cut four_7_4 <|
  (goodA setting 2 12 37).cut four_7_5 <|
  (goodA setting 2 12 37).cut four_7_6 <|
  (goodA setting 2 12 37).cut four_7_7 <|
  (goodA setting 2 12 37).cut four_7_8 <|
  (goodA setting 2 12 37).cut four_7_9 <|
  (goodA setting 2 12 37).cut four_7_10 <|
  (goodA setting 2 12 37).cut four_7_11 <|
  (goodA setting 2 12 37).cut four_7_12 <|
  (goodA setting 2 12 37).cut four_7_13 <|
  (goodA setting 2 12 37).cut four_7_14 <|
  (goodA setting 2 12 37).cut four_7_15 <|
  (goodA setting 2 12 37).cut four_7_16 <|
  (goodA setting 2 12 37).cut four_7_17 <|
  (goodA setting 2 12 37).cut four_7_18 <|
  (goodA setting 2 12 37).cut four_7_19 <|
  (goodA setting 2 12 37).cut four_7_20 <|
  (goodA setting 2 12 37).cut four_7_21 <|
  (goodA setting 2 12 37).cut four_7_22 <|
  (goodA setting 2 12 37).cut four_7_23 <|
  (goodA setting 2 12 37).cut four_7_24 <|
  (goodA setting 2 12 37).cut four_7_25 <|
  (goodA setting 2 12 37).cut four_7_26 <|
  (goodA setting 2 12 37).cut four_7_27 <|
  (goodA setting 2 12 37).cut four_7_28 <|
  (goodA setting 2 12 37).cut four_7_29 <|
  (goodA setting 2 12 37).cut four_7_30 <|
  (goodA setting 2 12 37).cut four_7_31 <|
  (goodA setting 2 12 37).cut four_7_32 <|
  (goodA setting 2 12 37).stop four_7_33
theorem four_8 : FourDead 25 13 [] 0 :=
  (goodA setting 2 12 25).cut four_8_1 <|
  (goodA setting 2 12 25).cut four_8_2 <|
  (goodA setting 2 12 25).cut four_8_3 <|
  (goodA setting 2 12 25).cut four_8_4 <|
  (goodA setting 2 12 25).cut four_8_5 <|
  (goodA setting 2 12 25).cut four_8_6 <|
  (goodA setting 2 12 25).cut four_8_7 <|
  (goodA setting 2 12 25).cut four_8_8 <|
  (goodA setting 2 12 25).cut four_8_9 <|
  (goodA setting 2 12 25).cut four_8_10 <|
  (goodA setting 2 12 25).cut four_8_11 <|
  (goodA setting 2 12 25).cut four_8_12 <|
  (goodA setting 2 12 25).cut four_8_13 <|
  (goodA setting 2 12 25).cut four_8_14 <|
  (goodA setting 2 12 25).cut four_8_15 <|
  (goodA setting 2 12 25).stop four_8_16
theorem four_9 : FourDead 14 13 [] 0 :=
  (goodA setting 2 12 14).cut four_9_1 <|
  (goodA setting 2 12 14).cut four_9_2 <|
  (goodA setting 2 12 14).cut four_9_3 <|
  (goodA setting 2 12 14).cut four_9_4 <|
  (goodA setting 2 12 14).cut four_9_5 <|
  (goodA setting 2 12 14).cut four_9_6 <|
  (goodA setting 2 12 14).cut four_9_7 <|
  (goodA setting 2 12 14).cut four_9_8 <|
  (goodA setting 2 12 14).cut four_9_9 <|
  (goodA setting 2 12 14).cut four_9_10 <|
  (goodA setting 2 12 14).cut four_9_11 <|
  (goodA setting 2 12 14).cut four_9_12 <|
  (goodA setting 2 12 14).cut four_9_13 <|
  (goodA setting 2 12 14).cut four_9_14 <|
  (goodA setting 2 12 14).cut four_9_15 <|
  (goodA setting 2 12 14).cut four_9_16 <|
  (goodA setting 2 12 14).cut four_9_17 <|
  (goodA setting 2 12 14).cut four_9_18 <|
  (goodA setting 2 12 14).cut four_9_19 <|
  (goodA setting 2 12 14).cut four_9_20 <|
  (goodA setting 2 12 14).cut four_9_21 <|
  (goodA setting 2 12 14).cut four_9_22 <|
  (goodA setting 2 12 14).cut four_9_23 <|
  (goodA setting 2 12 14).cut four_9_24 <|
  (goodA setting 2 12 14).cut four_9_25 <|
  (goodA setting 2 12 14).stop four_9_26
theorem four_10 : FourDead 7 13 [] 0 :=
  (goodA setting 2 12 7).cut four_10_1 <|
  (goodA setting 2 12 7).cut four_10_2 <|
  (goodA setting 2 12 7).cut four_10_3 <|
  (goodA setting 2 12 7).cut four_10_4 <|
  (goodA setting 2 12 7).cut four_10_5 <|
  (goodA setting 2 12 7).cut four_10_6 <|
  (goodA setting 2 12 7).cut four_10_7 <|
  (goodA setting 2 12 7).cut four_10_8 <|
  (goodA setting 2 12 7).cut four_10_9 <|
  (goodA setting 2 12 7).cut four_10_10 <|
  (goodA setting 2 12 7).cut four_10_11 <|
  (goodA setting 2 12 7).cut four_10_12 <|
  (goodA setting 2 12 7).cut four_10_13 <|
  (goodA setting 2 12 7).cut four_10_14 <|
  (goodA setting 2 12 7).cut four_10_15 <|
  (goodA setting 2 12 7).cut four_10_16 <|
  (goodA setting 2 12 7).cut four_10_17 <|
  (goodA setting 2 12 7).cut four_10_18 <|
  (goodA setting 2 12 7).cut four_10_19 <|
  (goodA setting 2 12 7).cut four_10_20 <|
  (goodA setting 2 12 7).cut four_10_21 <|
  (goodA setting 2 12 7).cut four_10_22 <|
  (goodA setting 2 12 7).cut four_10_23 <|
  (goodA setting 2 12 7).cut four_10_24 <|
  (goodA setting 2 12 7).cut four_10_25 <|
  (goodA setting 2 12 7).cut four_10_26 <|
  (goodA setting 2 12 7).cut four_10_27 <|
  (goodA setting 2 12 7).stop four_10_28
theorem four_11 : FourDead 38 13 [] 0 :=
  (goodA setting 2 12 38).cut four_11_1 <|
  (goodA setting 2 12 38).cut four_11_2 <|
  (goodA setting 2 12 38).cut four_11_3 <|
  (goodA setting 2 12 38).cut four_11_4 <|
  (goodA setting 2 12 38).cut four_11_5 <|
  (goodA setting 2 12 38).cut four_11_6 <|
  (goodA setting 2 12 38).cut four_11_7 <|
  (goodA setting 2 12 38).cut four_11_8 <|
  (goodA setting 2 12 38).cut four_11_9 <|
  (goodA setting 2 12 38).cut four_11_10 <|
  (goodA setting 2 12 38).cut four_11_11 <|
  (goodA setting 2 12 38).cut four_11_12 <|
  (goodA setting 2 12 38).cut four_11_13 <|
  (goodA setting 2 12 38).cut four_11_14 <|
  (goodA setting 2 12 38).cut four_11_15 <|
  (goodA setting 2 12 38).cut four_11_16 <|
  (goodA setting 2 12 38).cut four_11_17 <|
  (goodA setting 2 12 38).cut four_11_18 <|
  (goodA setting 2 12 38).stop four_11_19
theorem four_12 : FourDead 89 13 [] 0 :=
  (goodA setting 2 12 89).cut four_12_1 <|
  (goodA setting 2 12 89).cut four_12_2 <|
  (goodA setting 2 12 89).cut four_12_3 <|
  (goodA setting 2 12 89).cut four_12_4 <|
  (goodA setting 2 12 89).cut four_12_5 <|
  (goodA setting 2 12 89).cut four_12_6 <|
  (goodA setting 2 12 89).cut four_12_7 <|
  (goodA setting 2 12 89).cut four_12_8 <|
  (goodA setting 2 12 89).cut four_12_9 <|
  (goodA setting 2 12 89).cut four_12_10 <|
  (goodA setting 2 12 89).cut four_12_11 <|
  (goodA setting 2 12 89).cut four_12_12 <|
  (goodA setting 2 12 89).cut four_12_13 <|
  (goodA setting 2 12 89).cut four_12_14 <|
  (goodA setting 2 12 89).cut four_12_15 <|
  (goodA setting 2 12 89).cut four_12_16 <|
  (goodA setting 2 12 89).stop four_12_17
theorem four_13 : FourDead 8 13 [] 0 :=
  (goodA setting 2 12 8).cut four_13_1 <|
  (goodA setting 2 12 8).cut four_13_2 <|
  (goodA setting 2 12 8).cut four_13_3 <|
  (goodA setting 2 12 8).cut four_13_4 <|
  (goodA setting 2 12 8).cut four_13_5 <|
  (goodA setting 2 12 8).cut four_13_6 <|
  (goodA setting 2 12 8).cut four_13_7 <|
  (goodA setting 2 12 8).cut four_13_8 <|
  (goodA setting 2 12 8).cut four_13_9 <|
  (goodA setting 2 12 8).cut four_13_10 <|
  (goodA setting 2 12 8).cut four_13_11 <|
  (goodA setting 2 12 8).cut four_13_12 <|
  (goodA setting 2 12 8).cut four_13_13 <|
  (goodA setting 2 12 8).cut four_13_14 <|
  (goodA setting 2 12 8).cut four_13_15 <|
  (goodA setting 2 12 8).cut four_13_16 <|
  (goodA setting 2 12 8).cut four_13_17 <|
  (goodA setting 2 12 8).cut four_13_18 <|
  (goodA setting 2 12 8).cut four_13_19 <|
  (goodA setting 2 12 8).cut four_13_20 <|
  (goodA setting 2 12 8).cut four_13_21 <|
  (goodA setting 2 12 8).cut four_13_22 <|
  (goodA setting 2 12 8).cut four_13_23 <|
  (goodA setting 2 12 8).stop four_13_24
theorem four_14 : FourDead 60 13 [] 0 :=
  (goodA setting 2 12 60).cut four_14_1 <|
  (goodA setting 2 12 60).cut four_14_2 <|
  (goodA setting 2 12 60).cut four_14_3 <|
  (goodA setting 2 12 60).cut four_14_4 <|
  (goodA setting 2 12 60).cut four_14_5 <|
  (goodA setting 2 12 60).cut four_14_6 <|
  (goodA setting 2 12 60).stop four_14_7
theorem four_15 : FourDead 64 13 [] 0 :=
  (goodA setting 2 12 64).cut four_15_1 <|
  (goodA setting 2 12 64).cut four_15_2 <|
  (goodA setting 2 12 64).cut four_15_3 <|
  (goodA setting 2 12 64).cut four_15_4 <|
  (goodA setting 2 12 64).cut four_15_5 <|
  (goodA setting 2 12 64).cut four_15_6 <|
  (goodA setting 2 12 64).cut four_15_7 <|
  (goodA setting 2 12 64).cut four_15_8 <|
  (goodA setting 2 12 64).stop four_15_9
theorem four_16 : FourDead 160 13 [] 0 :=
  (goodA setting 2 12 160).cut four_16_1 <|
  (goodA setting 2 12 160).cut four_16_2 <|
  (goodA setting 2 12 160).cut four_16_3 <|
  (goodA setting 2 12 160).cut four_16_4 <|
  (goodA setting 2 12 160).cut four_16_5 <|
  (goodA setting 2 12 160).cut four_16_6 <|
  (goodA setting 2 12 160).cut four_16_7 <|
  (goodA setting 2 12 160).cut four_16_8 <|
  (goodA setting 2 12 160).cut four_16_9 <|
  (goodA setting 2 12 160).cut four_16_10 <|
  (goodA setting 2 12 160).cut four_16_11 <|
  (goodA setting 2 12 160).stop four_16_12
theorem four_17 : FourDead 127 13 [] 0 :=
  (goodA setting 2 12 127).cut four_17_1 <|
  (goodA setting 2 12 127).cut four_17_2 <|
  (goodA setting 2 12 127).cut four_17_3 <|
  (goodA setting 2 12 127).cut four_17_4 <|
  (goodA setting 2 12 127).cut four_17_5 <|
  (goodA setting 2 12 127).cut four_17_6 <|
  (goodA setting 2 12 127).cut four_17_7 <|
  (goodA setting 2 12 127).cut four_17_8 <|
  (goodA setting 2 12 127).cut four_17_9 <|
  (goodA setting 2 12 127).cut four_17_10 <|
  (goodA setting 2 12 127).cut four_17_11 <|
  (goodA setting 2 12 127).cut four_17_12 <|
  (goodA setting 2 12 127).cut four_17_13 <|
  (goodA setting 2 12 127).stop four_17_14
theorem four_18 : FourDead 30 13 [] 0 :=
  (goodA setting 2 12 30).cut four_18_1 <|
  (goodA setting 2 12 30).cut four_18_2 <|
  (goodA setting 2 12 30).cut four_18_3 <|
  (goodA setting 2 12 30).cut four_18_4 <|
  (goodA setting 2 12 30).cut four_18_5 <|
  (goodA setting 2 12 30).stop four_18_6
theorem four_19 : FourDead 141 13 [] 0 :=
  (goodA setting 2 12 141).cut four_19_1 <|
  (goodA setting 2 12 141).cut four_19_2 <|
  (goodA setting 2 12 141).cut four_19_3 <|
  (goodA setting 2 12 141).cut four_19_4 <|
  (goodA setting 2 12 141).cut four_19_5 <|
  (goodA setting 2 12 141).cut four_19_6 <|
  (goodA setting 2 12 141).cut four_19_7 <|
  (goodA setting 2 12 141).stop four_19_8
theorem four_20 : FourDead 82 13 [] 0 :=
  (goodA setting 2 12 82).cut four_20_1 <|
  (goodA setting 2 12 82).cut four_20_2 <|
  (goodA setting 2 12 82).stop four_20_3
theorem four_21 : FourDead 98 13 [] 0 :=
  (goodA setting 2 12 98).cut four_21_1 <|
  (goodA setting 2 12 98).cut four_21_2 <|
  (goodA setting 2 12 98).cut four_21_3 <|
  (goodA setting 2 12 98).stop four_21_4
theorem four_22 : FourDead 20 13 [] 0 :=
  (goodA setting 2 12 20).cut four_22_1 <|
  (goodA setting 2 12 20).cut four_22_2 <|
  (goodA setting 2 12 20).stop four_22_3
theorem four_23 : FourDead 51 13 [] 0 :=
  (goodA setting 2 12 51).cut four_23_1 <|
  (goodA setting 2 12 51).cut four_23_2 <|
  (goodA setting 2 12 51).cut four_23_3 <|
  (goodA setting 2 12 51).stop four_23_4
theorem four_24 : FourDead 183 13 [] 0 :=
  (goodA setting 2 12 183).cut four_24_1 <|
  (goodA setting 2 12 183).cut four_24_2 <|
  (goodA setting 2 12 183).stop four_24_3
theorem four_25 : FourDead 19 13 [] 0 :=
  (goodA setting 2 12 19).cut four_25_1 <|
  (goodA setting 2 12 19).stop four_25_2
theorem four_26 : FourDead 3 13 [] 0 :=
  (goodA setting 2 12 3).cut four_26_1 <|
  (goodA setting 2 12 3).stop four_26_2
theorem four_27 : FourDead 104 13 [] 0 :=
  (goodA setting 2 12 104).cut four_27_1 <|
  (goodA setting 2 12 104).stop four_27_2
theorem four_28 : FourDead 53 13 [] 0 :=
  (goodA setting 2 12 53).cut four_28_1 <|
  (goodA setting 2 12 53).cut four_28_2 <|
  (goodA setting 2 12 53).cut four_28_3 <|
  (goodA setting 2 12 53).stop four_28_4
theorem four_29 : FourDead 12 13 [] 0 :=
  (goodA setting 2 12 12).cut four_29_1 <|
  (goodA setting 2 12 12).stop four_29_2
theorem four_30 : FourDead 97 13 [] 0 :=
  (goodA setting 2 12 97).cut four_30_1 <|
  (goodA setting 2 12 97).stop four_30_2
theorem four_31 : FourDead 39 13 [] 0 :=
  (goodA setting 2 12 39).cut four_31_1 <|
  (goodA setting 2 12 39).stop four_31_2
theorem four_32 : FourDead 4 13 [] 0 :=
  (goodA setting 2 12 4).cut four_32_1 <|
  (goodA setting 2 12 4).stop four_32_2
theorem four_33 : FourDead 16 13 [] 0 :=
  (goodA setting 2 12 16).cut four_33_1 <|
  (goodA setting 2 12 16).stop four_33_2
theorem clique_0 : CliqueDead 11 [] 0 :=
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
  (goodK setting).cut clique_0_16 <|
  (goodK setting).cut clique_0_17 <|
  (goodK setting).cut clique_0_18 <|
  (goodK setting).cut clique_0_19 <|
  (goodK setting).cut clique_0_20 <|
  (goodK setting).cut clique_0_21 <|
  (goodK setting).cut clique_0_22 <|
  (goodK setting).cut clique_0_23 <|
  (goodK setting).cut clique_0_24 <|
  (goodK setting).cut clique_0_25 <|
  (goodK setting).stop clique_0_26
theorem pair_0 : PairDead 75 0 :=
  setting.pairs_cut pair_0_1 <|
  setting.pairs_cut pair_0_2 <|
  DeadP.none
theorem pair_1 : PairDead 80 0 :=
  setting.pairs_cut pair_1_1 <|
  setting.pairs_cut pair_1_2 <|
  DeadP.none
theorem pair_2 : PairDead 12 0 :=
  setting.pairs_cut pair_2_1 <|
  setting.pairs_cut pair_2_2 <|
  DeadP.none
theorem pair_3 : PairDead 4 0 :=
  setting.pairs_cut pair_3_1 <|
  setting.pairs_cut pair_3_2 <|
  DeadP.none
theorem pair_4 : PairDead 168 0 :=
  setting.pairs_cut pair_4_1 <|
  setting.pairs_cut pair_4_2 <|
  DeadP.none
theorem pair_5 : PairDead 49 0 :=
  setting.pairs_cut pair_5_1 <|
  setting.pairs_cut pair_5_2 <|
  DeadP.none
theorem pair_6 : PairDead 121 0 :=
  setting.pairs_cut pair_6_1 <|
  setting.pairs_cut pair_6_2 <|
  DeadP.none
theorem pair_7 : PairDead 183 0 :=
  setting.pairs_cut pair_7_1 <|
  setting.pairs_cut pair_7_2 <|
  DeadP.none
theorem pair_8 : PairDead 187 0 :=
  setting.pairs_cut pair_8_1 <|
  setting.pairs_cut pair_8_2 <|
  DeadP.none
theorem pair_9 : PairDead 201 0 :=
  setting.pairs_cut pair_9_1 <|
  setting.pairs_cut pair_9_2 <|
  DeadP.none
theorem pair_10 : PairDead 27 0 :=
  setting.pairs_cut pair_10_1 <|
  setting.pairs_cut pair_10_2 <|
  DeadP.none
theorem pair_11 : PairDead 139 0 :=
  setting.pairs_cut pair_11_1 <|
  setting.pairs_cut pair_11_2 <|
  DeadP.none
theorem pair_12 : PairDead 97 0 :=
  setting.pairs_cut pair_12_1 <|
  setting.pairs_cut pair_12_2 <|
  setting.pairs_cut pair_12_3 <|
  DeadP.none
theorem pair_13 : PairDead 40 0 :=
  setting.pairs_cut pair_13_1 <|
  setting.pairs_cut pair_13_2 <|
  setting.pairs_cut pair_13_3 <|
  DeadP.none
theorem pair_14 : PairDead 156 0 :=
  setting.pairs_cut pair_14_1 <|
  setting.pairs_cut pair_14_2 <|
  setting.pairs_cut pair_14_3 <|
  DeadP.none
theorem pair_15 : PairDead 16 0 :=
  setting.pairs_cut pair_15_1 <|
  setting.pairs_cut pair_15_2 <|
  DeadP.none
theorem pair_16 : PairDead 175 0 :=
  setting.pairs_cut pair_16_1 <|
  setting.pairs_cut pair_16_2 <|
  setting.pairs_cut pair_16_3 <|
  DeadP.none
theorem pair_17 : PairDead 89 0 :=
  setting.pairs_cut pair_17_1 <|
  setting.pairs_cut pair_17_2 <|
  DeadP.none
theorem pair_18 : PairDead 176 0 :=
  setting.pairs_cut pair_18_1 <|
  setting.pairs_cut pair_18_2 <|
  DeadP.none
theorem pair_19 : PairDead 138 0 :=
  setting.pairs_cut pair_19_1 <|
  setting.pairs_cut pair_19_2 <|
  DeadP.none
theorem pair_20 : PairDead 3 0 :=
  setting.pairs_cut pair_20_1 <|
  setting.pairs_cut pair_20_2 <|
  DeadP.none
theorem pair_21 : PairDead 114 0 :=
  setting.pairs_cut pair_21_1 <|
  setting.pairs_cut pair_21_2 <|
  DeadP.none
theorem pair_22 : PairDead 66 0 :=
  setting.pairs_cut pair_22_1 <|
  setting.pairs_cut pair_22_2 <|
  DeadP.none
theorem pair_23 : PairDead 132 0 :=
  setting.pairs_cut pair_23_1 <|
  setting.pairs_cut pair_23_2 <|
  DeadP.none
theorem pair_24 : PairDead 147 0 :=
  setting.pairs_cut pair_24_1 <|
  setting.pairs_cut pair_24_2 <|
  DeadP.none
theorem pair_25 : PairDead 177 0 :=
  setting.pairs_cut pair_25_1 <|
  setting.pairs_cut pair_25_2 <|
  DeadP.none
theorem pair_26 : PairDead 8 0 :=
  setting.pairs_cut pair_26_1 <|
  setting.pairs_cut pair_26_2 <|
  DeadP.none
theorem pair_27 : PairDead 127 0 :=
  setting.pairs_cut pair_27_1 <|
  setting.pairs_cut pair_27_2 <|
  DeadP.none
theorem pair_28 : PairDead 86 0 :=
  setting.pairs_cut pair_28_1 <|
  setting.pairs_cut pair_28_2 <|
  DeadP.none
theorem pair_29 : PairDead 30 0 :=
  setting.pairs_cut pair_29_1 <|
  setting.pairs_cut pair_29_2 <|
  DeadP.none
theorem pair_30 : PairDead 96 0 :=
  setting.pairs_cut pair_30_1 <|
  setting.pairs_cut pair_30_2 <|
  DeadP.none
theorem pair_31 : PairDead 19 0 :=
  setting.pairs_cut pair_31_1 <|
  setting.pairs_cut pair_31_2 <|
  DeadP.none
theorem pair_32 : PairDead 181 0 :=
  setting.pairs_cut pair_32_1 <|
  setting.pairs_cut pair_32_2 <|
  DeadP.none
theorem pair_33 : PairDead 155 0 :=
  setting.pairs_cut pair_33_1 <|
  setting.pairs_cut pair_33_2 <|
  DeadP.none
theorem pair_34 : PairDead 39 0 :=
  setting.pairs_cut pair_34_1 <|
  setting.pairs_cut pair_34_2 <|
  DeadP.none
theorem pair_35 : PairDead 104 0 :=
  setting.pairs_cut pair_35_1 <|
  setting.pairs_cut pair_35_2 <|
  DeadP.none
theorem pair_36 : PairDead 141 0 :=
  setting.pairs_cut pair_36_1 <|
  setting.pairs_cut pair_36_2 <|
  DeadP.none
theorem pair_37 : PairDead 118 0 :=
  setting.pairs_cut pair_37_1 <|
  setting.pairs_cut pair_37_2 <|
  DeadP.none
theorem pair_38 : PairDead 160 0 :=
  setting.pairs_cut pair_38_1 <|
  setting.pairs_cut pair_38_2 <|
  DeadP.none
theorem pair_39 : PairDead 7 0 :=
  setting.pairs_cut pair_39_1 <|
  setting.pairs_cut pair_39_2 <|
  DeadP.none
theorem pair_40 : PairDead 150 0 :=
  setting.pairs_cut pair_40_1 <|
  setting.pairs_cut pair_40_2 <|
  DeadP.none
theorem pair_41 : PairDead 152 0 :=
  setting.pairs_cut pair_41_1 <|
  setting.pairs_cut pair_41_2 <|
  DeadP.none
theorem pair_42 : PairDead 78 0 :=
  setting.pairs_cut pair_42_1 <|
  setting.pairs_cut pair_42_2 <|
  DeadP.none
theorem pair_43 : PairDead 81 0 :=
  setting.pairs_cut pair_43_1 <|
  setting.pairs_cut pair_43_2 <|
  DeadP.none
theorem pair_44 : PairDead 149 0 :=
  setting.pairs_cut pair_44_1 <|
  setting.pairs_cut pair_44_2 <|
  DeadP.none
theorem pair_45 : PairDead 38 0 :=
  setting.pairs_cut pair_45_1 <|
  setting.pairs_cut pair_45_2 <|
  DeadP.none
theorem pair_46 : PairDead 43 0 :=
  setting.pairs_cut pair_46_1 <|
  setting.pairs_cut pair_46_2 <|
  DeadP.none
theorem pair_47 : PairDead 14 0 :=
  setting.pairs_cut pair_47_1 <|
  setting.pairs_cut pair_47_2 <|
  DeadP.none
theorem pair_48 : PairDead 98 0 :=
  setting.pairs_cut pair_48_1 <|
  setting.pairs_cut pair_48_2 <|
  DeadP.none
theorem pair_49 : PairDead 125 0 :=
  setting.pairs_cut pair_49_1 <|
  setting.pairs_cut pair_49_2 <|
  DeadP.none
theorem pair_50 : PairDead 115 0 :=
  setting.pairs_cut pair_50_1 <|
  setting.pairs_cut pair_50_2 <|
  DeadP.none
theorem pair_51 : PairDead 51 0 :=
  setting.pairs_cut pair_51_1 <|
  setting.pairs_cut pair_51_2 <|
  DeadP.none
theorem pair_52 : PairDead 84 0 :=
  setting.pairs_cut pair_52_1 <|
  setting.pairs_cut pair_52_2 <|
  DeadP.none
theorem pair_53 : PairDead 162 0 :=
  setting.pairs_cut pair_53_1 <|
  setting.pairs_cut pair_53_2 <|
  DeadP.none
theorem pair_54 : PairDead 204 0 :=
  setting.pairs_cut pair_54_1 <|
  setting.pairs_cut pair_54_2 <|
  DeadP.none
theorem pair_55 : PairDead 26 0 :=
  setting.pairs_cut pair_55_1 <|
  setting.pairs_cut pair_55_2 <|
  DeadP.none
theorem pair_56 : PairDead 68 0 :=
  setting.pairs_cut pair_56_1 <|
  setting.pairs_cut pair_56_2 <|
  DeadP.none
theorem pair_57 : PairDead 171 0 :=
  setting.pairs_cut pair_57_1 <|
  setting.pairs_cut pair_57_2 <|
  DeadP.none
theorem pair_58 : PairDead 169 0 :=
  setting.pairs_cut pair_58_1 <|
  setting.pairs_cut pair_58_2 <|
  DeadP.none
theorem pair_59 : PairDead 73 0 :=
  setting.pairs_cut pair_59_1 <|
  setting.pairs_cut pair_59_2 <|
  DeadP.none
theorem pair_60 : PairDead 17 0 :=
  setting.pairs_cut pair_60_1 <|
  setting.pairs_cut pair_60_2 <|
  DeadP.none
theorem pair_61 : PairDead 20 0 :=
  setting.pairs_cut pair_61_1 <|
  setting.pairs_cut pair_61_2 <|
  DeadP.none
theorem pair_62 : PairDead 165 0 :=
  setting.pairs_cut pair_62_1 <|
  setting.pairs_cut pair_62_2 <|
  DeadP.none
theorem pair_63 : PairDead 197 0 :=
  setting.pairs_cut pair_63_1 <|
  setting.pairs_cut pair_63_2 <|
  DeadP.none
theorem pair_64 : PairDead 130 0 :=
  setting.pairs_cut pair_64_1 <|
  setting.pairs_cut pair_64_2 <|
  DeadP.none
theorem pair_65 : PairDead 113 0 :=
  setting.pairs_cut pair_65_1 <|
  setting.pairs_cut pair_65_2 <|
  DeadP.none
theorem pair_66 : PairDead 107 0 :=
  setting.pairs_cut pair_66_1 <|
  setting.pairs_cut pair_66_2 <|
  DeadP.none
theorem pair_67 : PairDead 170 0 :=
  setting.pairs_cut pair_67_1 <|
  setting.pairs_cut pair_67_2 <|
  DeadP.none
theorem pair_68 : PairDead 124 0 :=
  setting.pairs_cut pair_68_1 <|
  setting.pairs_cut pair_68_2 <|
  DeadP.none
theorem pair_69 : PairDead 64 0 :=
  setting.pairs_cut pair_69_1 <|
  setting.pairs_cut pair_69_2 <|
  DeadP.none
theorem pair_70 : PairDead 21 0 :=
  setting.pairs_cut pair_70_1 <|
  setting.pairs_cut pair_70_2 <|
  DeadP.none
theorem pair_71 : PairDead 82 0 :=
  setting.pairs_cut pair_71_1 <|
  setting.pairs_cut pair_71_2 <|
  DeadP.none
theorem pair_72 : PairDead 200 0 :=
  setting.pairs_cut pair_72_1 <|
  setting.pairs_cut pair_72_2 <|
  DeadP.none
theorem pair_73 : PairDead 106 0 :=
  setting.pairs_cut pair_73_1 <|
  setting.pairs_cut pair_73_2 <|
  DeadP.none
theorem pair_74 : PairDead 185 0 :=
  setting.pairs_cut pair_74_1 <|
  setting.pairs_cut pair_74_2 <|
  DeadP.none
theorem pair_75 : PairDead 71 0 :=
  setting.pairs_cut pair_75_1 <|
  setting.pairs_cut pair_75_2 <|
  DeadP.none
theorem pair_76 : PairDead 190 0 :=
  setting.pairs_cut pair_76_1 <|
  setting.pairs_cut pair_76_2 <|
  DeadP.none
theorem pair_77 : PairDead 37 0 :=
  setting.pairs_cut pair_77_1 <|
  setting.pairs_cut pair_77_2 <|
  DeadP.none
theorem pair_78 : PairDead 128 0 :=
  setting.pairs_cut pair_78_1 <|
  DeadP.none
theorem pair_79 : PairDead 188 0 :=
  setting.pairs_cut pair_79_1 <|
  DeadP.none
theorem pair_80 : PairDead 53 0 :=
  setting.pairs_cut pair_80_1 <|
  DeadP.none
theorem pair_81 : PairDead 135 0 :=
  setting.pairs_cut pair_81_1 <|
  DeadP.none
theorem pair_82 : PairDead 196 0 :=
  setting.pairs_cut pair_82_1 <|
  DeadP.none
theorem pair_83 : PairDead 151 0 :=
  setting.pairs_cut pair_83_1 <|
  DeadP.none
theorem pair_84 : PairDead 15 0 :=
  setting.pairs_cut pair_84_1 <|
  DeadP.none
theorem pair_85 : PairDead 60 0 :=
  setting.pairs_cut pair_85_1 <|
  DeadP.none
theorem pair_86 : PairDead 186 0 :=
  setting.pairs_cut pair_86_1 <|
  DeadP.none
theorem pair_87 : PairDead 74 0 :=
  setting.pairs_cut pair_87_1 <|
  DeadP.none
theorem pair_88 : PairDead 144 0 :=
  setting.pairs_cut pair_88_1 <|
  DeadP.none
theorem pair_89 : PairDead 46 0 :=
  setting.pairs_cut pair_89_1 <|
  DeadP.none
theorem pair_90 : PairDead 198 0 :=
  setting.pairs_cut pair_90_1 <|
  DeadP.none
theorem pair_91 : PairDead 59 0 :=
  setting.pairs_cut pair_91_1 <|
  DeadP.none
theorem pair_92 : PairDead 166 0 :=
  setting.pairs_cut pair_92_1 <|
  DeadP.none
theorem pair_93 : PairDead 31 0 :=
  setting.pairs_cut pair_93_1 <|
  DeadP.none
theorem pair_94 : PairDead 126 0 :=
  setting.pairs_cut pair_94_1 <|
  DeadP.none
theorem pair_95 : PairDead 146 0 :=
  setting.pairs_cut pair_95_1 <|
  DeadP.none
theorem pair_96 : PairDead 34 0 :=
  setting.pairs_cut pair_96_1 <|
  DeadP.none
theorem pair_97 : PairDead 25 0 :=
  setting.pairs_cut pair_97_1 <|
  DeadP.none
theorem pair_98 : PairDead 47 0 :=
  setting.pairs_cut pair_98_1 <|
  DeadP.none
theorem pair_99 : PairDead 22 0 :=
  setting.pairs_cut pair_99_1 <|
  DeadP.none
theorem pair_100 : PairDead 44 0 :=
  setting.pairs_cut pair_100_1 <|
  DeadP.none
theorem pair_101 : PairDead 99 0 :=
  setting.pairs_cut pair_101_1 <|
  DeadP.none

theorem triangles : ∀ r ∈ reps, TriangleDead r 14 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨tri_0, List.forall_mem_cons.2 ⟨tri_1, List.forall_mem_cons.2 ⟨tri_2, List.forall_mem_cons.2 ⟨tri_3, List.forall_mem_cons.2 ⟨tri_4, List.forall_mem_cons.2 ⟨tri_5, List.forall_mem_cons.2 ⟨tri_6, List.forall_mem_cons.2 ⟨tri_7, List.forall_mem_cons.2 ⟨tri_8, List.forall_mem_cons.2 ⟨tri_9, List.forall_mem_cons.2 ⟨tri_10, List.forall_mem_cons.2 ⟨tri_11, List.forall_mem_cons.2 ⟨tri_12, List.forall_mem_cons.2 ⟨tri_13, List.forall_mem_cons.2 ⟨tri_14, List.forall_mem_cons.2 ⟨tri_15, List.forall_mem_cons.2 ⟨tri_16, List.forall_mem_cons.2 ⟨tri_17, List.forall_mem_cons.2 ⟨tri_18, List.forall_mem_cons.2 ⟨tri_19, List.forall_mem_cons.2 ⟨tri_20, List.forall_mem_cons.2 ⟨tri_21, List.forall_mem_cons.2 ⟨tri_22, List.forall_mem_cons.2 ⟨tri_23, List.forall_mem_cons.2 ⟨tri_24, List.forall_mem_cons.2 ⟨tri_25, List.forall_mem_cons.2 ⟨tri_26, List.forall_mem_cons.2 ⟨tri_27, List.forall_mem_cons.2 ⟨tri_28, List.forall_mem_cons.2 ⟨tri_29, List.forall_mem_cons.2 ⟨tri_30, List.forall_mem_cons.2 ⟨tri_31, List.forall_mem_cons.2 ⟨tri_32, List.forall_mem_cons.2 ⟨tri_33, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem twos : ∀ r ∈ reps, TwoDead r 11 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨two_0, List.forall_mem_cons.2 ⟨two_1, List.forall_mem_cons.2 ⟨two_2, List.forall_mem_cons.2 ⟨two_3, List.forall_mem_cons.2 ⟨two_4, List.forall_mem_cons.2 ⟨two_5, List.forall_mem_cons.2 ⟨two_6, List.forall_mem_cons.2 ⟨two_7, List.forall_mem_cons.2 ⟨two_8, List.forall_mem_cons.2 ⟨two_9, List.forall_mem_cons.2 ⟨two_10, List.forall_mem_cons.2 ⟨two_11, List.forall_mem_cons.2 ⟨two_12, List.forall_mem_cons.2 ⟨two_13, List.forall_mem_cons.2 ⟨two_14, List.forall_mem_cons.2 ⟨two_15, List.forall_mem_cons.2 ⟨two_16, List.forall_mem_cons.2 ⟨two_17, List.forall_mem_cons.2 ⟨two_18, List.forall_mem_cons.2 ⟨two_19, List.forall_mem_cons.2 ⟨two_20, List.forall_mem_cons.2 ⟨two_21, List.forall_mem_cons.2 ⟨two_22, List.forall_mem_cons.2 ⟨two_23, List.forall_mem_cons.2 ⟨two_24, List.forall_mem_cons.2 ⟨two_25, List.forall_mem_cons.2 ⟨two_26, List.forall_mem_cons.2 ⟨two_27, List.forall_mem_cons.2 ⟨two_28, List.forall_mem_cons.2 ⟨two_29, List.forall_mem_cons.2 ⟨two_30, List.forall_mem_cons.2 ⟨two_31, List.forall_mem_cons.2 ⟨two_32, List.forall_mem_cons.2 ⟨two_33, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem threes : ∀ r ∈ reps, ThreeDead r 12 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨three_0, List.forall_mem_cons.2 ⟨three_1, List.forall_mem_cons.2 ⟨three_2, List.forall_mem_cons.2 ⟨three_3, List.forall_mem_cons.2 ⟨three_4, List.forall_mem_cons.2 ⟨three_5, List.forall_mem_cons.2 ⟨three_6, List.forall_mem_cons.2 ⟨three_7, List.forall_mem_cons.2 ⟨three_8, List.forall_mem_cons.2 ⟨three_9, List.forall_mem_cons.2 ⟨three_10, List.forall_mem_cons.2 ⟨three_11, List.forall_mem_cons.2 ⟨three_12, List.forall_mem_cons.2 ⟨three_13, List.forall_mem_cons.2 ⟨three_14, List.forall_mem_cons.2 ⟨three_15, List.forall_mem_cons.2 ⟨three_16, List.forall_mem_cons.2 ⟨three_17, List.forall_mem_cons.2 ⟨three_18, List.forall_mem_cons.2 ⟨three_19, List.forall_mem_cons.2 ⟨three_20, List.forall_mem_cons.2 ⟨three_21, List.forall_mem_cons.2 ⟨three_22, List.forall_mem_cons.2 ⟨three_23, List.forall_mem_cons.2 ⟨three_24, List.forall_mem_cons.2 ⟨three_25, List.forall_mem_cons.2 ⟨three_26, List.forall_mem_cons.2 ⟨three_27, List.forall_mem_cons.2 ⟨three_28, List.forall_mem_cons.2 ⟨three_29, List.forall_mem_cons.2 ⟨three_30, List.forall_mem_cons.2 ⟨three_31, List.forall_mem_cons.2 ⟨three_32, List.forall_mem_cons.2 ⟨three_33, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem fours : ∀ r ∈ reps, FourDead r 13 [] 0 := by
  unfold reps
  exact List.forall_mem_cons.2 ⟨four_0, List.forall_mem_cons.2 ⟨four_1, List.forall_mem_cons.2 ⟨four_2, List.forall_mem_cons.2 ⟨four_3, List.forall_mem_cons.2 ⟨four_4, List.forall_mem_cons.2 ⟨four_5, List.forall_mem_cons.2 ⟨four_6, List.forall_mem_cons.2 ⟨four_7, List.forall_mem_cons.2 ⟨four_8, List.forall_mem_cons.2 ⟨four_9, List.forall_mem_cons.2 ⟨four_10, List.forall_mem_cons.2 ⟨four_11, List.forall_mem_cons.2 ⟨four_12, List.forall_mem_cons.2 ⟨four_13, List.forall_mem_cons.2 ⟨four_14, List.forall_mem_cons.2 ⟨four_15, List.forall_mem_cons.2 ⟨four_16, List.forall_mem_cons.2 ⟨four_17, List.forall_mem_cons.2 ⟨four_18, List.forall_mem_cons.2 ⟨four_19, List.forall_mem_cons.2 ⟨four_20, List.forall_mem_cons.2 ⟨four_21, List.forall_mem_cons.2 ⟨four_22, List.forall_mem_cons.2 ⟨four_23, List.forall_mem_cons.2 ⟨four_24, List.forall_mem_cons.2 ⟨four_25, List.forall_mem_cons.2 ⟨four_26, List.forall_mem_cons.2 ⟨four_27, List.forall_mem_cons.2 ⟨four_28, List.forall_mem_cons.2 ⟨four_29, List.forall_mem_cons.2 ⟨four_30, List.forall_mem_cons.2 ⟨four_31, List.forall_mem_cons.2 ⟨four_32, List.forall_mem_cons.2 ⟨four_33, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem all_pairs : ∀ r ∈ reps2, PairDead r 0 := by
  unfold reps2
  exact List.forall_mem_cons.2 ⟨pair_0, List.forall_mem_cons.2 ⟨pair_1, List.forall_mem_cons.2 ⟨pair_2, List.forall_mem_cons.2 ⟨pair_3, List.forall_mem_cons.2 ⟨pair_4, List.forall_mem_cons.2 ⟨pair_5, List.forall_mem_cons.2 ⟨pair_6, List.forall_mem_cons.2 ⟨pair_7, List.forall_mem_cons.2 ⟨pair_8, List.forall_mem_cons.2 ⟨pair_9, List.forall_mem_cons.2 ⟨pair_10, List.forall_mem_cons.2 ⟨pair_11, List.forall_mem_cons.2 ⟨pair_12, List.forall_mem_cons.2 ⟨pair_13, List.forall_mem_cons.2 ⟨pair_14, List.forall_mem_cons.2 ⟨pair_15, List.forall_mem_cons.2 ⟨pair_16, List.forall_mem_cons.2 ⟨pair_17, List.forall_mem_cons.2 ⟨pair_18, List.forall_mem_cons.2 ⟨pair_19, List.forall_mem_cons.2 ⟨pair_20, List.forall_mem_cons.2 ⟨pair_21, List.forall_mem_cons.2 ⟨pair_22, List.forall_mem_cons.2 ⟨pair_23, List.forall_mem_cons.2 ⟨pair_24, List.forall_mem_cons.2 ⟨pair_25, List.forall_mem_cons.2 ⟨pair_26, List.forall_mem_cons.2 ⟨pair_27, List.forall_mem_cons.2 ⟨pair_28, List.forall_mem_cons.2 ⟨pair_29, List.forall_mem_cons.2 ⟨pair_30, List.forall_mem_cons.2 ⟨pair_31, List.forall_mem_cons.2 ⟨pair_32, List.forall_mem_cons.2 ⟨pair_33, List.forall_mem_cons.2 ⟨pair_34, List.forall_mem_cons.2 ⟨pair_35, List.forall_mem_cons.2 ⟨pair_36, List.forall_mem_cons.2 ⟨pair_37, List.forall_mem_cons.2 ⟨pair_38, List.forall_mem_cons.2 ⟨pair_39, List.forall_mem_cons.2 ⟨pair_40, List.forall_mem_cons.2 ⟨pair_41, List.forall_mem_cons.2 ⟨pair_42, List.forall_mem_cons.2 ⟨pair_43, List.forall_mem_cons.2 ⟨pair_44, List.forall_mem_cons.2 ⟨pair_45, List.forall_mem_cons.2 ⟨pair_46, List.forall_mem_cons.2 ⟨pair_47, List.forall_mem_cons.2 ⟨pair_48, List.forall_mem_cons.2 ⟨pair_49, List.forall_mem_cons.2 ⟨pair_50, List.forall_mem_cons.2 ⟨pair_51, List.forall_mem_cons.2 ⟨pair_52, List.forall_mem_cons.2 ⟨pair_53, List.forall_mem_cons.2 ⟨pair_54, List.forall_mem_cons.2 ⟨pair_55, List.forall_mem_cons.2 ⟨pair_56, List.forall_mem_cons.2 ⟨pair_57, List.forall_mem_cons.2 ⟨pair_58, List.forall_mem_cons.2 ⟨pair_59, List.forall_mem_cons.2 ⟨pair_60, List.forall_mem_cons.2 ⟨pair_61, List.forall_mem_cons.2 ⟨pair_62, List.forall_mem_cons.2 ⟨pair_63, List.forall_mem_cons.2 ⟨pair_64, List.forall_mem_cons.2 ⟨pair_65, List.forall_mem_cons.2 ⟨pair_66, List.forall_mem_cons.2 ⟨pair_67, List.forall_mem_cons.2 ⟨pair_68, List.forall_mem_cons.2 ⟨pair_69, List.forall_mem_cons.2 ⟨pair_70, List.forall_mem_cons.2 ⟨pair_71, List.forall_mem_cons.2 ⟨pair_72, List.forall_mem_cons.2 ⟨pair_73, List.forall_mem_cons.2 ⟨pair_74, List.forall_mem_cons.2 ⟨pair_75, List.forall_mem_cons.2 ⟨pair_76, List.forall_mem_cons.2 ⟨pair_77, List.forall_mem_cons.2 ⟨pair_78, List.forall_mem_cons.2 ⟨pair_79, List.forall_mem_cons.2 ⟨pair_80, List.forall_mem_cons.2 ⟨pair_81, List.forall_mem_cons.2 ⟨pair_82, List.forall_mem_cons.2 ⟨pair_83, List.forall_mem_cons.2 ⟨pair_84, List.forall_mem_cons.2 ⟨pair_85, List.forall_mem_cons.2 ⟨pair_86, List.forall_mem_cons.2 ⟨pair_87, List.forall_mem_cons.2 ⟨pair_88, List.forall_mem_cons.2 ⟨pair_89, List.forall_mem_cons.2 ⟨pair_90, List.forall_mem_cons.2 ⟨pair_91, List.forall_mem_cons.2 ⟨pair_92, List.forall_mem_cons.2 ⟨pair_93, List.forall_mem_cons.2 ⟨pair_94, List.forall_mem_cons.2 ⟨pair_95, List.forall_mem_cons.2 ⟨pair_96, List.forall_mem_cons.2 ⟨pair_97, List.forall_mem_cons.2 ⟨pair_98, List.forall_mem_cons.2 ⟨pair_99, List.forall_mem_cons.2 ⟨pair_100, List.forall_mem_cons.2 ⟨pair_101, fun _ x => absurd x List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every clique has at most 13 points. -/
theorem w13 : CliqueLe 821 sq 13 := clique_jobs setting (by decide) clique_0
/-- c ≤ 17 -/
theorem c17 : ClusterLe 821 sq 17 := cluster_jobs setting w13 (by decide) (by decide) reps_ok triangles reps2_ok all_pairs
/-- e(P) ≤ 11: the excess of a neighbourhood without the antipode. -/
theorem e11 (x : W 821) (H : Finset (W 821)) (nb : ∀ y ∈ H, (base 821 sq).Adj x y) (far : bar x ∉ H) (mu : Multi (base 821 sq) H) :
    H.card ≤ parts (base 821 sq) H + 11 :=
  excess_jobs setting w13 c17 (by decide) reps_ok (fun s hs => match s, hs with
    | 0, _ => twos | 1, _ => threes | 2, _ => fours
    | s+3, hs => absurd hs (by omega)) x H nb (Or.inr ⟨by decide,far⟩) mu

end Copies.Q821

#print axioms Copies.Q821.w13
#print axioms Copies.Q821.c17
#print axioms Copies.Q821.e11
