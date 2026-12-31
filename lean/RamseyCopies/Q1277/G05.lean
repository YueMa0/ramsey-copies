/- q = 1277: the pieces put together, part 5 of 6. -/
import RamseyCopies.Q1277.S029
import RamseyCopies.Q1277.S030
import RamseyCopies.Q1277.S031
import RamseyCopies.Q1277.S032
import RamseyCopies.Q1277.S033
import RamseyCopies.Q1277.S034
import RamseyCopies.Q1277.S035
import RamseyCopies.Q1277.S036
import RamseyCopies.Q1277.S037

namespace Copies.Q1277
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 198 steps

theorem iso3_6_at_2_dead : IsolatedDead 3 4 14 [2] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_2 <|
  (fitS setting half 3 18 4).cut iso3_6_3 <|
  (fitS setting half 3 18 4).stop iso3_6_4
theorem iso3_6_at_6_dead : IsolatedDead 3 4 14 [6] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_6 <|
  (fitS setting half 3 18 4).cut iso3_6_7 <|
  (fitS setting half 3 18 4).cut iso3_6_8 <|
  (fitS setting half 3 18 4).stop iso3_6_9
theorem iso3_6_at_8_dead : IsolatedDead 3 4 14 [8] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_11 <|
  (fitS setting half 3 18 4).cut iso3_6_12 <|
  (fitS setting half 3 18 4).cut iso3_6_13 <|
  (fitS setting half 3 18 4).cut iso3_6_14 <|
  (fitS setting half 3 18 4).cut iso3_6_15 <|
  (fitS setting half 3 18 4).stop iso3_6_16
theorem iso3_6_at_12_dead : IsolatedDead 3 4 14 [12] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_18 <|
  (fitS setting half 3 18 4).cut iso3_6_19 <|
  (fitS setting half 3 18 4).stop iso3_6_20
theorem iso3_6_at_15_dead : IsolatedDead 3 4 14 [15] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_22 <|
  (fitS setting half 3 18 4).cut iso3_6_23 <|
  (fitS setting half 3 18 4).cut iso3_6_24 <|
  (fitS setting half 3 18 4).stop iso3_6_25
theorem iso3_6_at_19_dead : IsolatedDead 3 4 14 [19] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_27 <|
  (fitS setting half 3 18 4).cut iso3_6_28 <|
  (fitS setting half 3 18 4).cut iso3_6_29 <|
  (fitS setting half 3 18 4).cut iso3_6_30 <|
  (fitS setting half 3 18 4).stop iso3_6_31
theorem iso3_6_at_21_dead : IsolatedDead 3 4 14 [21] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_33 <|
  (fitS setting half 3 18 4).cut iso3_6_34 <|
  (fitS setting half 3 18 4).cut iso3_6_35 <|
  (fitS setting half 3 18 4).stop iso3_6_36
theorem iso3_6_at_22_dead : IsolatedDead 3 4 14 [22] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_37 <|
  (fitS setting half 3 18 4).cut iso3_6_38 <|
  (fitS setting half 3 18 4).cut iso3_6_39 <|
  (fitS setting half 3 18 4).cut iso3_6_40 <|
  (fitS setting half 3 18 4).stop iso3_6_41
theorem iso3_6_at_23_dead : IsolatedDead 3 4 14 [23] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_42 <|
  (fitS setting half 3 18 4).cut iso3_6_43 <|
  (fitS setting half 3 18 4).cut iso3_6_44 <|
  (fitS setting half 3 18 4).cut iso3_6_45 <|
  (fitS setting half 3 18 4).cut iso3_6_46 <|
  (fitS setting half 3 18 4).stop iso3_6_47
theorem iso3_6_at_25_dead : IsolatedDead 3 4 14 [25] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_49 <|
  (fitS setting half 3 18 4).cut iso3_6_50 <|
  (fitS setting half 3 18 4).cut iso3_6_51 <|
  (fitS setting half 3 18 4).stop iso3_6_52
theorem iso3_6_at_37_dead : IsolatedDead 3 4 14 [37] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_54 <|
  (fitS setting half 3 18 4).cut iso3_6_55 <|
  (fitS setting half 3 18 4).cut iso3_6_56 <|
  (fitS setting half 3 18 4).stop iso3_6_57
theorem iso3_6_at_39_dead : IsolatedDead 3 4 14 [39] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_59 <|
  (fitS setting half 3 18 4).cut iso3_6_60 <|
  (fitS setting half 3 18 4).cut iso3_6_61 <|
  (fitS setting half 3 18 4).cut iso3_6_62 <|
  (fitS setting half 3 18 4).stop iso3_6_63
theorem iso3_6_at_41_dead : IsolatedDead 3 4 14 [41] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_65 <|
  (fitS setting half 3 18 4).cut iso3_6_66 <|
  (fitS setting half 3 18 4).stop iso3_6_67
theorem iso3_6_at_48_dead : IsolatedDead 3 4 14 [48] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_69 <|
  (fitS setting half 3 18 4).cut iso3_6_70 <|
  (fitS setting half 3 18 4).cut iso3_6_71 <|
  (fitS setting half 3 18 4).stop iso3_6_72
theorem iso3_6_at_53_dead : IsolatedDead 3 4 14 [53] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_74 <|
  (fitS setting half 3 18 4).cut iso3_6_75 <|
  (fitS setting half 3 18 4).cut iso3_6_76 <|
  (fitS setting half 3 18 4).cut iso3_6_77 <|
  (fitS setting half 3 18 4).stop iso3_6_78
theorem iso3_6_at_63_dead : IsolatedDead 3 4 14 [63] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_80 <|
  (fitS setting half 3 18 4).cut iso3_6_81 <|
  (fitS setting half 3 18 4).stop iso3_6_82
theorem iso3_6_at_67_dead : IsolatedDead 3 4 14 [67] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_84 <|
  (fitS setting half 3 18 4).cut iso3_6_85 <|
  (fitS setting half 3 18 4).cut iso3_6_86 <|
  (fitS setting half 3 18 4).cut iso3_6_87 <|
  (fitS setting half 3 18 4).stop iso3_6_88
theorem iso3_6_at_77_dead : IsolatedDead 3 4 14 [77] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_90 <|
  (fitS setting half 3 18 4).cut iso3_6_91 <|
  (fitS setting half 3 18 4).stop iso3_6_92
theorem iso3_6_at_81_dead : IsolatedDead 3 4 14 [81] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_94 <|
  (fitS setting half 3 18 4).cut iso3_6_95 <|
  (fitS setting half 3 18 4).cut iso3_6_96 <|
  (fitS setting half 3 18 4).stop iso3_6_97
theorem iso3_6_at_86_dead : IsolatedDead 3 4 14 [86] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_99 <|
  (fitS setting half 3 18 4).cut iso3_6_100 <|
  (fitS setting half 3 18 4).cut iso3_6_101 <|
  (fitS setting half 3 18 4).stop iso3_6_102
theorem iso3_6_at_94_dead : IsolatedDead 3 4 14 [94] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_104 <|
  (fitS setting half 3 18 4).cut iso3_6_105 <|
  (fitS setting half 3 18 4).cut iso3_6_106 <|
  (fitS setting half 3 18 4).stop iso3_6_107
theorem iso3_6_at_96_dead : IsolatedDead 3 4 14 [96] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_109 <|
  (fitS setting half 3 18 4).cut iso3_6_110 <|
  (fitS setting half 3 18 4).cut iso3_6_111 <|
  (fitS setting half 3 18 4).stop iso3_6_112
theorem iso3_6_at_105_dead : IsolatedDead 3 4 14 [105] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_114 <|
  (fitS setting half 3 18 4).cut iso3_6_115 <|
  (fitS setting half 3 18 4).stop iso3_6_116
theorem iso3_6_at_108_dead : IsolatedDead 3 4 14 [108] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_118 <|
  (fitS setting half 3 18 4).cut iso3_6_119 <|
  (fitS setting half 3 18 4).cut iso3_6_120 <|
  (fitS setting half 3 18 4).stop iso3_6_121
theorem iso3_6_at_110_dead : IsolatedDead 3 4 14 [110] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_123 <|
  (fitS setting half 3 18 4).cut iso3_6_124 <|
  (fitS setting half 3 18 4).cut iso3_6_125 <|
  (fitS setting half 3 18 4).stop iso3_6_126
theorem iso3_6_at_114_dead : IsolatedDead 3 4 14 [114] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_128 <|
  (fitS setting half 3 18 4).cut iso3_6_129 <|
  (fitS setting half 3 18 4).stop iso3_6_130
theorem iso3_6_at_136_dead : IsolatedDead 3 4 14 [136] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_132 <|
  (fitS setting half 3 18 4).cut iso3_6_133 <|
  (fitS setting half 3 18 4).cut iso3_6_134 <|
  (fitS setting half 3 18 4).stop iso3_6_135
theorem iso3_6_at_143_dead : IsolatedDead 3 4 14 [143] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_137 <|
  (fitS setting half 3 18 4).cut iso3_6_138 <|
  (fitS setting half 3 18 4).stop iso3_6_139
theorem iso3_6_at_146_dead : IsolatedDead 3 4 14 [146] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_141 <|
  (fitS setting half 3 18 4).cut iso3_6_142 <|
  (fitS setting half 3 18 4).cut iso3_6_143 <|
  (fitS setting half 3 18 4).stop iso3_6_144
theorem iso3_6_at_166_dead : IsolatedDead 3 4 14 [166] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_147 <|
  (fitS setting half 3 18 4).cut iso3_6_148 <|
  (fitS setting half 3 18 4).cut iso3_6_149 <|
  (fitS setting half 3 18 4).cut iso3_6_150 <|
  (fitS setting half 3 18 4).stop iso3_6_151
theorem iso3_6_at_170_dead : IsolatedDead 3 4 14 [170] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_153 <|
  (fitS setting half 3 18 4).cut iso3_6_154 <|
  (fitS setting half 3 18 4).stop iso3_6_155
theorem iso3_6_at_195_dead : IsolatedDead 3 4 14 [195] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_157 <|
  (fitS setting half 3 18 4).cut iso3_6_158 <|
  (fitS setting half 3 18 4).stop iso3_6_159
theorem iso3_6_at_247_dead : IsolatedDead 3 4 14 [247] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_164 <|
  (fitS setting half 3 18 4).cut iso3_6_165 <|
  (fitS setting half 3 18 4).cut iso3_6_166 <|
  (fitS setting half 3 18 4).stop iso3_6_167
theorem iso3_6_at_256_dead : IsolatedDead 3 4 14 [256] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_169 <|
  (fitS setting half 3 18 4).cut iso3_6_170 <|
  (fitS setting half 3 18 4).cut iso3_6_171 <|
  (fitS setting half 3 18 4).stop iso3_6_172
theorem iso3_6_at_263_dead : IsolatedDead 3 4 14 [263] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_174 <|
  (fitS setting half 3 18 4).cut iso3_6_175 <|
  (fitS setting half 3 18 4).stop iso3_6_176
theorem iso3_6_at_267_dead : IsolatedDead 3 4 14 [267] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_178 <|
  (fitS setting half 3 18 4).cut iso3_6_179 <|
  (fitS setting half 3 18 4).stop iso3_6_180
theorem iso3_6_at_275_dead : IsolatedDead 3 4 14 [275] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_182 <|
  (fitS setting half 3 18 4).cut iso3_6_183 <|
  (fitS setting half 3 18 4).cut iso3_6_184 <|
  (fitS setting half 3 18 4).cut iso3_6_185 <|
  (fitS setting half 3 18 4).stop iso3_6_186
theorem iso3_6_at_312_dead : IsolatedDead 3 4 14 [312] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_193 <|
  (fitS setting half 3 18 4).cut iso3_6_194 <|
  (fitS setting half 3 18 4).stop iso3_6_195
theorem iso3_6_at_325_dead : IsolatedDead 3 4 14 [325] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_199 <|
  (fitS setting half 3 18 4).cut iso3_6_200 <|
  (fitS setting half 3 18 4).stop iso3_6_201
theorem iso3_6_at_354_dead : IsolatedDead 3 4 14 [354] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_208 <|
  (fitS setting half 3 18 4).cut iso3_6_209 <|
  (fitS setting half 3 18 4).stop iso3_6_210
theorem iso3_6 : IsolatedDead 3 4 15 [] 0 :=
  (fitS setting half 3 18 4).cut iso3_6_1 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_2_dead <|
  (fitS setting half 3 18 4).cut iso3_6_5 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_6_dead <|
  (fitS setting half 3 18 4).cut iso3_6_10 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_8_dead <|
  (fitS setting half 3 18 4).cut iso3_6_17 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_12_dead <|
  (fitS setting half 3 18 4).cut iso3_6_21 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_15_dead <|
  (fitS setting half 3 18 4).cut iso3_6_26 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_19_dead <|
  (fitS setting half 3 18 4).cut iso3_6_32 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_21_dead <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_22_dead <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_23_dead <|
  (fitS setting half 3 18 4).cut iso3_6_48 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_25_dead <|
  (fitS setting half 3 18 4).cut iso3_6_53 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_37_dead <|
  (fitS setting half 3 18 4).cut iso3_6_58 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_39_dead <|
  (fitS setting half 3 18 4).cut iso3_6_64 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_41_dead <|
  (fitS setting half 3 18 4).cut iso3_6_68 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_48_dead <|
  (fitS setting half 3 18 4).cut iso3_6_73 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_53_dead <|
  (fitS setting half 3 18 4).cut iso3_6_79 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_63_dead <|
  (fitS setting half 3 18 4).cut iso3_6_83 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_67_dead <|
  (fitS setting half 3 18 4).cut iso3_6_89 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_77_dead <|
  (fitS setting half 3 18 4).cut iso3_6_93 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_81_dead <|
  (fitS setting half 3 18 4).cut iso3_6_98 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_86_dead <|
  (fitS setting half 3 18 4).cut iso3_6_103 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_94_dead <|
  (fitS setting half 3 18 4).cut iso3_6_108 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_96_dead <|
  (fitS setting half 3 18 4).cut iso3_6_113 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_105_dead <|
  (fitS setting half 3 18 4).cut iso3_6_117 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_108_dead <|
  (fitS setting half 3 18 4).cut iso3_6_122 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_110_dead <|
  (fitS setting half 3 18 4).cut iso3_6_127 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_114_dead <|
  (fitS setting half 3 18 4).cut iso3_6_131 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_136_dead <|
  (fitS setting half 3 18 4).cut iso3_6_136 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_143_dead <|
  (fitS setting half 3 18 4).cut iso3_6_140 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_146_dead <|
  (fitS setting half 3 18 4).cut iso3_6_145 <|
  (fitS setting half 3 18 4).cut iso3_6_146 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_166_dead <|
  (fitS setting half 3 18 4).cut iso3_6_152 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_170_dead <|
  (fitS setting half 3 18 4).cut iso3_6_156 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_195_dead <|
  (fitS setting half 3 18 4).cut iso3_6_160 <|
  (fitS setting half 3 18 4).cut iso3_6_161 <|
  (fitS setting half 3 18 4).cut iso3_6_162 <|
  (fitS setting half 3 18 4).cut iso3_6_163 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_247_dead <|
  (fitS setting half 3 18 4).cut iso3_6_168 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_256_dead <|
  (fitS setting half 3 18 4).cut iso3_6_173 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_263_dead <|
  (fitS setting half 3 18 4).cut iso3_6_177 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_267_dead <|
  (fitS setting half 3 18 4).cut iso3_6_181 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_275_dead <|
  (fitS setting half 3 18 4).cut iso3_6_187 <|
  (fitS setting half 3 18 4).cut iso3_6_188 <|
  (fitS setting half 3 18 4).cut iso3_6_189 <|
  (fitS setting half 3 18 4).cut iso3_6_190 <|
  (fitS setting half 3 18 4).cut iso3_6_191 <|
  (fitS setting half 3 18 4).cut iso3_6_192 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_312_dead <|
  (fitS setting half 3 18 4).cut iso3_6_196 <|
  (fitS setting half 3 18 4).cut iso3_6_197 <|
  (fitS setting half 3 18 4).cut iso3_6_198 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_325_dead <|
  (fitS setting half 3 18 4).cut iso3_6_202 <|
  (fitS setting half 3 18 4).cut iso3_6_203 <|
  (fitS setting half 3 18 4).cut iso3_6_204 <|
  (fitS setting half 3 18 4).cut iso3_6_205 <|
  (fitS setting half 3 18 4).cut iso3_6_206 <|
  (fitS setting half 3 18 4).cut iso3_6_207 <|
  (fitS setting half 3 18 4).point (path := []) iso3_6_at_354_dead <|
  (fitS setting half 3 18 4).cut iso3_6_211 <|
  (fitS setting half 3 18 4).cut iso3_6_212 <|
  (fitS setting half 3 18 4).cut iso3_6_213 <|
  (fitS setting half 3 18 4).cut iso3_6_214 <|
  (fitS setting half 3 18 4).cut iso3_6_215 <|
  (fitS setting half 3 18 4).cut iso3_6_216 <|
  (fitS setting half 3 18 4).cut iso3_6_217 <|
  (fitS setting half 3 18 4).cut iso3_6_218 <|
  (fitS setting half 3 18 4).cut iso3_6_219 <|
  (fitS setting half 3 18 4).cut iso3_6_220 <|
  (fitS setting half 3 18 4).cut iso3_6_221 <|
  (fitS setting half 3 18 4).cut iso3_6_222 <|
  (fitS setting half 3 18 4).cut iso3_6_223 <|
  (fitS setting half 3 18 4).cut iso3_6_224 <|
  (fitS setting half 3 18 4).cut iso3_6_225 <|
  (fitS setting half 3 18 4).cut iso3_6_226 <|
  (fitS setting half 3 18 4).cut iso3_6_227 <|
  (fitS setting half 3 18 4).cut iso3_6_228 <|
  (fitS setting half 3 18 4).cut iso3_6_229 <|
  (fitS setting half 3 18 4).cut iso3_6_230 <|
  (fitS setting half 3 18 4).cut iso3_6_231 <|
  (fitS setting half 3 18 4).cut iso3_6_232 <|
  (fitS setting half 3 18 4).cut iso3_6_233 <|
  (fitS setting half 3 18 4).cut iso3_6_234 <|
  (fitS setting half 3 18 4).cut iso3_6_235 <|
  (fitS setting half 3 18 4).cut iso3_6_236 <|
  (fitS setting half 3 18 4).cut iso3_6_237 <|
  (fitS setting half 3 18 4).cut iso3_6_238 <|
  (fitS setting half 3 18 4).cut iso3_6_239 <|
  (fitS setting half 3 18 4).cut iso3_6_240 <|
  (fitS setting half 3 18 4).cut iso3_6_241 <|
  (fitS setting half 3 18 4).cut iso3_6_242 <|
  (fitS setting half 3 18 4).stop iso3_6_243
theorem iso3_7_at_12_dead : IsolatedDead 3 305 14 [12] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_2 <|
  (fitS setting half 3 18 305).cut iso3_7_3 <|
  (fitS setting half 3 18 305).cut iso3_7_4 <|
  (fitS setting half 3 18 305).cut iso3_7_5 <|
  (fitS setting half 3 18 305).cut iso3_7_6 <|
  (fitS setting half 3 18 305).stop iso3_7_7
theorem iso3_7_at_21_dead : IsolatedDead 3 305 14 [21] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_9 <|
  (fitS setting half 3 18 305).cut iso3_7_10 <|
  (fitS setting half 3 18 305).cut iso3_7_11 <|
  (fitS setting half 3 18 305).stop iso3_7_12
theorem iso3_7_at_25_dead : IsolatedDead 3 305 14 [25] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_14 <|
  (fitS setting half 3 18 305).cut iso3_7_15 <|
  (fitS setting half 3 18 305).cut iso3_7_16 <|
  (fitS setting half 3 18 305).stop iso3_7_17
theorem iso3_7_at_27_dead : IsolatedDead 3 305 14 [27] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_19 <|
  (fitS setting half 3 18 305).cut iso3_7_20 <|
  (fitS setting half 3 18 305).cut iso3_7_21 <|
  (fitS setting half 3 18 305).stop iso3_7_22
theorem iso3_7_at_34_dead : IsolatedDead 3 305 14 [34] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_24 <|
  (fitS setting half 3 18 305).cut iso3_7_25 <|
  (fitS setting half 3 18 305).cut iso3_7_26 <|
  (fitS setting half 3 18 305).cut iso3_7_27 <|
  (fitS setting half 3 18 305).cut iso3_7_28 <|
  (fitS setting half 3 18 305).cut iso3_7_29 <|
  (fitS setting half 3 18 305).stop iso3_7_30
theorem iso3_7_at_37_dead : IsolatedDead 3 305 14 [37] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_32 <|
  (fitS setting half 3 18 305).cut iso3_7_33 <|
  (fitS setting half 3 18 305).cut iso3_7_34 <|
  (fitS setting half 3 18 305).cut iso3_7_35 <|
  (fitS setting half 3 18 305).cut iso3_7_36 <|
  (fitS setting half 3 18 305).cut iso3_7_37 <|
  (fitS setting half 3 18 305).stop iso3_7_38
theorem iso3_7_at_38_dead : IsolatedDead 3 305 14 [38] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_39 <|
  (fitS setting half 3 18 305).cut iso3_7_40 <|
  (fitS setting half 3 18 305).cut iso3_7_41 <|
  (fitS setting half 3 18 305).cut iso3_7_42 <|
  (fitS setting half 3 18 305).stop iso3_7_43
theorem iso3_7_at_40_dead : IsolatedDead 3 305 14 [40] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_45 <|
  (fitS setting half 3 18 305).cut iso3_7_46 <|
  (fitS setting half 3 18 305).stop iso3_7_47
theorem iso3_7_at_49_dead : IsolatedDead 3 305 14 [49] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_49 <|
  (fitS setting half 3 18 305).cut iso3_7_50 <|
  (fitS setting half 3 18 305).stop iso3_7_51
theorem iso3_7_at_53_dead : IsolatedDead 3 305 14 [53] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_53 <|
  (fitS setting half 3 18 305).cut iso3_7_54 <|
  (fitS setting half 3 18 305).stop iso3_7_55
theorem iso3_7_at_59_dead : IsolatedDead 3 305 14 [59] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_57 <|
  (fitS setting half 3 18 305).cut iso3_7_58 <|
  (fitS setting half 3 18 305).stop iso3_7_59
theorem iso3_7_at_70_dead : IsolatedDead 3 305 14 [70] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_61 <|
  (fitS setting half 3 18 305).cut iso3_7_62 <|
  (fitS setting half 3 18 305).cut iso3_7_63 <|
  (fitS setting half 3 18 305).cut iso3_7_64 <|
  (fitS setting half 3 18 305).cut iso3_7_65 <|
  (fitS setting half 3 18 305).stop iso3_7_66
theorem iso3_7_at_88_dead : IsolatedDead 3 305 14 [88] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_68 <|
  (fitS setting half 3 18 305).cut iso3_7_69 <|
  (fitS setting half 3 18 305).cut iso3_7_70 <|
  (fitS setting half 3 18 305).stop iso3_7_71
theorem iso3_7_at_95_dead : IsolatedDead 3 305 14 [95] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_73 <|
  (fitS setting half 3 18 305).cut iso3_7_74 <|
  (fitS setting half 3 18 305).stop iso3_7_75
theorem iso3_7_at_96_dead : IsolatedDead 3 305 14 [96] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_76 <|
  (fitS setting half 3 18 305).cut iso3_7_77 <|
  (fitS setting half 3 18 305).cut iso3_7_78 <|
  (fitS setting half 3 18 305).cut iso3_7_79 <|
  (fitS setting half 3 18 305).cut iso3_7_80 <|
  (fitS setting half 3 18 305).stop iso3_7_81
theorem iso3_7_at_110_dead : IsolatedDead 3 305 14 [110] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_83 <|
  (fitS setting half 3 18 305).cut iso3_7_84 <|
  (fitS setting half 3 18 305).cut iso3_7_85 <|
  (fitS setting half 3 18 305).stop iso3_7_86
theorem iso3_7_at_111_dead : IsolatedDead 3 305 14 [111] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_87 <|
  (fitS setting half 3 18 305).cut iso3_7_88 <|
  (fitS setting half 3 18 305).cut iso3_7_89 <|
  (fitS setting half 3 18 305).stop iso3_7_90
theorem iso3_7_at_114_dead : IsolatedDead 3 305 14 [114] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_92 <|
  (fitS setting half 3 18 305).cut iso3_7_93 <|
  (fitS setting half 3 18 305).cut iso3_7_94 <|
  (fitS setting half 3 18 305).stop iso3_7_95
theorem iso3_7_at_128_dead : IsolatedDead 3 305 14 [128] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_97 <|
  (fitS setting half 3 18 305).cut iso3_7_98 <|
  (fitS setting half 3 18 305).cut iso3_7_99 <|
  (fitS setting half 3 18 305).stop iso3_7_100
theorem iso3_7_at_138_dead : IsolatedDead 3 305 14 [138] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_102 <|
  (fitS setting half 3 18 305).cut iso3_7_103 <|
  (fitS setting half 3 18 305).cut iso3_7_104 <|
  (fitS setting half 3 18 305).stop iso3_7_105
theorem iso3_7_at_139_dead : IsolatedDead 3 305 14 [139] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_106 <|
  (fitS setting half 3 18 305).cut iso3_7_107 <|
  (fitS setting half 3 18 305).cut iso3_7_108 <|
  (fitS setting half 3 18 305).stop iso3_7_109
theorem iso3_7_at_166_dead : IsolatedDead 3 305 14 [166] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_111 <|
  (fitS setting half 3 18 305).cut iso3_7_112 <|
  (fitS setting half 3 18 305).cut iso3_7_113 <|
  (fitS setting half 3 18 305).stop iso3_7_114
theorem iso3_7_at_170_dead : IsolatedDead 3 305 14 [170] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_116 <|
  (fitS setting half 3 18 305).cut iso3_7_117 <|
  (fitS setting half 3 18 305).cut iso3_7_118 <|
  (fitS setting half 3 18 305).cut iso3_7_119 <|
  (fitS setting half 3 18 305).cut iso3_7_120 <|
  (fitS setting half 3 18 305).stop iso3_7_121
theorem iso3_7_at_171_dead : IsolatedDead 3 305 14 [171] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_122 <|
  (fitS setting half 3 18 305).cut iso3_7_123 <|
  (fitS setting half 3 18 305).cut iso3_7_124 <|
  (fitS setting half 3 18 305).stop iso3_7_125
theorem iso3_7_at_173_dead : IsolatedDead 3 305 14 [173] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_127 <|
  (fitS setting half 3 18 305).cut iso3_7_128 <|
  (fitS setting half 3 18 305).cut iso3_7_129 <|
  (fitS setting half 3 18 305).stop iso3_7_130
theorem iso3_7_at_177_dead : IsolatedDead 3 305 14 [177] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_132 <|
  (fitS setting half 3 18 305).cut iso3_7_133 <|
  (fitS setting half 3 18 305).cut iso3_7_134 <|
  (fitS setting half 3 18 305).stop iso3_7_135
theorem iso3_7_at_191_dead : IsolatedDead 3 305 14 [191] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_137 <|
  (fitS setting half 3 18 305).cut iso3_7_138 <|
  (fitS setting half 3 18 305).cut iso3_7_139 <|
  (fitS setting half 3 18 305).stop iso3_7_140
theorem iso3_7_at_194_dead : IsolatedDead 3 305 14 [194] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_142 <|
  (fitS setting half 3 18 305).cut iso3_7_143 <|
  (fitS setting half 3 18 305).cut iso3_7_144 <|
  (fitS setting half 3 18 305).stop iso3_7_145
theorem iso3_7_at_195_dead : IsolatedDead 3 305 14 [195] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_146 <|
  (fitS setting half 3 18 305).cut iso3_7_147 <|
  (fitS setting half 3 18 305).cut iso3_7_148 <|
  (fitS setting half 3 18 305).stop iso3_7_149
theorem iso3_7_at_201_dead : IsolatedDead 3 305 14 [201] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_151 <|
  (fitS setting half 3 18 305).cut iso3_7_152 <|
  (fitS setting half 3 18 305).cut iso3_7_153 <|
  (fitS setting half 3 18 305).cut iso3_7_154 <|
  (fitS setting half 3 18 305).cut iso3_7_155 <|
  (fitS setting half 3 18 305).stop iso3_7_156
theorem iso3_7_at_210_dead : IsolatedDead 3 305 14 [210] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_158 <|
  (fitS setting half 3 18 305).cut iso3_7_159 <|
  (fitS setting half 3 18 305).stop iso3_7_160
theorem iso3_7_at_217_dead : IsolatedDead 3 305 14 [217] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_162 <|
  (fitS setting half 3 18 305).cut iso3_7_163 <|
  (fitS setting half 3 18 305).stop iso3_7_164
theorem iso3_7_at_226_dead : IsolatedDead 3 305 14 [226] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_166 <|
  (fitS setting half 3 18 305).cut iso3_7_167 <|
  (fitS setting half 3 18 305).cut iso3_7_168 <|
  (fitS setting half 3 18 305).stop iso3_7_169
theorem iso3_7_at_235_dead : IsolatedDead 3 305 14 [235] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_171 <|
  (fitS setting half 3 18 305).cut iso3_7_172 <|
  (fitS setting half 3 18 305).cut iso3_7_173 <|
  (fitS setting half 3 18 305).stop iso3_7_174
theorem iso3_7_at_252_dead : IsolatedDead 3 305 14 [252] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_176 <|
  (fitS setting half 3 18 305).cut iso3_7_177 <|
  (fitS setting half 3 18 305).stop iso3_7_178
theorem iso3_7_at_256_dead : IsolatedDead 3 305 14 [256] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_180 <|
  (fitS setting half 3 18 305).cut iso3_7_181 <|
  (fitS setting half 3 18 305).cut iso3_7_182 <|
  (fitS setting half 3 18 305).stop iso3_7_183
theorem iso3_7_at_267_dead : IsolatedDead 3 305 14 [267] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_185 <|
  (fitS setting half 3 18 305).cut iso3_7_186 <|
  (fitS setting half 3 18 305).cut iso3_7_187 <|
  (fitS setting half 3 18 305).stop iso3_7_188
theorem iso3_7_at_278_dead : IsolatedDead 3 305 14 [278] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_190 <|
  (fitS setting half 3 18 305).cut iso3_7_191 <|
  (fitS setting half 3 18 305).stop iso3_7_192
theorem iso3_7_at_293_dead : IsolatedDead 3 305 14 [293] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_195 <|
  (fitS setting half 3 18 305).cut iso3_7_196 <|
  (fitS setting half 3 18 305).cut iso3_7_197 <|
  (fitS setting half 3 18 305).stop iso3_7_198
theorem iso3_7_at_300_dead : IsolatedDead 3 305 14 [300] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_200 <|
  (fitS setting half 3 18 305).cut iso3_7_201 <|
  (fitS setting half 3 18 305).stop iso3_7_202
theorem iso3_7_at_310_dead : IsolatedDead 3 305 14 [310] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_204 <|
  (fitS setting half 3 18 305).cut iso3_7_205 <|
  (fitS setting half 3 18 305).cut iso3_7_206 <|
  (fitS setting half 3 18 305).cut iso3_7_207 <|
  (fitS setting half 3 18 305).stop iso3_7_208
theorem iso3_7_at_338_dead : IsolatedDead 3 305 14 [338] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_215 <|
  (fitS setting half 3 18 305).cut iso3_7_216 <|
  (fitS setting half 3 18 305).stop iso3_7_217
theorem iso3_7_at_343_dead : IsolatedDead 3 305 14 [343] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_219 <|
  (fitS setting half 3 18 305).cut iso3_7_220 <|
  (fitS setting half 3 18 305).stop iso3_7_221
theorem iso3_7_at_345_dead : IsolatedDead 3 305 14 [345] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_223 <|
  (fitS setting half 3 18 305).cut iso3_7_224 <|
  (fitS setting half 3 18 305).stop iso3_7_225
theorem iso3_7_at_346_dead : IsolatedDead 3 305 14 [346] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_226 <|
  (fitS setting half 3 18 305).cut iso3_7_227 <|
  (fitS setting half 3 18 305).stop iso3_7_228
theorem iso3_7 : IsolatedDead 3 305 15 [] 0 :=
  (fitS setting half 3 18 305).cut iso3_7_1 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_12_dead <|
  (fitS setting half 3 18 305).cut iso3_7_8 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_21_dead <|
  (fitS setting half 3 18 305).cut iso3_7_13 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_25_dead <|
  (fitS setting half 3 18 305).cut iso3_7_18 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_27_dead <|
  (fitS setting half 3 18 305).cut iso3_7_23 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_34_dead <|
  (fitS setting half 3 18 305).cut iso3_7_31 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_37_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_38_dead <|
  (fitS setting half 3 18 305).cut iso3_7_44 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_40_dead <|
  (fitS setting half 3 18 305).cut iso3_7_48 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_49_dead <|
  (fitS setting half 3 18 305).cut iso3_7_52 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_53_dead <|
  (fitS setting half 3 18 305).cut iso3_7_56 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_59_dead <|
  (fitS setting half 3 18 305).cut iso3_7_60 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_70_dead <|
  (fitS setting half 3 18 305).cut iso3_7_67 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_88_dead <|
  (fitS setting half 3 18 305).cut iso3_7_72 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_95_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_96_dead <|
  (fitS setting half 3 18 305).cut iso3_7_82 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_110_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_111_dead <|
  (fitS setting half 3 18 305).cut iso3_7_91 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_114_dead <|
  (fitS setting half 3 18 305).cut iso3_7_96 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_128_dead <|
  (fitS setting half 3 18 305).cut iso3_7_101 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_138_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_139_dead <|
  (fitS setting half 3 18 305).cut iso3_7_110 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_166_dead <|
  (fitS setting half 3 18 305).cut iso3_7_115 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_170_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_171_dead <|
  (fitS setting half 3 18 305).cut iso3_7_126 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_173_dead <|
  (fitS setting half 3 18 305).cut iso3_7_131 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_177_dead <|
  (fitS setting half 3 18 305).cut iso3_7_136 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_191_dead <|
  (fitS setting half 3 18 305).cut iso3_7_141 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_194_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_195_dead <|
  (fitS setting half 3 18 305).cut iso3_7_150 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_201_dead <|
  (fitS setting half 3 18 305).cut iso3_7_157 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_210_dead <|
  (fitS setting half 3 18 305).cut iso3_7_161 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_217_dead <|
  (fitS setting half 3 18 305).cut iso3_7_165 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_226_dead <|
  (fitS setting half 3 18 305).cut iso3_7_170 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_235_dead <|
  (fitS setting half 3 18 305).cut iso3_7_175 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_252_dead <|
  (fitS setting half 3 18 305).cut iso3_7_179 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_256_dead <|
  (fitS setting half 3 18 305).cut iso3_7_184 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_267_dead <|
  (fitS setting half 3 18 305).cut iso3_7_189 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_278_dead <|
  (fitS setting half 3 18 305).cut iso3_7_193 <|
  (fitS setting half 3 18 305).cut iso3_7_194 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_293_dead <|
  (fitS setting half 3 18 305).cut iso3_7_199 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_300_dead <|
  (fitS setting half 3 18 305).cut iso3_7_203 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_310_dead <|
  (fitS setting half 3 18 305).cut iso3_7_209 <|
  (fitS setting half 3 18 305).cut iso3_7_210 <|
  (fitS setting half 3 18 305).cut iso3_7_211 <|
  (fitS setting half 3 18 305).cut iso3_7_212 <|
  (fitS setting half 3 18 305).cut iso3_7_213 <|
  (fitS setting half 3 18 305).cut iso3_7_214 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_338_dead <|
  (fitS setting half 3 18 305).cut iso3_7_218 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_343_dead <|
  (fitS setting half 3 18 305).cut iso3_7_222 <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_345_dead <|
  (fitS setting half 3 18 305).point (path := []) iso3_7_at_346_dead <|
  (fitS setting half 3 18 305).cut iso3_7_229 <|
  (fitS setting half 3 18 305).cut iso3_7_230 <|
  (fitS setting half 3 18 305).cut iso3_7_231 <|
  (fitS setting half 3 18 305).cut iso3_7_232 <|
  (fitS setting half 3 18 305).cut iso3_7_233 <|
  (fitS setting half 3 18 305).cut iso3_7_234 <|
  (fitS setting half 3 18 305).cut iso3_7_235 <|
  (fitS setting half 3 18 305).cut iso3_7_236 <|
  (fitS setting half 3 18 305).cut iso3_7_237 <|
  (fitS setting half 3 18 305).cut iso3_7_238 <|
  (fitS setting half 3 18 305).cut iso3_7_239 <|
  (fitS setting half 3 18 305).cut iso3_7_240 <|
  (fitS setting half 3 18 305).cut iso3_7_241 <|
  (fitS setting half 3 18 305).cut iso3_7_242 <|
  (fitS setting half 3 18 305).cut iso3_7_243 <|
  (fitS setting half 3 18 305).cut iso3_7_244 <|
  (fitS setting half 3 18 305).cut iso3_7_245 <|
  (fitS setting half 3 18 305).cut iso3_7_246 <|
  (fitS setting half 3 18 305).cut iso3_7_247 <|
  (fitS setting half 3 18 305).cut iso3_7_248 <|
  (fitS setting half 3 18 305).cut iso3_7_249 <|
  (fitS setting half 3 18 305).cut iso3_7_250 <|
  (fitS setting half 3 18 305).cut iso3_7_251 <|
  (fitS setting half 3 18 305).cut iso3_7_252 <|
  (fitS setting half 3 18 305).cut iso3_7_253 <|
  (fitS setting half 3 18 305).cut iso3_7_254 <|
  (fitS setting half 3 18 305).cut iso3_7_255 <|
  (fitS setting half 3 18 305).cut iso3_7_256 <|
  (fitS setting half 3 18 305).stop iso3_7_257
theorem iso3_8_at_8_dead : IsolatedDead 3 114 14 [8] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_2 <|
  (fitS setting half 3 18 114).cut iso3_8_3 <|
  (fitS setting half 3 18 114).cut iso3_8_4 <|
  (fitS setting half 3 18 114).stop iso3_8_5
theorem iso3_8_at_18_dead : IsolatedDead 3 114 14 [18] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_7 <|
  (fitS setting half 3 18 114).cut iso3_8_8 <|
  (fitS setting half 3 18 114).cut iso3_8_9 <|
  (fitS setting half 3 18 114).stop iso3_8_10
theorem iso3_8_at_19_dead : IsolatedDead 3 114 14 [19] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_11 <|
  (fitS setting half 3 18 114).cut iso3_8_12 <|
  (fitS setting half 3 18 114).cut iso3_8_13 <|
  (fitS setting half 3 18 114).stop iso3_8_14
theorem iso3_8_at_21_dead : IsolatedDead 3 114 14 [21] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_16 <|
  (fitS setting half 3 18 114).cut iso3_8_17 <|
  (fitS setting half 3 18 114).cut iso3_8_18 <|
  (fitS setting half 3 18 114).cut iso3_8_19 <|
  (fitS setting half 3 18 114).cut iso3_8_20 <|
  (fitS setting half 3 18 114).stop iso3_8_21
theorem iso3_8_at_22_dead : IsolatedDead 3 114 14 [22] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_22 <|
  (fitS setting half 3 18 114).cut iso3_8_23 <|
  (fitS setting half 3 18 114).cut iso3_8_24 <|
  (fitS setting half 3 18 114).stop iso3_8_25
theorem iso3_8_at_24_dead : IsolatedDead 3 114 14 [24] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_27 <|
  (fitS setting half 3 18 114).cut iso3_8_28 <|
  (fitS setting half 3 18 114).cut iso3_8_29 <|
  (fitS setting half 3 18 114).cut iso3_8_30 <|
  (fitS setting half 3 18 114).stop iso3_8_31
theorem iso3_8_at_26_dead : IsolatedDead 3 114 14 [26] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_33 <|
  (fitS setting half 3 18 114).cut iso3_8_34 <|
  (fitS setting half 3 18 114).cut iso3_8_35 <|
  (fitS setting half 3 18 114).stop iso3_8_36
theorem iso3_8_at_27_dead : IsolatedDead 3 114 14 [27] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_37 <|
  (fitS setting half 3 18 114).cut iso3_8_38 <|
  (fitS setting half 3 18 114).cut iso3_8_39 <|
  (fitS setting half 3 18 114).stop iso3_8_40
theorem iso3_8_at_32_dead : IsolatedDead 3 114 14 [32] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_42 <|
  (fitS setting half 3 18 114).cut iso3_8_43 <|
  (fitS setting half 3 18 114).cut iso3_8_44 <|
  (fitS setting half 3 18 114).stop iso3_8_45
theorem iso3_8_at_33_dead : IsolatedDead 3 114 14 [33] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_46 <|
  (fitS setting half 3 18 114).cut iso3_8_47 <|
  (fitS setting half 3 18 114).cut iso3_8_48 <|
  (fitS setting half 3 18 114).stop iso3_8_49
theorem iso3_8_at_35_dead : IsolatedDead 3 114 14 [35] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_51 <|
  (fitS setting half 3 18 114).cut iso3_8_52 <|
  (fitS setting half 3 18 114).cut iso3_8_53 <|
  (fitS setting half 3 18 114).stop iso3_8_54
theorem iso3_8_at_44_dead : IsolatedDead 3 114 14 [44] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_56 <|
  (fitS setting half 3 18 114).cut iso3_8_57 <|
  (fitS setting half 3 18 114).cut iso3_8_58 <|
  (fitS setting half 3 18 114).stop iso3_8_59
theorem iso3_8_at_70_dead : IsolatedDead 3 114 14 [70] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_61 <|
  (fitS setting half 3 18 114).cut iso3_8_62 <|
  (fitS setting half 3 18 114).cut iso3_8_63 <|
  (fitS setting half 3 18 114).stop iso3_8_64
theorem iso3_8_at_73_dead : IsolatedDead 3 114 14 [73] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_66 <|
  (fitS setting half 3 18 114).cut iso3_8_67 <|
  (fitS setting half 3 18 114).cut iso3_8_68 <|
  (fitS setting half 3 18 114).stop iso3_8_69
theorem iso3_8_at_81_dead : IsolatedDead 3 114 14 [81] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_71 <|
  (fitS setting half 3 18 114).cut iso3_8_72 <|
  (fitS setting half 3 18 114).stop iso3_8_73
theorem iso3_8_at_82_dead : IsolatedDead 3 114 14 [82] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_74 <|
  (fitS setting half 3 18 114).cut iso3_8_75 <|
  (fitS setting half 3 18 114).stop iso3_8_76
theorem iso3_8_at_87_dead : IsolatedDead 3 114 14 [87] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_78 <|
  (fitS setting half 3 18 114).cut iso3_8_79 <|
  (fitS setting half 3 18 114).cut iso3_8_80 <|
  (fitS setting half 3 18 114).stop iso3_8_81
theorem iso3_8_at_88_dead : IsolatedDead 3 114 14 [88] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_82 <|
  (fitS setting half 3 18 114).cut iso3_8_83 <|
  (fitS setting half 3 18 114).stop iso3_8_84
theorem iso3_8_at_92_dead : IsolatedDead 3 114 14 [92] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_86 <|
  (fitS setting half 3 18 114).cut iso3_8_87 <|
  (fitS setting half 3 18 114).cut iso3_8_88 <|
  (fitS setting half 3 18 114).stop iso3_8_89
theorem iso3_8_at_95_dead : IsolatedDead 3 114 14 [95] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_91 <|
  (fitS setting half 3 18 114).cut iso3_8_92 <|
  (fitS setting half 3 18 114).cut iso3_8_93 <|
  (fitS setting half 3 18 114).stop iso3_8_94
theorem iso3_8_at_96_dead : IsolatedDead 3 114 14 [96] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_95 <|
  (fitS setting half 3 18 114).cut iso3_8_96 <|
  (fitS setting half 3 18 114).stop iso3_8_97
theorem iso3_8_at_105_dead : IsolatedDead 3 114 14 [105] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_99 <|
  (fitS setting half 3 18 114).cut iso3_8_100 <|
  (fitS setting half 3 18 114).cut iso3_8_101 <|
  (fitS setting half 3 18 114).cut iso3_8_102 <|
  (fitS setting half 3 18 114).stop iso3_8_103
theorem iso3_8_at_110_dead : IsolatedDead 3 114 14 [110] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_105 <|
  (fitS setting half 3 18 114).cut iso3_8_106 <|
  (fitS setting half 3 18 114).stop iso3_8_107
theorem iso3_8_at_126_dead : IsolatedDead 3 114 14 [126] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_109 <|
  (fitS setting half 3 18 114).cut iso3_8_110 <|
  (fitS setting half 3 18 114).cut iso3_8_111 <|
  (fitS setting half 3 18 114).stop iso3_8_112
theorem iso3_8_at_129_dead : IsolatedDead 3 114 14 [129] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_114 <|
  (fitS setting half 3 18 114).cut iso3_8_115 <|
  (fitS setting half 3 18 114).cut iso3_8_116 <|
  (fitS setting half 3 18 114).cut iso3_8_117 <|
  (fitS setting half 3 18 114).stop iso3_8_118
theorem iso3_8_at_133_dead : IsolatedDead 3 114 14 [133] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_120 <|
  (fitS setting half 3 18 114).cut iso3_8_121 <|
  (fitS setting half 3 18 114).stop iso3_8_122
theorem iso3_8_at_139_dead : IsolatedDead 3 114 14 [139] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_124 <|
  (fitS setting half 3 18 114).cut iso3_8_125 <|
  (fitS setting half 3 18 114).stop iso3_8_126
theorem iso3_8_at_162_dead : IsolatedDead 3 114 14 [162] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_129 <|
  (fitS setting half 3 18 114).cut iso3_8_130 <|
  (fitS setting half 3 18 114).stop iso3_8_131
theorem iso3_8_at_207_dead : IsolatedDead 3 114 14 [207] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_137 <|
  (fitS setting half 3 18 114).cut iso3_8_138 <|
  (fitS setting half 3 18 114).cut iso3_8_139 <|
  (fitS setting half 3 18 114).stop iso3_8_140
theorem iso3_8_at_209_dead : IsolatedDead 3 114 14 [209] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_142 <|
  (fitS setting half 3 18 114).cut iso3_8_143 <|
  (fitS setting half 3 18 114).stop iso3_8_144
theorem iso3_8_at_246_dead : IsolatedDead 3 114 14 [246] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_149 <|
  (fitS setting half 3 18 114).cut iso3_8_150 <|
  (fitS setting half 3 18 114).cut iso3_8_151 <|
  (fitS setting half 3 18 114).stop iso3_8_152
theorem iso3_8 : IsolatedDead 3 114 15 [] 0 :=
  (fitS setting half 3 18 114).cut iso3_8_1 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_8_dead <|
  (fitS setting half 3 18 114).cut iso3_8_6 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_18_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_19_dead <|
  (fitS setting half 3 18 114).cut iso3_8_15 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_21_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_22_dead <|
  (fitS setting half 3 18 114).cut iso3_8_26 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_24_dead <|
  (fitS setting half 3 18 114).cut iso3_8_32 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_26_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_27_dead <|
  (fitS setting half 3 18 114).cut iso3_8_41 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_32_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_33_dead <|
  (fitS setting half 3 18 114).cut iso3_8_50 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_35_dead <|
  (fitS setting half 3 18 114).cut iso3_8_55 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_44_dead <|
  (fitS setting half 3 18 114).cut iso3_8_60 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_70_dead <|
  (fitS setting half 3 18 114).cut iso3_8_65 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_73_dead <|
  (fitS setting half 3 18 114).cut iso3_8_70 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_81_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_82_dead <|
  (fitS setting half 3 18 114).cut iso3_8_77 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_87_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_88_dead <|
  (fitS setting half 3 18 114).cut iso3_8_85 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_92_dead <|
  (fitS setting half 3 18 114).cut iso3_8_90 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_95_dead <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_96_dead <|
  (fitS setting half 3 18 114).cut iso3_8_98 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_105_dead <|
  (fitS setting half 3 18 114).cut iso3_8_104 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_110_dead <|
  (fitS setting half 3 18 114).cut iso3_8_108 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_126_dead <|
  (fitS setting half 3 18 114).cut iso3_8_113 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_129_dead <|
  (fitS setting half 3 18 114).cut iso3_8_119 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_133_dead <|
  (fitS setting half 3 18 114).cut iso3_8_123 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_139_dead <|
  (fitS setting half 3 18 114).cut iso3_8_127 <|
  (fitS setting half 3 18 114).cut iso3_8_128 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_162_dead <|
  (fitS setting half 3 18 114).cut iso3_8_132 <|
  (fitS setting half 3 18 114).cut iso3_8_133 <|
  (fitS setting half 3 18 114).cut iso3_8_134 <|
  (fitS setting half 3 18 114).cut iso3_8_135 <|
  (fitS setting half 3 18 114).cut iso3_8_136 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_207_dead <|
  (fitS setting half 3 18 114).cut iso3_8_141 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_209_dead <|
  (fitS setting half 3 18 114).cut iso3_8_145 <|
  (fitS setting half 3 18 114).cut iso3_8_146 <|
  (fitS setting half 3 18 114).cut iso3_8_147 <|
  (fitS setting half 3 18 114).cut iso3_8_148 <|
  (fitS setting half 3 18 114).point (path := []) iso3_8_at_246_dead <|
  (fitS setting half 3 18 114).cut iso3_8_153 <|
  (fitS setting half 3 18 114).cut iso3_8_154 <|
  (fitS setting half 3 18 114).cut iso3_8_155 <|
  (fitS setting half 3 18 114).cut iso3_8_156 <|
  (fitS setting half 3 18 114).cut iso3_8_157 <|
  (fitS setting half 3 18 114).cut iso3_8_158 <|
  (fitS setting half 3 18 114).cut iso3_8_159 <|
  (fitS setting half 3 18 114).cut iso3_8_160 <|
  (fitS setting half 3 18 114).cut iso3_8_161 <|
  (fitS setting half 3 18 114).cut iso3_8_162 <|
  (fitS setting half 3 18 114).cut iso3_8_163 <|
  (fitS setting half 3 18 114).cut iso3_8_164 <|
  (fitS setting half 3 18 114).cut iso3_8_165 <|
  (fitS setting half 3 18 114).cut iso3_8_166 <|
  (fitS setting half 3 18 114).cut iso3_8_167 <|
  (fitS setting half 3 18 114).cut iso3_8_168 <|
  (fitS setting half 3 18 114).cut iso3_8_169 <|
  (fitS setting half 3 18 114).cut iso3_8_170 <|
  (fitS setting half 3 18 114).cut iso3_8_171 <|
  (fitS setting half 3 18 114).cut iso3_8_172 <|
  (fitS setting half 3 18 114).cut iso3_8_173 <|
  (fitS setting half 3 18 114).cut iso3_8_174 <|
  (fitS setting half 3 18 114).cut iso3_8_175 <|
  (fitS setting half 3 18 114).cut iso3_8_176 <|
  (fitS setting half 3 18 114).cut iso3_8_177 <|
  (fitS setting half 3 18 114).cut iso3_8_178 <|
  (fitS setting half 3 18 114).cut iso3_8_179 <|
  (fitS setting half 3 18 114).stop iso3_8_180
theorem iso3_9_at_2_dead : IsolatedDead 3 41 14 [2] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_2 <|
  (fitS setting half 3 18 41).cut iso3_9_3 <|
  (fitS setting half 3 18 41).stop iso3_9_4
theorem iso3_9_at_6_dead : IsolatedDead 3 41 14 [6] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_6 <|
  (fitS setting half 3 18 41).cut iso3_9_7 <|
  (fitS setting half 3 18 41).cut iso3_9_8 <|
  (fitS setting half 3 18 41).stop iso3_9_9
theorem iso3_9_at_17_dead : IsolatedDead 3 41 14 [17] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_11 <|
  (fitS setting half 3 18 41).cut iso3_9_12 <|
  (fitS setting half 3 18 41).cut iso3_9_13 <|
  (fitS setting half 3 18 41).cut iso3_9_14 <|
  (fitS setting half 3 18 41).stop iso3_9_15
theorem iso3_9_at_18_dead : IsolatedDead 3 41 14 [18] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_16 <|
  (fitS setting half 3 18 41).cut iso3_9_17 <|
  (fitS setting half 3 18 41).cut iso3_9_18 <|
  (fitS setting half 3 18 41).cut iso3_9_19 <|
  (fitS setting half 3 18 41).stop iso3_9_20
theorem iso3_9_at_19_dead : IsolatedDead 3 41 14 [19] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_21 <|
  (fitS setting half 3 18 41).cut iso3_9_22 <|
  (fitS setting half 3 18 41).stop iso3_9_23
theorem iso3_9_at_22_dead : IsolatedDead 3 41 14 [22] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_25 <|
  (fitS setting half 3 18 41).cut iso3_9_26 <|
  (fitS setting half 3 18 41).cut iso3_9_27 <|
  (fitS setting half 3 18 41).cut iso3_9_28 <|
  (fitS setting half 3 18 41).stop iso3_9_29
theorem iso3_9_at_23_dead : IsolatedDead 3 41 14 [23] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_30 <|
  (fitS setting half 3 18 41).cut iso3_9_31 <|
  (fitS setting half 3 18 41).stop iso3_9_32
theorem iso3_9_at_24_dead : IsolatedDead 3 41 14 [24] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_33 <|
  (fitS setting half 3 18 41).cut iso3_9_34 <|
  (fitS setting half 3 18 41).stop iso3_9_35
theorem iso3_9_at_26_dead : IsolatedDead 3 41 14 [26] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_37 <|
  (fitS setting half 3 18 41).cut iso3_9_38 <|
  (fitS setting half 3 18 41).stop iso3_9_39
theorem iso3_9_at_32_dead : IsolatedDead 3 41 14 [32] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_41 <|
  (fitS setting half 3 18 41).cut iso3_9_42 <|
  (fitS setting half 3 18 41).cut iso3_9_43 <|
  (fitS setting half 3 18 41).cut iso3_9_44 <|
  (fitS setting half 3 18 41).cut iso3_9_45 <|
  (fitS setting half 3 18 41).stop iso3_9_46
theorem iso3_9_at_35_dead : IsolatedDead 3 41 14 [35] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_48 <|
  (fitS setting half 3 18 41).cut iso3_9_49 <|
  (fitS setting half 3 18 41).stop iso3_9_50
theorem iso3_9_at_39_dead : IsolatedDead 3 41 14 [39] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_52 <|
  (fitS setting half 3 18 41).cut iso3_9_53 <|
  (fitS setting half 3 18 41).stop iso3_9_54
theorem iso3_9_at_49_dead : IsolatedDead 3 41 14 [49] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_56 <|
  (fitS setting half 3 18 41).cut iso3_9_57 <|
  (fitS setting half 3 18 41).stop iso3_9_58
theorem iso3_9_at_63_dead : IsolatedDead 3 41 14 [63] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_60 <|
  (fitS setting half 3 18 41).cut iso3_9_61 <|
  (fitS setting half 3 18 41).stop iso3_9_62
theorem iso3_9_at_67_dead : IsolatedDead 3 41 14 [67] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_64 <|
  (fitS setting half 3 18 41).cut iso3_9_65 <|
  (fitS setting half 3 18 41).cut iso3_9_66 <|
  (fitS setting half 3 18 41).stop iso3_9_67
theorem iso3_9_at_73_dead : IsolatedDead 3 41 14 [73] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_69 <|
  (fitS setting half 3 18 41).cut iso3_9_70 <|
  (fitS setting half 3 18 41).cut iso3_9_71 <|
  (fitS setting half 3 18 41).stop iso3_9_72
theorem iso3_9_at_78_dead : IsolatedDead 3 41 14 [78] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_74 <|
  (fitS setting half 3 18 41).cut iso3_9_75 <|
  (fitS setting half 3 18 41).cut iso3_9_76 <|
  (fitS setting half 3 18 41).stop iso3_9_77
theorem iso3_9_at_82_dead : IsolatedDead 3 41 14 [82] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_79 <|
  (fitS setting half 3 18 41).cut iso3_9_80 <|
  (fitS setting half 3 18 41).cut iso3_9_81 <|
  (fitS setting half 3 18 41).stop iso3_9_82
theorem iso3_9_at_95_dead : IsolatedDead 3 41 14 [95] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_84 <|
  (fitS setting half 3 18 41).cut iso3_9_85 <|
  (fitS setting half 3 18 41).cut iso3_9_86 <|
  (fitS setting half 3 18 41).stop iso3_9_87
theorem iso3_9_at_122_dead : IsolatedDead 3 41 14 [122] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_91 <|
  (fitS setting half 3 18 41).cut iso3_9_92 <|
  (fitS setting half 3 18 41).cut iso3_9_93 <|
  (fitS setting half 3 18 41).stop iso3_9_94
theorem iso3_9_at_131_dead : IsolatedDead 3 41 14 [131] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_96 <|
  (fitS setting half 3 18 41).cut iso3_9_97 <|
  (fitS setting half 3 18 41).cut iso3_9_98 <|
  (fitS setting half 3 18 41).cut iso3_9_99 <|
  (fitS setting half 3 18 41).stop iso3_9_100
theorem iso3_9_at_146_dead : IsolatedDead 3 41 14 [146] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_103 <|
  (fitS setting half 3 18 41).cut iso3_9_104 <|
  (fitS setting half 3 18 41).cut iso3_9_105 <|
  (fitS setting half 3 18 41).stop iso3_9_106
theorem iso3_9_at_147_dead : IsolatedDead 3 41 14 [147] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_107 <|
  (fitS setting half 3 18 41).cut iso3_9_108 <|
  (fitS setting half 3 18 41).stop iso3_9_109
theorem iso3_9_at_158_dead : IsolatedDead 3 41 14 [158] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_111 <|
  (fitS setting half 3 18 41).cut iso3_9_112 <|
  (fitS setting half 3 18 41).stop iso3_9_113
theorem iso3_9_at_170_dead : IsolatedDead 3 41 14 [170] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_116 <|
  (fitS setting half 3 18 41).cut iso3_9_117 <|
  (fitS setting half 3 18 41).cut iso3_9_118 <|
  (fitS setting half 3 18 41).stop iso3_9_119
theorem iso3_9_at_171_dead : IsolatedDead 3 41 14 [171] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_120 <|
  (fitS setting half 3 18 41).cut iso3_9_121 <|
  (fitS setting half 3 18 41).cut iso3_9_122 <|
  (fitS setting half 3 18 41).cut iso3_9_123 <|
  (fitS setting half 3 18 41).stop iso3_9_124
theorem iso3_9_at_180_dead : IsolatedDead 3 41 14 [180] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_126 <|
  (fitS setting half 3 18 41).cut iso3_9_127 <|
  (fitS setting half 3 18 41).stop iso3_9_128
theorem iso3_9_at_252_dead : IsolatedDead 3 41 14 [252] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_135 <|
  (fitS setting half 3 18 41).cut iso3_9_136 <|
  (fitS setting half 3 18 41).stop iso3_9_137
theorem iso3_9 : IsolatedDead 3 41 15 [] 0 :=
  (fitS setting half 3 18 41).cut iso3_9_1 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_2_dead <|
  (fitS setting half 3 18 41).cut iso3_9_5 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_6_dead <|
  (fitS setting half 3 18 41).cut iso3_9_10 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_17_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_18_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_19_dead <|
  (fitS setting half 3 18 41).cut iso3_9_24 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_22_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_23_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_24_dead <|
  (fitS setting half 3 18 41).cut iso3_9_36 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_26_dead <|
  (fitS setting half 3 18 41).cut iso3_9_40 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_32_dead <|
  (fitS setting half 3 18 41).cut iso3_9_47 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_35_dead <|
  (fitS setting half 3 18 41).cut iso3_9_51 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_39_dead <|
  (fitS setting half 3 18 41).cut iso3_9_55 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_49_dead <|
  (fitS setting half 3 18 41).cut iso3_9_59 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_63_dead <|
  (fitS setting half 3 18 41).cut iso3_9_63 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_67_dead <|
  (fitS setting half 3 18 41).cut iso3_9_68 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_73_dead <|
  (fitS setting half 3 18 41).cut iso3_9_73 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_78_dead <|
  (fitS setting half 3 18 41).cut iso3_9_78 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_82_dead <|
  (fitS setting half 3 18 41).cut iso3_9_83 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_95_dead <|
  (fitS setting half 3 18 41).cut iso3_9_88 <|
  (fitS setting half 3 18 41).cut iso3_9_89 <|
  (fitS setting half 3 18 41).cut iso3_9_90 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_122_dead <|
  (fitS setting half 3 18 41).cut iso3_9_95 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_131_dead <|
  (fitS setting half 3 18 41).cut iso3_9_101 <|
  (fitS setting half 3 18 41).cut iso3_9_102 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_146_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_147_dead <|
  (fitS setting half 3 18 41).cut iso3_9_110 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_158_dead <|
  (fitS setting half 3 18 41).cut iso3_9_114 <|
  (fitS setting half 3 18 41).cut iso3_9_115 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_170_dead <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_171_dead <|
  (fitS setting half 3 18 41).cut iso3_9_125 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_180_dead <|
  (fitS setting half 3 18 41).cut iso3_9_129 <|
  (fitS setting half 3 18 41).cut iso3_9_130 <|
  (fitS setting half 3 18 41).cut iso3_9_131 <|
  (fitS setting half 3 18 41).cut iso3_9_132 <|
  (fitS setting half 3 18 41).cut iso3_9_133 <|
  (fitS setting half 3 18 41).cut iso3_9_134 <|
  (fitS setting half 3 18 41).point (path := []) iso3_9_at_252_dead <|
  (fitS setting half 3 18 41).cut iso3_9_138 <|
  (fitS setting half 3 18 41).cut iso3_9_139 <|
  (fitS setting half 3 18 41).cut iso3_9_140 <|
  (fitS setting half 3 18 41).cut iso3_9_141 <|
  (fitS setting half 3 18 41).cut iso3_9_142 <|
  (fitS setting half 3 18 41).cut iso3_9_143 <|
  (fitS setting half 3 18 41).cut iso3_9_144 <|
  (fitS setting half 3 18 41).cut iso3_9_145 <|
  (fitS setting half 3 18 41).cut iso3_9_146 <|
  (fitS setting half 3 18 41).cut iso3_9_147 <|
  (fitS setting half 3 18 41).cut iso3_9_148 <|
  (fitS setting half 3 18 41).cut iso3_9_149 <|
  (fitS setting half 3 18 41).cut iso3_9_150 <|
  (fitS setting half 3 18 41).cut iso3_9_151 <|
  (fitS setting half 3 18 41).cut iso3_9_152 <|
  (fitS setting half 3 18 41).cut iso3_9_153 <|
  (fitS setting half 3 18 41).cut iso3_9_154 <|
  (fitS setting half 3 18 41).cut iso3_9_155 <|
  (fitS setting half 3 18 41).cut iso3_9_156 <|
  (fitS setting half 3 18 41).cut iso3_9_157 <|
  (fitS setting half 3 18 41).cut iso3_9_158 <|
  (fitS setting half 3 18 41).cut iso3_9_159 <|
  (fitS setting half 3 18 41).cut iso3_9_160 <|
  (fitS setting half 3 18 41).cut iso3_9_161 <|
  (fitS setting half 3 18 41).cut iso3_9_162 <|
  (fitS setting half 3 18 41).cut iso3_9_163 <|
  (fitS setting half 3 18 41).cut iso3_9_164 <|
  (fitS setting half 3 18 41).cut iso3_9_165 <|
  (fitS setting half 3 18 41).cut iso3_9_166 <|
  (fitS setting half 3 18 41).cut iso3_9_167 <|
  (fitS setting half 3 18 41).cut iso3_9_168 <|
  (fitS setting half 3 18 41).cut iso3_9_169 <|
  (fitS setting half 3 18 41).cut iso3_9_170 <|
  (fitS setting half 3 18 41).cut iso3_9_171 <|
  (fitS setting half 3 18 41).cut iso3_9_172 <|
  (fitS setting half 3 18 41).stop iso3_9_173
theorem iso3_10_at_2_dead : IsolatedDead 3 19 14 [2] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_2 <|
  (fitS setting half 3 18 19).cut iso3_10_3 <|
  (fitS setting half 3 18 19).cut iso3_10_4 <|
  (fitS setting half 3 18 19).cut iso3_10_5 <|
  (fitS setting half 3 18 19).stop iso3_10_6
theorem iso3_10_at_8_dead : IsolatedDead 3 19 14 [8] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_8 <|
  (fitS setting half 3 18 19).cut iso3_10_9 <|
  (fitS setting half 3 18 19).cut iso3_10_10 <|
  (fitS setting half 3 18 19).cut iso3_10_11 <|
  (fitS setting half 3 18 19).cut iso3_10_12 <|
  (fitS setting half 3 18 19).stop iso3_10_13
theorem iso3_10_at_11_dead : IsolatedDead 3 19 14 [11] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_15 <|
  (fitS setting half 3 18 19).cut iso3_10_16 <|
  (fitS setting half 3 18 19).cut iso3_10_17 <|
  (fitS setting half 3 18 19).cut iso3_10_18 <|
  (fitS setting half 3 18 19).stop iso3_10_19
theorem iso3_10_at_17_dead : IsolatedDead 3 19 14 [17] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_21 <|
  (fitS setting half 3 18 19).cut iso3_10_22 <|
  (fitS setting half 3 18 19).cut iso3_10_23 <|
  (fitS setting half 3 18 19).stop iso3_10_24
theorem iso3_10_at_21_dead : IsolatedDead 3 19 14 [21] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_26 <|
  (fitS setting half 3 18 19).cut iso3_10_27 <|
  (fitS setting half 3 18 19).cut iso3_10_28 <|
  (fitS setting half 3 18 19).stop iso3_10_29
theorem iso3_10_at_23_dead : IsolatedDead 3 19 14 [23] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_31 <|
  (fitS setting half 3 18 19).cut iso3_10_32 <|
  (fitS setting half 3 18 19).cut iso3_10_33 <|
  (fitS setting half 3 18 19).cut iso3_10_34 <|
  (fitS setting half 3 18 19).cut iso3_10_35 <|
  (fitS setting half 3 18 19).stop iso3_10_36
theorem iso3_10_at_24_dead : IsolatedDead 3 19 14 [24] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_37 <|
  (fitS setting half 3 18 19).cut iso3_10_38 <|
  (fitS setting half 3 18 19).cut iso3_10_39 <|
  (fitS setting half 3 18 19).stop iso3_10_40
theorem iso3_10_at_25_dead : IsolatedDead 3 19 14 [25] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_41 <|
  (fitS setting half 3 18 19).cut iso3_10_42 <|
  (fitS setting half 3 18 19).stop iso3_10_43
theorem iso3_10_at_34_dead : IsolatedDead 3 19 14 [34] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_45 <|
  (fitS setting half 3 18 19).cut iso3_10_46 <|
  (fitS setting half 3 18 19).cut iso3_10_47 <|
  (fitS setting half 3 18 19).stop iso3_10_48
theorem iso3_10_at_37_dead : IsolatedDead 3 19 14 [37] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_50 <|
  (fitS setting half 3 18 19).cut iso3_10_51 <|
  (fitS setting half 3 18 19).cut iso3_10_52 <|
  (fitS setting half 3 18 19).stop iso3_10_53
theorem iso3_10_at_38_dead : IsolatedDead 3 19 14 [38] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_54 <|
  (fitS setting half 3 18 19).cut iso3_10_55 <|
  (fitS setting half 3 18 19).stop iso3_10_56
theorem iso3_10_at_53_dead : IsolatedDead 3 19 14 [53] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_58 <|
  (fitS setting half 3 18 19).cut iso3_10_59 <|
  (fitS setting half 3 18 19).cut iso3_10_60 <|
  (fitS setting half 3 18 19).stop iso3_10_61
theorem iso3_10_at_54_dead : IsolatedDead 3 19 14 [54] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_62 <|
  (fitS setting half 3 18 19).cut iso3_10_63 <|
  (fitS setting half 3 18 19).cut iso3_10_64 <|
  (fitS setting half 3 18 19).stop iso3_10_65
theorem iso3_10_at_63_dead : IsolatedDead 3 19 14 [63] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_67 <|
  (fitS setting half 3 18 19).cut iso3_10_68 <|
  (fitS setting half 3 18 19).cut iso3_10_69 <|
  (fitS setting half 3 18 19).stop iso3_10_70
theorem iso3_10_at_67_dead : IsolatedDead 3 19 14 [67] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_72 <|
  (fitS setting half 3 18 19).cut iso3_10_73 <|
  (fitS setting half 3 18 19).cut iso3_10_74 <|
  (fitS setting half 3 18 19).stop iso3_10_75
theorem iso3_10_at_78_dead : IsolatedDead 3 19 14 [78] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_77 <|
  (fitS setting half 3 18 19).cut iso3_10_78 <|
  (fitS setting half 3 18 19).stop iso3_10_79
theorem iso3_10_at_86_dead : IsolatedDead 3 19 14 [86] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_81 <|
  (fitS setting half 3 18 19).cut iso3_10_82 <|
  (fitS setting half 3 18 19).stop iso3_10_83
theorem iso3_10_at_100_dead : IsolatedDead 3 19 14 [100] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_85 <|
  (fitS setting half 3 18 19).cut iso3_10_86 <|
  (fitS setting half 3 18 19).cut iso3_10_87 <|
  (fitS setting half 3 18 19).stop iso3_10_88
theorem iso3_10_at_101_dead : IsolatedDead 3 19 14 [101] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_89 <|
  (fitS setting half 3 18 19).cut iso3_10_90 <|
  (fitS setting half 3 18 19).cut iso3_10_91 <|
  (fitS setting half 3 18 19).stop iso3_10_92
theorem iso3_10_at_106_dead : IsolatedDead 3 19 14 [106] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_94 <|
  (fitS setting half 3 18 19).cut iso3_10_95 <|
  (fitS setting half 3 18 19).cut iso3_10_96 <|
  (fitS setting half 3 18 19).stop iso3_10_97
theorem iso3_10_at_133_dead : IsolatedDead 3 19 14 [133] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_99 <|
  (fitS setting half 3 18 19).cut iso3_10_100 <|
  (fitS setting half 3 18 19).stop iso3_10_101
theorem iso3_10_at_136_dead : IsolatedDead 3 19 14 [136] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_103 <|
  (fitS setting half 3 18 19).cut iso3_10_104 <|
  (fitS setting half 3 18 19).cut iso3_10_105 <|
  (fitS setting half 3 18 19).stop iso3_10_106
theorem iso3_10_at_147_dead : IsolatedDead 3 19 14 [147] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_108 <|
  (fitS setting half 3 18 19).cut iso3_10_109 <|
  (fitS setting half 3 18 19).cut iso3_10_110 <|
  (fitS setting half 3 18 19).stop iso3_10_111
theorem iso3_10_at_158_dead : IsolatedDead 3 19 14 [158] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_113 <|
  (fitS setting half 3 18 19).cut iso3_10_114 <|
  (fitS setting half 3 18 19).stop iso3_10_115
theorem iso3_10_at_160_dead : IsolatedDead 3 19 14 [160] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_117 <|
  (fitS setting half 3 18 19).cut iso3_10_118 <|
  (fitS setting half 3 18 19).stop iso3_10_119
theorem iso3_10_at_177_dead : IsolatedDead 3 19 14 [177] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_121 <|
  (fitS setting half 3 18 19).cut iso3_10_122 <|
  (fitS setting half 3 18 19).stop iso3_10_123
theorem iso3_10_at_201_dead : IsolatedDead 3 19 14 [201] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_125 <|
  (fitS setting half 3 18 19).cut iso3_10_126 <|
  (fitS setting half 3 18 19).stop iso3_10_127
theorem iso3_10_at_230_dead : IsolatedDead 3 19 14 [230] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_132 <|
  (fitS setting half 3 18 19).cut iso3_10_133 <|
  (fitS setting half 3 18 19).stop iso3_10_134
theorem iso3_10 : IsolatedDead 3 19 15 [] 0 :=
  (fitS setting half 3 18 19).cut iso3_10_1 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_2_dead <|
  (fitS setting half 3 18 19).cut iso3_10_7 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_8_dead <|
  (fitS setting half 3 18 19).cut iso3_10_14 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_11_dead <|
  (fitS setting half 3 18 19).cut iso3_10_20 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_17_dead <|
  (fitS setting half 3 18 19).cut iso3_10_25 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_21_dead <|
  (fitS setting half 3 18 19).cut iso3_10_30 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_23_dead <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_24_dead <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_25_dead <|
  (fitS setting half 3 18 19).cut iso3_10_44 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_34_dead <|
  (fitS setting half 3 18 19).cut iso3_10_49 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_37_dead <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_38_dead <|
  (fitS setting half 3 18 19).cut iso3_10_57 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_53_dead <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_54_dead <|
  (fitS setting half 3 18 19).cut iso3_10_66 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_63_dead <|
  (fitS setting half 3 18 19).cut iso3_10_71 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_67_dead <|
  (fitS setting half 3 18 19).cut iso3_10_76 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_78_dead <|
  (fitS setting half 3 18 19).cut iso3_10_80 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_86_dead <|
  (fitS setting half 3 18 19).cut iso3_10_84 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_100_dead <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_101_dead <|
  (fitS setting half 3 18 19).cut iso3_10_93 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_106_dead <|
  (fitS setting half 3 18 19).cut iso3_10_98 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_133_dead <|
  (fitS setting half 3 18 19).cut iso3_10_102 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_136_dead <|
  (fitS setting half 3 18 19).cut iso3_10_107 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_147_dead <|
  (fitS setting half 3 18 19).cut iso3_10_112 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_158_dead <|
  (fitS setting half 3 18 19).cut iso3_10_116 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_160_dead <|
  (fitS setting half 3 18 19).cut iso3_10_120 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_177_dead <|
  (fitS setting half 3 18 19).cut iso3_10_124 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_201_dead <|
  (fitS setting half 3 18 19).cut iso3_10_128 <|
  (fitS setting half 3 18 19).cut iso3_10_129 <|
  (fitS setting half 3 18 19).cut iso3_10_130 <|
  (fitS setting half 3 18 19).cut iso3_10_131 <|
  (fitS setting half 3 18 19).point (path := []) iso3_10_at_230_dead <|
  (fitS setting half 3 18 19).cut iso3_10_135 <|
  (fitS setting half 3 18 19).cut iso3_10_136 <|
  (fitS setting half 3 18 19).cut iso3_10_137 <|
  (fitS setting half 3 18 19).cut iso3_10_138 <|
  (fitS setting half 3 18 19).cut iso3_10_139 <|
  (fitS setting half 3 18 19).cut iso3_10_140 <|
  (fitS setting half 3 18 19).cut iso3_10_141 <|
  (fitS setting half 3 18 19).cut iso3_10_142 <|
  (fitS setting half 3 18 19).cut iso3_10_143 <|
  (fitS setting half 3 18 19).cut iso3_10_144 <|
  (fitS setting half 3 18 19).cut iso3_10_145 <|
  (fitS setting half 3 18 19).cut iso3_10_146 <|
  (fitS setting half 3 18 19).cut iso3_10_147 <|
  (fitS setting half 3 18 19).cut iso3_10_148 <|
  (fitS setting half 3 18 19).cut iso3_10_149 <|
  (fitS setting half 3 18 19).cut iso3_10_150 <|
  (fitS setting half 3 18 19).cut iso3_10_151 <|
  (fitS setting half 3 18 19).cut iso3_10_152 <|
  (fitS setting half 3 18 19).cut iso3_10_153 <|
  (fitS setting half 3 18 19).cut iso3_10_154 <|
  (fitS setting half 3 18 19).cut iso3_10_155 <|
  (fitS setting half 3 18 19).cut iso3_10_156 <|
  (fitS setting half 3 18 19).cut iso3_10_157 <|
  (fitS setting half 3 18 19).cut iso3_10_158 <|
  (fitS setting half 3 18 19).cut iso3_10_159 <|
  (fitS setting half 3 18 19).cut iso3_10_160 <|
  (fitS setting half 3 18 19).cut iso3_10_161 <|
  (fitS setting half 3 18 19).cut iso3_10_162 <|
  (fitS setting half 3 18 19).cut iso3_10_163 <|
  (fitS setting half 3 18 19).cut iso3_10_164 <|
  (fitS setting half 3 18 19).cut iso3_10_165 <|
  (fitS setting half 3 18 19).cut iso3_10_166 <|
  (fitS setting half 3 18 19).cut iso3_10_167 <|
  (fitS setting half 3 18 19).cut iso3_10_168 <|
  (fitS setting half 3 18 19).cut iso3_10_169 <|
  (fitS setting half 3 18 19).cut iso3_10_170 <|
  (fitS setting half 3 18 19).stop iso3_10_171
theorem iso3_11_at_12_dead : IsolatedDead 3 38 14 [12] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_2 <|
  (fitS setting half 3 18 38).cut iso3_11_3 <|
  (fitS setting half 3 18 38).cut iso3_11_4 <|
  (fitS setting half 3 18 38).stop iso3_11_5
theorem iso3_11_at_23_dead : IsolatedDead 3 38 14 [23] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_7 <|
  (fitS setting half 3 18 38).cut iso3_11_8 <|
  (fitS setting half 3 18 38).cut iso3_11_9 <|
  (fitS setting half 3 18 38).stop iso3_11_10
theorem iso3_11_at_26_dead : IsolatedDead 3 38 14 [26] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_12 <|
  (fitS setting half 3 18 38).cut iso3_11_13 <|
  (fitS setting half 3 18 38).cut iso3_11_14 <|
  (fitS setting half 3 18 38).stop iso3_11_15
theorem iso3_11_at_49_dead : IsolatedDead 3 38 14 [49] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_18 <|
  (fitS setting half 3 18 38).cut iso3_11_19 <|
  (fitS setting half 3 18 38).stop iso3_11_20
theorem iso3_11_at_70_dead : IsolatedDead 3 38 14 [70] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_22 <|
  (fitS setting half 3 18 38).cut iso3_11_23 <|
  (fitS setting half 3 18 38).stop iso3_11_24
theorem iso3_11_at_73_dead : IsolatedDead 3 38 14 [73] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_26 <|
  (fitS setting half 3 18 38).cut iso3_11_27 <|
  (fitS setting half 3 18 38).cut iso3_11_28 <|
  (fitS setting half 3 18 38).stop iso3_11_29
theorem iso3_11_at_78_dead : IsolatedDead 3 38 14 [78] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_31 <|
  (fitS setting half 3 18 38).cut iso3_11_32 <|
  (fitS setting half 3 18 38).cut iso3_11_33 <|
  (fitS setting half 3 18 38).stop iso3_11_34
theorem iso3_11_at_82_dead : IsolatedDead 3 38 14 [82] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_36 <|
  (fitS setting half 3 18 38).cut iso3_11_37 <|
  (fitS setting half 3 18 38).stop iso3_11_38
theorem iso3_11_at_87_dead : IsolatedDead 3 38 14 [87] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_40 <|
  (fitS setting half 3 18 38).cut iso3_11_41 <|
  (fitS setting half 3 18 38).cut iso3_11_42 <|
  (fitS setting half 3 18 38).stop iso3_11_43
theorem iso3_11_at_131_dead : IsolatedDead 3 38 14 [131] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_48 <|
  (fitS setting half 3 18 38).cut iso3_11_49 <|
  (fitS setting half 3 18 38).stop iso3_11_50
theorem iso3_11_at_142_dead : IsolatedDead 3 38 14 [142] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_52 <|
  (fitS setting half 3 18 38).cut iso3_11_53 <|
  (fitS setting half 3 18 38).cut iso3_11_54 <|
  (fitS setting half 3 18 38).stop iso3_11_55
theorem iso3_11_at_170_dead : IsolatedDead 3 38 14 [170] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_60 <|
  (fitS setting half 3 18 38).cut iso3_11_61 <|
  (fitS setting half 3 18 38).stop iso3_11_62
theorem iso3_11_at_173_dead : IsolatedDead 3 38 14 [173] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_64 <|
  (fitS setting half 3 18 38).cut iso3_11_65 <|
  (fitS setting half 3 18 38).stop iso3_11_66
theorem iso3_11 : IsolatedDead 3 38 15 [] 0 :=
  (fitS setting half 3 18 38).cut iso3_11_1 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_12_dead <|
  (fitS setting half 3 18 38).cut iso3_11_6 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_23_dead <|
  (fitS setting half 3 18 38).cut iso3_11_11 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_26_dead <|
  (fitS setting half 3 18 38).cut iso3_11_16 <|
  (fitS setting half 3 18 38).cut iso3_11_17 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_49_dead <|
  (fitS setting half 3 18 38).cut iso3_11_21 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_70_dead <|
  (fitS setting half 3 18 38).cut iso3_11_25 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_73_dead <|
  (fitS setting half 3 18 38).cut iso3_11_30 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_78_dead <|
  (fitS setting half 3 18 38).cut iso3_11_35 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_82_dead <|
  (fitS setting half 3 18 38).cut iso3_11_39 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_87_dead <|
  (fitS setting half 3 18 38).cut iso3_11_44 <|
  (fitS setting half 3 18 38).cut iso3_11_45 <|
  (fitS setting half 3 18 38).cut iso3_11_46 <|
  (fitS setting half 3 18 38).cut iso3_11_47 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_131_dead <|
  (fitS setting half 3 18 38).cut iso3_11_51 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_142_dead <|
  (fitS setting half 3 18 38).cut iso3_11_56 <|
  (fitS setting half 3 18 38).cut iso3_11_57 <|
  (fitS setting half 3 18 38).cut iso3_11_58 <|
  (fitS setting half 3 18 38).cut iso3_11_59 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_170_dead <|
  (fitS setting half 3 18 38).cut iso3_11_63 <|
  (fitS setting half 3 18 38).point (path := []) iso3_11_at_173_dead <|
  (fitS setting half 3 18 38).cut iso3_11_67 <|
  (fitS setting half 3 18 38).cut iso3_11_68 <|
  (fitS setting half 3 18 38).cut iso3_11_69 <|
  (fitS setting half 3 18 38).cut iso3_11_70 <|
  (fitS setting half 3 18 38).cut iso3_11_71 <|
  (fitS setting half 3 18 38).cut iso3_11_72 <|
  (fitS setting half 3 18 38).cut iso3_11_73 <|
  (fitS setting half 3 18 38).cut iso3_11_74 <|
  (fitS setting half 3 18 38).cut iso3_11_75 <|
  (fitS setting half 3 18 38).cut iso3_11_76 <|
  (fitS setting half 3 18 38).cut iso3_11_77 <|
  (fitS setting half 3 18 38).cut iso3_11_78 <|
  (fitS setting half 3 18 38).cut iso3_11_79 <|
  (fitS setting half 3 18 38).cut iso3_11_80 <|
  (fitS setting half 3 18 38).cut iso3_11_81 <|
  (fitS setting half 3 18 38).cut iso3_11_82 <|
  (fitS setting half 3 18 38).cut iso3_11_83 <|
  (fitS setting half 3 18 38).cut iso3_11_84 <|
  (fitS setting half 3 18 38).cut iso3_11_85 <|
  (fitS setting half 3 18 38).cut iso3_11_86 <|
  (fitS setting half 3 18 38).cut iso3_11_87 <|
  (fitS setting half 3 18 38).cut iso3_11_88 <|
  (fitS setting half 3 18 38).cut iso3_11_89 <|
  (fitS setting half 3 18 38).cut iso3_11_90 <|
  (fitS setting half 3 18 38).cut iso3_11_91 <|
  (fitS setting half 3 18 38).cut iso3_11_92 <|
  (fitS setting half 3 18 38).cut iso3_11_93 <|
  (fitS setting half 3 18 38).cut iso3_11_94 <|
  (fitS setting half 3 18 38).cut iso3_11_95 <|
  (fitS setting half 3 18 38).cut iso3_11_96 <|
  (fitS setting half 3 18 38).cut iso3_11_97 <|
  (fitS setting half 3 18 38).cut iso3_11_98 <|
  (fitS setting half 3 18 38).cut iso3_11_99 <|
  (fitS setting half 3 18 38).stop iso3_11_100
theorem iso3_12_at_11_dead : IsolatedDead 3 44 14 [11] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_2 <|
  (fitS setting half 3 18 44).cut iso3_12_3 <|
  (fitS setting half 3 18 44).stop iso3_12_4
theorem iso3_12_at_35_dead : IsolatedDead 3 44 14 [35] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_10 <|
  (fitS setting half 3 18 44).cut iso3_12_11 <|
  (fitS setting half 3 18 44).stop iso3_12_12
theorem iso3_12_at_67_dead : IsolatedDead 3 44 14 [67] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_14 <|
  (fitS setting half 3 18 44).cut iso3_12_15 <|
  (fitS setting half 3 18 44).stop iso3_12_16
theorem iso3_12_at_77_dead : IsolatedDead 3 44 14 [77] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_18 <|
  (fitS setting half 3 18 44).cut iso3_12_19 <|
  (fitS setting half 3 18 44).stop iso3_12_20
theorem iso3_12_at_82_dead : IsolatedDead 3 44 14 [82] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_23 <|
  (fitS setting half 3 18 44).cut iso3_12_24 <|
  (fitS setting half 3 18 44).stop iso3_12_25
theorem iso3_12 : IsolatedDead 3 44 15 [] 0 :=
  (fitS setting half 3 18 44).cut iso3_12_1 <|
  (fitS setting half 3 18 44).point (path := []) iso3_12_at_11_dead <|
  (fitS setting half 3 18 44).cut iso3_12_5 <|
  (fitS setting half 3 18 44).cut iso3_12_6 <|
  (fitS setting half 3 18 44).cut iso3_12_7 <|
  (fitS setting half 3 18 44).cut iso3_12_8 <|
  (fitS setting half 3 18 44).cut iso3_12_9 <|
  (fitS setting half 3 18 44).point (path := []) iso3_12_at_35_dead <|
  (fitS setting half 3 18 44).cut iso3_12_13 <|
  (fitS setting half 3 18 44).point (path := []) iso3_12_at_67_dead <|
  (fitS setting half 3 18 44).cut iso3_12_17 <|
  (fitS setting half 3 18 44).point (path := []) iso3_12_at_77_dead <|
  (fitS setting half 3 18 44).cut iso3_12_21 <|
  (fitS setting half 3 18 44).cut iso3_12_22 <|
  (fitS setting half 3 18 44).point (path := []) iso3_12_at_82_dead <|
  (fitS setting half 3 18 44).cut iso3_12_26 <|
  (fitS setting half 3 18 44).cut iso3_12_27 <|
  (fitS setting half 3 18 44).cut iso3_12_28 <|
  (fitS setting half 3 18 44).cut iso3_12_29 <|
  (fitS setting half 3 18 44).cut iso3_12_30 <|
  (fitS setting half 3 18 44).cut iso3_12_31 <|
  (fitS setting half 3 18 44).cut iso3_12_32 <|
  (fitS setting half 3 18 44).cut iso3_12_33 <|
  (fitS setting half 3 18 44).cut iso3_12_34 <|
  (fitS setting half 3 18 44).cut iso3_12_35 <|
  (fitS setting half 3 18 44).cut iso3_12_36 <|
  (fitS setting half 3 18 44).cut iso3_12_37 <|
  (fitS setting half 3 18 44).cut iso3_12_38 <|
  (fitS setting half 3 18 44).cut iso3_12_39 <|
  (fitS setting half 3 18 44).cut iso3_12_40 <|
  (fitS setting half 3 18 44).cut iso3_12_41 <|
  (fitS setting half 3 18 44).cut iso3_12_42 <|
  (fitS setting half 3 18 44).cut iso3_12_43 <|
  (fitS setting half 3 18 44).cut iso3_12_44 <|
  (fitS setting half 3 18 44).cut iso3_12_45 <|
  (fitS setting half 3 18 44).cut iso3_12_46 <|
  (fitS setting half 3 18 44).cut iso3_12_47 <|
  (fitS setting half 3 18 44).cut iso3_12_48 <|
  (fitS setting half 3 18 44).cut iso3_12_49 <|
  (fitS setting half 3 18 44).cut iso3_12_50 <|
  (fitS setting half 3 18 44).cut iso3_12_51 <|
  (fitS setting half 3 18 44).cut iso3_12_52 <|
  (fitS setting half 3 18 44).cut iso3_12_53 <|
  (fitS setting half 3 18 44).cut iso3_12_54 <|
  (fitS setting half 3 18 44).cut iso3_12_55 <|
  (fitS setting half 3 18 44).cut iso3_12_56 <|
  (fitS setting half 3 18 44).cut iso3_12_57 <|
  (fitS setting half 3 18 44).cut iso3_12_58 <|
  (fitS setting half 3 18 44).cut iso3_12_59 <|
  (fitS setting half 3 18 44).cut iso3_12_60 <|
  (fitS setting half 3 18 44).stop iso3_12_61
theorem iso3_13_at_6_dead : IsolatedDead 3 12 14 [6] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_2 <|
  (fitS setting half 3 18 12).cut iso3_13_3 <|
  (fitS setting half 3 18 12).stop iso3_13_4
theorem iso3_13_at_8_dead : IsolatedDead 3 12 14 [8] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_6 <|
  (fitS setting half 3 18 12).cut iso3_13_7 <|
  (fitS setting half 3 18 12).cut iso3_13_8 <|
  (fitS setting half 3 18 12).stop iso3_13_9
theorem iso3_13_at_21_dead : IsolatedDead 3 12 14 [21] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_11 <|
  (fitS setting half 3 18 12).cut iso3_13_12 <|
  (fitS setting half 3 18 12).cut iso3_13_13 <|
  (fitS setting half 3 18 12).stop iso3_13_14
theorem iso3_13_at_24_dead : IsolatedDead 3 12 14 [24] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_16 <|
  (fitS setting half 3 18 12).cut iso3_13_17 <|
  (fitS setting half 3 18 12).stop iso3_13_18
theorem iso3_13_at_49_dead : IsolatedDead 3 12 14 [49] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_23 <|
  (fitS setting half 3 18 12).cut iso3_13_24 <|
  (fitS setting half 3 18 12).stop iso3_13_25
theorem iso3_13_at_142_dead : IsolatedDead 3 12 14 [142] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_33 <|
  (fitS setting half 3 18 12).cut iso3_13_34 <|
  (fitS setting half 3 18 12).cut iso3_13_35 <|
  (fitS setting half 3 18 12).stop iso3_13_36
theorem iso3_13_at_147_dead : IsolatedDead 3 12 14 [147] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_38 <|
  (fitS setting half 3 18 12).cut iso3_13_39 <|
  (fitS setting half 3 18 12).stop iso3_13_40
theorem iso3_13 : IsolatedDead 3 12 15 [] 0 :=
  (fitS setting half 3 18 12).cut iso3_13_1 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_6_dead <|
  (fitS setting half 3 18 12).cut iso3_13_5 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_8_dead <|
  (fitS setting half 3 18 12).cut iso3_13_10 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_21_dead <|
  (fitS setting half 3 18 12).cut iso3_13_15 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_24_dead <|
  (fitS setting half 3 18 12).cut iso3_13_19 <|
  (fitS setting half 3 18 12).cut iso3_13_20 <|
  (fitS setting half 3 18 12).cut iso3_13_21 <|
  (fitS setting half 3 18 12).cut iso3_13_22 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_49_dead <|
  (fitS setting half 3 18 12).cut iso3_13_26 <|
  (fitS setting half 3 18 12).cut iso3_13_27 <|
  (fitS setting half 3 18 12).cut iso3_13_28 <|
  (fitS setting half 3 18 12).cut iso3_13_29 <|
  (fitS setting half 3 18 12).cut iso3_13_30 <|
  (fitS setting half 3 18 12).cut iso3_13_31 <|
  (fitS setting half 3 18 12).cut iso3_13_32 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_142_dead <|
  (fitS setting half 3 18 12).cut iso3_13_37 <|
  (fitS setting half 3 18 12).point (path := []) iso3_13_at_147_dead <|
  (fitS setting half 3 18 12).cut iso3_13_41 <|
  (fitS setting half 3 18 12).cut iso3_13_42 <|
  (fitS setting half 3 18 12).cut iso3_13_43 <|
  (fitS setting half 3 18 12).cut iso3_13_44 <|
  (fitS setting half 3 18 12).cut iso3_13_45 <|
  (fitS setting half 3 18 12).cut iso3_13_46 <|
  (fitS setting half 3 18 12).cut iso3_13_47 <|
  (fitS setting half 3 18 12).cut iso3_13_48 <|
  (fitS setting half 3 18 12).cut iso3_13_49 <|
  (fitS setting half 3 18 12).cut iso3_13_50 <|
  (fitS setting half 3 18 12).cut iso3_13_51 <|
  (fitS setting half 3 18 12).cut iso3_13_52 <|
  (fitS setting half 3 18 12).cut iso3_13_53 <|
  (fitS setting half 3 18 12).cut iso3_13_54 <|
  (fitS setting half 3 18 12).cut iso3_13_55 <|
  (fitS setting half 3 18 12).cut iso3_13_56 <|
  (fitS setting half 3 18 12).cut iso3_13_57 <|
  (fitS setting half 3 18 12).cut iso3_13_58 <|
  (fitS setting half 3 18 12).cut iso3_13_59 <|
  (fitS setting half 3 18 12).cut iso3_13_60 <|
  (fitS setting half 3 18 12).cut iso3_13_61 <|
  (fitS setting half 3 18 12).cut iso3_13_62 <|
  (fitS setting half 3 18 12).cut iso3_13_63 <|
  (fitS setting half 3 18 12).cut iso3_13_64 <|
  (fitS setting half 3 18 12).stop iso3_13_65
theorem iso3_14_at_18_dead : IsolatedDead 3 35 14 [18] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_3 <|
  (fitS setting half 3 18 35).cut iso3_14_4 <|
  (fitS setting half 3 18 35).stop iso3_14_5
theorem iso3_14_at_39_dead : IsolatedDead 3 35 14 [39] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_9 <|
  (fitS setting half 3 18 35).cut iso3_14_10 <|
  (fitS setting half 3 18 35).cut iso3_14_11 <|
  (fitS setting half 3 18 35).cut iso3_14_12 <|
  (fitS setting half 3 18 35).stop iso3_14_13
theorem iso3_14_at_54_dead : IsolatedDead 3 35 14 [54] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_15 <|
  (fitS setting half 3 18 35).cut iso3_14_16 <|
  (fitS setting half 3 18 35).stop iso3_14_17
theorem iso3_14_at_70_dead : IsolatedDead 3 35 14 [70] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_20 <|
  (fitS setting half 3 18 35).cut iso3_14_21 <|
  (fitS setting half 3 18 35).stop iso3_14_22
theorem iso3_14_at_73_dead : IsolatedDead 3 35 14 [73] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_24 <|
  (fitS setting half 3 18 35).cut iso3_14_25 <|
  (fitS setting half 3 18 35).cut iso3_14_26 <|
  (fitS setting half 3 18 35).stop iso3_14_27
theorem iso3_14_at_87_dead : IsolatedDead 3 35 14 [87] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_29 <|
  (fitS setting half 3 18 35).cut iso3_14_30 <|
  (fitS setting half 3 18 35).stop iso3_14_31
theorem iso3_14_at_170_dead : IsolatedDead 3 35 14 [170] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_36 <|
  (fitS setting half 3 18 35).cut iso3_14_37 <|
  (fitS setting half 3 18 35).cut iso3_14_38 <|
  (fitS setting half 3 18 35).stop iso3_14_39
theorem iso3_14_at_343_dead : IsolatedDead 3 35 14 [343] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_53 <|
  (fitS setting half 3 18 35).cut iso3_14_54 <|
  (fitS setting half 3 18 35).stop iso3_14_55
theorem iso3_14 : IsolatedDead 3 35 15 [] 0 :=
  (fitS setting half 3 18 35).cut iso3_14_1 <|
  (fitS setting half 3 18 35).cut iso3_14_2 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_18_dead <|
  (fitS setting half 3 18 35).cut iso3_14_6 <|
  (fitS setting half 3 18 35).cut iso3_14_7 <|
  (fitS setting half 3 18 35).cut iso3_14_8 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_39_dead <|
  (fitS setting half 3 18 35).cut iso3_14_14 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_54_dead <|
  (fitS setting half 3 18 35).cut iso3_14_18 <|
  (fitS setting half 3 18 35).cut iso3_14_19 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_70_dead <|
  (fitS setting half 3 18 35).cut iso3_14_23 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_73_dead <|
  (fitS setting half 3 18 35).cut iso3_14_28 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_87_dead <|
  (fitS setting half 3 18 35).cut iso3_14_32 <|
  (fitS setting half 3 18 35).cut iso3_14_33 <|
  (fitS setting half 3 18 35).cut iso3_14_34 <|
  (fitS setting half 3 18 35).cut iso3_14_35 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_170_dead <|
  (fitS setting half 3 18 35).cut iso3_14_40 <|
  (fitS setting half 3 18 35).cut iso3_14_41 <|
  (fitS setting half 3 18 35).cut iso3_14_42 <|
  (fitS setting half 3 18 35).cut iso3_14_43 <|
  (fitS setting half 3 18 35).cut iso3_14_44 <|
  (fitS setting half 3 18 35).cut iso3_14_45 <|
  (fitS setting half 3 18 35).cut iso3_14_46 <|
  (fitS setting half 3 18 35).cut iso3_14_47 <|
  (fitS setting half 3 18 35).cut iso3_14_48 <|
  (fitS setting half 3 18 35).cut iso3_14_49 <|
  (fitS setting half 3 18 35).cut iso3_14_50 <|
  (fitS setting half 3 18 35).cut iso3_14_51 <|
  (fitS setting half 3 18 35).cut iso3_14_52 <|
  (fitS setting half 3 18 35).point (path := []) iso3_14_at_343_dead <|
  (fitS setting half 3 18 35).cut iso3_14_56 <|
  (fitS setting half 3 18 35).cut iso3_14_57 <|
  (fitS setting half 3 18 35).cut iso3_14_58 <|
  (fitS setting half 3 18 35).cut iso3_14_59 <|
  (fitS setting half 3 18 35).cut iso3_14_60 <|
  (fitS setting half 3 18 35).cut iso3_14_61 <|
  (fitS setting half 3 18 35).cut iso3_14_62 <|
  (fitS setting half 3 18 35).cut iso3_14_63 <|
  (fitS setting half 3 18 35).cut iso3_14_64 <|
  (fitS setting half 3 18 35).cut iso3_14_65 <|
  (fitS setting half 3 18 35).cut iso3_14_66 <|
  (fitS setting half 3 18 35).cut iso3_14_67 <|
  (fitS setting half 3 18 35).stop iso3_14_68
theorem iso3_15_at_8_dead : IsolatedDead 3 147 14 [8] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_2 <|
  (fitS setting half 3 18 147).cut iso3_15_3 <|
  (fitS setting half 3 18 147).cut iso3_15_4 <|
  (fitS setting half 3 18 147).stop iso3_15_5
theorem iso3_15_at_17_dead : IsolatedDead 3 147 14 [17] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_7 <|
  (fitS setting half 3 18 147).cut iso3_15_8 <|
  (fitS setting half 3 18 147).cut iso3_15_9 <|
  (fitS setting half 3 18 147).stop iso3_15_10
theorem iso3_15_at_18_dead : IsolatedDead 3 147 14 [18] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_11 <|
  (fitS setting half 3 18 147).cut iso3_15_12 <|
  (fitS setting half 3 18 147).cut iso3_15_13 <|
  (fitS setting half 3 18 147).stop iso3_15_14
theorem iso3_15_at_25_dead : IsolatedDead 3 147 14 [25] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_16 <|
  (fitS setting half 3 18 147).cut iso3_15_17 <|
  (fitS setting half 3 18 147).stop iso3_15_18
theorem iso3_15_at_53_dead : IsolatedDead 3 147 14 [53] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_20 <|
  (fitS setting half 3 18 147).cut iso3_15_21 <|
  (fitS setting half 3 18 147).stop iso3_15_22
theorem iso3_15_at_94_dead : IsolatedDead 3 147 14 [94] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_25 <|
  (fitS setting half 3 18 147).cut iso3_15_26 <|
  (fitS setting half 3 18 147).stop iso3_15_27
theorem iso3_15_at_142_dead : IsolatedDead 3 147 14 [142] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_32 <|
  (fitS setting half 3 18 147).cut iso3_15_33 <|
  (fitS setting half 3 18 147).stop iso3_15_34
theorem iso3_15_at_246_dead : IsolatedDead 3 147 14 [246] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_46 <|
  (fitS setting half 3 18 147).cut iso3_15_47 <|
  (fitS setting half 3 18 147).cut iso3_15_48 <|
  (fitS setting half 3 18 147).stop iso3_15_49
theorem iso3_15 : IsolatedDead 3 147 15 [] 0 :=
  (fitS setting half 3 18 147).cut iso3_15_1 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_8_dead <|
  (fitS setting half 3 18 147).cut iso3_15_6 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_17_dead <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_18_dead <|
  (fitS setting half 3 18 147).cut iso3_15_15 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_25_dead <|
  (fitS setting half 3 18 147).cut iso3_15_19 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_53_dead <|
  (fitS setting half 3 18 147).cut iso3_15_23 <|
  (fitS setting half 3 18 147).cut iso3_15_24 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_94_dead <|
  (fitS setting half 3 18 147).cut iso3_15_28 <|
  (fitS setting half 3 18 147).cut iso3_15_29 <|
  (fitS setting half 3 18 147).cut iso3_15_30 <|
  (fitS setting half 3 18 147).cut iso3_15_31 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_142_dead <|
  (fitS setting half 3 18 147).cut iso3_15_35 <|
  (fitS setting half 3 18 147).cut iso3_15_36 <|
  (fitS setting half 3 18 147).cut iso3_15_37 <|
  (fitS setting half 3 18 147).cut iso3_15_38 <|
  (fitS setting half 3 18 147).cut iso3_15_39 <|
  (fitS setting half 3 18 147).cut iso3_15_40 <|
  (fitS setting half 3 18 147).cut iso3_15_41 <|
  (fitS setting half 3 18 147).cut iso3_15_42 <|
  (fitS setting half 3 18 147).cut iso3_15_43 <|
  (fitS setting half 3 18 147).cut iso3_15_44 <|
  (fitS setting half 3 18 147).cut iso3_15_45 <|
  (fitS setting half 3 18 147).point (path := []) iso3_15_at_246_dead <|
  (fitS setting half 3 18 147).cut iso3_15_50 <|
  (fitS setting half 3 18 147).cut iso3_15_51 <|
  (fitS setting half 3 18 147).cut iso3_15_52 <|
  (fitS setting half 3 18 147).cut iso3_15_53 <|
  (fitS setting half 3 18 147).cut iso3_15_54 <|
  (fitS setting half 3 18 147).cut iso3_15_55 <|
  (fitS setting half 3 18 147).cut iso3_15_56 <|
  (fitS setting half 3 18 147).cut iso3_15_57 <|
  (fitS setting half 3 18 147).cut iso3_15_58 <|
  (fitS setting half 3 18 147).cut iso3_15_59 <|
  (fitS setting half 3 18 147).cut iso3_15_60 <|
  (fitS setting half 3 18 147).cut iso3_15_61 <|
  (fitS setting half 3 18 147).cut iso3_15_62 <|
  (fitS setting half 3 18 147).cut iso3_15_63 <|
  (fitS setting half 3 18 147).cut iso3_15_64 <|
  (fitS setting half 3 18 147).cut iso3_15_65 <|
  (fitS setting half 3 18 147).cut iso3_15_66 <|
  (fitS setting half 3 18 147).cut iso3_15_67 <|
  (fitS setting half 3 18 147).cut iso3_15_68 <|
  (fitS setting half 3 18 147).cut iso3_15_69 <|
  (fitS setting half 3 18 147).stop iso3_15_70
theorem iso3_16 : IsolatedDead 3 77 15 [] 0 :=
  (fitS setting half 3 18 77).cut iso3_16_1 <|
  (fitS setting half 3 18 77).cut iso3_16_2 <|
  (fitS setting half 3 18 77).cut iso3_16_3 <|
  (fitS setting half 3 18 77).cut iso3_16_4 <|
  (fitS setting half 3 18 77).cut iso3_16_5 <|
  (fitS setting half 3 18 77).cut iso3_16_6 <|
  (fitS setting half 3 18 77).cut iso3_16_7 <|
  (fitS setting half 3 18 77).cut iso3_16_8 <|
  (fitS setting half 3 18 77).cut iso3_16_9 <|
  (fitS setting half 3 18 77).cut iso3_16_10 <|
  (fitS setting half 3 18 77).cut iso3_16_11 <|
  (fitS setting half 3 18 77).cut iso3_16_12 <|
  (fitS setting half 3 18 77).cut iso3_16_13 <|
  (fitS setting half 3 18 77).cut iso3_16_14 <|
  (fitS setting half 3 18 77).cut iso3_16_15 <|
  (fitS setting half 3 18 77).cut iso3_16_16 <|
  (fitS setting half 3 18 77).cut iso3_16_17 <|
  (fitS setting half 3 18 77).cut iso3_16_18 <|
  (fitS setting half 3 18 77).cut iso3_16_19 <|
  (fitS setting half 3 18 77).cut iso3_16_20 <|
  (fitS setting half 3 18 77).cut iso3_16_21 <|
  (fitS setting half 3 18 77).cut iso3_16_22 <|
  (fitS setting half 3 18 77).cut iso3_16_23 <|
  (fitS setting half 3 18 77).cut iso3_16_24 <|
  (fitS setting half 3 18 77).cut iso3_16_25 <|
  (fitS setting half 3 18 77).cut iso3_16_26 <|
  (fitS setting half 3 18 77).cut iso3_16_27 <|
  (fitS setting half 3 18 77).cut iso3_16_28 <|
  (fitS setting half 3 18 77).cut iso3_16_29 <|
  (fitS setting half 3 18 77).cut iso3_16_30 <|
  (fitS setting half 3 18 77).cut iso3_16_31 <|
  (fitS setting half 3 18 77).cut iso3_16_32 <|
  (fitS setting half 3 18 77).stop iso3_16_33
theorem iso3_17_at_2_dead : IsolatedDead 3 54 14 [2] 0 :=
  (fitS setting half 3 18 54).cut iso3_17_2 <|
  (fitS setting half 3 18 54).cut iso3_17_3 <|
  (fitS setting half 3 18 54).cut iso3_17_4 <|
  (fitS setting half 3 18 54).stop iso3_17_5
theorem iso3_17 : IsolatedDead 3 54 15 [] 0 :=
  (fitS setting half 3 18 54).cut iso3_17_1 <|
  (fitS setting half 3 18 54).point (path := []) iso3_17_at_2_dead <|
  (fitS setting half 3 18 54).cut iso3_17_6 <|
  (fitS setting half 3 18 54).cut iso3_17_7 <|
  (fitS setting half 3 18 54).cut iso3_17_8 <|
  (fitS setting half 3 18 54).cut iso3_17_9 <|
  (fitS setting half 3 18 54).cut iso3_17_10 <|
  (fitS setting half 3 18 54).cut iso3_17_11 <|
  (fitS setting half 3 18 54).cut iso3_17_12 <|
  (fitS setting half 3 18 54).cut iso3_17_13 <|
  (fitS setting half 3 18 54).cut iso3_17_14 <|
  (fitS setting half 3 18 54).cut iso3_17_15 <|
  (fitS setting half 3 18 54).cut iso3_17_16 <|
  (fitS setting half 3 18 54).cut iso3_17_17 <|
  (fitS setting half 3 18 54).cut iso3_17_18 <|
  (fitS setting half 3 18 54).cut iso3_17_19 <|
  (fitS setting half 3 18 54).cut iso3_17_20 <|
  (fitS setting half 3 18 54).cut iso3_17_21 <|
  (fitS setting half 3 18 54).cut iso3_17_22 <|
  (fitS setting half 3 18 54).cut iso3_17_23 <|
  (fitS setting half 3 18 54).cut iso3_17_24 <|
  (fitS setting half 3 18 54).cut iso3_17_25 <|
  (fitS setting half 3 18 54).cut iso3_17_26 <|
  (fitS setting half 3 18 54).cut iso3_17_27 <|
  (fitS setting half 3 18 54).cut iso3_17_28 <|
  (fitS setting half 3 18 54).cut iso3_17_29 <|
  (fitS setting half 3 18 54).stop iso3_17_30
theorem iso3_18 : IsolatedDead 3 24 15 [] 0 :=
  (fitS setting half 3 18 24).cut iso3_18_1 <|
  (fitS setting half 3 18 24).cut iso3_18_2 <|
  (fitS setting half 3 18 24).cut iso3_18_3 <|
  (fitS setting half 3 18 24).cut iso3_18_4 <|
  (fitS setting half 3 18 24).cut iso3_18_5 <|
  (fitS setting half 3 18 24).cut iso3_18_6 <|
  (fitS setting half 3 18 24).cut iso3_18_7 <|
  (fitS setting half 3 18 24).cut iso3_18_8 <|
  (fitS setting half 3 18 24).cut iso3_18_9 <|
  (fitS setting half 3 18 24).cut iso3_18_10 <|
  (fitS setting half 3 18 24).cut iso3_18_11 <|
  (fitS setting half 3 18 24).cut iso3_18_12 <|
  (fitS setting half 3 18 24).cut iso3_18_13 <|
  (fitS setting half 3 18 24).cut iso3_18_14 <|
  (fitS setting half 3 18 24).cut iso3_18_15 <|
  (fitS setting half 3 18 24).cut iso3_18_16 <|
  (fitS setting half 3 18 24).cut iso3_18_17 <|
  (fitS setting half 3 18 24).stop iso3_18_18
theorem iso3_19_at_2_dead : IsolatedDead 3 106 14 [2] 0 :=
  (fitS setting half 3 18 106).cut iso3_19_2 <|
  (fitS setting half 3 18 106).cut iso3_19_3 <|
  (fitS setting half 3 18 106).cut iso3_19_4 <|
  (fitS setting half 3 18 106).stop iso3_19_5
theorem iso3_19_at_95_dead : IsolatedDead 3 106 14 [95] 0 :=
  (fitS setting half 3 18 106).cut iso3_19_14 <|
  (fitS setting half 3 18 106).cut iso3_19_15 <|
  (fitS setting half 3 18 106).stop iso3_19_16
theorem iso3_19_at_101_dead : IsolatedDead 3 106 14 [101] 0 :=
  (fitS setting half 3 18 106).cut iso3_19_18 <|
  (fitS setting half 3 18 106).cut iso3_19_19 <|
  (fitS setting half 3 18 106).stop iso3_19_20
theorem iso3_19 : IsolatedDead 3 106 15 [] 0 :=
  (fitS setting half 3 18 106).cut iso3_19_1 <|
  (fitS setting half 3 18 106).point (path := []) iso3_19_at_2_dead <|
  (fitS setting half 3 18 106).cut iso3_19_6 <|
  (fitS setting half 3 18 106).cut iso3_19_7 <|
  (fitS setting half 3 18 106).cut iso3_19_8 <|
  (fitS setting half 3 18 106).cut iso3_19_9 <|
  (fitS setting half 3 18 106).cut iso3_19_10 <|
  (fitS setting half 3 18 106).cut iso3_19_11 <|
  (fitS setting half 3 18 106).cut iso3_19_12 <|
  (fitS setting half 3 18 106).cut iso3_19_13 <|
  (fitS setting half 3 18 106).point (path := []) iso3_19_at_95_dead <|
  (fitS setting half 3 18 106).cut iso3_19_17 <|
  (fitS setting half 3 18 106).point (path := []) iso3_19_at_101_dead <|
  (fitS setting half 3 18 106).cut iso3_19_21 <|
  (fitS setting half 3 18 106).cut iso3_19_22 <|
  (fitS setting half 3 18 106).cut iso3_19_23 <|
  (fitS setting half 3 18 106).cut iso3_19_24 <|
  (fitS setting half 3 18 106).cut iso3_19_25 <|
  (fitS setting half 3 18 106).cut iso3_19_26 <|
  (fitS setting half 3 18 106).cut iso3_19_27 <|
  (fitS setting half 3 18 106).cut iso3_19_28 <|
  (fitS setting half 3 18 106).cut iso3_19_29 <|
  (fitS setting half 3 18 106).cut iso3_19_30 <|
  (fitS setting half 3 18 106).cut iso3_19_31 <|
  (fitS setting half 3 18 106).cut iso3_19_32 <|
  (fitS setting half 3 18 106).cut iso3_19_33 <|
  (fitS setting half 3 18 106).cut iso3_19_34 <|
  (fitS setting half 3 18 106).cut iso3_19_35 <|
  (fitS setting half 3 18 106).cut iso3_19_36 <|
  (fitS setting half 3 18 106).cut iso3_19_37 <|
  (fitS setting half 3 18 106).stop iso3_19_38
theorem iso3_20 : IsolatedDead 3 169 15 [] 0 :=
  (fitS setting half 3 18 169).cut iso3_20_1 <|
  (fitS setting half 3 18 169).cut iso3_20_2 <|
  (fitS setting half 3 18 169).cut iso3_20_3 <|
  (fitS setting half 3 18 169).cut iso3_20_4 <|
  (fitS setting half 3 18 169).cut iso3_20_5 <|
  (fitS setting half 3 18 169).cut iso3_20_6 <|
  (fitS setting half 3 18 169).cut iso3_20_7 <|
  (fitS setting half 3 18 169).cut iso3_20_8 <|
  (fitS setting half 3 18 169).cut iso3_20_9 <|
  (fitS setting half 3 18 169).cut iso3_20_10 <|
  (fitS setting half 3 18 169).cut iso3_20_11 <|
  (fitS setting half 3 18 169).cut iso3_20_12 <|
  (fitS setting half 3 18 169).cut iso3_20_13 <|
  (fitS setting half 3 18 169).cut iso3_20_14 <|
  (fitS setting half 3 18 169).cut iso3_20_15 <|
  (fitS setting half 3 18 169).cut iso3_20_16 <|
  (fitS setting half 3 18 169).cut iso3_20_17 <|
  (fitS setting half 3 18 169).cut iso3_20_18 <|
  (fitS setting half 3 18 169).cut iso3_20_19 <|
  (fitS setting half 3 18 169).cut iso3_20_20 <|
  (fitS setting half 3 18 169).cut iso3_20_21 <|
  (fitS setting half 3 18 169).cut iso3_20_22 <|
  (fitS setting half 3 18 169).cut iso3_20_23 <|
  (fitS setting half 3 18 169).cut iso3_20_24 <|
  (fitS setting half 3 18 169).stop iso3_20_25
theorem iso3_21 : IsolatedDead 3 32 15 [] 0 :=
  (fitS setting half 3 18 32).cut iso3_21_1 <|
  (fitS setting half 3 18 32).cut iso3_21_2 <|
  (fitS setting half 3 18 32).cut iso3_21_3 <|
  (fitS setting half 3 18 32).cut iso3_21_4 <|
  (fitS setting half 3 18 32).cut iso3_21_5 <|
  (fitS setting half 3 18 32).cut iso3_21_6 <|
  (fitS setting half 3 18 32).cut iso3_21_7 <|
  (fitS setting half 3 18 32).cut iso3_21_8 <|
  (fitS setting half 3 18 32).cut iso3_21_9 <|
  (fitS setting half 3 18 32).cut iso3_21_10 <|
  (fitS setting half 3 18 32).cut iso3_21_11 <|
  (fitS setting half 3 18 32).cut iso3_21_12 <|
  (fitS setting half 3 18 32).cut iso3_21_13 <|
  (fitS setting half 3 18 32).cut iso3_21_14 <|
  (fitS setting half 3 18 32).cut iso3_21_15 <|
  (fitS setting half 3 18 32).cut iso3_21_16 <|
  (fitS setting half 3 18 32).stop iso3_21_17
theorem iso3_22 : IsolatedDead 3 37 15 [] 0 :=
  (fitS setting half 3 18 37).cut iso3_22_1 <|
  (fitS setting half 3 18 37).cut iso3_22_2 <|
  (fitS setting half 3 18 37).cut iso3_22_3 <|
  (fitS setting half 3 18 37).cut iso3_22_4 <|
  (fitS setting half 3 18 37).cut iso3_22_5 <|
  (fitS setting half 3 18 37).cut iso3_22_6 <|
  (fitS setting half 3 18 37).cut iso3_22_7 <|
  (fitS setting half 3 18 37).cut iso3_22_8 <|
  (fitS setting half 3 18 37).cut iso3_22_9 <|
  (fitS setting half 3 18 37).cut iso3_22_10 <|
  (fitS setting half 3 18 37).stop iso3_22_11
theorem iso3_23 : IsolatedDead 3 81 15 [] 0 :=
  (fitS setting half 3 18 81).cut iso3_23_1 <|
  (fitS setting half 3 18 81).cut iso3_23_2 <|
  (fitS setting half 3 18 81).cut iso3_23_3 <|
  (fitS setting half 3 18 81).stop iso3_23_4
theorem iso3_24 : IsolatedDead 3 27 15 [] 0 :=
  (fitS setting half 3 18 27).cut iso3_24_1 <|
  (fitS setting half 3 18 27).cut iso3_24_2 <|
  (fitS setting half 3 18 27).cut iso3_24_3 <|
  (fitS setting half 3 18 27).cut iso3_24_4 <|
  (fitS setting half 3 18 27).cut iso3_24_5 <|
  (fitS setting half 3 18 27).cut iso3_24_6 <|
  (fitS setting half 3 18 27).cut iso3_24_7 <|
  (fitS setting half 3 18 27).cut iso3_24_8 <|
  (fitS setting half 3 18 27).cut iso3_24_9 <|
  (fitS setting half 3 18 27).cut iso3_24_10 <|
  (fitS setting half 3 18 27).stop iso3_24_11
theorem iso3_25 : IsolatedDead 3 49 15 [] 0 :=
  (fitS setting half 3 18 49).cut iso3_25_1 <|
  (fitS setting half 3 18 49).cut iso3_25_2 <|
  (fitS setting half 3 18 49).cut iso3_25_3 <|
  (fitS setting half 3 18 49).cut iso3_25_4 <|
  (fitS setting half 3 18 49).cut iso3_25_5 <|
  (fitS setting half 3 18 49).cut iso3_25_6 <|
  (fitS setting half 3 18 49).cut iso3_25_7 <|
  (fitS setting half 3 18 49).stop iso3_25_8
theorem iso3_26 : IsolatedDead 3 26 15 [] 0 :=
  (fitS setting half 3 18 26).cut iso3_26_1 <|
  (fitS setting half 3 18 26).cut iso3_26_2 <|
  (fitS setting half 3 18 26).stop iso3_26_3
theorem iso3_27 : IsolatedDead 3 158 15 [] 0 :=
  (fitS setting half 3 18 158).cut iso3_27_1 <|
  (fitS setting half 3 18 158).cut iso3_27_2 <|
  (fitS setting half 3 18 158).cut iso3_27_3 <|
  (fitS setting half 3 18 158).cut iso3_27_4 <|
  (fitS setting half 3 18 158).stop iso3_27_5
theorem iso3_28 : IsolatedDead 3 17 15 [] 0 :=
  (fitS setting half 3 18 17).cut iso3_28_1 <|
  (fitS setting half 3 18 17).cut iso3_28_2 <|
  (fitS setting half 3 18 17).cut iso3_28_3 <|
  (fitS setting half 3 18 17).stop iso3_28_4
theorem iso3_29 : IsolatedDead 3 275 15 [] 0 :=
  (fitS setting half 3 18 275).cut iso3_29_1 <|
  (fitS setting half 3 18 275).stop iso3_29_2
theorem iso3_30 : IsolatedDead 3 252 15 [] 0 :=
  (fitS setting half 3 18 252).cut iso3_30_1 <|
  (fitS setting half 3 18 252).cut iso3_30_2 <|
  (fitS setting half 3 18 252).cut iso3_30_3 <|
  (fitS setting half 3 18 252).cut iso3_30_4 <|
  (fitS setting half 3 18 252).cut iso3_30_5 <|
  (fitS setting half 3 18 252).cut iso3_30_6 <|
  (fitS setting half 3 18 252).cut iso3_30_7 <|
  (fitS setting half 3 18 252).cut iso3_30_8 <|
  (fitS setting half 3 18 252).stop iso3_30_9
theorem iso3_31 : IsolatedDead 3 288 15 [] 0 :=
  (fitS setting half 3 18 288).cut iso3_31_1 <|
  (fitS setting half 3 18 288).cut iso3_31_2 <|
  (fitS setting half 3 18 288).stop iso3_31_3
theorem iso3_32 : IsolatedDead 3 22 15 [] 0 :=
  (fitS setting half 3 18 22).cut iso3_32_1 <|
  (fitS setting half 3 18 22).stop iso3_32_2
theorem iso3_33 : IsolatedDead 3 6 15 [] 0 :=
  (fitS setting half 3 18 6).cut iso3_33_1 <|
  (fitS setting half 3 18 6).stop iso3_33_2
theorem iso3_34 : IsolatedDead 3 59 15 [] 0 :=
  (fitS setting half 3 18 59).cut iso3_34_1 <|
  (fitS setting half 3 18 59).stop iso3_34_2
theorem iso3_35 : IsolatedDead 3 11 15 [] 0 :=
  (fitS setting half 3 18 11).cut iso3_35_1 <|
  (fitS setting half 3 18 11).stop iso3_35_2
theorem iso3_36 : IsolatedDead 3 173 15 [] 0 :=
  (fitS setting half 3 18 173).cut iso3_36_1 <|
  (fitS setting half 3 18 173).stop iso3_36_2
theorem iso3_37 : IsolatedDead 3 138 15 [] 0 :=
  (fitS setting half 3 18 138).cut iso3_37_1 <|
  (fitS setting half 3 18 138).stop iso3_37_2
theorem iso3_38 : IsolatedDead 3 73 15 [] 0 :=
  (fitS setting half 3 18 73).cut iso3_38_1 <|
  (fitS setting half 3 18 73).stop iso3_38_2
theorem iso3_39 : IsolatedDead 3 8 15 [] 0 :=
  (fitS setting half 3 18 8).cut iso3_39_1 <|
  (fitS setting half 3 18 8).stop iso3_39_2
theorem iso3_40 : IsolatedDead 3 87 15 [] 0 :=
  (fitS setting half 3 18 87).cut iso3_40_1 <|
  (fitS setting half 3 18 87).stop iso3_40_2
theorem iso3_41 : IsolatedDead 3 18 15 [] 0 :=
  (fitS setting half 3 18 18).cut iso3_41_1 <|
  (fitS setting half 3 18 18).stop iso3_41_2
theorem iso3_42 : IsolatedDead 3 2 15 [] 0 :=
  (fitS setting half 3 18 2).cut iso3_42_1 <|
  (fitS setting half 3 18 2).stop iso3_42_2
theorem iso3_43 : IsolatedDead 3 171 15 [] 0 :=
  (fitS setting half 3 18 171).cut iso3_43_1 <|
  (fitS setting half 3 18 171).stop iso3_43_2
theorem iso3_44 : IsolatedDead 3 34 15 [] 0 :=
  (fitS setting half 3 18 34).cut iso3_44_1 <|
  (fitS setting half 3 18 34).stop iso3_44_2
theorem iso3_45 : IsolatedDead 3 185 15 [] 0 :=
  (fitS setting half 3 18 185).cut iso3_45_1 <|
  (fitS setting half 3 18 185).stop iso3_45_2
theorem iso3_46 : IsolatedDead 3 193 15 [] 0 :=
  (fitS setting half 3 18 193).cut iso3_46_1 <|
  (fitS setting half 3 18 193).stop iso3_46_2
theorem iso3_47 : IsolatedDead 3 92 15 [] 0 :=
  (fitS setting half 3 18 92).cut iso3_47_1 <|
  (fitS setting half 3 18 92).stop iso3_47_2
theorem iso3_48 : IsolatedDead 3 146 15 [] 0 :=
  (fitS setting half 3 18 146).cut iso3_48_1 <|
  (fitS setting half 3 18 146).stop iso3_48_2
theorem iso3_49 : IsolatedDead 3 78 15 [] 0 :=
  (fitS setting half 3 18 78).cut iso3_49_1 <|
  (fitS setting half 3 18 78).stop iso3_49_2
theorem iso3_50 : IsolatedDead 3 39 15 [] 0 :=
  (fitS setting half 3 18 39).cut iso3_50_1 <|
  (fitS setting half 3 18 39).stop iso3_50_2
theorem iso3_51 : IsolatedDead 3 136 15 [] 0 :=
  (fitS setting half 3 18 136).cut iso3_51_1 <|
  (fitS setting half 3 18 136).stop iso3_51_2
theorem iso3_52 : IsolatedDead 3 53 15 [] 0 :=
  (fitS setting half 3 18 53).cut iso3_52_1 <|
  (fitS setting half 3 18 53).stop iso3_52_2
theorem clique_at_2_dead : CliqueDead 9 [2] 0 :=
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
  (goodK setting).stop clique_12
theorem clique_at_4_dead : CliqueDead 9 [4] 0 :=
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
  (goodK setting).stop clique_29
theorem clique_at_5_dead : CliqueDead 9 [5] 0 :=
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
  (goodK setting).stop clique_43
theorem clique_at_6_dead : CliqueDead 9 [6] 0 :=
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
  (goodK setting).stop clique_56
theorem clique_at_8_dead : CliqueDead 9 [8] 0 :=
  (goodK setting).cut clique_58 <|
  (goodK setting).cut clique_59 <|
  (goodK setting).cut clique_60 <|
  (goodK setting).cut clique_61 <|
  (goodK setting).cut clique_62 <|
  (goodK setting).cut clique_63 <|
  (goodK setting).cut clique_64 <|
  (goodK setting).cut clique_65 <|
  (goodK setting).stop clique_66
theorem clique_at_9_dead : CliqueDead 9 [9] 0 :=
  (goodK setting).cut clique_67 <|
  (goodK setting).cut clique_68 <|
  (goodK setting).cut clique_69 <|
  (goodK setting).cut clique_70 <|
  (goodK setting).cut clique_71 <|
  (goodK setting).cut clique_72 <|
  (goodK setting).cut clique_73 <|
  (goodK setting).cut clique_74 <|
  (goodK setting).cut clique_75 <|
  (goodK setting).cut clique_76 <|
  (goodK setting).cut clique_77 <|
  (goodK setting).cut clique_78 <|
  (goodK setting).cut clique_79 <|
  (goodK setting).cut clique_80 <|
  (goodK setting).stop clique_81
theorem clique_at_11_dead : CliqueDead 9 [11] 0 :=
  (goodK setting).cut clique_83 <|
  (goodK setting).cut clique_84 <|
  (goodK setting).cut clique_85 <|
  (goodK setting).cut clique_86 <|
  (goodK setting).cut clique_87 <|
  (goodK setting).cut clique_88 <|
  (goodK setting).cut clique_89 <|
  (goodK setting).cut clique_90 <|
  (goodK setting).cut clique_91 <|
  (goodK setting).cut clique_92 <|
  (goodK setting).cut clique_93 <|
  (goodK setting).stop clique_94
theorem clique_at_12_dead : CliqueDead 9 [12] 0 :=
  (goodK setting).cut clique_95 <|
  (goodK setting).cut clique_96 <|
  (goodK setting).cut clique_97 <|
  (goodK setting).cut clique_98 <|
  (goodK setting).cut clique_99 <|
  (goodK setting).cut clique_100 <|
  (goodK setting).cut clique_101 <|
  (goodK setting).cut clique_102 <|
  (goodK setting).cut clique_103 <|
  (goodK setting).cut clique_104 <|
  (goodK setting).cut clique_105 <|
  (goodK setting).stop clique_106
theorem clique_at_15_dead : CliqueDead 9 [15] 0 :=
  (goodK setting).cut clique_108 <|
  (goodK setting).cut clique_109 <|
  (goodK setting).cut clique_110 <|
  (goodK setting).cut clique_111 <|
  (goodK setting).cut clique_112 <|
  (goodK setting).cut clique_113 <|
  (goodK setting).cut clique_114 <|
  (goodK setting).cut clique_115 <|
  (goodK setting).cut clique_116 <|
  (goodK setting).cut clique_117 <|
  (goodK setting).cut clique_118 <|
  (goodK setting).cut clique_119 <|
  (goodK setting).cut clique_120 <|
  (goodK setting).stop clique_121
theorem clique_at_17_dead : CliqueDead 9 [17] 0 :=
  (goodK setting).cut clique_123 <|
  (goodK setting).cut clique_124 <|
  (goodK setting).cut clique_125 <|
  (goodK setting).cut clique_126 <|
  (goodK setting).cut clique_127 <|
  (goodK setting).cut clique_128 <|
  (goodK setting).cut clique_129 <|
  (goodK setting).stop clique_130
theorem clique_at_18_dead : CliqueDead 9 [18] 0 :=
  (goodK setting).cut clique_131 <|
  (goodK setting).cut clique_132 <|
  (goodK setting).cut clique_133 <|
  (goodK setting).cut clique_134 <|
  (goodK setting).cut clique_135 <|
  (goodK setting).cut clique_136 <|
  (goodK setting).cut clique_137 <|
  (goodK setting).cut clique_138 <|
  (goodK setting).cut clique_139 <|
  (goodK setting).stop clique_140
theorem clique_at_19_dead : CliqueDead 9 [19] 0 :=
  (goodK setting).cut clique_141 <|
  (goodK setting).cut clique_142 <|
  (goodK setting).cut clique_143 <|
  (goodK setting).cut clique_144 <|
  (goodK setting).cut clique_145 <|
  (goodK setting).cut clique_146 <|
  (goodK setting).cut clique_147 <|
  (goodK setting).cut clique_148 <|
  (goodK setting).cut clique_149 <|
  (goodK setting).stop clique_150
theorem clique_at_21_dead : CliqueDead 9 [21] 0 :=
  (goodK setting).cut clique_152 <|
  (goodK setting).cut clique_153 <|
  (goodK setting).cut clique_154 <|
  (goodK setting).cut clique_155 <|
  (goodK setting).cut clique_156 <|
  (goodK setting).cut clique_157 <|
  (goodK setting).cut clique_158 <|
  (goodK setting).stop clique_159
theorem clique_at_22_dead : CliqueDead 9 [22] 0 :=
  (goodK setting).cut clique_160 <|
  (goodK setting).cut clique_161 <|
  (goodK setting).cut clique_162 <|
  (goodK setting).cut clique_163 <|
  (goodK setting).cut clique_164 <|
  (goodK setting).cut clique_165 <|
  (goodK setting).cut clique_166 <|
  (goodK setting).stop clique_167
theorem clique_at_23_dead : CliqueDead 9 [23] 0 :=
  (goodK setting).cut clique_168 <|
  (goodK setting).cut clique_169 <|
  (goodK setting).cut clique_170 <|
  (goodK setting).cut clique_171 <|
  (goodK setting).cut clique_172 <|
  (goodK setting).cut clique_173 <|
  (goodK setting).cut clique_174 <|
  (goodK setting).stop clique_175
theorem clique_at_24_dead : CliqueDead 9 [24] 0 :=
  (goodK setting).cut clique_176 <|
  (goodK setting).cut clique_177 <|
  (goodK setting).cut clique_178 <|
  (goodK setting).cut clique_179 <|
  (goodK setting).cut clique_180 <|
  (goodK setting).cut clique_181 <|
  (goodK setting).cut clique_182 <|
  (goodK setting).stop clique_183
theorem clique_at_25_dead : CliqueDead 9 [25] 0 :=
  (goodK setting).cut clique_184 <|
  (goodK setting).cut clique_185 <|
  (goodK setting).cut clique_186 <|
  (goodK setting).cut clique_187 <|
  (goodK setting).cut clique_188 <|
  (goodK setting).cut clique_189 <|
  (goodK setting).cut clique_190 <|
  (goodK setting).cut clique_191 <|
  (goodK setting).stop clique_192
theorem clique_at_26_dead : CliqueDead 9 [26] 0 :=
  (goodK setting).cut clique_193 <|
  (goodK setting).cut clique_194 <|
  (goodK setting).cut clique_195 <|
  (goodK setting).cut clique_196 <|
  (goodK setting).cut clique_197 <|
  (goodK setting).cut clique_198 <|
  (goodK setting).cut clique_199 <|
  (goodK setting).stop clique_200
theorem clique_at_27_dead : CliqueDead 9 [27] 0 :=
  (goodK setting).cut clique_201 <|
  (goodK setting).cut clique_202 <|
  (goodK setting).cut clique_203 <|
  (goodK setting).cut clique_204 <|
  (goodK setting).cut clique_205 <|
  (goodK setting).cut clique_206 <|
  (goodK setting).stop clique_207
theorem clique_at_32_dead : CliqueDead 9 [32] 0 :=
  (goodK setting).cut clique_209 <|
  (goodK setting).cut clique_210 <|
  (goodK setting).cut clique_211 <|
  (goodK setting).cut clique_212 <|
  (goodK setting).cut clique_213 <|
  (goodK setting).cut clique_214 <|
  (goodK setting).stop clique_215
theorem clique_at_33_dead : CliqueDead 9 [33] 0 :=
  (goodK setting).cut clique_216 <|
  (goodK setting).cut clique_217 <|
  (goodK setting).cut clique_218 <|
  (goodK setting).cut clique_219 <|
  (goodK setting).cut clique_220 <|
  (goodK setting).cut clique_221 <|
  (goodK setting).cut clique_222 <|
  (goodK setting).stop clique_223
theorem clique_at_34_dead : CliqueDead 9 [34] 0 :=
  (goodK setting).cut clique_224 <|
  (goodK setting).cut clique_225 <|
  (goodK setting).cut clique_226 <|
  (goodK setting).cut clique_227 <|
  (goodK setting).cut clique_228 <|
  (goodK setting).cut clique_229 <|
  (goodK setting).stop clique_230
theorem clique_at_35_dead : CliqueDead 9 [35] 0 :=
  (goodK setting).cut clique_231 <|
  (goodK setting).cut clique_232 <|
  (goodK setting).cut clique_233 <|
  (goodK setting).cut clique_234 <|
  (goodK setting).cut clique_235 <|
  (goodK setting).cut clique_236 <|
  (goodK setting).cut clique_237 <|
  (goodK setting).stop clique_238
theorem clique_at_37_dead : CliqueDead 9 [37] 0 :=
  (goodK setting).cut clique_240 <|
  (goodK setting).cut clique_241 <|
  (goodK setting).cut clique_242 <|
  (goodK setting).cut clique_243 <|
  (goodK setting).cut clique_244 <|
  (goodK setting).cut clique_245 <|
  (goodK setting).cut clique_246 <|
  (goodK setting).stop clique_247
theorem clique_at_38_dead : CliqueDead 9 [38] 0 :=
  (goodK setting).cut clique_248 <|
  (goodK setting).cut clique_249 <|
  (goodK setting).cut clique_250 <|
  (goodK setting).cut clique_251 <|
  (goodK setting).cut clique_252 <|
  (goodK setting).cut clique_253 <|
  (goodK setting).cut clique_254 <|
  (goodK setting).stop clique_255
theorem clique_at_39_dead : CliqueDead 9 [39] 0 :=
  (goodK setting).cut clique_256 <|
  (goodK setting).cut clique_257 <|
  (goodK setting).cut clique_258 <|
  (goodK setting).cut clique_259 <|
  (goodK setting).cut clique_260 <|
  (goodK setting).stop clique_261
theorem clique_at_40_dead : CliqueDead 9 [40] 0 :=
  (goodK setting).cut clique_262 <|
  (goodK setting).cut clique_263 <|
  (goodK setting).cut clique_264 <|
  (goodK setting).cut clique_265 <|
  (goodK setting).cut clique_266 <|
  (goodK setting).cut clique_267 <|
  (goodK setting).cut clique_268 <|
  (goodK setting).stop clique_269
theorem clique_at_41_dead : CliqueDead 9 [41] 0 :=
  (goodK setting).cut clique_270 <|
  (goodK setting).cut clique_271 <|
  (goodK setting).cut clique_272 <|
  (goodK setting).cut clique_273 <|
  (goodK setting).cut clique_274 <|
  (goodK setting).cut clique_275 <|
  (goodK setting).stop clique_276
theorem clique_at_44_dead : CliqueDead 9 [44] 0 :=
  (goodK setting).cut clique_278 <|
  (goodK setting).cut clique_279 <|
  (goodK setting).cut clique_280 <|
  (goodK setting).cut clique_281 <|
  (goodK setting).cut clique_282 <|
  (goodK setting).stop clique_283
theorem clique_at_48_dead : CliqueDead 9 [48] 0 :=
  (goodK setting).cut clique_285 <|
  (goodK setting).cut clique_286 <|
  (goodK setting).cut clique_287 <|
  (goodK setting).cut clique_288 <|
  (goodK setting).cut clique_289 <|
  (goodK setting).cut clique_290 <|
  (goodK setting).stop clique_291
theorem clique_at_49_dead : CliqueDead 9 [49] 0 :=
  (goodK setting).cut clique_292 <|
  (goodK setting).cut clique_293 <|
  (goodK setting).cut clique_294 <|
  (goodK setting).cut clique_295 <|
  (goodK setting).cut clique_296 <|
  (goodK setting).stop clique_297
theorem clique_at_52_dead : CliqueDead 9 [52] 0 :=
  (goodK setting).cut clique_299 <|
  (goodK setting).cut clique_300 <|
  (goodK setting).cut clique_301 <|
  (goodK setting).cut clique_302 <|
  (goodK setting).cut clique_303 <|
  (goodK setting).cut clique_304 <|
  (goodK setting).cut clique_305 <|
  (goodK setting).stop clique_306
theorem clique_at_53_dead : CliqueDead 9 [53] 0 :=
  (goodK setting).cut clique_307 <|
  (goodK setting).cut clique_308 <|
  (goodK setting).cut clique_309 <|
  (goodK setting).cut clique_310 <|
  (goodK setting).stop clique_311
theorem clique_at_54_dead : CliqueDead 9 [54] 0 :=
  (goodK setting).cut clique_312 <|
  (goodK setting).cut clique_313 <|
  (goodK setting).cut clique_314 <|
  (goodK setting).cut clique_315 <|
  (goodK setting).cut clique_316 <|
  (goodK setting).cut clique_317 <|
  (goodK setting).stop clique_318
theorem clique_at_59_dead : CliqueDead 9 [59] 0 :=
  (goodK setting).cut clique_320 <|
  (goodK setting).cut clique_321 <|
  (goodK setting).cut clique_322 <|
  (goodK setting).cut clique_323 <|
  (goodK setting).stop clique_324
theorem clique_at_63_dead : CliqueDead 9 [63] 0 :=
  (goodK setting).cut clique_326 <|
  (goodK setting).cut clique_327 <|
  (goodK setting).cut clique_328 <|
  (goodK setting).cut clique_329 <|
  (goodK setting).cut clique_330 <|
  (goodK setting).stop clique_331
theorem clique_at_67_dead : CliqueDead 9 [67] 0 :=
  (goodK setting).cut clique_333 <|
  (goodK setting).cut clique_334 <|
  (goodK setting).cut clique_335 <|
  (goodK setting).cut clique_336 <|
  (goodK setting).stop clique_337
theorem clique_at_70_dead : CliqueDead 9 [70] 0 :=
  (goodK setting).cut clique_339 <|
  (goodK setting).cut clique_340 <|
  (goodK setting).cut clique_341 <|
  (goodK setting).cut clique_342 <|
  (goodK setting).cut clique_343 <|
  (goodK setting).cut clique_344 <|
  (goodK setting).stop clique_345
theorem clique_at_73_dead : CliqueDead 9 [73] 0 :=
  (goodK setting).cut clique_347 <|
  (goodK setting).cut clique_348 <|
  (goodK setting).cut clique_349 <|
  (goodK setting).cut clique_350 <|
  (goodK setting).cut clique_351 <|
  (goodK setting).cut clique_352 <|
  (goodK setting).stop clique_353
theorem clique_at_77_dead : CliqueDead 9 [77] 0 :=
  (goodK setting).cut clique_355 <|
  (goodK setting).cut clique_356 <|
  (goodK setting).cut clique_357 <|
  (goodK setting).cut clique_358 <|
  (goodK setting).cut clique_359 <|
  (goodK setting).cut clique_360 <|
  (goodK setting).stop clique_361
theorem clique_at_78_dead : CliqueDead 9 [78] 0 :=
  (goodK setting).cut clique_362 <|
  (goodK setting).cut clique_363 <|
  (goodK setting).cut clique_364 <|
  (goodK setting).cut clique_365 <|
  (goodK setting).cut clique_366 <|
  (goodK setting).stop clique_367
theorem clique_at_79_dead : CliqueDead 9 [79] 0 :=
  (goodK setting).cut clique_368 <|
  (goodK setting).cut clique_369 <|
  (goodK setting).cut clique_370 <|
  (goodK setting).cut clique_371 <|
  (goodK setting).cut clique_372 <|
  (goodK setting).cut clique_373 <|
  (goodK setting).stop clique_374
theorem clique_at_81_dead : CliqueDead 9 [81] 0 :=
  (goodK setting).cut clique_376 <|
  (goodK setting).cut clique_377 <|
  (goodK setting).cut clique_378 <|
  (goodK setting).cut clique_379 <|
  (goodK setting).cut clique_380 <|
  (goodK setting).cut clique_381 <|
  (goodK setting).stop clique_382
theorem clique_at_82_dead : CliqueDead 9 [82] 0 :=
  (goodK setting).cut clique_383 <|
  (goodK setting).cut clique_384 <|
  (goodK setting).cut clique_385 <|
  (goodK setting).cut clique_386 <|
  (goodK setting).cut clique_387 <|
  (goodK setting).cut clique_388 <|
  (goodK setting).stop clique_389
theorem clique_at_86_dead : CliqueDead 9 [86] 0 :=
  (goodK setting).cut clique_391 <|
  (goodK setting).cut clique_392 <|
  (goodK setting).cut clique_393 <|
  (goodK setting).stop clique_394
theorem clique_at_87_dead : CliqueDead 9 [87] 0 :=
  (goodK setting).cut clique_395 <|
  (goodK setting).cut clique_396 <|
  (goodK setting).cut clique_397 <|
  (goodK setting).cut clique_398 <|
  (goodK setting).cut clique_399 <|
  (goodK setting).stop clique_400
theorem clique_at_88_dead : CliqueDead 9 [88] 0 :=
  (goodK setting).cut clique_401 <|
  (goodK setting).cut clique_402 <|
  (goodK setting).cut clique_403 <|
  (goodK setting).cut clique_404 <|
  (goodK setting).stop clique_405
theorem clique_at_90_dead : CliqueDead 9 [90] 0 :=
  (goodK setting).cut clique_407 <|
  (goodK setting).cut clique_408 <|
  (goodK setting).cut clique_409 <|
  (goodK setting).cut clique_410 <|
  (goodK setting).cut clique_411 <|
  (goodK setting).cut clique_412 <|
  (goodK setting).stop clique_413
theorem clique_at_92_dead : CliqueDead 9 [92] 0 :=
  (goodK setting).cut clique_415 <|
  (goodK setting).cut clique_416 <|
  (goodK setting).cut clique_417 <|
  (goodK setting).stop clique_418
theorem clique_at_93_dead : CliqueDead 9 [93] 0 :=
  (goodK setting).cut clique_419 <|
  (goodK setting).cut clique_420 <|
  (goodK setting).cut clique_421 <|
  (goodK setting).cut clique_422 <|
  (goodK setting).cut clique_423 <|
  (goodK setting).stop clique_424
theorem clique_at_94_dead : CliqueDead 9 [94] 0 :=
  (goodK setting).cut clique_425 <|
  (goodK setting).cut clique_426 <|
  (goodK setting).cut clique_427 <|
  (goodK setting).stop clique_428
theorem clique_at_95_dead : CliqueDead 9 [95] 0 :=
  (goodK setting).cut clique_429 <|
  (goodK setting).cut clique_430 <|
  (goodK setting).cut clique_431 <|
  (goodK setting).cut clique_432 <|
  (goodK setting).cut clique_433 <|
  (goodK setting).cut clique_434 <|
  (goodK setting).stop clique_435
theorem clique_at_96_dead : CliqueDead 9 [96] 0 :=
  (goodK setting).cut clique_436 <|
  (goodK setting).cut clique_437 <|
  (goodK setting).cut clique_438 <|
  (goodK setting).stop clique_439
theorem clique_at_99_dead : CliqueDead 9 [99] 0 :=
  (goodK setting).cut clique_441 <|
  (goodK setting).cut clique_442 <|
  (goodK setting).cut clique_443 <|
  (goodK setting).cut clique_444 <|
  (goodK setting).cut clique_445 <|
  (goodK setting).stop clique_446
theorem clique_at_100_dead : CliqueDead 9 [100] 0 :=
  (goodK setting).cut clique_447 <|
  (goodK setting).cut clique_448 <|
  (goodK setting).cut clique_449 <|
  (goodK setting).stop clique_450
theorem clique_at_101_dead : CliqueDead 9 [101] 0 :=
  (goodK setting).cut clique_451 <|
  (goodK setting).cut clique_452 <|
  (goodK setting).cut clique_453 <|
  (goodK setting).stop clique_454
theorem clique_at_104_dead : CliqueDead 9 [104] 0 :=
  (goodK setting).cut clique_456 <|
  (goodK setting).cut clique_457 <|
  (goodK setting).cut clique_458 <|
  (goodK setting).cut clique_459 <|
  (goodK setting).stop clique_460
theorem clique_at_105_dead : CliqueDead 9 [105] 0 :=
  (goodK setting).cut clique_461 <|
  (goodK setting).cut clique_462 <|
  (goodK setting).cut clique_463 <|
  (goodK setting).stop clique_464
theorem clique_at_106_dead : CliqueDead 9 [106] 0 :=
  (goodK setting).cut clique_465 <|
  (goodK setting).cut clique_466 <|
  (goodK setting).cut clique_467 <|
  (goodK setting).cut clique_468 <|
  (goodK setting).stop clique_469
theorem clique_at_108_dead : CliqueDead 9 [108] 0 :=
  (goodK setting).cut clique_471 <|
  (goodK setting).cut clique_472 <|
  (goodK setting).cut clique_473 <|
  (goodK setting).stop clique_474
theorem clique_at_110_dead : CliqueDead 9 [110] 0 :=
  (goodK setting).cut clique_476 <|
  (goodK setting).cut clique_477 <|
  (goodK setting).cut clique_478 <|
  (goodK setting).stop clique_479
theorem clique_at_111_dead : CliqueDead 9 [111] 0 :=
  (goodK setting).cut clique_480 <|
  (goodK setting).cut clique_481 <|
  (goodK setting).cut clique_482 <|
  (goodK setting).stop clique_483
theorem clique_at_114_dead : CliqueDead 9 [114] 0 :=
  (goodK setting).cut clique_485 <|
  (goodK setting).cut clique_486 <|
  (goodK setting).cut clique_487 <|
  (goodK setting).stop clique_488
theorem clique_at_116_dead : CliqueDead 9 [116] 0 :=
  (goodK setting).cut clique_490 <|
  (goodK setting).cut clique_491 <|
  (goodK setting).cut clique_492 <|
  (goodK setting).stop clique_493
theorem clique_at_117_dead : CliqueDead 9 [117] 0 :=
  (goodK setting).cut clique_494 <|
  (goodK setting).cut clique_495 <|
  (goodK setting).cut clique_496 <|
  (goodK setting).stop clique_497
theorem clique_at_122_dead : CliqueDead 9 [122] 0 :=
  (goodK setting).cut clique_499 <|
  (goodK setting).cut clique_500 <|
  (goodK setting).cut clique_501 <|
  (goodK setting).stop clique_502
theorem clique_at_127_dead : CliqueDead 9 [127] 0 :=
  (goodK setting).cut clique_504 <|
  (goodK setting).cut clique_505 <|
  (goodK setting).stop clique_506
theorem clique_at_128_dead : CliqueDead 9 [128] 0 :=
  (goodK setting).cut clique_507 <|
  (goodK setting).cut clique_508 <|
  (goodK setting).cut clique_509 <|
  (goodK setting).cut clique_510 <|
  (goodK setting).stop clique_511
theorem clique_at_129_dead : CliqueDead 9 [129] 0 :=
  (goodK setting).cut clique_512 <|
  (goodK setting).cut clique_513 <|
  (goodK setting).cut clique_514 <|
  (goodK setting).stop clique_515
theorem clique_at_130_dead : CliqueDead 9 [130] 0 :=
  (goodK setting).cut clique_516 <|
  (goodK setting).cut clique_517 <|
  (goodK setting).cut clique_518 <|
  (goodK setting).cut clique_519 <|
  (goodK setting).stop clique_520
theorem clique_at_131_dead : CliqueDead 9 [131] 0 :=
  (goodK setting).cut clique_521 <|
  (goodK setting).cut clique_522 <|
  (goodK setting).stop clique_523
theorem clique_at_132_dead : CliqueDead 9 [132] 0 :=
  (goodK setting).cut clique_524 <|
  (goodK setting).cut clique_525 <|
  (goodK setting).cut clique_526 <|
  (goodK setting).stop clique_527
theorem clique_at_133_dead : CliqueDead 9 [133] 0 :=
  (goodK setting).cut clique_528 <|
  (goodK setting).cut clique_529 <|
  (goodK setting).stop clique_530
theorem clique_at_134_dead : CliqueDead 9 [134] 0 :=
  (goodK setting).cut clique_531 <|
  (goodK setting).cut clique_532 <|
  (goodK setting).stop clique_533
theorem clique_at_135_dead : CliqueDead 9 [135] 0 :=
  (goodK setting).cut clique_534 <|
  (goodK setting).cut clique_535 <|
  (goodK setting).cut clique_536 <|
  (goodK setting).stop clique_537
theorem clique_at_139_dead : CliqueDead 9 [139] 0 :=
  (goodK setting).cut clique_540 <|
  (goodK setting).cut clique_541 <|
  (goodK setting).cut clique_542 <|
  (goodK setting).stop clique_543
theorem clique_at_141_dead : CliqueDead 9 [141] 0 :=
  (goodK setting).cut clique_545 <|
  (goodK setting).cut clique_546 <|
  (goodK setting).stop clique_547
theorem clique_at_142_dead : CliqueDead 9 [142] 0 :=
  (goodK setting).cut clique_548 <|
  (goodK setting).cut clique_549 <|
  (goodK setting).stop clique_550
theorem clique_at_150_dead : CliqueDead 9 [150] 0 :=
  (goodK setting).cut clique_554 <|
  (goodK setting).cut clique_555 <|
  (goodK setting).stop clique_556
theorem clique_at_162_dead : CliqueDead 9 [162] 0 :=
  (goodK setting).cut clique_559 <|
  (goodK setting).cut clique_560 <|
  (goodK setting).cut clique_561 <|
  (goodK setting).stop clique_562
theorem clique_at_167_dead : CliqueDead 9 [167] 0 :=
  (goodK setting).cut clique_564 <|
  (goodK setting).cut clique_565 <|
  (goodK setting).stop clique_566
theorem clique_at_177_dead : CliqueDead 9 [177] 0 :=
  (goodK setting).cut clique_571 <|
  (goodK setting).cut clique_572 <|
  (goodK setting).stop clique_573
theorem clique_at_186_dead : CliqueDead 9 [186] 0 :=
  (goodK setting).cut clique_577 <|
  (goodK setting).cut clique_578 <|
  (goodK setting).stop clique_579
theorem clique_at_198_dead : CliqueDead 9 [198] 0 :=
  (goodK setting).cut clique_584 <|
  (goodK setting).cut clique_585 <|
  (goodK setting).stop clique_586
theorem clique_at_211_dead : CliqueDead 9 [211] 0 :=
  (goodK setting).cut clique_591 <|
  (goodK setting).cut clique_592 <|
  (goodK setting).stop clique_593
theorem clique_dead : CliqueDead 10 [] 0 :=
  (goodK setting).cut clique_1 <|
  (goodK setting).point (path := []) clique_at_2_dead <|
  (goodK setting).cut clique_13 <|
  (goodK setting).point (path := []) clique_at_4_dead <|
  (goodK setting).point (path := []) clique_at_5_dead <|
  (goodK setting).point (path := []) clique_at_6_dead <|
  (goodK setting).cut clique_57 <|
  (goodK setting).point (path := []) clique_at_8_dead <|
  (goodK setting).point (path := []) clique_at_9_dead <|
  (goodK setting).cut clique_82 <|
  (goodK setting).point (path := []) clique_at_11_dead <|
  (goodK setting).point (path := []) clique_at_12_dead <|
  (goodK setting).cut clique_107 <|
  (goodK setting).point (path := []) clique_at_15_dead <|
  (goodK setting).cut clique_122 <|
  (goodK setting).point (path := []) clique_at_17_dead <|
  (goodK setting).point (path := []) clique_at_18_dead <|
  (goodK setting).point (path := []) clique_at_19_dead <|
  (goodK setting).cut clique_151 <|
  (goodK setting).point (path := []) clique_at_21_dead <|
  (goodK setting).point (path := []) clique_at_22_dead <|
  (goodK setting).point (path := []) clique_at_23_dead <|
  (goodK setting).point (path := []) clique_at_24_dead <|
  (goodK setting).point (path := []) clique_at_25_dead <|
  (goodK setting).point (path := []) clique_at_26_dead <|
  (goodK setting).point (path := []) clique_at_27_dead <|
  (goodK setting).cut clique_208 <|
  (goodK setting).point (path := []) clique_at_32_dead <|
  (goodK setting).point (path := []) clique_at_33_dead <|
  (goodK setting).point (path := []) clique_at_34_dead <|
  (goodK setting).point (path := []) clique_at_35_dead <|
  (goodK setting).cut clique_239 <|
  (goodK setting).point (path := []) clique_at_37_dead <|
  (goodK setting).point (path := []) clique_at_38_dead <|
  (goodK setting).point (path := []) clique_at_39_dead <|
  (goodK setting).point (path := []) clique_at_40_dead <|
  (goodK setting).point (path := []) clique_at_41_dead <|
  (goodK setting).cut clique_277 <|
  (goodK setting).point (path := []) clique_at_44_dead <|
  (goodK setting).cut clique_284 <|
  (goodK setting).point (path := []) clique_at_48_dead <|
  (goodK setting).point (path := []) clique_at_49_dead <|
  (goodK setting).cut clique_298 <|
  (goodK setting).point (path := []) clique_at_52_dead <|
  (goodK setting).point (path := []) clique_at_53_dead <|
  (goodK setting).point (path := []) clique_at_54_dead <|
  (goodK setting).cut clique_319 <|
  (goodK setting).point (path := []) clique_at_59_dead <|
  (goodK setting).cut clique_325 <|
  (goodK setting).point (path := []) clique_at_63_dead <|
  (goodK setting).cut clique_332 <|
  (goodK setting).point (path := []) clique_at_67_dead <|
  (goodK setting).cut clique_338 <|
  (goodK setting).point (path := []) clique_at_70_dead <|
  (goodK setting).cut clique_346 <|
  (goodK setting).point (path := []) clique_at_73_dead <|
  (goodK setting).cut clique_354 <|
  (goodK setting).point (path := []) clique_at_77_dead <|
  (goodK setting).point (path := []) clique_at_78_dead <|
  (goodK setting).point (path := []) clique_at_79_dead <|
  (goodK setting).cut clique_375 <|
  (goodK setting).point (path := []) clique_at_81_dead <|
  (goodK setting).point (path := []) clique_at_82_dead <|
  (goodK setting).cut clique_390 <|
  (goodK setting).point (path := []) clique_at_86_dead <|
  (goodK setting).point (path := []) clique_at_87_dead <|
  (goodK setting).point (path := []) clique_at_88_dead <|
  (goodK setting).cut clique_406 <|
  (goodK setting).point (path := []) clique_at_90_dead <|
  (goodK setting).cut clique_414 <|
  (goodK setting).point (path := []) clique_at_92_dead <|
  (goodK setting).point (path := []) clique_at_93_dead <|
  (goodK setting).point (path := []) clique_at_94_dead <|
  (goodK setting).point (path := []) clique_at_95_dead <|
  (goodK setting).point (path := []) clique_at_96_dead <|
  (goodK setting).cut clique_440 <|
  (goodK setting).point (path := []) clique_at_99_dead <|
  (goodK setting).point (path := []) clique_at_100_dead <|
  (goodK setting).point (path := []) clique_at_101_dead <|
  (goodK setting).cut clique_455 <|
  (goodK setting).point (path := []) clique_at_104_dead <|
  (goodK setting).point (path := []) clique_at_105_dead <|
  (goodK setting).point (path := []) clique_at_106_dead <|
  (goodK setting).cut clique_470 <|
  (goodK setting).point (path := []) clique_at_108_dead <|
  (goodK setting).cut clique_475 <|
  (goodK setting).point (path := []) clique_at_110_dead <|
  (goodK setting).point (path := []) clique_at_111_dead <|
  (goodK setting).cut clique_484 <|
  (goodK setting).point (path := []) clique_at_114_dead <|
  (goodK setting).cut clique_489 <|
  (goodK setting).point (path := []) clique_at_116_dead <|
  (goodK setting).point (path := []) clique_at_117_dead <|
  (goodK setting).cut clique_498 <|
  (goodK setting).point (path := []) clique_at_122_dead <|
  (goodK setting).cut clique_503 <|
  (goodK setting).point (path := []) clique_at_127_dead <|
  (goodK setting).point (path := []) clique_at_128_dead <|
  (goodK setting).point (path := []) clique_at_129_dead <|
  (goodK setting).point (path := []) clique_at_130_dead <|
  (goodK setting).point (path := []) clique_at_131_dead <|
  (goodK setting).point (path := []) clique_at_132_dead <|
  (goodK setting).point (path := []) clique_at_133_dead <|
  (goodK setting).point (path := []) clique_at_134_dead <|
  (goodK setting).point (path := []) clique_at_135_dead <|
  (goodK setting).cut clique_538 <|
  (goodK setting).cut clique_539 <|
  (goodK setting).point (path := []) clique_at_139_dead <|
  (goodK setting).cut clique_544 <|
  (goodK setting).point (path := []) clique_at_141_dead <|
  (goodK setting).point (path := []) clique_at_142_dead <|
  (goodK setting).cut clique_551 <|
  (goodK setting).cut clique_552 <|
  (goodK setting).cut clique_553 <|
  (goodK setting).point (path := []) clique_at_150_dead <|
  (goodK setting).cut clique_557 <|
  (goodK setting).cut clique_558 <|
  (goodK setting).point (path := []) clique_at_162_dead <|
  (goodK setting).cut clique_563 <|
  (goodK setting).point (path := []) clique_at_167_dead <|
  (goodK setting).cut clique_567 <|
  (goodK setting).cut clique_568 <|
  (goodK setting).cut clique_569 <|
  (goodK setting).cut clique_570 <|
  (goodK setting).point (path := []) clique_at_177_dead <|
  (goodK setting).cut clique_574 <|
  (goodK setting).cut clique_575 <|
  (goodK setting).cut clique_576 <|
  (goodK setting).point (path := []) clique_at_186_dead <|
  (goodK setting).cut clique_580 <|
  (goodK setting).cut clique_581 <|
  (goodK setting).cut clique_582 <|
  (goodK setting).cut clique_583 <|
  (goodK setting).point (path := []) clique_at_198_dead <|
  (goodK setting).cut clique_587 <|
  (goodK setting).cut clique_588 <|
  (goodK setting).cut clique_589 <|
  (goodK setting).cut clique_590 <|
  (goodK setting).point (path := []) clique_at_211_dead <|
  (goodK setting).cut clique_594 <|
  (goodK setting).cut clique_595 <|
  (goodK setting).cut clique_596 <|
  (goodK setting).cut clique_597 <|
  (goodK setting).cut clique_598 <|
  (goodK setting).cut clique_599 <|
  (goodK setting).cut clique_600 <|
  (goodK setting).cut clique_601 <|
  (goodK setting).cut clique_602 <|
  (goodK setting).cut clique_603 <|
  (goodK setting).cut clique_604 <|
  (goodK setting).cut clique_605 <|
  (goodK setting).cut clique_606 <|
  (goodK setting).cut clique_607 <|
  (goodK setting).cut clique_608 <|
  (goodK setting).cut clique_609 <|
  (goodK setting).cut clique_610 <|
  (goodK setting).cut clique_611 <|
  (goodK setting).cut clique_612 <|
  (goodK setting).cut clique_613 <|
  (goodK setting).cut clique_614 <|
  (goodK setting).cut clique_615 <|
  (goodK setting).cut clique_616 <|
  (goodK setting).cut clique_617 <|
  (goodK setting).cut clique_618 <|
  (goodK setting).cut clique_619 <|
  (goodK setting).cut clique_620 <|
  (goodK setting).cut clique_621 <|
  (goodK setting).cut clique_622 <|
  (goodK setting).cut clique_623 <|
  (goodK setting).cut clique_624 <|
  (goodK setting).cut clique_625 <|
  (goodK setting).cut clique_626 <|
  (goodK setting).cut clique_627 <|
  (goodK setting).cut clique_628 <|
  (goodK setting).cut clique_629 <|
  (goodK setting).cut clique_630 <|
  (goodK setting).cut clique_631 <|
  (goodK setting).cut clique_632 <|
  (goodK setting).cut clique_633 <|
  (goodK setting).cut clique_634 <|
  (goodK setting).cut clique_635 <|
  (goodK setting).cut clique_636 <|
  (goodK setting).cut clique_637 <|
  (goodK setting).cut clique_638 <|
  (goodK setting).cut clique_639 <|
  (goodK setting).cut clique_640 <|
  (goodK setting).cut clique_641 <|
  (goodK setting).cut clique_642 <|
  (goodK setting).cut clique_643 <|
  (goodK setting).cut clique_644 <|
  (goodK setting).cut clique_645 <|
  (goodK setting).cut clique_646 <|
  (goodK setting).cut clique_647 <|
  (goodK setting).cut clique_648 <|
  (goodK setting).cut clique_649 <|
  (goodK setting).cut clique_650 <|
  (goodK setting).cut clique_651 <|
  (goodK setting).stop clique_652
theorem pair_0 : NextPairDead 142 16 [] 0 :=
  (goodQ setting half2 142).cutY pair_0_1 <|
  (goodQ setting half2 142).cutY pair_0_2 <|
  (goodQ setting half2 142).cutY pair_0_3 <|
  (goodQ setting half2 142).cutY pair_0_4 <|
  ColdY.none
theorem pair_1 : NextPairDead 210 16 [] 0 :=
  (goodQ setting half2 210).cutY pair_1_1 <|
  (goodQ setting half2 210).cutY pair_1_2 <|
  (goodQ setting half2 210).cutY pair_1_3 <|
  (goodQ setting half2 210).cutY pair_1_4 <|
  ColdY.none
theorem pair_2 : NextPairDead 180 16 [] 0 :=
  (goodQ setting half2 180).cutY pair_2_1 <|
  (goodQ setting half2 180).cutY pair_2_2 <|
  (goodQ setting half2 180).cutY pair_2_3 <|
  (goodQ setting half2 180).cutY pair_2_4 <|
  ColdY.none
theorem pair_3 : NextPairDead 295 16 [] 0 :=
  (goodQ setting half2 295).cutY pair_3_1 <|
  (goodQ setting half2 295).cutY pair_3_2 <|
  (goodQ setting half2 295).cutY pair_3_3 <|
  (goodQ setting half2 295).cutY pair_3_4 <|
  ColdY.none
theorem pair_4 : NextPairDead 292 16 [] 0 :=
  (goodQ setting half2 292).cutY pair_4_1 <|
  (goodQ setting half2 292).cutY pair_4_2 <|
  (goodQ setting half2 292).cutY pair_4_3 <|
  (goodQ setting half2 292).cutY pair_4_4 <|
  ColdY.none
theorem pair_5 : NextPairDead 193 16 [] 0 :=
  (goodQ setting half2 193).cutY pair_5_1 <|
  (goodQ setting half2 193).cutY pair_5_2 <|
  (goodQ setting half2 193).cutY pair_5_3 <|
  (goodQ setting half2 193).cutY pair_5_4 <|
  (goodQ setting half2 193).cutY pair_5_5 <|
  ColdY.none
theorem pair_6 : NextPairDead 170 16 [] 0 :=
  (goodQ setting half2 170).cutY pair_6_1 <|
  (goodQ setting half2 170).cutY pair_6_2 <|
  (goodQ setting half2 170).cutY pair_6_3 <|
  (goodQ setting half2 170).cutY pair_6_4 <|
  (goodQ setting half2 170).cutY pair_6_5 <|
  ColdY.none
theorem pair_7 : NextPairDead 266 16 [] 0 :=
  (goodQ setting half2 266).cutY pair_7_1 <|
  (goodQ setting half2 266).cutY pair_7_2 <|
  (goodQ setting half2 266).cutY pair_7_3 <|
  (goodQ setting half2 266).cutY pair_7_4 <|
  ColdY.none
theorem pair_8 : NextPairDead 256 16 [] 0 :=
  (goodQ setting half2 256).cutY pair_8_1 <|
  (goodQ setting half2 256).cutY pair_8_2 <|
  (goodQ setting half2 256).cutY pair_8_3 <|
  (goodQ setting half2 256).cutY pair_8_4 <|
  ColdY.none
theorem pair_9 : NextPairDead 207 16 [] 0 :=
  (goodQ setting half2 207).cutY pair_9_1 <|
  (goodQ setting half2 207).cutY pair_9_2 <|
  (goodQ setting half2 207).cutY pair_9_3 <|
  (goodQ setting half2 207).cutY pair_9_4 <|
  (goodQ setting half2 207).cutY pair_9_5 <|
  ColdY.none
theorem pair_10 : NextPairDead 185 16 [] 0 :=
  (goodQ setting half2 185).cutY pair_10_1 <|
  (goodQ setting half2 185).cutY pair_10_2 <|
  (goodQ setting half2 185).cutY pair_10_3 <|
  (goodQ setting half2 185).cutY pair_10_4 <|
  (goodQ setting half2 185).cutY pair_10_5 <|
  ColdY.none
theorem pair_11 : NextPairDead 146 16 [] 0 :=
  (goodQ setting half2 146).cutY pair_11_1 <|
  (goodQ setting half2 146).cutY pair_11_2 <|
  (goodQ setting half2 146).cutY pair_11_3 <|
  (goodQ setting half2 146).cutY pair_11_4 <|
  (goodQ setting half2 146).cutY pair_11_5 <|
  ColdY.none
theorem pair_12 : NextPairDead 246 16 [] 0 :=
  (goodQ setting half2 246).cutY pair_12_1 <|
  (goodQ setting half2 246).cutY pair_12_2 <|
  (goodQ setting half2 246).cutY pair_12_3 <|
  (goodQ setting half2 246).cutY pair_12_4 <|
  (goodQ setting half2 246).cutY pair_12_5 <|
  ColdY.none
theorem pair_13 : NextPairDead 21 16 [] 0 :=
  (goodQ setting half2 21).cutY pair_13_1 <|
  (goodQ setting half2 21).cutY pair_13_2 <|
  (goodQ setting half2 21).cutY pair_13_3 <|
  (goodQ setting half2 21).cutY pair_13_4 <|
  (goodQ setting half2 21).cutY pair_13_5 <|
  ColdY.none
theorem pair_14 : NextPairDead 34 16 [] 0 :=
  (goodQ setting half2 34).cutY pair_14_1 <|
  (goodQ setting half2 34).cutY pair_14_2 <|
  (goodQ setting half2 34).cutY pair_14_3 <|
  (goodQ setting half2 34).cutY pair_14_4 <|
  (goodQ setting half2 34).cutY pair_14_5 <|
  ColdY.none
theorem pair_15 : NextPairDead 131 16 [] 0 :=
  (goodQ setting half2 131).cutY pair_15_1 <|
  (goodQ setting half2 131).cutY pair_15_2 <|
  (goodQ setting half2 131).cutY pair_15_3 <|
  (goodQ setting half2 131).cutY pair_15_4 <|
  (goodQ setting half2 131).cutY pair_15_5 <|
  ColdY.none
theorem pair_16 : NextPairDead 313 16 [] 0 :=
  (goodQ setting half2 313).cutY pair_16_1 <|
  (goodQ setting half2 313).cutY pair_16_2 <|
  (goodQ setting half2 313).cutY pair_16_3 <|
  (goodQ setting half2 313).cutY pair_16_4 <|
  (goodQ setting half2 313).cutY pair_16_5 <|
  ColdY.none
theorem pair_17 : NextPairDead 53 16 [] 0 :=
  (goodQ setting half2 53).cutY pair_17_1 <|
  (goodQ setting half2 53).cutY pair_17_2 <|
  (goodQ setting half2 53).cutY pair_17_3 <|
  (goodQ setting half2 53).cutY pair_17_4 <|
  (goodQ setting half2 53).cutY pair_17_5 <|
  ColdY.none
theorem pair_18 : NextPairDead 126 16 [] 0 :=
  (goodQ setting half2 126).cutY pair_18_1 <|
  (goodQ setting half2 126).cutY pair_18_2 <|
  (goodQ setting half2 126).cutY pair_18_3 <|
  (goodQ setting half2 126).cutY pair_18_4 <|
  (goodQ setting half2 126).cutY pair_18_5 <|
  ColdY.none
theorem pair_19 : NextPairDead 73 16 [] 0 :=
  (goodQ setting half2 73).cutY pair_19_1 <|
  (goodQ setting half2 73).cutY pair_19_2 <|
  (goodQ setting half2 73).cutY pair_19_3 <|
  (goodQ setting half2 73).cutY pair_19_4 <|
  (goodQ setting half2 73).cutY pair_19_5 <|
  ColdY.none
theorem pair_20 : NextPairDead 136 16 [] 0 :=
  (goodQ setting half2 136).cutY pair_20_1 <|
  (goodQ setting half2 136).cutY pair_20_2 <|
  (goodQ setting half2 136).cutY pair_20_3 <|
  (goodQ setting half2 136).cutY pair_20_4 <|
  (goodQ setting half2 136).cutY pair_20_5 <|
  ColdY.none
theorem pair_21 : NextPairDead 230 16 [] 0 :=
  (goodQ setting half2 230).cutY pair_21_1 <|
  (goodQ setting half2 230).cutY pair_21_2 <|
  (goodQ setting half2 230).cutY pair_21_3 <|
  (goodQ setting half2 230).cutY pair_21_4 <|
  (goodQ setting half2 230).cutY pair_21_5 <|
  ColdY.none
theorem pair_22 : NextPairDead 252 16 [] 0 :=
  (goodQ setting half2 252).cutY pair_22_1 <|
  (goodQ setting half2 252).cutY pair_22_2 <|
  (goodQ setting half2 252).cutY pair_22_3 <|
  (goodQ setting half2 252).cutY pair_22_4 <|
  (goodQ setting half2 252).cutY pair_22_5 <|
  ColdY.none
theorem pair_23 : NextPairDead 18 16 [] 0 :=
  (goodQ setting half2 18).cutY pair_23_1 <|
  (goodQ setting half2 18).cutY pair_23_2 <|
  (goodQ setting half2 18).cutY pair_23_3 <|
  (goodQ setting half2 18).cutY pair_23_4 <|
  (goodQ setting half2 18).cutY pair_23_5 <|
  ColdY.none
theorem pair_24 : NextPairDead 288 16 [] 0 :=
  (goodQ setting half2 288).cutY pair_24_1 <|
  (goodQ setting half2 288).cutY pair_24_2 <|
  (goodQ setting half2 288).cutY pair_24_3 <|
  (goodQ setting half2 288).cutY pair_24_4 <|
  (goodQ setting half2 288).cutY pair_24_5 <|
  ColdY.none
theorem pair_25 : NextPairDead 216 16 [] 0 :=
  (goodQ setting half2 216).cutY pair_25_1 <|
  (goodQ setting half2 216).cutY pair_25_2 <|
  (goodQ setting half2 216).cutY pair_25_3 <|
  (goodQ setting half2 216).cutY pair_25_4 <|
  (goodQ setting half2 216).cutY pair_25_5 <|
  ColdY.none
theorem pair_26 : NextPairDead 86 16 [] 0 :=
  (goodQ setting half2 86).cutY pair_26_1 <|
  (goodQ setting half2 86).cutY pair_26_2 <|
  (goodQ setting half2 86).cutY pair_26_3 <|
  (goodQ setting half2 86).cutY pair_26_4 <|
  (goodQ setting half2 86).cutY pair_26_5 <|
  ColdY.none
theorem pair_27 : NextPairDead 39 16 [] 0 :=
  (goodQ setting half2 39).cutY pair_27_1 <|
  (goodQ setting half2 39).cutY pair_27_2 <|
  (goodQ setting half2 39).cutY pair_27_3 <|
  (goodQ setting half2 39).cutY pair_27_4 <|
  (goodQ setting half2 39).cutY pair_27_5 <|
  ColdY.none
theorem pair_28 : NextPairDead 247 16 [] 0 :=
  (goodQ setting half2 247).cutY pair_28_1 <|
  (goodQ setting half2 247).cutY pair_28_2 <|
  (goodQ setting half2 247).cutY pair_28_3 <|
  (goodQ setting half2 247).cutY pair_28_4 <|
  (goodQ setting half2 247).cutY pair_28_5 <|
  ColdY.none
theorem pair_29 : NextPairDead 278 16 [] 0 :=
  (goodQ setting half2 278).cutY pair_29_1 <|
  (goodQ setting half2 278).cutY pair_29_2 <|
  (goodQ setting half2 278).cutY pair_29_3 <|
  (goodQ setting half2 278).cutY pair_29_4 <|
  (goodQ setting half2 278).cutY pair_29_5 <|
  ColdY.none
theorem pair_30 : NextPairDead 280 16 [] 0 :=
  (goodQ setting half2 280).cutY pair_30_1 <|
  (goodQ setting half2 280).cutY pair_30_2 <|
  (goodQ setting half2 280).cutY pair_30_3 <|
  (goodQ setting half2 280).cutY pair_30_4 <|
  (goodQ setting half2 280).cutY pair_30_5 <|
  ColdY.none
theorem pair_31 : NextPairDead 284 16 [] 0 :=
  (goodQ setting half2 284).cutY pair_31_1 <|
  (goodQ setting half2 284).cutY pair_31_2 <|
  (goodQ setting half2 284).cutY pair_31_3 <|
  (goodQ setting half2 284).cutY pair_31_4 <|
  (goodQ setting half2 284).cutY pair_31_5 <|
  ColdY.none
theorem pair_32 : NextPairDead 283 16 [] 0 :=
  (goodQ setting half2 283).cutY pair_32_1 <|
  (goodQ setting half2 283).cutY pair_32_2 <|
  (goodQ setting half2 283).cutY pair_32_3 <|
  (goodQ setting half2 283).cutY pair_32_4 <|
  (goodQ setting half2 283).cutY pair_32_5 <|
  ColdY.none
theorem pair_33 : NextPairDead 171 16 [] 0 :=
  (goodQ setting half2 171).cutY pair_33_1 <|
  (goodQ setting half2 171).cutY pair_33_2 <|
  (goodQ setting half2 171).cutY pair_33_3 <|
  (goodQ setting half2 171).cutY pair_33_4 <|
  (goodQ setting half2 171).cutY pair_33_5 <|
  ColdY.none
theorem pair_34 : NextPairDead 257 16 [] 0 :=
  (goodQ setting half2 257).cutY pair_34_1 <|
  (goodQ setting half2 257).cutY pair_34_2 <|
  (goodQ setting half2 257).cutY pair_34_3 <|
  (goodQ setting half2 257).cutY pair_34_4 <|
  (goodQ setting half2 257).cutY pair_34_5 <|
  ColdY.none
theorem pair_35 : NextPairDead 300 16 [] 0 :=
  (goodQ setting half2 300).cutY pair_35_1 <|
  (goodQ setting half2 300).cutY pair_35_2 <|
  (goodQ setting half2 300).cutY pair_35_3 <|
  (goodQ setting half2 300).cutY pair_35_4 <|
  (goodQ setting half2 300).cutY pair_35_5 <|
  ColdY.none
theorem pair_36 : NextPairDead 59 16 [] 0 :=
  (goodQ setting half2 59).cutY pair_36_1 <|
  (goodQ setting half2 59).cutY pair_36_2 <|
  (goodQ setting half2 59).cutY pair_36_3 <|
  (goodQ setting half2 59).cutY pair_36_4 <|
  (goodQ setting half2 59).cutY pair_36_5 <|
  ColdY.none
theorem pair_37 : NextPairDead 310 16 [] 0 :=
  (goodQ setting half2 310).cutY pair_37_1 <|
  (goodQ setting half2 310).cutY pair_37_2 <|
  (goodQ setting half2 310).cutY pair_37_3 <|
  (goodQ setting half2 310).cutY pair_37_4 <|
  (goodQ setting half2 310).cutY pair_37_5 <|
  ColdY.none
theorem pair_38 : NextPairDead 194 16 [] 0 :=
  (goodQ setting half2 194).cutY pair_38_1 <|
  (goodQ setting half2 194).cutY pair_38_2 <|
  (goodQ setting half2 194).cutY pair_38_3 <|
  (goodQ setting half2 194).cutY pair_38_4 <|
  (goodQ setting half2 194).cutY pair_38_5 <|
  ColdY.none
theorem pair_39 : NextPairDead 275 16 [] 0 :=
  (goodQ setting half2 275).cutY pair_39_1 <|
  (goodQ setting half2 275).cutY pair_39_2 <|
  (goodQ setting half2 275).cutY pair_39_3 <|
  (goodQ setting half2 275).cutY pair_39_4 <|
  (goodQ setting half2 275).cutY pair_39_5 <|
  ColdY.none
theorem pair_40 : NextPairDead 307 16 [] 0 :=
  (goodQ setting half2 307).cutY pair_40_1 <|
  (goodQ setting half2 307).cutY pair_40_2 <|
  (goodQ setting half2 307).cutY pair_40_3 <|
  (goodQ setting half2 307).cutY pair_40_4 <|
  (goodQ setting half2 307).cutY pair_40_5 <|
  ColdY.none
theorem pair_41 : NextPairDead 195 16 [] 0 :=
  (goodQ setting half2 195).cutY pair_41_1 <|
  (goodQ setting half2 195).cutY pair_41_2 <|
  (goodQ setting half2 195).cutY pair_41_3 <|
  (goodQ setting half2 195).cutY pair_41_4 <|
  (goodQ setting half2 195).cutY pair_41_5 <|
  ColdY.none
theorem pair_42 : NextPairDead 291 16 [] 0 :=
  (goodQ setting half2 291).cutY pair_42_1 <|
  (goodQ setting half2 291).cutY pair_42_2 <|
  (goodQ setting half2 291).cutY pair_42_3 <|
  (goodQ setting half2 291).cutY pair_42_4 <|
  (goodQ setting half2 291).cutY pair_42_5 <|
  ColdY.none
theorem pair_43 : NextPairDead 245 16 [] 0 :=
  (goodQ setting half2 245).cutY pair_43_1 <|
  (goodQ setting half2 245).cutY pair_43_2 <|
  (goodQ setting half2 245).cutY pair_43_3 <|
  (goodQ setting half2 245).cutY pair_43_4 <|
  (goodQ setting half2 245).cutY pair_43_5 <|
  ColdY.none
theorem pair_44 : NextPairDead 8 16 [] 0 :=
  (goodQ setting half2 8).cutY pair_44_1 <|
  (goodQ setting half2 8).cutY pair_44_2 <|
  (goodQ setting half2 8).cutY pair_44_3 <|
  (goodQ setting half2 8).cutY pair_44_4 <|
  (goodQ setting half2 8).cutY pair_44_5 <|
  ColdY.none
theorem pair_45 : NextPairDead 100 16 [] 0 :=
  (goodQ setting half2 100).cutY pair_45_1 <|
  (goodQ setting half2 100).cutY pair_45_2 <|
  (goodQ setting half2 100).cutY pair_45_3 <|
  (goodQ setting half2 100).cutY pair_45_4 <|
  (goodQ setting half2 100).cutY pair_45_5 <|
  ColdY.none
theorem pair_46 : NextPairDead 94 16 [] 0 :=
  (goodQ setting half2 94).cutY pair_46_1 <|
  (goodQ setting half2 94).cutY pair_46_2 <|
  (goodQ setting half2 94).cutY pair_46_3 <|
  (goodQ setting half2 94).cutY pair_46_4 <|
  (goodQ setting half2 94).cutY pair_46_5 <|
  ColdY.none
theorem pair_47 : NextPairDead 92 16 [] 0 :=
  (goodQ setting half2 92).cutY pair_47_1 <|
  (goodQ setting half2 92).cutY pair_47_2 <|
  (goodQ setting half2 92).cutY pair_47_3 <|
  (goodQ setting half2 92).cutY pair_47_4 <|
  (goodQ setting half2 92).cutY pair_47_5 <|
  ColdY.none
theorem pair_48 : NextPairDead 139 16 [] 0 :=
  (goodQ setting half2 139).cutY pair_48_1 <|
  (goodQ setting half2 139).cutY pair_48_2 <|
  (goodQ setting half2 139).cutY pair_48_3 <|
  (goodQ setting half2 139).cutY pair_48_4 <|
  (goodQ setting half2 139).cutY pair_48_5 <|
  ColdY.none
theorem pair_49 : NextPairDead 166 16 [] 0 :=
  (goodQ setting half2 166).cutY pair_49_1 <|
  (goodQ setting half2 166).cutY pair_49_2 <|
  (goodQ setting half2 166).cutY pair_49_3 <|
  (goodQ setting half2 166).cutY pair_49_4 <|
  (goodQ setting half2 166).cutY pair_49_5 <|
  ColdY.none
theorem pair_50 : NextPairDead 240 16 [] 0 :=
  (goodQ setting half2 240).cutY pair_50_1 <|
  (goodQ setting half2 240).cutY pair_50_2 <|
  (goodQ setting half2 240).cutY pair_50_3 <|
  (goodQ setting half2 240).cutY pair_50_4 <|
  (goodQ setting half2 240).cutY pair_50_5 <|
  ColdY.none
theorem pair_51 : NextPairDead 110 16 [] 0 :=
  (goodQ setting half2 110).cutY pair_51_1 <|
  (goodQ setting half2 110).cutY pair_51_2 <|
  (goodQ setting half2 110).cutY pair_51_3 <|
  (goodQ setting half2 110).cutY pair_51_4 <|
  (goodQ setting half2 110).cutY pair_51_5 <|
  ColdY.none
theorem pair_52 : NextPairDead 293 16 [] 0 :=
  (goodQ setting half2 293).cutY pair_52_1 <|
  (goodQ setting half2 293).cutY pair_52_2 <|
  (goodQ setting half2 293).cutY pair_52_3 <|
  (goodQ setting half2 293).cutY pair_52_4 <|
  (goodQ setting half2 293).cutY pair_52_5 <|
  ColdY.none
theorem pair_53 : NextPairDead 22 16 [] 0 :=
  (goodQ setting half2 22).cutY pair_53_1 <|
  (goodQ setting half2 22).cutY pair_53_2 <|
  (goodQ setting half2 22).cutY pair_53_3 <|
  (goodQ setting half2 22).cutY pair_53_4 <|
  (goodQ setting half2 22).cutY pair_53_5 <|
  ColdY.none
theorem pair_54 : NextPairDead 127 16 [] 0 :=
  (goodQ setting half2 127).cutY pair_54_1 <|
  (goodQ setting half2 127).cutY pair_54_2 <|
  (goodQ setting half2 127).cutY pair_54_3 <|
  (goodQ setting half2 127).cutY pair_54_4 <|
  (goodQ setting half2 127).cutY pair_54_5 <|
  ColdY.none
theorem pair_55 : NextPairDead 87 16 [] 0 :=
  (goodQ setting half2 87).cutY pair_55_1 <|
  (goodQ setting half2 87).cutY pair_55_2 <|
  (goodQ setting half2 87).cutY pair_55_3 <|
  (goodQ setting half2 87).cutY pair_55_4 <|
  (goodQ setting half2 87).cutY pair_55_5 <|
  ColdY.none
theorem pair_56 : NextPairDead 150 16 [] 0 :=
  (goodQ setting half2 150).cutY pair_56_1 <|
  (goodQ setting half2 150).cutY pair_56_2 <|
  (goodQ setting half2 150).cutY pair_56_3 <|
  (goodQ setting half2 150).cutY pair_56_4 <|
  (goodQ setting half2 150).cutY pair_56_5 <|
  ColdY.none
theorem pair_57 : NextPairDead 25 16 [] 0 :=
  (goodQ setting half2 25).cutY pair_57_1 <|
  (goodQ setting half2 25).cutY pair_57_2 <|
  (goodQ setting half2 25).cutY pair_57_3 <|
  (goodQ setting half2 25).cutY pair_57_4 <|
  ColdY.none
theorem pair_58 : NextPairDead 201 16 [] 0 :=
  (goodQ setting half2 201).cutY pair_58_1 <|
  (goodQ setting half2 201).cutY pair_58_2 <|
  (goodQ setting half2 201).cutY pair_58_3 <|
  (goodQ setting half2 201).cutY pair_58_4 <|
  (goodQ setting half2 201).cutY pair_58_5 <|
  ColdY.none
theorem pair_59 : NextPairDead 160 16 [] 0 :=
  (goodQ setting half2 160).cutY pair_59_1 <|
  (goodQ setting half2 160).cutY pair_59_2 <|
  (goodQ setting half2 160).cutY pair_59_3 <|
  (goodQ setting half2 160).cutY pair_59_4 <|
  ColdY.none
theorem pair_60 : NextPairDead 173 16 [] 0 :=
  (goodQ setting half2 173).cutY pair_60_1 <|
  (goodQ setting half2 173).cutY pair_60_2 <|
  (goodQ setting half2 173).cutY pair_60_3 <|
  (goodQ setting half2 173).cutY pair_60_4 <|
  ColdY.none
theorem pair_61 : NextPairDead 297 16 [] 0 :=
  (goodQ setting half2 297).cutY pair_61_1 <|
  (goodQ setting half2 297).cutY pair_61_2 <|
  (goodQ setting half2 297).cutY pair_61_3 <|
  (goodQ setting half2 297).cutY pair_61_4 <|
  (goodQ setting half2 297).cutY pair_61_5 <|
  ColdY.none
theorem pair_62 : NextPairDead 191 16 [] 0 :=
  (goodQ setting half2 191).cutY pair_62_1 <|
  (goodQ setting half2 191).cutY pair_62_2 <|
  (goodQ setting half2 191).cutY pair_62_3 <|
  (goodQ setting half2 191).cutY pair_62_4 <|
  ColdY.none
theorem pair_63 : NextPairDead 138 16 [] 0 :=
  (goodQ setting half2 138).cutY pair_63_1 <|
  (goodQ setting half2 138).cutY pair_63_2 <|
  (goodQ setting half2 138).cutY pair_63_3 <|
  (goodQ setting half2 138).cutY pair_63_4 <|
  ColdY.none
theorem pair_64 : NextPairDead 217 16 [] 0 :=
  (goodQ setting half2 217).cutY pair_64_1 <|
  (goodQ setting half2 217).cutY pair_64_2 <|
  (goodQ setting half2 217).cutY pair_64_3 <|
  (goodQ setting half2 217).cutY pair_64_4 <|
  ColdY.none
theorem pair_65 : NextPairDead 198 16 [] 0 :=
  (goodQ setting half2 198).cutY pair_65_1 <|
  (goodQ setting half2 198).cutY pair_65_2 <|
  (goodQ setting half2 198).cutY pair_65_3 <|
  (goodQ setting half2 198).cutY pair_65_4 <|
  ColdY.none
theorem pair_66 : NextPairDead 96 16 [] 0 :=
  (goodQ setting half2 96).cutY pair_66_1 <|
  (goodQ setting half2 96).cutY pair_66_2 <|
  (goodQ setting half2 96).cutY pair_66_3 <|
  (goodQ setting half2 96).cutY pair_66_4 <|
  ColdY.none
theorem pair_67 : NextPairDead 88 16 [] 0 :=
  (goodQ setting half2 88).cutY pair_67_1 <|
  (goodQ setting half2 88).cutY pair_67_2 <|
  (goodQ setting half2 88).cutY pair_67_3 <|
  (goodQ setting half2 88).cutY pair_67_4 <|
  (goodQ setting half2 88).cutY pair_67_5 <|
  ColdY.none

end Copies.Q1277
