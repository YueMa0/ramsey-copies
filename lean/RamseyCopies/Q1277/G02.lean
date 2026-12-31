/- q = 1277: the pieces put together, part 2 of 6. -/
import RamseyCopies.Q1277.S008
import RamseyCopies.Q1277.S009
import RamseyCopies.Q1277.S010
import RamseyCopies.Q1277.S011
import RamseyCopies.Q1277.S012
import RamseyCopies.Q1277.S013
import RamseyCopies.Q1277.S014
import RamseyCopies.Q1277.S015
import RamseyCopies.Q1277.S016

namespace Copies.Q1277
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 242 steps

theorem tri_2_at_9_dead : TriangleDead 5 15 [9] 0 :=
  (fitL setting half 19 5).cut tri_2_2 <|
  (fitL setting half 19 5).cut tri_2_3 <|
  (fitL setting half 19 5).cut tri_2_4 <|
  (fitL setting half 19 5).cut tri_2_5 <|
  (fitL setting half 19 5).cut tri_2_6 <|
  (fitL setting half 19 5).cut tri_2_7 <|
  (fitL setting half 19 5).cut tri_2_8 <|
  (fitL setting half 19 5).stop tri_2_9
theorem tri_2_at_11_dead : TriangleDead 5 15 [11] 0 :=
  (fitL setting half 19 5).cut tri_2_11 <|
  (fitL setting half 19 5).cut tri_2_12 <|
  (fitL setting half 19 5).cut tri_2_13 <|
  (fitL setting half 19 5).cut tri_2_14 <|
  (fitL setting half 19 5).cut tri_2_15 <|
  (fitL setting half 19 5).cut tri_2_16 <|
  (fitL setting half 19 5).stop tri_2_17
theorem tri_2_at_17_dead : TriangleDead 5 15 [17] 0 :=
  (fitL setting half 19 5).cut tri_2_19 <|
  (fitL setting half 19 5).cut tri_2_20 <|
  (fitL setting half 19 5).cut tri_2_21 <|
  (fitL setting half 19 5).cut tri_2_22 <|
  (fitL setting half 19 5).cut tri_2_23 <|
  (fitL setting half 19 5).cut tri_2_24 <|
  (fitL setting half 19 5).stop tri_2_25
theorem tri_2_at_22_dead : TriangleDead 5 15 [22] 0 :=
  (fitL setting half 19 5).cut tri_2_27 <|
  (fitL setting half 19 5).cut tri_2_28 <|
  (fitL setting half 19 5).cut tri_2_29 <|
  (fitL setting half 19 5).cut tri_2_30 <|
  (fitL setting half 19 5).cut tri_2_31 <|
  (fitL setting half 19 5).stop tri_2_32
theorem tri_2_at_23_dead : TriangleDead 5 15 [23] 0 :=
  (fitL setting half 19 5).cut tri_2_33 <|
  (fitL setting half 19 5).cut tri_2_34 <|
  (fitL setting half 19 5).cut tri_2_35 <|
  (fitL setting half 19 5).cut tri_2_36 <|
  (fitL setting half 19 5).cut tri_2_37 <|
  (fitL setting half 19 5).cut tri_2_38 <|
  (fitL setting half 19 5).stop tri_2_39
theorem tri_2_at_24_second : SecondDead (triangleB 5 15 [24]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_47 <|
  (goodL setting half 19 15 _).cutZ tri_2_48 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_49 <|
  ColdY.none
theorem tri_2_at_24_dead : TriangleDead 5 15 [24] 0 :=
  (fitL setting half 19 5).cut tri_2_40 <|
  (fitL setting half 19 5).cut tri_2_41 <|
  (fitL setting half 19 5).cut tri_2_42 <|
  (fitL setting half 19 5).cut tri_2_43 <|
  (fitL setting half 19 5).cut tri_2_44 <|
  (fitL setting half 19 5).cut tri_2_45 <|
  (fitL setting half 19 5).cut tri_2_46 <|
  openL setting tri_2_at_24_second
theorem tri_2_at_26_dead : TriangleDead 5 15 [26] 0 :=
  (fitL setting half 19 5).cut tri_2_51 <|
  (fitL setting half 19 5).cut tri_2_52 <|
  (fitL setting half 19 5).cut tri_2_53 <|
  (fitL setting half 19 5).cut tri_2_54 <|
  (fitL setting half 19 5).stop tri_2_55
theorem tri_2_at_27_dead : TriangleDead 5 15 [27] 0 :=
  (fitL setting half 19 5).cut tri_2_56 <|
  (fitL setting half 19 5).cut tri_2_57 <|
  (fitL setting half 19 5).cut tri_2_58 <|
  (fitL setting half 19 5).cut tri_2_59 <|
  (fitL setting half 19 5).stop tri_2_60
theorem tri_2_at_32_dead : TriangleDead 5 15 [32] 0 :=
  (fitL setting half 19 5).cut tri_2_62 <|
  (fitL setting half 19 5).cut tri_2_63 <|
  (fitL setting half 19 5).cut tri_2_64 <|
  (fitL setting half 19 5).cut tri_2_65 <|
  (fitL setting half 19 5).cut tri_2_66 <|
  (fitL setting half 19 5).stop tri_2_67
theorem tri_2_at_37_dead : TriangleDead 5 15 [37] 0 :=
  (fitL setting half 19 5).cut tri_2_69 <|
  (fitL setting half 19 5).cut tri_2_70 <|
  (fitL setting half 19 5).cut tri_2_71 <|
  (fitL setting half 19 5).cut tri_2_72 <|
  (fitL setting half 19 5).cut tri_2_73 <|
  (fitL setting half 19 5).cut tri_2_74 <|
  (fitL setting half 19 5).stop tri_2_75
theorem tri_2_at_38_dead : TriangleDead 5 15 [38] 0 :=
  (fitL setting half 19 5).cut tri_2_76 <|
  (fitL setting half 19 5).cut tri_2_77 <|
  (fitL setting half 19 5).cut tri_2_78 <|
  (fitL setting half 19 5).cut tri_2_79 <|
  (fitL setting half 19 5).cut tri_2_80 <|
  (fitL setting half 19 5).stop tri_2_81
theorem tri_2_at_39_dead : TriangleDead 5 15 [39] 0 :=
  (fitL setting half 19 5).cut tri_2_82 <|
  (fitL setting half 19 5).cut tri_2_83 <|
  (fitL setting half 19 5).cut tri_2_84 <|
  (fitL setting half 19 5).cut tri_2_85 <|
  (fitL setting half 19 5).stop tri_2_86
theorem tri_2_at_40_dead : TriangleDead 5 15 [40] 0 :=
  (fitL setting half 19 5).cut tri_2_87 <|
  (fitL setting half 19 5).cut tri_2_88 <|
  (fitL setting half 19 5).cut tri_2_89 <|
  (fitL setting half 19 5).cut tri_2_90 <|
  (fitL setting half 19 5).cut tri_2_91 <|
  (fitL setting half 19 5).stop tri_2_92
theorem tri_2_at_44_dead : TriangleDead 5 15 [44] 0 :=
  (fitL setting half 19 5).cut tri_2_94 <|
  (fitL setting half 19 5).cut tri_2_95 <|
  (fitL setting half 19 5).cut tri_2_96 <|
  (fitL setting half 19 5).stop tri_2_97
theorem tri_2_at_49_dead : TriangleDead 5 15 [49] 0 :=
  (fitL setting half 19 5).cut tri_2_99 <|
  (fitL setting half 19 5).cut tri_2_100 <|
  (fitL setting half 19 5).cut tri_2_101 <|
  (fitL setting half 19 5).cut tri_2_102 <|
  (fitL setting half 19 5).cut tri_2_103 <|
  (fitL setting half 19 5).stop tri_2_104
theorem tri_2_at_54_dead : TriangleDead 5 15 [54] 0 :=
  (fitL setting half 19 5).cut tri_2_106 <|
  (fitL setting half 19 5).cut tri_2_107 <|
  (fitL setting half 19 5).cut tri_2_108 <|
  (fitL setting half 19 5).cut tri_2_109 <|
  (fitL setting half 19 5).cut tri_2_110 <|
  (fitL setting half 19 5).stop tri_2_111
theorem tri_2_at_59_dead : TriangleDead 5 15 [59] 0 :=
  (fitL setting half 19 5).cut tri_2_113 <|
  (fitL setting half 19 5).cut tri_2_114 <|
  (fitL setting half 19 5).cut tri_2_115 <|
  (fitL setting half 19 5).stop tri_2_116
theorem tri_2_at_78_dead : TriangleDead 5 15 [78] 0 :=
  (fitL setting half 19 5).cut tri_2_118 <|
  (fitL setting half 19 5).cut tri_2_119 <|
  (fitL setting half 19 5).cut tri_2_120 <|
  (fitL setting half 19 5).cut tri_2_121 <|
  (fitL setting half 19 5).stop tri_2_122
theorem tri_2_at_82_dead : TriangleDead 5 15 [82] 0 :=
  (fitL setting half 19 5).cut tri_2_124 <|
  (fitL setting half 19 5).cut tri_2_125 <|
  (fitL setting half 19 5).cut tri_2_126 <|
  (fitL setting half 19 5).cut tri_2_127 <|
  (fitL setting half 19 5).cut tri_2_128 <|
  (fitL setting half 19 5).stop tri_2_129
theorem tri_2_at_86_dead : TriangleDead 5 15 [86] 0 :=
  (fitL setting half 19 5).cut tri_2_131 <|
  (fitL setting half 19 5).cut tri_2_132 <|
  (fitL setting half 19 5).cut tri_2_133 <|
  (fitL setting half 19 5).cut tri_2_134 <|
  (fitL setting half 19 5).stop tri_2_135
theorem tri_2_at_87_dead : TriangleDead 5 15 [87] 0 :=
  (fitL setting half 19 5).cut tri_2_136 <|
  (fitL setting half 19 5).cut tri_2_137 <|
  (fitL setting half 19 5).cut tri_2_138 <|
  (fitL setting half 19 5).cut tri_2_139 <|
  (fitL setting half 19 5).cut tri_2_140 <|
  (fitL setting half 19 5).stop tri_2_141
theorem tri_2_at_92_dead : TriangleDead 5 15 [92] 0 :=
  (fitL setting half 19 5).cut tri_2_143 <|
  (fitL setting half 19 5).cut tri_2_144 <|
  (fitL setting half 19 5).cut tri_2_145 <|
  (fitL setting half 19 5).cut tri_2_146 <|
  (fitL setting half 19 5).cut tri_2_147 <|
  (fitL setting half 19 5).stop tri_2_148
theorem tri_2_at_93_dead : TriangleDead 5 15 [93] 0 :=
  (fitL setting half 19 5).cut tri_2_149 <|
  (fitL setting half 19 5).cut tri_2_150 <|
  (fitL setting half 19 5).cut tri_2_151 <|
  (fitL setting half 19 5).cut tri_2_152 <|
  (fitL setting half 19 5).stop tri_2_153
theorem tri_2_at_95_second : SecondDead (triangleB 5 15 [95]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_161 <|
  (goodL setting half 19 15 _).cutZ tri_2_162 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_163 <|
  ColdY.none
theorem tri_2_at_95_dead : TriangleDead 5 15 [95] 0 :=
  (fitL setting half 19 5).cut tri_2_155 <|
  (fitL setting half 19 5).cut tri_2_156 <|
  (fitL setting half 19 5).cut tri_2_157 <|
  (fitL setting half 19 5).cut tri_2_158 <|
  (fitL setting half 19 5).cut tri_2_159 <|
  (fitL setting half 19 5).cut tri_2_160 <|
  openL setting tri_2_at_95_second
theorem tri_2_at_99_dead : TriangleDead 5 15 [99] 0 :=
  (fitL setting half 19 5).cut tri_2_165 <|
  (fitL setting half 19 5).cut tri_2_166 <|
  (fitL setting half 19 5).cut tri_2_167 <|
  (fitL setting half 19 5).stop tri_2_168
theorem tri_2_at_100_dead : TriangleDead 5 15 [100] 0 :=
  (fitL setting half 19 5).cut tri_2_169 <|
  (fitL setting half 19 5).cut tri_2_170 <|
  (fitL setting half 19 5).cut tri_2_171 <|
  (fitL setting half 19 5).cut tri_2_172 <|
  (fitL setting half 19 5).cut tri_2_173 <|
  (fitL setting half 19 5).stop tri_2_174
theorem tri_2_at_101_dead : TriangleDead 5 15 [101] 0 :=
  (fitL setting half 19 5).cut tri_2_175 <|
  (fitL setting half 19 5).cut tri_2_176 <|
  (fitL setting half 19 5).cut tri_2_177 <|
  (fitL setting half 19 5).stop tri_2_178
theorem tri_2_at_104_dead : TriangleDead 5 15 [104] 0 :=
  (fitL setting half 19 5).cut tri_2_180 <|
  (fitL setting half 19 5).cut tri_2_181 <|
  (fitL setting half 19 5).cut tri_2_182 <|
  (fitL setting half 19 5).cut tri_2_183 <|
  (fitL setting half 19 5).cut tri_2_184 <|
  (fitL setting half 19 5).cut tri_2_185 <|
  (fitL setting half 19 5).stop tri_2_186
theorem tri_2_at_105_dead : TriangleDead 5 15 [105] 0 :=
  (fitL setting half 19 5).cut tri_2_187 <|
  (fitL setting half 19 5).cut tri_2_188 <|
  (fitL setting half 19 5).cut tri_2_189 <|
  (fitL setting half 19 5).stop tri_2_190
theorem tri_2_at_106_dead : TriangleDead 5 15 [106] 0 :=
  (fitL setting half 19 5).cut tri_2_191 <|
  (fitL setting half 19 5).cut tri_2_192 <|
  (fitL setting half 19 5).cut tri_2_193 <|
  (fitL setting half 19 5).stop tri_2_194
theorem tri_2_at_110_dead : TriangleDead 5 15 [110] 0 :=
  (fitL setting half 19 5).cut tri_2_196 <|
  (fitL setting half 19 5).cut tri_2_197 <|
  (fitL setting half 19 5).cut tri_2_198 <|
  (fitL setting half 19 5).stop tri_2_199
theorem tri_2_at_111_dead : TriangleDead 5 15 [111] 0 :=
  (fitL setting half 19 5).cut tri_2_200 <|
  (fitL setting half 19 5).cut tri_2_201 <|
  (fitL setting half 19 5).cut tri_2_202 <|
  (fitL setting half 19 5).stop tri_2_203
theorem tri_2_at_116_dead : TriangleDead 5 15 [116] 0 :=
  (fitL setting half 19 5).cut tri_2_205 <|
  (fitL setting half 19 5).cut tri_2_206 <|
  (fitL setting half 19 5).stop tri_2_207
theorem tri_2_at_122_dead : TriangleDead 5 15 [122] 0 :=
  (fitL setting half 19 5).cut tri_2_209 <|
  (fitL setting half 19 5).cut tri_2_210 <|
  (fitL setting half 19 5).cut tri_2_211 <|
  (fitL setting half 19 5).cut tri_2_212 <|
  (fitL setting half 19 5).stop tri_2_213
theorem tri_2_at_127_dead : TriangleDead 5 15 [127] 0 :=
  (fitL setting half 19 5).cut tri_2_215 <|
  (fitL setting half 19 5).cut tri_2_216 <|
  (fitL setting half 19 5).cut tri_2_217 <|
  (fitL setting half 19 5).stop tri_2_218
theorem tri_2_at_131_dead : TriangleDead 5 15 [131] 0 :=
  (fitL setting half 19 5).cut tri_2_220 <|
  (fitL setting half 19 5).cut tri_2_221 <|
  (fitL setting half 19 5).cut tri_2_222 <|
  (fitL setting half 19 5).stop tri_2_223
theorem tri_2_at_133_dead : TriangleDead 5 15 [133] 0 :=
  (fitL setting half 19 5).cut tri_2_225 <|
  (fitL setting half 19 5).cut tri_2_226 <|
  (fitL setting half 19 5).cut tri_2_227 <|
  (fitL setting half 19 5).cut tri_2_228 <|
  (fitL setting half 19 5).stop tri_2_229
theorem tri_2_at_134_dead : TriangleDead 5 15 [134] 0 :=
  (fitL setting half 19 5).cut tri_2_230 <|
  (fitL setting half 19 5).cut tri_2_231 <|
  (fitL setting half 19 5).cut tri_2_232 <|
  (fitL setting half 19 5).cut tri_2_233 <|
  (fitL setting half 19 5).stop tri_2_234
theorem tri_2_at_136_dead : TriangleDead 5 15 [136] 0 :=
  (fitL setting half 19 5).cut tri_2_236 <|
  (fitL setting half 19 5).cut tri_2_237 <|
  (fitL setting half 19 5).cut tri_2_238 <|
  (fitL setting half 19 5).stop tri_2_239
theorem tri_2_at_138_dead : TriangleDead 5 15 [138] 0 :=
  (fitL setting half 19 5).cut tri_2_241 <|
  (fitL setting half 19 5).cut tri_2_242 <|
  (fitL setting half 19 5).cut tri_2_243 <|
  (fitL setting half 19 5).stop tri_2_244
theorem tri_2_at_139_dead : TriangleDead 5 15 [139] 0 :=
  (fitL setting half 19 5).cut tri_2_245 <|
  (fitL setting half 19 5).cut tri_2_246 <|
  (fitL setting half 19 5).cut tri_2_247 <|
  (fitL setting half 19 5).stop tri_2_248
theorem tri_2_at_141_dead : TriangleDead 5 15 [141] 0 :=
  (fitL setting half 19 5).cut tri_2_250 <|
  (fitL setting half 19 5).cut tri_2_251 <|
  (fitL setting half 19 5).stop tri_2_252
theorem tri_2_at_143_dead : TriangleDead 5 15 [143] 0 :=
  (fitL setting half 19 5).cut tri_2_254 <|
  (fitL setting half 19 5).cut tri_2_255 <|
  (fitL setting half 19 5).stop tri_2_256
theorem tri_2_at_146_dead : TriangleDead 5 15 [146] 0 :=
  (fitL setting half 19 5).cut tri_2_258 <|
  (fitL setting half 19 5).cut tri_2_259 <|
  (fitL setting half 19 5).cut tri_2_260 <|
  (fitL setting half 19 5).stop tri_2_261
theorem tri_2_at_147_dead : TriangleDead 5 15 [147] 0 :=
  (fitL setting half 19 5).cut tri_2_262 <|
  (fitL setting half 19 5).cut tri_2_263 <|
  (fitL setting half 19 5).stop tri_2_264
theorem tri_2_at_167_dead : TriangleDead 5 15 [167] 0 :=
  (fitL setting half 19 5).cut tri_2_266 <|
  (fitL setting half 19 5).cut tri_2_267 <|
  (fitL setting half 19 5).cut tri_2_268 <|
  (fitL setting half 19 5).cut tri_2_269 <|
  (fitL setting half 19 5).stop tri_2_270
theorem tri_2_at_171_dead : TriangleDead 5 15 [171] 0 :=
  (fitL setting half 19 5).cut tri_2_272 <|
  (fitL setting half 19 5).cut tri_2_273 <|
  (fitL setting half 19 5).cut tri_2_274 <|
  (fitL setting half 19 5).stop tri_2_275
theorem tri_2_at_182_dead : TriangleDead 5 15 [182] 0 :=
  (fitL setting half 19 5).cut tri_2_277 <|
  (fitL setting half 19 5).cut tri_2_278 <|
  (fitL setting half 19 5).cut tri_2_279 <|
  (fitL setting half 19 5).stop tri_2_280
theorem tri_2_at_185_dead : TriangleDead 5 15 [185] 0 :=
  (fitL setting half 19 5).cut tri_2_282 <|
  (fitL setting half 19 5).cut tri_2_283 <|
  (fitL setting half 19 5).stop tri_2_284
theorem tri_2_at_191_dead : TriangleDead 5 15 [191] 0 :=
  (fitL setting half 19 5).cut tri_2_286 <|
  (fitL setting half 19 5).cut tri_2_287 <|
  (fitL setting half 19 5).cut tri_2_288 <|
  (fitL setting half 19 5).cut tri_2_289 <|
  (fitL setting half 19 5).stop tri_2_290
theorem tri_2_at_198_dead : TriangleDead 5 15 [198] 0 :=
  (fitL setting half 19 5).cut tri_2_292 <|
  (fitL setting half 19 5).cut tri_2_293 <|
  (fitL setting half 19 5).stop tri_2_294
theorem tri_2_at_214_dead : TriangleDead 5 15 [214] 0 :=
  (fitL setting half 19 5).cut tri_2_296 <|
  (fitL setting half 19 5).cut tri_2_297 <|
  (fitL setting half 19 5).cut tri_2_298 <|
  (fitL setting half 19 5).cut tri_2_299 <|
  (fitL setting half 19 5).cut tri_2_300 <|
  (fitL setting half 19 5).stop tri_2_301
theorem tri_2_at_226_second : SecondDead (triangleB 5 15 [226]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_307 <|
  (goodL setting half 19 15 _).cutZ tri_2_308 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_309 <|
  ColdY.none
theorem tri_2_at_226_dead : TriangleDead 5 15 [226] 0 :=
  (fitL setting half 19 5).cut tri_2_303 <|
  (fitL setting half 19 5).cut tri_2_304 <|
  (fitL setting half 19 5).cut tri_2_305 <|
  (fitL setting half 19 5).cut tri_2_306 <|
  openL setting tri_2_at_226_second
theorem tri_2_at_235_dead : TriangleDead 5 15 [235] 0 :=
  (fitL setting half 19 5).cut tri_2_311 <|
  (fitL setting half 19 5).cut tri_2_312 <|
  (fitL setting half 19 5).stop tri_2_313
theorem tri_2_at_240_dead : TriangleDead 5 15 [240] 0 :=
  (fitL setting half 19 5).cut tri_2_315 <|
  (fitL setting half 19 5).cut tri_2_316 <|
  (fitL setting half 19 5).cut tri_2_317 <|
  (fitL setting half 19 5).cut tri_2_318 <|
  (fitL setting half 19 5).stop tri_2_319
theorem tri_2_at_243_dead : TriangleDead 5 15 [243] 0 :=
  (fitL setting half 19 5).cut tri_2_321 <|
  (fitL setting half 19 5).cut tri_2_322 <|
  (fitL setting half 19 5).cut tri_2_323 <|
  (fitL setting half 19 5).stop tri_2_324
theorem tri_2_at_245_dead : TriangleDead 5 15 [245] 0 :=
  (fitL setting half 19 5).cut tri_2_326 <|
  (fitL setting half 19 5).cut tri_2_327 <|
  (fitL setting half 19 5).cut tri_2_328 <|
  (fitL setting half 19 5).stop tri_2_329
theorem tri_2_at_252_dead : TriangleDead 5 15 [252] 0 :=
  (fitL setting half 19 5).cut tri_2_331 <|
  (fitL setting half 19 5).cut tri_2_332 <|
  (fitL setting half 19 5).stop tri_2_333
theorem tri_2_at_257_dead : TriangleDead 5 15 [257] 0 :=
  (fitL setting half 19 5).cut tri_2_335 <|
  (fitL setting half 19 5).cut tri_2_336 <|
  (fitL setting half 19 5).stop tri_2_337
theorem tri_2_at_271_dead : TriangleDead 5 15 [271] 0 :=
  (fitL setting half 19 5).cut tri_2_339 <|
  (fitL setting half 19 5).cut tri_2_340 <|
  (fitL setting half 19 5).stop tri_2_341
theorem tri_2_at_280_dead : TriangleDead 5 15 [280] 0 :=
  (fitL setting half 19 5).cut tri_2_343 <|
  (fitL setting half 19 5).cut tri_2_344 <|
  (fitL setting half 19 5).stop tri_2_345
theorem tri_2_at_283_dead : TriangleDead 5 15 [283] 0 :=
  (fitL setting half 19 5).cut tri_2_347 <|
  (fitL setting half 19 5).cut tri_2_348 <|
  (fitL setting half 19 5).stop tri_2_349
theorem tri_2_at_288_second : SecondDead (triangleB 5 15 [288]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_354 <|
  (goodL setting half 19 15 _).cutZ tri_2_355 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_356 <|
  ColdY.none
theorem tri_2_at_288_dead : TriangleDead 5 15 [288] 0 :=
  (fitL setting half 19 5).cut tri_2_351 <|
  (fitL setting half 19 5).cut tri_2_352 <|
  (fitL setting half 19 5).cut tri_2_353 <|
  openL setting tri_2_at_288_second
theorem tri_2_at_289_dead : TriangleDead 5 15 [289] 0 :=
  (fitL setting half 19 5).cut tri_2_357 <|
  (fitL setting half 19 5).cut tri_2_358 <|
  (fitL setting half 19 5).stop tri_2_359
theorem tri_2_at_295_dead : TriangleDead 5 15 [295] 0 :=
  (fitL setting half 19 5).cut tri_2_361 <|
  (fitL setting half 19 5).cut tri_2_362 <|
  (fitL setting half 19 5).cut tri_2_363 <|
  (fitL setting half 19 5).stop tri_2_364
theorem tri_2_at_297_dead : TriangleDead 5 15 [297] 0 :=
  (fitL setting half 19 5).cut tri_2_366 <|
  (fitL setting half 19 5).cut tri_2_367 <|
  (fitL setting half 19 5).stop tri_2_368
theorem tri_2_at_300_dead : TriangleDead 5 15 [300] 0 :=
  (fitL setting half 19 5).cut tri_2_370 <|
  (fitL setting half 19 5).cut tri_2_371 <|
  (fitL setting half 19 5).stop tri_2_372
theorem tri_2_at_302_dead : TriangleDead 5 15 [302] 0 :=
  (fitL setting half 19 5).cut tri_2_374 <|
  (fitL setting half 19 5).cut tri_2_375 <|
  (fitL setting half 19 5).stop tri_2_376
theorem tri_2_at_305_dead : TriangleDead 5 15 [305] 0 :=
  (fitL setting half 19 5).cut tri_2_378 <|
  (fitL setting half 19 5).cut tri_2_379 <|
  (fitL setting half 19 5).stop tri_2_380
theorem tri_2_at_307_dead : TriangleDead 5 15 [307] 0 :=
  (fitL setting half 19 5).cut tri_2_382 <|
  (fitL setting half 19 5).cut tri_2_383 <|
  (fitL setting half 19 5).cut tri_2_384 <|
  (fitL setting half 19 5).stop tri_2_385
theorem tri_2_at_310_dead : TriangleDead 5 15 [310] 0 :=
  (fitL setting half 19 5).cut tri_2_387 <|
  (fitL setting half 19 5).cut tri_2_388 <|
  (fitL setting half 19 5).cut tri_2_389 <|
  (fitL setting half 19 5).stop tri_2_390
theorem tri_2_at_312_dead : TriangleDead 5 15 [312] 0 :=
  (fitL setting half 19 5).cut tri_2_392 <|
  (fitL setting half 19 5).cut tri_2_393 <|
  (fitL setting half 19 5).stop tri_2_394
theorem tri_2_at_313_dead : TriangleDead 5 15 [313] 0 :=
  (fitL setting half 19 5).cut tri_2_395 <|
  (fitL setting half 19 5).cut tri_2_396 <|
  (fitL setting half 19 5).stop tri_2_397
theorem tri_2_at_315_dead : TriangleDead 5 15 [315] 0 :=
  (fitL setting half 19 5).cut tri_2_399 <|
  (fitL setting half 19 5).cut tri_2_400 <|
  (fitL setting half 19 5).stop tri_2_401
theorem tri_2_at_317_dead : TriangleDead 5 15 [317] 0 :=
  (fitL setting half 19 5).cut tri_2_403 <|
  (fitL setting half 19 5).cut tri_2_404 <|
  (fitL setting half 19 5).stop tri_2_405
theorem tri_2_at_326_dead : TriangleDead 5 15 [326] 0 :=
  (fitL setting half 19 5).cut tri_2_407 <|
  (fitL setting half 19 5).cut tri_2_408 <|
  (fitL setting half 19 5).cut tri_2_409 <|
  (fitL setting half 19 5).stop tri_2_410
theorem tri_2_at_328_dead : TriangleDead 5 15 [328] 0 :=
  (fitL setting half 19 5).cut tri_2_412 <|
  (fitL setting half 19 5).cut tri_2_413 <|
  (fitL setting half 19 5).cut tri_2_414 <|
  (fitL setting half 19 5).stop tri_2_415
theorem tri_2_at_330_dead : TriangleDead 5 15 [330] 0 :=
  (fitL setting half 19 5).cut tri_2_417 <|
  (fitL setting half 19 5).cut tri_2_418 <|
  (fitL setting half 19 5).stop tri_2_419
theorem tri_2_at_331_dead : TriangleDead 5 15 [331] 0 :=
  (fitL setting half 19 5).cut tri_2_420 <|
  (fitL setting half 19 5).cut tri_2_421 <|
  (fitL setting half 19 5).stop tri_2_422
theorem tri_2_at_333_dead : TriangleDead 5 15 [333] 0 :=
  (fitL setting half 19 5).cut tri_2_424 <|
  (fitL setting half 19 5).cut tri_2_425 <|
  (fitL setting half 19 5).stop tri_2_426
theorem tri_2_at_336_dead : TriangleDead 5 15 [336] 0 :=
  (fitL setting half 19 5).cut tri_2_428 <|
  (fitL setting half 19 5).cut tri_2_429 <|
  (fitL setting half 19 5).stop tri_2_430
theorem tri_2_at_338_dead : TriangleDead 5 15 [338] 0 :=
  (fitL setting half 19 5).cut tri_2_432 <|
  (fitL setting half 19 5).cut tri_2_433 <|
  (fitL setting half 19 5).stop tri_2_434
theorem tri_2_at_341_dead : TriangleDead 5 15 [341] 0 :=
  (fitL setting half 19 5).cut tri_2_436 <|
  (fitL setting half 19 5).cut tri_2_437 <|
  (fitL setting half 19 5).stop tri_2_438
theorem tri_2_at_343_second : SecondDead (triangleB 5 15 [343]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_442 <|
  (goodL setting half 19 15 _).cutZ tri_2_443 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_444 <|
  ColdY.none
theorem tri_2_at_343_dead : TriangleDead 5 15 [343] 0 :=
  (fitL setting half 19 5).cut tri_2_440 <|
  (fitL setting half 19 5).cut tri_2_441 <|
  openL setting tri_2_at_343_second
theorem tri_2_at_346_dead : TriangleDead 5 15 [346] 0 :=
  (fitL setting half 19 5).cut tri_2_446 <|
  (fitL setting half 19 5).cut tri_2_447 <|
  (fitL setting half 19 5).stop tri_2_448
theorem tri_2_at_354_dead : TriangleDead 5 15 [354] 0 :=
  (fitL setting half 19 5).cut tri_2_450 <|
  (fitL setting half 19 5).cut tri_2_451 <|
  (fitL setting half 19 5).stop tri_2_452
theorem tri_2_at_355_dead : TriangleDead 5 15 [355] 0 :=
  (fitL setting half 19 5).cut tri_2_453 <|
  (fitL setting half 19 5).cut tri_2_454 <|
  (fitL setting half 19 5).stop tri_2_455
theorem tri_2_at_360_dead : TriangleDead 5 15 [360] 0 :=
  (fitL setting half 19 5).cut tri_2_457 <|
  (fitL setting half 19 5).stop tri_2_458
theorem tri_2_at_363_dead : TriangleDead 5 15 [363] 0 :=
  (fitL setting half 19 5).cut tri_2_460 <|
  (fitL setting half 19 5).cut tri_2_461 <|
  (fitL setting half 19 5).stop tri_2_462
theorem tri_2_at_372_second : SecondDead (triangleB 5 15 [372]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_466 <|
  (goodL setting half 19 15 _).cutZ tri_2_467 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_468 <|
  ColdY.none
theorem tri_2_at_372_dead : TriangleDead 5 15 [372] 0 :=
  (fitL setting half 19 5).cut tri_2_464 <|
  (fitL setting half 19 5).cut tri_2_465 <|
  openL setting tri_2_at_372_second
theorem tri_2_at_375_dead : TriangleDead 5 15 [375] 0 :=
  (fitL setting half 19 5).cut tri_2_470 <|
  (fitL setting half 19 5).cut tri_2_471 <|
  (fitL setting half 19 5).stop tri_2_472
theorem tri_2_at_386_dead : TriangleDead 5 15 [386] 0 :=
  (fitL setting half 19 5).cut tri_2_474 <|
  (fitL setting half 19 5).stop tri_2_475
theorem tri_2_at_391_dead : TriangleDead 5 15 [391] 0 :=
  (fitL setting half 19 5).cut tri_2_477 <|
  (fitL setting half 19 5).cut tri_2_478 <|
  (fitL setting half 19 5).stop tri_2_479
theorem tri_2_at_400_dead : TriangleDead 5 15 [400] 0 :=
  (fitL setting half 19 5).cut tri_2_481 <|
  (fitL setting half 19 5).cut tri_2_482 <|
  (fitL setting half 19 5).stop tri_2_483
theorem tri_2_at_403_dead : TriangleDead 5 15 [403] 0 :=
  (fitL setting half 19 5).cut tri_2_485 <|
  (fitL setting half 19 5).stop tri_2_486
theorem tri_2_at_408_dead : TriangleDead 5 15 [408] 0 :=
  (fitL setting half 19 5).cut tri_2_488 <|
  (fitL setting half 19 5).cut tri_2_489 <|
  (fitL setting half 19 5).stop tri_2_490
theorem tri_2_at_417_dead : TriangleDead 5 15 [417] 0 :=
  (fitL setting half 19 5).cut tri_2_492 <|
  (fitL setting half 19 5).cut tri_2_493 <|
  (fitL setting half 19 5).stop tri_2_494
theorem tri_2_at_422_second : SecondDead (triangleB 5 15 [422]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_499 <|
  (goodL setting half 19 15 _).cutZ tri_2_500 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_501 <|
  ColdY.none
theorem tri_2_at_422_dead : TriangleDead 5 15 [422] 0 :=
  (fitL setting half 19 5).cut tri_2_496 <|
  (fitL setting half 19 5).cut tri_2_497 <|
  (fitL setting half 19 5).cut tri_2_498 <|
  openL setting tri_2_at_422_second
theorem tri_2_at_429_dead : TriangleDead 5 15 [429] 0 :=
  (fitL setting half 19 5).cut tri_2_503 <|
  (fitL setting half 19 5).stop tri_2_504
theorem tri_2_at_445_dead : TriangleDead 5 15 [445] 0 :=
  (fitL setting half 19 5).cut tri_2_506 <|
  (fitL setting half 19 5).cut tri_2_507 <|
  (fitL setting half 19 5).stop tri_2_508
theorem tri_2_at_452_dead : TriangleDead 5 15 [452] 0 :=
  (fitL setting half 19 5).cut tri_2_510 <|
  (fitL setting half 19 5).cut tri_2_511 <|
  (fitL setting half 19 5).stop tri_2_512
theorem tri_2_at_458_dead : TriangleDead 5 15 [458] 0 :=
  (fitL setting half 19 5).cut tri_2_514 <|
  (fitL setting half 19 5).cut tri_2_515 <|
  (fitL setting half 19 5).stop tri_2_516
theorem tri_2_at_461_dead : TriangleDead 5 15 [461] 0 :=
  (fitL setting half 19 5).cut tri_2_518 <|
  (fitL setting half 19 5).stop tri_2_519
theorem tri_2_at_472_dead : TriangleDead 5 15 [472] 0 :=
  (fitL setting half 19 5).cut tri_2_521 <|
  (fitL setting half 19 5).cut tri_2_522 <|
  (fitL setting half 19 5).stop tri_2_523
theorem tri_2_at_476_dead : TriangleDead 5 15 [476] 0 :=
  (fitL setting half 19 5).cut tri_2_525 <|
  (fitL setting half 19 5).stop tri_2_526
theorem tri_2_at_496_second : SecondDead (triangleB 5 15 [496]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_530 <|
  (goodL setting half 19 15 _).cutZ tri_2_531 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_532 <|
  ColdY.none
theorem tri_2_at_496_dead : TriangleDead 5 15 [496] 0 :=
  (fitL setting half 19 5).cut tri_2_528 <|
  (fitL setting half 19 5).cut tri_2_529 <|
  openL setting tri_2_at_496_second
theorem tri_2_at_500_dead : TriangleDead 5 15 [500] 0 :=
  (fitL setting half 19 5).cut tri_2_534 <|
  (fitL setting half 19 5).cut tri_2_535 <|
  (fitL setting half 19 5).stop tri_2_536
theorem tri_2_at_502_dead : TriangleDead 5 15 [502] 0 :=
  (fitL setting half 19 5).cut tri_2_538 <|
  (fitL setting half 19 5).stop tri_2_539
theorem tri_2_at_505_dead : TriangleDead 5 15 [505] 0 :=
  (fitL setting half 19 5).cut tri_2_541 <|
  (fitL setting half 19 5).stop tri_2_542
theorem tri_2_at_507_dead : TriangleDead 5 15 [507] 0 :=
  (fitL setting half 19 5).cut tri_2_544 <|
  (fitL setting half 19 5).stop tri_2_545
theorem tri_2_at_509_dead : TriangleDead 5 15 [509] 0 :=
  (fitL setting half 19 5).cut tri_2_547 <|
  (fitL setting half 19 5).stop tri_2_548
theorem tri_2_at_511_dead : TriangleDead 5 15 [511] 0 :=
  (fitL setting half 19 5).cut tri_2_550 <|
  (fitL setting half 19 5).cut tri_2_551 <|
  (fitL setting half 19 5).stop tri_2_552
theorem tri_2_at_512_dead : TriangleDead 5 15 [512] 0 :=
  (fitL setting half 19 5).cut tri_2_553 <|
  (fitL setting half 19 5).stop tri_2_554
theorem tri_2_at_521_dead : TriangleDead 5 15 [521] 0 :=
  (fitL setting half 19 5).cut tri_2_556 <|
  (fitL setting half 19 5).stop tri_2_557
theorem tri_2_at_527_second : SecondDead (triangleB 5 15 [527]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_561 <|
  (goodL setting half 19 15 _).cutZ tri_2_562 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_563 <|
  ColdY.none
theorem tri_2_at_527_dead : TriangleDead 5 15 [527] 0 :=
  (fitL setting half 19 5).cut tri_2_559 <|
  (fitL setting half 19 5).cut tri_2_560 <|
  openL setting tri_2_at_527_second
theorem tri_2_at_538_dead : TriangleDead 5 15 [538] 0 :=
  (fitL setting half 19 5).cut tri_2_567 <|
  (fitL setting half 19 5).stop tri_2_568
theorem tri_2_at_539_dead : TriangleDead 5 15 [539] 0 :=
  (fitL setting half 19 5).cut tri_2_569 <|
  (fitL setting half 19 5).stop tri_2_570
theorem tri_2_at_544_second : SecondDead (triangleB 5 15 [544]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_574 <|
  (goodL setting half 19 15 _).cutZ tri_2_575 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_576 <|
  ColdY.none
theorem tri_2_at_544_dead : TriangleDead 5 15 [544] 0 :=
  (fitL setting half 19 5).cut tri_2_573 <|
  openL setting tri_2_at_544_second
theorem tri_2_at_550_second : SecondDead (triangleB 5 15 [550]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_2_579 <|
  (goodL setting half 19 15 _).cutZ tri_2_580 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_2_581 <|
  ColdY.none
theorem tri_2_at_550_dead : TriangleDead 5 15 [550] 0 :=
  (fitL setting half 19 5).cut tri_2_578 <|
  openL setting tri_2_at_550_second
theorem tri_2_second : SecondDead (triangleB 5 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_2_604 <|
  (goodL setting half 19 16 _).cutZ tri_2_605 <|
  (goodL setting half 19 16 _).cutZ tri_2_606 <|
  (goodL setting half 19 16 _).cutZ tri_2_607 <|
  (goodL setting half 19 16 _).cutZ tri_2_608 <|
  (goodL setting half 19 16 _).cutZ tri_2_609 <|
  (goodL setting half 19 16 _).cutZ tri_2_610 <|
  (goodL setting half 19 16 _).cutZ tri_2_611 <|
  (goodL setting half 19 16 _).cutZ tri_2_612 <|
  (goodL setting half 19 16 _).cutZ tri_2_613 <|
  (goodL setting half 19 16 _).cutZ tri_2_614 <|
  (goodL setting half 19 16 _).cutZ tri_2_615 <|
  (goodL setting half 19 16 _).cutZ tri_2_616 <|
  (goodL setting half 19 16 _).cutZ tri_2_617 <|
  (goodL setting half 19 16 _).cutZ tri_2_618 <|
  (goodL setting half 19 16 _).cutZ tri_2_619 <|
  (goodL setting half 19 16 _).cutZ tri_2_620 <|
  (goodL setting half 19 16 _).cutZ tri_2_621 <|
  (goodL setting half 19 16 _).cutZ tri_2_622 <|
  (goodL setting half 19 16 _).cutZ tri_2_623 <|
  (goodL setting half 19 16 _).cutZ tri_2_624 <|
  (goodL setting half 19 16 _).cutZ tri_2_625 <|
  (goodL setting half 19 16 _).cutZ tri_2_626 <|
  (goodL setting half 19 16 _).cutZ tri_2_627 <|
  (goodL setting half 19 16 _).cutZ tri_2_628 <|
  (goodL setting half 19 16 _).cutZ tri_2_629 <|
  (goodL setting half 19 16 _).cutZ tri_2_630 <|
  (goodL setting half 19 16 _).cutZ tri_2_631 <|
  (goodL setting half 19 16 _).cutZ tri_2_632 <|
  (goodL setting half 19 16 _).cutZ tri_2_633 <|
  (goodL setting half 19 16 _).cutZ tri_2_634 <|
  (goodL setting half 19 16 _).cutZ tri_2_635 <|
  (goodL setting half 19 16 _).cutZ tri_2_636 <|
  (goodL setting half 19 16 _).cutZ tri_2_637 <|
  (goodL setting half 19 16 _).cutZ tri_2_638 <|
  (goodL setting half 19 16 _).cutZ tri_2_639 <|
  (goodL setting half 19 16 _).cutZ tri_2_640 <|
  (goodL setting half 19 16 _).cutZ tri_2_641 <|
  (goodL setting half 19 16 _).cutZ tri_2_642 <|
  (goodL setting half 19 16 _).cutZ tri_2_643 <|
  (goodL setting half 19 16 _).cutZ tri_2_644 <|
  (goodL setting half 19 16 _).cutZ tri_2_645 <|
  (goodL setting half 19 16 _).cutZ tri_2_646 <|
  (goodL setting half 19 16 _).cutZ tri_2_647 <|
  (goodL setting half 19 16 _).cutZ tri_2_648 <|
  (goodL setting half 19 16 _).cutZ tri_2_649 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_2_650 <|
  (goodL setting half 19 16 _).cutY tri_2_651 <|
  (goodL setting half 19 16 _).cutY tri_2_652 <|
  (goodL setting half 19 16 _).cutY tri_2_653 <|
  (goodL setting half 19 16 _).cutY tri_2_654 <|
  (goodL setting half 19 16 _).cutY tri_2_655 <|
  (goodL setting half 19 16 _).cutY tri_2_656 <|
  (goodL setting half 19 16 _).cutY tri_2_657 <|
  (goodL setting half 19 16 _).cutY tri_2_658 <|
  (goodL setting half 19 16 _).cutY tri_2_659 <|
  (goodL setting half 19 16 _).cutY tri_2_660 <|
  (goodL setting half 19 16 _).cutY tri_2_661 <|
  ColdY.none
theorem tri_2 : TriangleDead 5 16 [] 0 :=
  (fitL setting half 19 5).cut tri_2_1 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_9_dead <|
  (fitL setting half 19 5).cut tri_2_10 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_11_dead <|
  (fitL setting half 19 5).cut tri_2_18 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_17_dead <|
  (fitL setting half 19 5).cut tri_2_26 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_22_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_23_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_24_dead <|
  (fitL setting half 19 5).cut tri_2_50 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_26_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_27_dead <|
  (fitL setting half 19 5).cut tri_2_61 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_32_dead <|
  (fitL setting half 19 5).cut tri_2_68 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_37_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_38_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_39_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_40_dead <|
  (fitL setting half 19 5).cut tri_2_93 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_44_dead <|
  (fitL setting half 19 5).cut tri_2_98 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_49_dead <|
  (fitL setting half 19 5).cut tri_2_105 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_54_dead <|
  (fitL setting half 19 5).cut tri_2_112 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_59_dead <|
  (fitL setting half 19 5).cut tri_2_117 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_78_dead <|
  (fitL setting half 19 5).cut tri_2_123 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_82_dead <|
  (fitL setting half 19 5).cut tri_2_130 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_86_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_87_dead <|
  (fitL setting half 19 5).cut tri_2_142 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_92_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_93_dead <|
  (fitL setting half 19 5).cut tri_2_154 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_95_dead <|
  (fitL setting half 19 5).cut tri_2_164 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_99_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_100_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_101_dead <|
  (fitL setting half 19 5).cut tri_2_179 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_104_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_105_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_106_dead <|
  (fitL setting half 19 5).cut tri_2_195 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_110_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_111_dead <|
  (fitL setting half 19 5).cut tri_2_204 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_116_dead <|
  (fitL setting half 19 5).cut tri_2_208 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_122_dead <|
  (fitL setting half 19 5).cut tri_2_214 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_127_dead <|
  (fitL setting half 19 5).cut tri_2_219 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_131_dead <|
  (fitL setting half 19 5).cut tri_2_224 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_133_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_134_dead <|
  (fitL setting half 19 5).cut tri_2_235 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_136_dead <|
  (fitL setting half 19 5).cut tri_2_240 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_138_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_139_dead <|
  (fitL setting half 19 5).cut tri_2_249 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_141_dead <|
  (fitL setting half 19 5).cut tri_2_253 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_143_dead <|
  (fitL setting half 19 5).cut tri_2_257 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_146_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_147_dead <|
  (fitL setting half 19 5).cut tri_2_265 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_167_dead <|
  (fitL setting half 19 5).cut tri_2_271 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_171_dead <|
  (fitL setting half 19 5).cut tri_2_276 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_182_dead <|
  (fitL setting half 19 5).cut tri_2_281 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_185_dead <|
  (fitL setting half 19 5).cut tri_2_285 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_191_dead <|
  (fitL setting half 19 5).cut tri_2_291 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_198_dead <|
  (fitL setting half 19 5).cut tri_2_295 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_214_dead <|
  (fitL setting half 19 5).cut tri_2_302 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_226_dead <|
  (fitL setting half 19 5).cut tri_2_310 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_235_dead <|
  (fitL setting half 19 5).cut tri_2_314 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_240_dead <|
  (fitL setting half 19 5).cut tri_2_320 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_243_dead <|
  (fitL setting half 19 5).cut tri_2_325 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_245_dead <|
  (fitL setting half 19 5).cut tri_2_330 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_252_dead <|
  (fitL setting half 19 5).cut tri_2_334 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_257_dead <|
  (fitL setting half 19 5).cut tri_2_338 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_271_dead <|
  (fitL setting half 19 5).cut tri_2_342 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_280_dead <|
  (fitL setting half 19 5).cut tri_2_346 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_283_dead <|
  (fitL setting half 19 5).cut tri_2_350 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_288_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_289_dead <|
  (fitL setting half 19 5).cut tri_2_360 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_295_dead <|
  (fitL setting half 19 5).cut tri_2_365 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_297_dead <|
  (fitL setting half 19 5).cut tri_2_369 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_300_dead <|
  (fitL setting half 19 5).cut tri_2_373 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_302_dead <|
  (fitL setting half 19 5).cut tri_2_377 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_305_dead <|
  (fitL setting half 19 5).cut tri_2_381 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_307_dead <|
  (fitL setting half 19 5).cut tri_2_386 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_310_dead <|
  (fitL setting half 19 5).cut tri_2_391 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_312_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_313_dead <|
  (fitL setting half 19 5).cut tri_2_398 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_315_dead <|
  (fitL setting half 19 5).cut tri_2_402 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_317_dead <|
  (fitL setting half 19 5).cut tri_2_406 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_326_dead <|
  (fitL setting half 19 5).cut tri_2_411 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_328_dead <|
  (fitL setting half 19 5).cut tri_2_416 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_330_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_331_dead <|
  (fitL setting half 19 5).cut tri_2_423 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_333_dead <|
  (fitL setting half 19 5).cut tri_2_427 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_336_dead <|
  (fitL setting half 19 5).cut tri_2_431 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_338_dead <|
  (fitL setting half 19 5).cut tri_2_435 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_341_dead <|
  (fitL setting half 19 5).cut tri_2_439 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_343_dead <|
  (fitL setting half 19 5).cut tri_2_445 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_346_dead <|
  (fitL setting half 19 5).cut tri_2_449 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_354_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_355_dead <|
  (fitL setting half 19 5).cut tri_2_456 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_360_dead <|
  (fitL setting half 19 5).cut tri_2_459 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_363_dead <|
  (fitL setting half 19 5).cut tri_2_463 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_372_dead <|
  (fitL setting half 19 5).cut tri_2_469 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_375_dead <|
  (fitL setting half 19 5).cut tri_2_473 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_386_dead <|
  (fitL setting half 19 5).cut tri_2_476 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_391_dead <|
  (fitL setting half 19 5).cut tri_2_480 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_400_dead <|
  (fitL setting half 19 5).cut tri_2_484 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_403_dead <|
  (fitL setting half 19 5).cut tri_2_487 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_408_dead <|
  (fitL setting half 19 5).cut tri_2_491 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_417_dead <|
  (fitL setting half 19 5).cut tri_2_495 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_422_dead <|
  (fitL setting half 19 5).cut tri_2_502 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_429_dead <|
  (fitL setting half 19 5).cut tri_2_505 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_445_dead <|
  (fitL setting half 19 5).cut tri_2_509 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_452_dead <|
  (fitL setting half 19 5).cut tri_2_513 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_458_dead <|
  (fitL setting half 19 5).cut tri_2_517 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_461_dead <|
  (fitL setting half 19 5).cut tri_2_520 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_472_dead <|
  (fitL setting half 19 5).cut tri_2_524 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_476_dead <|
  (fitL setting half 19 5).cut tri_2_527 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_496_dead <|
  (fitL setting half 19 5).cut tri_2_533 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_500_dead <|
  (fitL setting half 19 5).cut tri_2_537 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_502_dead <|
  (fitL setting half 19 5).cut tri_2_540 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_505_dead <|
  (fitL setting half 19 5).cut tri_2_543 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_507_dead <|
  (fitL setting half 19 5).cut tri_2_546 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_509_dead <|
  (fitL setting half 19 5).cut tri_2_549 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_511_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_512_dead <|
  (fitL setting half 19 5).cut tri_2_555 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_521_dead <|
  (fitL setting half 19 5).cut tri_2_558 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_527_dead <|
  (fitL setting half 19 5).cut tri_2_564 <|
  (fitL setting half 19 5).cut tri_2_565 <|
  (fitL setting half 19 5).cut tri_2_566 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_538_dead <|
  (fitL setting half 19 5).point (path := []) tri_2_at_539_dead <|
  (fitL setting half 19 5).cut tri_2_571 <|
  (fitL setting half 19 5).cut tri_2_572 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_544_dead <|
  (fitL setting half 19 5).cut tri_2_577 <|
  (fitL setting half 19 5).point (path := []) tri_2_at_550_dead <|
  (fitL setting half 19 5).cut tri_2_582 <|
  (fitL setting half 19 5).cut tri_2_583 <|
  (fitL setting half 19 5).cut tri_2_584 <|
  (fitL setting half 19 5).cut tri_2_585 <|
  (fitL setting half 19 5).cut tri_2_586 <|
  (fitL setting half 19 5).cut tri_2_587 <|
  (fitL setting half 19 5).cut tri_2_588 <|
  (fitL setting half 19 5).cut tri_2_589 <|
  (fitL setting half 19 5).cut tri_2_590 <|
  (fitL setting half 19 5).cut tri_2_591 <|
  (fitL setting half 19 5).cut tri_2_592 <|
  (fitL setting half 19 5).cut tri_2_593 <|
  (fitL setting half 19 5).cut tri_2_594 <|
  (fitL setting half 19 5).cut tri_2_595 <|
  (fitL setting half 19 5).cut tri_2_596 <|
  (fitL setting half 19 5).cut tri_2_597 <|
  (fitL setting half 19 5).cut tri_2_598 <|
  (fitL setting half 19 5).cut tri_2_599 <|
  (fitL setting half 19 5).cut tri_2_600 <|
  (fitL setting half 19 5).cut tri_2_601 <|
  (fitL setting half 19 5).cut tri_2_602 <|
  (fitL setting half 19 5).cut tri_2_603 <|
  openL setting tri_2_second
theorem tri_3_at_4_dead : TriangleDead 99 15 [4] 0 :=
  (fitL setting half 19 99).cut tri_3_2 <|
  (fitL setting half 19 99).cut tri_3_3 <|
  (fitL setting half 19 99).cut tri_3_4 <|
  (fitL setting half 19 99).cut tri_3_5 <|
  (fitL setting half 19 99).stop tri_3_6
theorem tri_3_at_6_dead : TriangleDead 99 15 [6] 0 :=
  (fitL setting half 19 99).cut tri_3_8 <|
  (fitL setting half 19 99).cut tri_3_9 <|
  (fitL setting half 19 99).cut tri_3_10 <|
  (fitL setting half 19 99).cut tri_3_11 <|
  (fitL setting half 19 99).cut tri_3_12 <|
  (fitL setting half 19 99).stop tri_3_13
theorem tri_3_at_9_dead : TriangleDead 99 15 [9] 0 :=
  (fitL setting half 19 99).cut tri_3_15 <|
  (fitL setting half 19 99).cut tri_3_16 <|
  (fitL setting half 19 99).cut tri_3_17 <|
  (fitL setting half 19 99).cut tri_3_18 <|
  (fitL setting half 19 99).stop tri_3_19
theorem tri_3_at_11_dead : TriangleDead 99 15 [11] 0 :=
  (fitL setting half 19 99).cut tri_3_21 <|
  (fitL setting half 19 99).cut tri_3_22 <|
  (fitL setting half 19 99).cut tri_3_23 <|
  (fitL setting half 19 99).cut tri_3_24 <|
  (fitL setting half 19 99).stop tri_3_25
theorem tri_3_at_12_dead : TriangleDead 99 15 [12] 0 :=
  (fitL setting half 19 99).cut tri_3_26 <|
  (fitL setting half 19 99).cut tri_3_27 <|
  (fitL setting half 19 99).cut tri_3_28 <|
  (fitL setting half 19 99).stop tri_3_29
theorem tri_3_at_17_dead : TriangleDead 99 15 [17] 0 :=
  (fitL setting half 19 99).cut tri_3_31 <|
  (fitL setting half 19 99).cut tri_3_32 <|
  (fitL setting half 19 99).cut tri_3_33 <|
  (fitL setting half 19 99).stop tri_3_34
theorem tri_3_at_18_dead : TriangleDead 99 15 [18] 0 :=
  (fitL setting half 19 99).cut tri_3_35 <|
  (fitL setting half 19 99).cut tri_3_36 <|
  (fitL setting half 19 99).cut tri_3_37 <|
  (fitL setting half 19 99).stop tri_3_38
theorem tri_3_at_21_dead : TriangleDead 99 15 [21] 0 :=
  (fitL setting half 19 99).cut tri_3_40 <|
  (fitL setting half 19 99).cut tri_3_41 <|
  (fitL setting half 19 99).cut tri_3_42 <|
  (fitL setting half 19 99).stop tri_3_43
theorem tri_3_at_22_dead : TriangleDead 99 15 [22] 0 :=
  (fitL setting half 19 99).cut tri_3_44 <|
  (fitL setting half 19 99).cut tri_3_45 <|
  (fitL setting half 19 99).cut tri_3_46 <|
  (fitL setting half 19 99).stop tri_3_47
theorem tri_3_at_26_dead : TriangleDead 99 15 [26] 0 :=
  (fitL setting half 19 99).cut tri_3_49 <|
  (fitL setting half 19 99).cut tri_3_50 <|
  (fitL setting half 19 99).cut tri_3_51 <|
  (fitL setting half 19 99).stop tri_3_52
theorem tri_3_at_32_dead : TriangleDead 99 15 [32] 0 :=
  (fitL setting half 19 99).cut tri_3_54 <|
  (fitL setting half 19 99).cut tri_3_55 <|
  (fitL setting half 19 99).stop tri_3_56
theorem tri_3_at_40_dead : TriangleDead 99 15 [40] 0 :=
  (fitL setting half 19 99).cut tri_3_58 <|
  (fitL setting half 19 99).cut tri_3_59 <|
  (fitL setting half 19 99).stop tri_3_60
theorem tri_3_at_59_dead : TriangleDead 99 15 [59] 0 :=
  (fitL setting half 19 99).cut tri_3_62 <|
  (fitL setting half 19 99).cut tri_3_63 <|
  (fitL setting half 19 99).cut tri_3_64 <|
  (fitL setting half 19 99).cut tri_3_65 <|
  (fitL setting half 19 99).stop tri_3_66
theorem tri_3_at_67_dead : TriangleDead 99 15 [67] 0 :=
  (fitL setting half 19 99).cut tri_3_68 <|
  (fitL setting half 19 99).cut tri_3_69 <|
  (fitL setting half 19 99).cut tri_3_70 <|
  (fitL setting half 19 99).cut tri_3_71 <|
  (fitL setting half 19 99).stop tri_3_72
theorem tri_3_at_73_dead : TriangleDead 99 15 [73] 0 :=
  (fitL setting half 19 99).cut tri_3_74 <|
  (fitL setting half 19 99).cut tri_3_75 <|
  (fitL setting half 19 99).cut tri_3_76 <|
  (fitL setting half 19 99).stop tri_3_77
theorem tri_3_at_77_dead : TriangleDead 99 15 [77] 0 :=
  (fitL setting half 19 99).cut tri_3_79 <|
  (fitL setting half 19 99).cut tri_3_80 <|
  (fitL setting half 19 99).cut tri_3_81 <|
  (fitL setting half 19 99).stop tri_3_82
theorem tri_3_at_78_dead : TriangleDead 99 15 [78] 0 :=
  (fitL setting half 19 99).cut tri_3_83 <|
  (fitL setting half 19 99).cut tri_3_84 <|
  (fitL setting half 19 99).cut tri_3_85 <|
  (fitL setting half 19 99).stop tri_3_86
theorem tri_3_at_81_dead : TriangleDead 99 15 [81] 0 :=
  (fitL setting half 19 99).cut tri_3_88 <|
  (fitL setting half 19 99).cut tri_3_89 <|
  (fitL setting half 19 99).cut tri_3_90 <|
  (fitL setting half 19 99).stop tri_3_91
theorem tri_3_at_82_dead : TriangleDead 99 15 [82] 0 :=
  (fitL setting half 19 99).cut tri_3_92 <|
  (fitL setting half 19 99).cut tri_3_93 <|
  (fitL setting half 19 99).cut tri_3_94 <|
  (fitL setting half 19 99).stop tri_3_95
theorem tri_3_at_87_dead : TriangleDead 99 15 [87] 0 :=
  (fitL setting half 19 99).cut tri_3_97 <|
  (fitL setting half 19 99).cut tri_3_98 <|
  (fitL setting half 19 99).cut tri_3_99 <|
  (fitL setting half 19 99).cut tri_3_100 <|
  (fitL setting half 19 99).stop tri_3_101
theorem tri_3_at_88_dead : TriangleDead 99 15 [88] 0 :=
  (fitL setting half 19 99).cut tri_3_102 <|
  (fitL setting half 19 99).cut tri_3_103 <|
  (fitL setting half 19 99).cut tri_3_104 <|
  (fitL setting half 19 99).stop tri_3_105
theorem tri_3_at_90_dead : TriangleDead 99 15 [90] 0 :=
  (fitL setting half 19 99).cut tri_3_107 <|
  (fitL setting half 19 99).cut tri_3_108 <|
  (fitL setting half 19 99).cut tri_3_109 <|
  (fitL setting half 19 99).cut tri_3_110 <|
  (fitL setting half 19 99).stop tri_3_111
theorem tri_3_at_94_second : SecondDead (triangleB 99 15 [94]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_3_117 <|
  (goodL setting half 19 15 _).cutZ tri_3_118 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_3_119 <|
  ColdY.none
theorem tri_3_at_94_dead : TriangleDead 99 15 [94] 0 :=
  (fitL setting half 19 99).cut tri_3_113 <|
  (fitL setting half 19 99).cut tri_3_114 <|
  (fitL setting half 19 99).cut tri_3_115 <|
  (fitL setting half 19 99).cut tri_3_116 <|
  openL setting tri_3_at_94_second
theorem tri_3_at_95_dead : TriangleDead 99 15 [95] 0 :=
  (fitL setting half 19 99).cut tri_3_120 <|
  (fitL setting half 19 99).cut tri_3_121 <|
  (fitL setting half 19 99).cut tri_3_122 <|
  (fitL setting half 19 99).cut tri_3_123 <|
  (fitL setting half 19 99).stop tri_3_124
theorem tri_3_at_101_dead : TriangleDead 99 15 [101] 0 :=
  (fitL setting half 19 99).cut tri_3_126 <|
  (fitL setting half 19 99).cut tri_3_127 <|
  (fitL setting half 19 99).stop tri_3_128
theorem tri_3_at_104_dead : TriangleDead 99 15 [104] 0 :=
  (fitL setting half 19 99).cut tri_3_130 <|
  (fitL setting half 19 99).cut tri_3_131 <|
  (fitL setting half 19 99).cut tri_3_132 <|
  (fitL setting half 19 99).stop tri_3_133
theorem tri_3_at_105_dead : TriangleDead 99 15 [105] 0 :=
  (fitL setting half 19 99).cut tri_3_134 <|
  (fitL setting half 19 99).cut tri_3_135 <|
  (fitL setting half 19 99).stop tri_3_136
theorem tri_3_at_108_dead : TriangleDead 99 15 [108] 0 :=
  (fitL setting half 19 99).cut tri_3_138 <|
  (fitL setting half 19 99).cut tri_3_139 <|
  (fitL setting half 19 99).cut tri_3_140 <|
  (fitL setting half 19 99).stop tri_3_141
theorem tri_3_at_110_dead : TriangleDead 99 15 [110] 0 :=
  (fitL setting half 19 99).cut tri_3_143 <|
  (fitL setting half 19 99).cut tri_3_144 <|
  (fitL setting half 19 99).stop tri_3_145
theorem tri_3_at_111_dead : TriangleDead 99 15 [111] 0 :=
  (fitL setting half 19 99).cut tri_3_146 <|
  (fitL setting half 19 99).cut tri_3_147 <|
  (fitL setting half 19 99).stop tri_3_148
theorem tri_3_at_114_dead : TriangleDead 99 15 [114] 0 :=
  (fitL setting half 19 99).cut tri_3_150 <|
  (fitL setting half 19 99).cut tri_3_151 <|
  (fitL setting half 19 99).cut tri_3_152 <|
  (fitL setting half 19 99).stop tri_3_153
theorem tri_3_at_117_dead : TriangleDead 99 15 [117] 0 :=
  (fitL setting half 19 99).cut tri_3_155 <|
  (fitL setting half 19 99).cut tri_3_156 <|
  (fitL setting half 19 99).stop tri_3_157
theorem tri_3_at_131_dead : TriangleDead 99 15 [131] 0 :=
  (fitL setting half 19 99).cut tri_3_159 <|
  (fitL setting half 19 99).cut tri_3_160 <|
  (fitL setting half 19 99).cut tri_3_161 <|
  (fitL setting half 19 99).stop tri_3_162
theorem tri_3_at_133_dead : TriangleDead 99 15 [133] 0 :=
  (fitL setting half 19 99).cut tri_3_164 <|
  (fitL setting half 19 99).cut tri_3_165 <|
  (fitL setting half 19 99).stop tri_3_166
theorem tri_3_at_136_dead : TriangleDead 99 15 [136] 0 :=
  (fitL setting half 19 99).cut tri_3_168 <|
  (fitL setting half 19 99).cut tri_3_169 <|
  (fitL setting half 19 99).stop tri_3_170
theorem tri_3_at_139_dead : TriangleDead 99 15 [139] 0 :=
  (fitL setting half 19 99).cut tri_3_172 <|
  (fitL setting half 19 99).cut tri_3_173 <|
  (fitL setting half 19 99).stop tri_3_174
theorem tri_3_at_143_dead : TriangleDead 99 15 [143] 0 :=
  (fitL setting half 19 99).cut tri_3_176 <|
  (fitL setting half 19 99).cut tri_3_177 <|
  (fitL setting half 19 99).stop tri_3_178
theorem tri_3_at_147_dead : TriangleDead 99 15 [147] 0 :=
  (fitL setting half 19 99).cut tri_3_180 <|
  (fitL setting half 19 99).cut tri_3_181 <|
  (fitL setting half 19 99).cut tri_3_182 <|
  (fitL setting half 19 99).stop tri_3_183
theorem tri_3_at_162_dead : TriangleDead 99 15 [162] 0 :=
  (fitL setting half 19 99).cut tri_3_185 <|
  (fitL setting half 19 99).cut tri_3_186 <|
  (fitL setting half 19 99).stop tri_3_187
theorem tri_3_at_166_dead : TriangleDead 99 15 [166] 0 :=
  (fitL setting half 19 99).cut tri_3_189 <|
  (fitL setting half 19 99).cut tri_3_190 <|
  (fitL setting half 19 99).stop tri_3_191
theorem tri_3_at_169_dead : TriangleDead 99 15 [169] 0 :=
  (fitL setting half 19 99).cut tri_3_193 <|
  (fitL setting half 19 99).cut tri_3_194 <|
  (fitL setting half 19 99).cut tri_3_195 <|
  (fitL setting half 19 99).stop tri_3_196
theorem tri_3_at_177_dead : TriangleDead 99 15 [177] 0 :=
  (fitL setting half 19 99).cut tri_3_198 <|
  (fitL setting half 19 99).cut tri_3_199 <|
  (fitL setting half 19 99).stop tri_3_200
theorem tri_3_at_180_dead : TriangleDead 99 15 [180] 0 :=
  (fitL setting half 19 99).cut tri_3_202 <|
  (fitL setting half 19 99).cut tri_3_203 <|
  (fitL setting half 19 99).stop tri_3_204
theorem tri_3_at_185_dead : TriangleDead 99 15 [185] 0 :=
  (fitL setting half 19 99).cut tri_3_206 <|
  (fitL setting half 19 99).stop tri_3_207
theorem tri_3_at_191_dead : TriangleDead 99 15 [191] 0 :=
  (fitL setting half 19 99).cut tri_3_209 <|
  (fitL setting half 19 99).cut tri_3_210 <|
  (fitL setting half 19 99).stop tri_3_211
theorem tri_3_at_193_dead : TriangleDead 99 15 [193] 0 :=
  (fitL setting half 19 99).cut tri_3_213 <|
  (fitL setting half 19 99).cut tri_3_214 <|
  (fitL setting half 19 99).stop tri_3_215
theorem tri_3_at_194_dead : TriangleDead 99 15 [194] 0 :=
  (fitL setting half 19 99).cut tri_3_216 <|
  (fitL setting half 19 99).cut tri_3_217 <|
  (fitL setting half 19 99).stop tri_3_218
theorem tri_3_at_195_dead : TriangleDead 99 15 [195] 0 :=
  (fitL setting half 19 99).cut tri_3_219 <|
  (fitL setting half 19 99).cut tri_3_220 <|
  (fitL setting half 19 99).stop tri_3_221
theorem tri_3_at_198_dead : TriangleDead 99 15 [198] 0 :=
  (fitL setting half 19 99).cut tri_3_223 <|
  (fitL setting half 19 99).cut tri_3_224 <|
  (fitL setting half 19 99).stop tri_3_225
theorem tri_3_at_207_dead : TriangleDead 99 15 [207] 0 :=
  (fitL setting half 19 99).cut tri_3_227 <|
  (fitL setting half 19 99).cut tri_3_228 <|
  (fitL setting half 19 99).stop tri_3_229
theorem tri_3_at_210_dead : TriangleDead 99 15 [210] 0 :=
  (fitL setting half 19 99).cut tri_3_231 <|
  (fitL setting half 19 99).stop tri_3_232
theorem tri_3_at_216_dead : TriangleDead 99 15 [216] 0 :=
  (fitL setting half 19 99).cut tri_3_234 <|
  (fitL setting half 19 99).cut tri_3_235 <|
  (fitL setting half 19 99).stop tri_3_236
theorem tri_3_at_229_dead : TriangleDead 99 15 [229] 0 :=
  (fitL setting half 19 99).cut tri_3_238 <|
  (fitL setting half 19 99).cut tri_3_239 <|
  (fitL setting half 19 99).stop tri_3_240
theorem tri_3_at_238_dead : TriangleDead 99 15 [238] 0 :=
  (fitL setting half 19 99).cut tri_3_243 <|
  (fitL setting half 19 99).cut tri_3_244 <|
  (fitL setting half 19 99).stop tri_3_245
theorem tri_3_at_240_dead : TriangleDead 99 15 [240] 0 :=
  (fitL setting half 19 99).cut tri_3_247 <|
  (fitL setting half 19 99).cut tri_3_248 <|
  (fitL setting half 19 99).stop tri_3_249
theorem tri_3_at_245_dead : TriangleDead 99 15 [245] 0 :=
  (fitL setting half 19 99).cut tri_3_251 <|
  (fitL setting half 19 99).stop tri_3_252
theorem tri_3_at_246_dead : TriangleDead 99 15 [246] 0 :=
  (fitL setting half 19 99).cut tri_3_253 <|
  (fitL setting half 19 99).cut tri_3_254 <|
  (fitL setting half 19 99).stop tri_3_255
theorem tri_3_at_257_dead : TriangleDead 99 15 [257] 0 :=
  (fitL setting half 19 99).cut tri_3_257 <|
  (fitL setting half 19 99).stop tri_3_258
theorem tri_3_at_259_dead : TriangleDead 99 15 [259] 0 :=
  (fitL setting half 19 99).cut tri_3_260 <|
  (fitL setting half 19 99).cut tri_3_261 <|
  (fitL setting half 19 99).stop tri_3_262
theorem tri_3_at_265_dead : TriangleDead 99 15 [265] 0 :=
  (fitL setting half 19 99).cut tri_3_264 <|
  (fitL setting half 19 99).cut tri_3_265 <|
  (fitL setting half 19 99).stop tri_3_266
theorem tri_3_at_266_dead : TriangleDead 99 15 [266] 0 :=
  (fitL setting half 19 99).cut tri_3_267 <|
  (fitL setting half 19 99).cut tri_3_268 <|
  (fitL setting half 19 99).stop tri_3_269
theorem tri_3_at_290_dead : TriangleDead 99 15 [290] 0 :=
  (fitL setting half 19 99).cut tri_3_271 <|
  (fitL setting half 19 99).cut tri_3_272 <|
  (fitL setting half 19 99).stop tri_3_273
theorem tri_3_at_300_dead : TriangleDead 99 15 [300] 0 :=
  (fitL setting half 19 99).cut tri_3_275 <|
  (fitL setting half 19 99).cut tri_3_276 <|
  (fitL setting half 19 99).stop tri_3_277
theorem tri_3_at_308_dead : TriangleDead 99 15 [308] 0 :=
  (fitL setting half 19 99).cut tri_3_279 <|
  (fitL setting half 19 99).stop tri_3_280
theorem tri_3_at_310_second : SecondDead (triangleB 99 15 [310]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_3_284 <|
  (goodL setting half 19 15 _).cutZ tri_3_285 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_3_286 <|
  ColdY.none
theorem tri_3_at_310_dead : TriangleDead 99 15 [310] 0 :=
  (fitL setting half 19 99).cut tri_3_282 <|
  (fitL setting half 19 99).cut tri_3_283 <|
  openL setting tri_3_at_310_second
theorem tri_3_at_328_dead : TriangleDead 99 15 [328] 0 :=
  (fitL setting half 19 99).cut tri_3_290 <|
  (fitL setting half 19 99).stop tri_3_291
theorem tri_3_at_358_dead : TriangleDead 99 15 [358] 0 :=
  (fitL setting half 19 99).cut tri_3_295 <|
  (fitL setting half 19 99).stop tri_3_296
theorem tri_3_at_367_dead : TriangleDead 99 15 [367] 0 :=
  (fitL setting half 19 99).cut tri_3_298 <|
  (fitL setting half 19 99).stop tri_3_299
theorem tri_3_at_379_dead : TriangleDead 99 15 [379] 0 :=
  (fitL setting half 19 99).cut tri_3_301 <|
  (fitL setting half 19 99).stop tri_3_302
theorem tri_3_at_408_dead : TriangleDead 99 15 [408] 0 :=
  (fitL setting half 19 99).cut tri_3_305 <|
  (fitL setting half 19 99).stop tri_3_306
theorem tri_3_at_412_dead : TriangleDead 99 15 [412] 0 :=
  (fitL setting half 19 99).cut tri_3_308 <|
  (fitL setting half 19 99).cut tri_3_309 <|
  (fitL setting half 19 99).stop tri_3_310
theorem tri_3_at_422_dead : TriangleDead 99 15 [422] 0 :=
  (fitL setting half 19 99).cut tri_3_312 <|
  (fitL setting half 19 99).cut tri_3_313 <|
  (fitL setting half 19 99).stop tri_3_314
theorem tri_3_at_427_dead : TriangleDead 99 15 [427] 0 :=
  (fitL setting half 19 99).cut tri_3_316 <|
  (fitL setting half 19 99).stop tri_3_317
theorem tri_3_at_428_dead : TriangleDead 99 15 [428] 0 :=
  (fitL setting half 19 99).cut tri_3_318 <|
  (fitL setting half 19 99).cut tri_3_319 <|
  (fitL setting half 19 99).stop tri_3_320
theorem tri_3_at_429_dead : TriangleDead 99 15 [429] 0 :=
  (fitL setting half 19 99).cut tri_3_321 <|
  (fitL setting half 19 99).cut tri_3_322 <|
  (fitL setting half 19 99).stop tri_3_323
theorem tri_3_at_571_dead : TriangleDead 99 15 [571] 0 :=
  (fitL setting half 19 99).cut tri_3_354 <|
  (fitL setting half 19 99).stop tri_3_355
theorem tri_3_second : SecondDead (triangleB 99 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_3_371 <|
  (goodL setting half 19 16 _).cutZ tri_3_372 <|
  (goodL setting half 19 16 _).cutZ tri_3_373 <|
  (goodL setting half 19 16 _).cutZ tri_3_374 <|
  (goodL setting half 19 16 _).cutZ tri_3_375 <|
  (goodL setting half 19 16 _).cutZ tri_3_376 <|
  (goodL setting half 19 16 _).cutZ tri_3_377 <|
  (goodL setting half 19 16 _).cutZ tri_3_378 <|
  (goodL setting half 19 16 _).cutZ tri_3_379 <|
  (goodL setting half 19 16 _).cutZ tri_3_380 <|
  (goodL setting half 19 16 _).cutZ tri_3_381 <|
  (goodL setting half 19 16 _).cutZ tri_3_382 <|
  (goodL setting half 19 16 _).cutZ tri_3_383 <|
  (goodL setting half 19 16 _).cutZ tri_3_384 <|
  (goodL setting half 19 16 _).cutZ tri_3_385 <|
  (goodL setting half 19 16 _).cutZ tri_3_386 <|
  (goodL setting half 19 16 _).cutZ tri_3_387 <|
  (goodL setting half 19 16 _).cutZ tri_3_388 <|
  (goodL setting half 19 16 _).cutZ tri_3_389 <|
  (goodL setting half 19 16 _).cutZ tri_3_390 <|
  (goodL setting half 19 16 _).cutZ tri_3_391 <|
  (goodL setting half 19 16 _).cutZ tri_3_392 <|
  (goodL setting half 19 16 _).cutZ tri_3_393 <|
  (goodL setting half 19 16 _).cutZ tri_3_394 <|
  (goodL setting half 19 16 _).cutZ tri_3_395 <|
  (goodL setting half 19 16 _).cutZ tri_3_396 <|
  (goodL setting half 19 16 _).cutZ tri_3_397 <|
  (goodL setting half 19 16 _).cutZ tri_3_398 <|
  (goodL setting half 19 16 _).cutZ tri_3_399 <|
  (goodL setting half 19 16 _).cutZ tri_3_400 <|
  (goodL setting half 19 16 _).cutZ tri_3_401 <|
  (goodL setting half 19 16 _).cutZ tri_3_402 <|
  (goodL setting half 19 16 _).cutZ tri_3_403 <|
  (goodL setting half 19 16 _).cutZ tri_3_404 <|
  (goodL setting half 19 16 _).cutZ tri_3_405 <|
  (goodL setting half 19 16 _).cutZ tri_3_406 <|
  (goodL setting half 19 16 _).cutZ tri_3_407 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_3_408 <|
  (goodL setting half 19 16 _).cutY tri_3_409 <|
  (goodL setting half 19 16 _).cutY tri_3_410 <|
  (goodL setting half 19 16 _).cutY tri_3_411 <|
  (goodL setting half 19 16 _).cutY tri_3_412 <|
  (goodL setting half 19 16 _).cutY tri_3_413 <|
  (goodL setting half 19 16 _).cutY tri_3_414 <|
  (goodL setting half 19 16 _).cutY tri_3_415 <|
  (goodL setting half 19 16 _).cutY tri_3_416 <|
  (goodL setting half 19 16 _).cutY tri_3_417 <|
  ColdY.none
theorem tri_3 : TriangleDead 99 16 [] 0 :=
  (fitL setting half 19 99).cut tri_3_1 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_4_dead <|
  (fitL setting half 19 99).cut tri_3_7 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_6_dead <|
  (fitL setting half 19 99).cut tri_3_14 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_9_dead <|
  (fitL setting half 19 99).cut tri_3_20 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_11_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_12_dead <|
  (fitL setting half 19 99).cut tri_3_30 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_17_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_18_dead <|
  (fitL setting half 19 99).cut tri_3_39 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_21_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_22_dead <|
  (fitL setting half 19 99).cut tri_3_48 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_26_dead <|
  (fitL setting half 19 99).cut tri_3_53 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_32_dead <|
  (fitL setting half 19 99).cut tri_3_57 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_40_dead <|
  (fitL setting half 19 99).cut tri_3_61 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_59_dead <|
  (fitL setting half 19 99).cut tri_3_67 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_67_dead <|
  (fitL setting half 19 99).cut tri_3_73 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_73_dead <|
  (fitL setting half 19 99).cut tri_3_78 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_77_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_78_dead <|
  (fitL setting half 19 99).cut tri_3_87 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_81_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_82_dead <|
  (fitL setting half 19 99).cut tri_3_96 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_87_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_88_dead <|
  (fitL setting half 19 99).cut tri_3_106 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_90_dead <|
  (fitL setting half 19 99).cut tri_3_112 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_94_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_95_dead <|
  (fitL setting half 19 99).cut tri_3_125 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_101_dead <|
  (fitL setting half 19 99).cut tri_3_129 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_104_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_105_dead <|
  (fitL setting half 19 99).cut tri_3_137 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_108_dead <|
  (fitL setting half 19 99).cut tri_3_142 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_110_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_111_dead <|
  (fitL setting half 19 99).cut tri_3_149 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_114_dead <|
  (fitL setting half 19 99).cut tri_3_154 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_117_dead <|
  (fitL setting half 19 99).cut tri_3_158 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_131_dead <|
  (fitL setting half 19 99).cut tri_3_163 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_133_dead <|
  (fitL setting half 19 99).cut tri_3_167 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_136_dead <|
  (fitL setting half 19 99).cut tri_3_171 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_139_dead <|
  (fitL setting half 19 99).cut tri_3_175 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_143_dead <|
  (fitL setting half 19 99).cut tri_3_179 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_147_dead <|
  (fitL setting half 19 99).cut tri_3_184 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_162_dead <|
  (fitL setting half 19 99).cut tri_3_188 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_166_dead <|
  (fitL setting half 19 99).cut tri_3_192 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_169_dead <|
  (fitL setting half 19 99).cut tri_3_197 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_177_dead <|
  (fitL setting half 19 99).cut tri_3_201 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_180_dead <|
  (fitL setting half 19 99).cut tri_3_205 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_185_dead <|
  (fitL setting half 19 99).cut tri_3_208 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_191_dead <|
  (fitL setting half 19 99).cut tri_3_212 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_193_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_194_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_195_dead <|
  (fitL setting half 19 99).cut tri_3_222 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_198_dead <|
  (fitL setting half 19 99).cut tri_3_226 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_207_dead <|
  (fitL setting half 19 99).cut tri_3_230 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_210_dead <|
  (fitL setting half 19 99).cut tri_3_233 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_216_dead <|
  (fitL setting half 19 99).cut tri_3_237 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_229_dead <|
  (fitL setting half 19 99).cut tri_3_241 <|
  (fitL setting half 19 99).cut tri_3_242 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_238_dead <|
  (fitL setting half 19 99).cut tri_3_246 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_240_dead <|
  (fitL setting half 19 99).cut tri_3_250 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_245_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_246_dead <|
  (fitL setting half 19 99).cut tri_3_256 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_257_dead <|
  (fitL setting half 19 99).cut tri_3_259 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_259_dead <|
  (fitL setting half 19 99).cut tri_3_263 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_265_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_266_dead <|
  (fitL setting half 19 99).cut tri_3_270 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_290_dead <|
  (fitL setting half 19 99).cut tri_3_274 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_300_dead <|
  (fitL setting half 19 99).cut tri_3_278 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_308_dead <|
  (fitL setting half 19 99).cut tri_3_281 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_310_dead <|
  (fitL setting half 19 99).cut tri_3_287 <|
  (fitL setting half 19 99).cut tri_3_288 <|
  (fitL setting half 19 99).cut tri_3_289 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_328_dead <|
  (fitL setting half 19 99).cut tri_3_292 <|
  (fitL setting half 19 99).cut tri_3_293 <|
  (fitL setting half 19 99).cut tri_3_294 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_358_dead <|
  (fitL setting half 19 99).cut tri_3_297 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_367_dead <|
  (fitL setting half 19 99).cut tri_3_300 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_379_dead <|
  (fitL setting half 19 99).cut tri_3_303 <|
  (fitL setting half 19 99).cut tri_3_304 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_408_dead <|
  (fitL setting half 19 99).cut tri_3_307 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_412_dead <|
  (fitL setting half 19 99).cut tri_3_311 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_422_dead <|
  (fitL setting half 19 99).cut tri_3_315 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_427_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_428_dead <|
  (fitL setting half 19 99).point (path := []) tri_3_at_429_dead <|
  (fitL setting half 19 99).cut tri_3_324 <|
  (fitL setting half 19 99).cut tri_3_325 <|
  (fitL setting half 19 99).cut tri_3_326 <|
  (fitL setting half 19 99).cut tri_3_327 <|
  (fitL setting half 19 99).cut tri_3_328 <|
  (fitL setting half 19 99).cut tri_3_329 <|
  (fitL setting half 19 99).cut tri_3_330 <|
  (fitL setting half 19 99).cut tri_3_331 <|
  (fitL setting half 19 99).cut tri_3_332 <|
  (fitL setting half 19 99).cut tri_3_333 <|
  (fitL setting half 19 99).cut tri_3_334 <|
  (fitL setting half 19 99).cut tri_3_335 <|
  (fitL setting half 19 99).cut tri_3_336 <|
  (fitL setting half 19 99).cut tri_3_337 <|
  (fitL setting half 19 99).cut tri_3_338 <|
  (fitL setting half 19 99).cut tri_3_339 <|
  (fitL setting half 19 99).cut tri_3_340 <|
  (fitL setting half 19 99).cut tri_3_341 <|
  (fitL setting half 19 99).cut tri_3_342 <|
  (fitL setting half 19 99).cut tri_3_343 <|
  (fitL setting half 19 99).cut tri_3_344 <|
  (fitL setting half 19 99).cut tri_3_345 <|
  (fitL setting half 19 99).cut tri_3_346 <|
  (fitL setting half 19 99).cut tri_3_347 <|
  (fitL setting half 19 99).cut tri_3_348 <|
  (fitL setting half 19 99).cut tri_3_349 <|
  (fitL setting half 19 99).cut tri_3_350 <|
  (fitL setting half 19 99).cut tri_3_351 <|
  (fitL setting half 19 99).cut tri_3_352 <|
  (fitL setting half 19 99).cut tri_3_353 <|
  (fitL setting half 19 99).point (path := []) tri_3_at_571_dead <|
  (fitL setting half 19 99).cut tri_3_356 <|
  (fitL setting half 19 99).cut tri_3_357 <|
  (fitL setting half 19 99).cut tri_3_358 <|
  (fitL setting half 19 99).cut tri_3_359 <|
  (fitL setting half 19 99).cut tri_3_360 <|
  (fitL setting half 19 99).cut tri_3_361 <|
  (fitL setting half 19 99).cut tri_3_362 <|
  (fitL setting half 19 99).cut tri_3_363 <|
  (fitL setting half 19 99).cut tri_3_364 <|
  (fitL setting half 19 99).cut tri_3_365 <|
  (fitL setting half 19 99).cut tri_3_366 <|
  (fitL setting half 19 99).cut tri_3_367 <|
  (fitL setting half 19 99).cut tri_3_368 <|
  (fitL setting half 19 99).cut tri_3_369 <|
  (fitL setting half 19 99).cut tri_3_370 <|
  openL setting tri_3_second
theorem tri_4_at_4_dead : TriangleDead 9 15 [4] 0 :=
  (fitL setting half 19 9).cut tri_4_2 <|
  (fitL setting half 19 9).cut tri_4_3 <|
  (fitL setting half 19 9).cut tri_4_4 <|
  (fitL setting half 19 9).stop tri_4_5
theorem tri_4_at_11_dead : TriangleDead 9 15 [11] 0 :=
  (fitL setting half 19 9).cut tri_4_7 <|
  (fitL setting half 19 9).cut tri_4_8 <|
  (fitL setting half 19 9).stop tri_4_9
theorem tri_4_at_15_dead : TriangleDead 9 15 [15] 0 :=
  (fitL setting half 19 9).cut tri_4_11 <|
  (fitL setting half 19 9).cut tri_4_12 <|
  (fitL setting half 19 9).cut tri_4_13 <|
  (fitL setting half 19 9).stop tri_4_14
theorem tri_4_at_17_dead : TriangleDead 9 15 [17] 0 :=
  (fitL setting half 19 9).cut tri_4_16 <|
  (fitL setting half 19 9).cut tri_4_17 <|
  (fitL setting half 19 9).stop tri_4_18
theorem tri_4_at_18_dead : TriangleDead 9 15 [18] 0 :=
  (fitL setting half 19 9).cut tri_4_19 <|
  (fitL setting half 19 9).cut tri_4_20 <|
  (fitL setting half 19 9).cut tri_4_21 <|
  (fitL setting half 19 9).stop tri_4_22
theorem tri_4_at_21_dead : TriangleDead 9 15 [21] 0 :=
  (fitL setting half 19 9).cut tri_4_24 <|
  (fitL setting half 19 9).cut tri_4_25 <|
  (fitL setting half 19 9).stop tri_4_26
theorem tri_4_at_24_dead : TriangleDead 9 15 [24] 0 :=
  (fitL setting half 19 9).cut tri_4_28 <|
  (fitL setting half 19 9).cut tri_4_29 <|
  (fitL setting half 19 9).cut tri_4_30 <|
  (fitL setting half 19 9).stop tri_4_31
theorem tri_4_at_27_dead : TriangleDead 9 15 [27] 0 :=
  (fitL setting half 19 9).cut tri_4_33 <|
  (fitL setting half 19 9).cut tri_4_34 <|
  (fitL setting half 19 9).stop tri_4_35
theorem tri_4_at_32_dead : TriangleDead 9 15 [32] 0 :=
  (fitL setting half 19 9).cut tri_4_37 <|
  (fitL setting half 19 9).cut tri_4_38 <|
  (fitL setting half 19 9).stop tri_4_39
theorem tri_4_at_33_dead : TriangleDead 9 15 [33] 0 :=
  (fitL setting half 19 9).cut tri_4_40 <|
  (fitL setting half 19 9).cut tri_4_41 <|
  (fitL setting half 19 9).stop tri_4_42
theorem tri_4_at_34_dead : TriangleDead 9 15 [34] 0 :=
  (fitL setting half 19 9).cut tri_4_43 <|
  (fitL setting half 19 9).cut tri_4_44 <|
  (fitL setting half 19 9).stop tri_4_45
theorem tri_4_at_41_dead : TriangleDead 9 15 [41] 0 :=
  (fitL setting half 19 9).cut tri_4_47 <|
  (fitL setting half 19 9).cut tri_4_48 <|
  (fitL setting half 19 9).stop tri_4_49
theorem tri_4_at_44_dead : TriangleDead 9 15 [44] 0 :=
  (fitL setting half 19 9).cut tri_4_51 <|
  (fitL setting half 19 9).cut tri_4_52 <|
  (fitL setting half 19 9).stop tri_4_53
theorem tri_4_at_53_dead : TriangleDead 9 15 [53] 0 :=
  (fitL setting half 19 9).cut tri_4_55 <|
  (fitL setting half 19 9).cut tri_4_56 <|
  (fitL setting half 19 9).stop tri_4_57
theorem tri_4_at_86_dead : TriangleDead 9 15 [86] 0 :=
  (fitL setting half 19 9).cut tri_4_59 <|
  (fitL setting half 19 9).cut tri_4_60 <|
  (fitL setting half 19 9).stop tri_4_61
theorem tri_4_at_88_dead : TriangleDead 9 15 [88] 0 :=
  (fitL setting half 19 9).cut tri_4_63 <|
  (fitL setting half 19 9).cut tri_4_64 <|
  (fitL setting half 19 9).stop tri_4_65
theorem tri_4_at_95_dead : TriangleDead 9 15 [95] 0 :=
  (fitL setting half 19 9).cut tri_4_67 <|
  (fitL setting half 19 9).cut tri_4_68 <|
  (fitL setting half 19 9).stop tri_4_69
theorem tri_4_at_96_dead : TriangleDead 9 15 [96] 0 :=
  (fitL setting half 19 9).cut tri_4_70 <|
  (fitL setting half 19 9).cut tri_4_71 <|
  (fitL setting half 19 9).stop tri_4_72
theorem tri_4_at_101_dead : TriangleDead 9 15 [101] 0 :=
  (fitL setting half 19 9).cut tri_4_74 <|
  (fitL setting half 19 9).cut tri_4_75 <|
  (fitL setting half 19 9).stop tri_4_76
theorem tri_4_at_105_dead : TriangleDead 9 15 [105] 0 :=
  (fitL setting half 19 9).cut tri_4_78 <|
  (fitL setting half 19 9).cut tri_4_79 <|
  (fitL setting half 19 9).stop tri_4_80
theorem tri_4_at_108_dead : TriangleDead 9 15 [108] 0 :=
  (fitL setting half 19 9).cut tri_4_82 <|
  (fitL setting half 19 9).cut tri_4_83 <|
  (fitL setting half 19 9).cut tri_4_84 <|
  (fitL setting half 19 9).stop tri_4_85
theorem tri_4_at_110_dead : TriangleDead 9 15 [110] 0 :=
  (fitL setting half 19 9).cut tri_4_87 <|
  (fitL setting half 19 9).cut tri_4_88 <|
  (fitL setting half 19 9).stop tri_4_89
theorem tri_4_at_117_dead : TriangleDead 9 15 [117] 0 :=
  (fitL setting half 19 9).cut tri_4_91 <|
  (fitL setting half 19 9).cut tri_4_92 <|
  (fitL setting half 19 9).stop tri_4_93
theorem tri_4_at_126_dead : TriangleDead 9 15 [126] 0 :=
  (fitL setting half 19 9).cut tri_4_95 <|
  (fitL setting half 19 9).cut tri_4_96 <|
  (fitL setting half 19 9).stop tri_4_97
theorem tri_4_at_131_dead : TriangleDead 9 15 [131] 0 :=
  (fitL setting half 19 9).cut tri_4_99 <|
  (fitL setting half 19 9).cut tri_4_100 <|
  (fitL setting half 19 9).stop tri_4_101
theorem tri_4_at_138_dead : TriangleDead 9 15 [138] 0 :=
  (fitL setting half 19 9).cut tri_4_103 <|
  (fitL setting half 19 9).cut tri_4_104 <|
  (fitL setting half 19 9).stop tri_4_105
theorem tri_4_at_139_dead : TriangleDead 9 15 [139] 0 :=
  (fitL setting half 19 9).cut tri_4_106 <|
  (fitL setting half 19 9).cut tri_4_107 <|
  (fitL setting half 19 9).stop tri_4_108
theorem tri_4_at_141_second : SecondDead (triangleB 9 15 [141]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_4_113 <|
  (goodL setting half 19 15 _).cutZ tri_4_114 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_4_115 <|
  ColdY.none
theorem tri_4_at_141_dead : TriangleDead 9 15 [141] 0 :=
  (fitL setting half 19 9).cut tri_4_110 <|
  (fitL setting half 19 9).cut tri_4_111 <|
  (fitL setting half 19 9).cut tri_4_112 <|
  openL setting tri_4_at_141_second
theorem tri_4_at_167_dead : TriangleDead 9 15 [167] 0 :=
  (fitL setting half 19 9).cut tri_4_119 <|
  (fitL setting half 19 9).cut tri_4_120 <|
  (fitL setting half 19 9).stop tri_4_121
theorem tri_4_at_169_dead : TriangleDead 9 15 [169] 0 :=
  (fitL setting half 19 9).cut tri_4_123 <|
  (fitL setting half 19 9).cut tri_4_124 <|
  (fitL setting half 19 9).stop tri_4_125
theorem tri_4_at_182_dead : TriangleDead 9 15 [182] 0 :=
  (fitL setting half 19 9).cut tri_4_128 <|
  (fitL setting half 19 9).cut tri_4_129 <|
  (fitL setting half 19 9).stop tri_4_130
theorem tri_4_at_186_dead : TriangleDead 9 15 [186] 0 :=
  (fitL setting half 19 9).cut tri_4_132 <|
  (fitL setting half 19 9).cut tri_4_133 <|
  (fitL setting half 19 9).stop tri_4_134
theorem tri_4_at_191_dead : TriangleDead 9 15 [191] 0 :=
  (fitL setting half 19 9).cut tri_4_136 <|
  (fitL setting half 19 9).cut tri_4_137 <|
  (fitL setting half 19 9).stop tri_4_138
theorem tri_4_at_195_dead : TriangleDead 9 15 [195] 0 :=
  (fitL setting half 19 9).cut tri_4_140 <|
  (fitL setting half 19 9).stop tri_4_141
theorem tri_4_at_210_dead : TriangleDead 9 15 [210] 0 :=
  (fitL setting half 19 9).cut tri_4_143 <|
  (fitL setting half 19 9).stop tri_4_144
theorem tri_4_at_226_dead : TriangleDead 9 15 [226] 0 :=
  (fitL setting half 19 9).cut tri_4_146 <|
  (fitL setting half 19 9).stop tri_4_147
theorem tri_4_at_229_dead : TriangleDead 9 15 [229] 0 :=
  (fitL setting half 19 9).cut tri_4_149 <|
  (fitL setting half 19 9).cut tri_4_150 <|
  (fitL setting half 19 9).stop tri_4_151
theorem tri_4_at_230_dead : TriangleDead 9 15 [230] 0 :=
  (fitL setting half 19 9).cut tri_4_152 <|
  (fitL setting half 19 9).cut tri_4_153 <|
  (fitL setting half 19 9).stop tri_4_154
theorem tri_4_at_238_dead : TriangleDead 9 15 [238] 0 :=
  (fitL setting half 19 9).cut tri_4_156 <|
  (fitL setting half 19 9).cut tri_4_157 <|
  (fitL setting half 19 9).stop tri_4_158
theorem tri_4_at_247_dead : TriangleDead 9 15 [247] 0 :=
  (fitL setting half 19 9).cut tri_4_160 <|
  (fitL setting half 19 9).stop tri_4_161
theorem tri_4_at_265_dead : TriangleDead 9 15 [265] 0 :=
  (fitL setting half 19 9).cut tri_4_164 <|
  (fitL setting half 19 9).cut tri_4_165 <|
  (fitL setting half 19 9).stop tri_4_166
theorem tri_4_at_280_dead : TriangleDead 9 15 [280] 0 :=
  (fitL setting half 19 9).cut tri_4_170 <|
  (fitL setting half 19 9).stop tri_4_171
theorem tri_4_at_292_dead : TriangleDead 9 15 [292] 0 :=
  (fitL setting half 19 9).cut tri_4_174 <|
  (fitL setting half 19 9).stop tri_4_175
theorem tri_4_at_302_dead : TriangleDead 9 15 [302] 0 :=
  (fitL setting half 19 9).cut tri_4_178 <|
  (fitL setting half 19 9).stop tri_4_179
theorem tri_4_at_317_dead : TriangleDead 9 15 [317] 0 :=
  (fitL setting half 19 9).cut tri_4_181 <|
  (fitL setting half 19 9).stop tri_4_182
theorem tri_4_at_345_dead : TriangleDead 9 15 [345] 0 :=
  (fitL setting half 19 9).cut tri_4_185 <|
  (fitL setting half 19 9).stop tri_4_186
theorem tri_4_at_350_dead : TriangleDead 9 15 [350] 0 :=
  (fitL setting half 19 9).cut tri_4_188 <|
  (fitL setting half 19 9).stop tri_4_189
theorem tri_4_at_465_dead : TriangleDead 9 15 [465] 0 :=
  (fitL setting half 19 9).cut tri_4_212 <|
  (fitL setting half 19 9).stop tri_4_213
theorem tri_4_at_512_dead : TriangleDead 9 15 [512] 0 :=
  (fitL setting half 19 9).cut tri_4_222 <|
  (fitL setting half 19 9).stop tri_4_223
theorem tri_4_at_599_dead : TriangleDead 9 15 [599] 0 :=
  (fitL setting half 19 9).cut tri_4_235 <|
  (fitL setting half 19 9).stop tri_4_236
theorem tri_4_at_614_dead : TriangleDead 9 15 [614] 0 :=
  (fitL setting half 19 9).cut tri_4_241 <|
  (fitL setting half 19 9).stop tri_4_242
theorem tri_4_second : SecondDead (triangleB 9 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_4_250 <|
  (goodL setting half 19 16 _).cutZ tri_4_251 <|
  (goodL setting half 19 16 _).cutZ tri_4_252 <|
  (goodL setting half 19 16 _).cutZ tri_4_253 <|
  (goodL setting half 19 16 _).cutZ tri_4_254 <|
  (goodL setting half 19 16 _).cutZ tri_4_255 <|
  (goodL setting half 19 16 _).cutZ tri_4_256 <|
  (goodL setting half 19 16 _).cutZ tri_4_257 <|
  (goodL setting half 19 16 _).cutZ tri_4_258 <|
  (goodL setting half 19 16 _).cutZ tri_4_259 <|
  (goodL setting half 19 16 _).cutZ tri_4_260 <|
  (goodL setting half 19 16 _).cutZ tri_4_261 <|
  (goodL setting half 19 16 _).cutZ tri_4_262 <|
  (goodL setting half 19 16 _).cutZ tri_4_263 <|
  (goodL setting half 19 16 _).cutZ tri_4_264 <|
  (goodL setting half 19 16 _).cutZ tri_4_265 <|
  (goodL setting half 19 16 _).cutZ tri_4_266 <|
  (goodL setting half 19 16 _).cutZ tri_4_267 <|
  (goodL setting half 19 16 _).cutZ tri_4_268 <|
  (goodL setting half 19 16 _).cutZ tri_4_269 <|
  (goodL setting half 19 16 _).cutZ tri_4_270 <|
  (goodL setting half 19 16 _).cutZ tri_4_271 <|
  (goodL setting half 19 16 _).cutZ tri_4_272 <|
  (goodL setting half 19 16 _).cutZ tri_4_273 <|
  (goodL setting half 19 16 _).cutZ tri_4_274 <|
  (goodL setting half 19 16 _).cutZ tri_4_275 <|
  (goodL setting half 19 16 _).cutZ tri_4_276 <|
  (goodL setting half 19 16 _).cutZ tri_4_277 <|
  (goodL setting half 19 16 _).cutZ tri_4_278 <|
  (goodL setting half 19 16 _).cutZ tri_4_279 <|
  (goodL setting half 19 16 _).cutZ tri_4_280 <|
  (goodL setting half 19 16 _).cutZ tri_4_281 <|
  (goodL setting half 19 16 _).cutZ tri_4_282 <|
  (goodL setting half 19 16 _).cutZ tri_4_283 <|
  (goodL setting half 19 16 _).cutZ tri_4_284 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_4_285 <|
  (goodL setting half 19 16 _).cutY tri_4_286 <|
  (goodL setting half 19 16 _).cutY tri_4_287 <|
  (goodL setting half 19 16 _).cutY tri_4_288 <|
  (goodL setting half 19 16 _).cutY tri_4_289 <|
  (goodL setting half 19 16 _).cutY tri_4_290 <|
  (goodL setting half 19 16 _).cutY tri_4_291 <|
  (goodL setting half 19 16 _).cutY tri_4_292 <|
  (goodL setting half 19 16 _).cutY tri_4_293 <|
  ColdY.none
theorem tri_4 : TriangleDead 9 16 [] 0 :=
  (fitL setting half 19 9).cut tri_4_1 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_4_dead <|
  (fitL setting half 19 9).cut tri_4_6 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_11_dead <|
  (fitL setting half 19 9).cut tri_4_10 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_15_dead <|
  (fitL setting half 19 9).cut tri_4_15 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_17_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_18_dead <|
  (fitL setting half 19 9).cut tri_4_23 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_21_dead <|
  (fitL setting half 19 9).cut tri_4_27 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_24_dead <|
  (fitL setting half 19 9).cut tri_4_32 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_27_dead <|
  (fitL setting half 19 9).cut tri_4_36 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_32_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_33_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_34_dead <|
  (fitL setting half 19 9).cut tri_4_46 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_41_dead <|
  (fitL setting half 19 9).cut tri_4_50 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_44_dead <|
  (fitL setting half 19 9).cut tri_4_54 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_53_dead <|
  (fitL setting half 19 9).cut tri_4_58 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_86_dead <|
  (fitL setting half 19 9).cut tri_4_62 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_88_dead <|
  (fitL setting half 19 9).cut tri_4_66 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_95_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_96_dead <|
  (fitL setting half 19 9).cut tri_4_73 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_101_dead <|
  (fitL setting half 19 9).cut tri_4_77 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_105_dead <|
  (fitL setting half 19 9).cut tri_4_81 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_108_dead <|
  (fitL setting half 19 9).cut tri_4_86 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_110_dead <|
  (fitL setting half 19 9).cut tri_4_90 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_117_dead <|
  (fitL setting half 19 9).cut tri_4_94 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_126_dead <|
  (fitL setting half 19 9).cut tri_4_98 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_131_dead <|
  (fitL setting half 19 9).cut tri_4_102 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_138_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_139_dead <|
  (fitL setting half 19 9).cut tri_4_109 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_141_dead <|
  (fitL setting half 19 9).cut tri_4_116 <|
  (fitL setting half 19 9).cut tri_4_117 <|
  (fitL setting half 19 9).cut tri_4_118 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_167_dead <|
  (fitL setting half 19 9).cut tri_4_122 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_169_dead <|
  (fitL setting half 19 9).cut tri_4_126 <|
  (fitL setting half 19 9).cut tri_4_127 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_182_dead <|
  (fitL setting half 19 9).cut tri_4_131 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_186_dead <|
  (fitL setting half 19 9).cut tri_4_135 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_191_dead <|
  (fitL setting half 19 9).cut tri_4_139 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_195_dead <|
  (fitL setting half 19 9).cut tri_4_142 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_210_dead <|
  (fitL setting half 19 9).cut tri_4_145 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_226_dead <|
  (fitL setting half 19 9).cut tri_4_148 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_229_dead <|
  (fitL setting half 19 9).point (path := []) tri_4_at_230_dead <|
  (fitL setting half 19 9).cut tri_4_155 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_238_dead <|
  (fitL setting half 19 9).cut tri_4_159 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_247_dead <|
  (fitL setting half 19 9).cut tri_4_162 <|
  (fitL setting half 19 9).cut tri_4_163 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_265_dead <|
  (fitL setting half 19 9).cut tri_4_167 <|
  (fitL setting half 19 9).cut tri_4_168 <|
  (fitL setting half 19 9).cut tri_4_169 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_280_dead <|
  (fitL setting half 19 9).cut tri_4_172 <|
  (fitL setting half 19 9).cut tri_4_173 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_292_dead <|
  (fitL setting half 19 9).cut tri_4_176 <|
  (fitL setting half 19 9).cut tri_4_177 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_302_dead <|
  (fitL setting half 19 9).cut tri_4_180 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_317_dead <|
  (fitL setting half 19 9).cut tri_4_183 <|
  (fitL setting half 19 9).cut tri_4_184 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_345_dead <|
  (fitL setting half 19 9).cut tri_4_187 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_350_dead <|
  (fitL setting half 19 9).cut tri_4_190 <|
  (fitL setting half 19 9).cut tri_4_191 <|
  (fitL setting half 19 9).cut tri_4_192 <|
  (fitL setting half 19 9).cut tri_4_193 <|
  (fitL setting half 19 9).cut tri_4_194 <|
  (fitL setting half 19 9).cut tri_4_195 <|
  (fitL setting half 19 9).cut tri_4_196 <|
  (fitL setting half 19 9).cut tri_4_197 <|
  (fitL setting half 19 9).cut tri_4_198 <|
  (fitL setting half 19 9).cut tri_4_199 <|
  (fitL setting half 19 9).cut tri_4_200 <|
  (fitL setting half 19 9).cut tri_4_201 <|
  (fitL setting half 19 9).cut tri_4_202 <|
  (fitL setting half 19 9).cut tri_4_203 <|
  (fitL setting half 19 9).cut tri_4_204 <|
  (fitL setting half 19 9).cut tri_4_205 <|
  (fitL setting half 19 9).cut tri_4_206 <|
  (fitL setting half 19 9).cut tri_4_207 <|
  (fitL setting half 19 9).cut tri_4_208 <|
  (fitL setting half 19 9).cut tri_4_209 <|
  (fitL setting half 19 9).cut tri_4_210 <|
  (fitL setting half 19 9).cut tri_4_211 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_465_dead <|
  (fitL setting half 19 9).cut tri_4_214 <|
  (fitL setting half 19 9).cut tri_4_215 <|
  (fitL setting half 19 9).cut tri_4_216 <|
  (fitL setting half 19 9).cut tri_4_217 <|
  (fitL setting half 19 9).cut tri_4_218 <|
  (fitL setting half 19 9).cut tri_4_219 <|
  (fitL setting half 19 9).cut tri_4_220 <|
  (fitL setting half 19 9).cut tri_4_221 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_512_dead <|
  (fitL setting half 19 9).cut tri_4_224 <|
  (fitL setting half 19 9).cut tri_4_225 <|
  (fitL setting half 19 9).cut tri_4_226 <|
  (fitL setting half 19 9).cut tri_4_227 <|
  (fitL setting half 19 9).cut tri_4_228 <|
  (fitL setting half 19 9).cut tri_4_229 <|
  (fitL setting half 19 9).cut tri_4_230 <|
  (fitL setting half 19 9).cut tri_4_231 <|
  (fitL setting half 19 9).cut tri_4_232 <|
  (fitL setting half 19 9).cut tri_4_233 <|
  (fitL setting half 19 9).cut tri_4_234 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_599_dead <|
  (fitL setting half 19 9).cut tri_4_237 <|
  (fitL setting half 19 9).cut tri_4_238 <|
  (fitL setting half 19 9).cut tri_4_239 <|
  (fitL setting half 19 9).cut tri_4_240 <|
  (fitL setting half 19 9).point (path := []) tri_4_at_614_dead <|
  (fitL setting half 19 9).cut tri_4_243 <|
  (fitL setting half 19 9).cut tri_4_244 <|
  (fitL setting half 19 9).cut tri_4_245 <|
  (fitL setting half 19 9).cut tri_4_246 <|
  (fitL setting half 19 9).cut tri_4_247 <|
  (fitL setting half 19 9).cut tri_4_248 <|
  (fitL setting half 19 9).cut tri_4_249 <|
  openL setting tri_4_second
theorem tri_5_at_11_dead : TriangleDead 117 15 [11] 0 :=
  (fitL setting half 19 117).cut tri_5_2 <|
  (fitL setting half 19 117).cut tri_5_3 <|
  (fitL setting half 19 117).stop tri_5_4
theorem tri_5_at_21_dead : TriangleDead 117 15 [21] 0 :=
  (fitL setting half 19 117).cut tri_5_6 <|
  (fitL setting half 19 117).cut tri_5_7 <|
  (fitL setting half 19 117).stop tri_5_8
theorem tri_5_at_22_dead : TriangleDead 117 15 [22] 0 :=
  (fitL setting half 19 117).cut tri_5_9 <|
  (fitL setting half 19 117).cut tri_5_10 <|
  (fitL setting half 19 117).stop tri_5_11
theorem tri_5_at_24_dead : TriangleDead 117 15 [24] 0 :=
  (fitL setting half 19 117).cut tri_5_13 <|
  (fitL setting half 19 117).cut tri_5_14 <|
  (fitL setting half 19 117).stop tri_5_15
theorem tri_5_at_38_dead : TriangleDead 117 15 [38] 0 :=
  (fitL setting half 19 117).cut tri_5_18 <|
  (fitL setting half 19 117).cut tri_5_19 <|
  (fitL setting half 19 117).stop tri_5_20
theorem tri_5_at_54_dead : TriangleDead 117 15 [54] 0 :=
  (fitL setting half 19 117).cut tri_5_24 <|
  (fitL setting half 19 117).cut tri_5_25 <|
  (fitL setting half 19 117).stop tri_5_26
theorem tri_5_at_73_dead : TriangleDead 117 15 [73] 0 :=
  (fitL setting half 19 117).cut tri_5_28 <|
  (fitL setting half 19 117).cut tri_5_29 <|
  (fitL setting half 19 117).stop tri_5_30
theorem tri_5_at_77_dead : TriangleDead 117 15 [77] 0 :=
  (fitL setting half 19 117).cut tri_5_32 <|
  (fitL setting half 19 117).cut tri_5_33 <|
  (fitL setting half 19 117).stop tri_5_34
theorem tri_5_at_82_dead : TriangleDead 117 15 [82] 0 :=
  (fitL setting half 19 117).cut tri_5_36 <|
  (fitL setting half 19 117).cut tri_5_37 <|
  (fitL setting half 19 117).stop tri_5_38
theorem tri_5_at_96_dead : TriangleDead 117 15 [96] 0 :=
  (fitL setting half 19 117).cut tri_5_42 <|
  (fitL setting half 19 117).stop tri_5_43
theorem tri_5_at_108_dead : TriangleDead 117 15 [108] 0 :=
  (fitL setting half 19 117).cut tri_5_46 <|
  (fitL setting half 19 117).cut tri_5_47 <|
  (fitL setting half 19 117).stop tri_5_48
theorem tri_5_at_122_dead : TriangleDead 117 15 [122] 0 :=
  (fitL setting half 19 117).cut tri_5_50 <|
  (fitL setting half 19 117).cut tri_5_51 <|
  (fitL setting half 19 117).stop tri_5_52
theorem tri_5_at_126_dead : TriangleDead 117 15 [126] 0 :=
  (fitL setting half 19 117).cut tri_5_54 <|
  (fitL setting half 19 117).stop tri_5_55
theorem tri_5_at_129_dead : TriangleDead 117 15 [129] 0 :=
  (fitL setting half 19 117).cut tri_5_57 <|
  (fitL setting half 19 117).stop tri_5_58
theorem tri_5_at_136_second : SecondDead (triangleB 117 15 [136]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_5_62 <|
  (goodL setting half 19 15 _).cutZ tri_5_63 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_5_64 <|
  ColdY.none
theorem tri_5_at_136_dead : TriangleDead 117 15 [136] 0 :=
  (fitL setting half 19 117).cut tri_5_60 <|
  (fitL setting half 19 117).cut tri_5_61 <|
  openL setting tri_5_at_136_second
theorem tri_5_at_150_second : SecondDead (triangleB 117 15 [150]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_5_70 <|
  (goodL setting half 19 15 _).cutZ tri_5_71 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_5_72 <|
  ColdY.none
theorem tri_5_at_150_dead : TriangleDead 117 15 [150] 0 :=
  (fitL setting half 19 117).cut tri_5_68 <|
  (fitL setting half 19 117).cut tri_5_69 <|
  openL setting tri_5_at_150_second
theorem tri_5_at_158_dead : TriangleDead 117 15 [158] 0 :=
  (fitL setting half 19 117).cut tri_5_74 <|
  (fitL setting half 19 117).cut tri_5_75 <|
  (fitL setting half 19 117).stop tri_5_76
theorem tri_5_at_169_dead : TriangleDead 117 15 [169] 0 :=
  (fitL setting half 19 117).cut tri_5_78 <|
  (fitL setting half 19 117).cut tri_5_79 <|
  (fitL setting half 19 117).stop tri_5_80
theorem tri_5_at_207_dead : TriangleDead 117 15 [207] 0 :=
  (fitL setting half 19 117).cut tri_5_86 <|
  (fitL setting half 19 117).stop tri_5_87
theorem tri_5_at_210_dead : TriangleDead 117 15 [210] 0 :=
  (fitL setting half 19 117).cut tri_5_89 <|
  (fitL setting half 19 117).stop tri_5_90
theorem tri_5_at_216_second : SecondDead (triangleB 117 15 [216]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_5_93 <|
  (goodL setting half 19 15 _).cutZ tri_5_94 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_5_95 <|
  ColdY.none
theorem tri_5_at_216_dead : TriangleDead 117 15 [216] 0 :=
  (fitL setting half 19 117).cut tri_5_92 <|
  openL setting tri_5_at_216_second
theorem tri_5_at_245_dead : TriangleDead 117 15 [245] 0 :=
  (fitL setting half 19 117).cut tri_5_98 <|
  (fitL setting half 19 117).stop tri_5_99
theorem tri_5_at_246_dead : TriangleDead 117 15 [246] 0 :=
  (fitL setting half 19 117).cut tri_5_100 <|
  (fitL setting half 19 117).stop tri_5_101
theorem tri_5_at_247_dead : TriangleDead 117 15 [247] 0 :=
  (fitL setting half 19 117).cut tri_5_102 <|
  (fitL setting half 19 117).stop tri_5_103
theorem tri_5_at_252_second : SecondDead (triangleB 117 15 [252]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_5_107 <|
  (goodL setting half 19 15 _).cutZ tri_5_108 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_5_109 <|
  ColdY.none
theorem tri_5_at_252_dead : TriangleDead 117 15 [252] 0 :=
  (fitL setting half 19 117).cut tri_5_105 <|
  (fitL setting half 19 117).cut tri_5_106 <|
  openL setting tri_5_at_252_second
theorem tri_5_at_422_dead : TriangleDead 117 15 [422] 0 :=
  (fitL setting half 19 117).cut tri_5_133 <|
  (fitL setting half 19 117).stop tri_5_134
theorem tri_5_at_488_dead : TriangleDead 117 15 [488] 0 :=
  (fitL setting half 19 117).cut tri_5_145 <|
  (fitL setting half 19 117).stop tri_5_146
theorem tri_5_second : SecondDead (triangleB 117 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_5_168 <|
  (goodL setting half 19 16 _).cutZ tri_5_169 <|
  (goodL setting half 19 16 _).cutZ tri_5_170 <|
  (goodL setting half 19 16 _).cutZ tri_5_171 <|
  (goodL setting half 19 16 _).cutZ tri_5_172 <|
  (goodL setting half 19 16 _).cutZ tri_5_173 <|
  (goodL setting half 19 16 _).cutZ tri_5_174 <|
  (goodL setting half 19 16 _).cutZ tri_5_175 <|
  (goodL setting half 19 16 _).cutZ tri_5_176 <|
  (goodL setting half 19 16 _).cutZ tri_5_177 <|
  (goodL setting half 19 16 _).cutZ tri_5_178 <|
  (goodL setting half 19 16 _).cutZ tri_5_179 <|
  (goodL setting half 19 16 _).cutZ tri_5_180 <|
  (goodL setting half 19 16 _).cutZ tri_5_181 <|
  (goodL setting half 19 16 _).cutZ tri_5_182 <|
  (goodL setting half 19 16 _).cutZ tri_5_183 <|
  (goodL setting half 19 16 _).cutZ tri_5_184 <|
  (goodL setting half 19 16 _).cutZ tri_5_185 <|
  (goodL setting half 19 16 _).cutZ tri_5_186 <|
  (goodL setting half 19 16 _).cutZ tri_5_187 <|
  (goodL setting half 19 16 _).cutZ tri_5_188 <|
  (goodL setting half 19 16 _).cutZ tri_5_189 <|
  (goodL setting half 19 16 _).cutZ tri_5_190 <|
  (goodL setting half 19 16 _).cutZ tri_5_191 <|
  (goodL setting half 19 16 _).cutZ tri_5_192 <|
  (goodL setting half 19 16 _).cutZ tri_5_193 <|
  (goodL setting half 19 16 _).cutZ tri_5_194 <|
  (goodL setting half 19 16 _).cutZ tri_5_195 <|
  (goodL setting half 19 16 _).cutZ tri_5_196 <|
  (goodL setting half 19 16 _).cutZ tri_5_197 <|
  (goodL setting half 19 16 _).cutZ tri_5_198 <|
  (goodL setting half 19 16 _).cutZ tri_5_199 <|
  (goodL setting half 19 16 _).cutZ tri_5_200 <|
  (goodL setting half 19 16 _).cutZ tri_5_201 <|
  (goodL setting half 19 16 _).cutZ tri_5_202 <|
  (goodL setting half 19 16 _).cutZ tri_5_203 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_5_204 <|
  (goodL setting half 19 16 _).cutY tri_5_205 <|
  (goodL setting half 19 16 _).cutY tri_5_206 <|
  (goodL setting half 19 16 _).cutY tri_5_207 <|
  (goodL setting half 19 16 _).cutY tri_5_208 <|
  (goodL setting half 19 16 _).cutY tri_5_209 <|
  (goodL setting half 19 16 _).cutY tri_5_210 <|
  (goodL setting half 19 16 _).cutY tri_5_211 <|
  (goodL setting half 19 16 _).cutY tri_5_212 <|
  (goodL setting half 19 16 _).cutY tri_5_213 <|
  ColdY.none
theorem tri_5 : TriangleDead 117 16 [] 0 :=
  (fitL setting half 19 117).cut tri_5_1 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_11_dead <|
  (fitL setting half 19 117).cut tri_5_5 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_21_dead <|
  (fitL setting half 19 117).point (path := []) tri_5_at_22_dead <|
  (fitL setting half 19 117).cut tri_5_12 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_24_dead <|
  (fitL setting half 19 117).cut tri_5_16 <|
  (fitL setting half 19 117).cut tri_5_17 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_38_dead <|
  (fitL setting half 19 117).cut tri_5_21 <|
  (fitL setting half 19 117).cut tri_5_22 <|
  (fitL setting half 19 117).cut tri_5_23 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_54_dead <|
  (fitL setting half 19 117).cut tri_5_27 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_73_dead <|
  (fitL setting half 19 117).cut tri_5_31 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_77_dead <|
  (fitL setting half 19 117).cut tri_5_35 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_82_dead <|
  (fitL setting half 19 117).cut tri_5_39 <|
  (fitL setting half 19 117).cut tri_5_40 <|
  (fitL setting half 19 117).cut tri_5_41 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_96_dead <|
  (fitL setting half 19 117).cut tri_5_44 <|
  (fitL setting half 19 117).cut tri_5_45 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_108_dead <|
  (fitL setting half 19 117).cut tri_5_49 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_122_dead <|
  (fitL setting half 19 117).cut tri_5_53 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_126_dead <|
  (fitL setting half 19 117).cut tri_5_56 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_129_dead <|
  (fitL setting half 19 117).cut tri_5_59 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_136_dead <|
  (fitL setting half 19 117).cut tri_5_65 <|
  (fitL setting half 19 117).cut tri_5_66 <|
  (fitL setting half 19 117).cut tri_5_67 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_150_dead <|
  (fitL setting half 19 117).cut tri_5_73 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_158_dead <|
  (fitL setting half 19 117).cut tri_5_77 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_169_dead <|
  (fitL setting half 19 117).cut tri_5_81 <|
  (fitL setting half 19 117).cut tri_5_82 <|
  (fitL setting half 19 117).cut tri_5_83 <|
  (fitL setting half 19 117).cut tri_5_84 <|
  (fitL setting half 19 117).cut tri_5_85 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_207_dead <|
  (fitL setting half 19 117).cut tri_5_88 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_210_dead <|
  (fitL setting half 19 117).cut tri_5_91 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_216_dead <|
  (fitL setting half 19 117).cut tri_5_96 <|
  (fitL setting half 19 117).cut tri_5_97 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_245_dead <|
  (fitL setting half 19 117).point (path := []) tri_5_at_246_dead <|
  (fitL setting half 19 117).point (path := []) tri_5_at_247_dead <|
  (fitL setting half 19 117).cut tri_5_104 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_252_dead <|
  (fitL setting half 19 117).cut tri_5_110 <|
  (fitL setting half 19 117).cut tri_5_111 <|
  (fitL setting half 19 117).cut tri_5_112 <|
  (fitL setting half 19 117).cut tri_5_113 <|
  (fitL setting half 19 117).cut tri_5_114 <|
  (fitL setting half 19 117).cut tri_5_115 <|
  (fitL setting half 19 117).cut tri_5_116 <|
  (fitL setting half 19 117).cut tri_5_117 <|
  (fitL setting half 19 117).cut tri_5_118 <|
  (fitL setting half 19 117).cut tri_5_119 <|
  (fitL setting half 19 117).cut tri_5_120 <|
  (fitL setting half 19 117).cut tri_5_121 <|
  (fitL setting half 19 117).cut tri_5_122 <|
  (fitL setting half 19 117).cut tri_5_123 <|
  (fitL setting half 19 117).cut tri_5_124 <|
  (fitL setting half 19 117).cut tri_5_125 <|
  (fitL setting half 19 117).cut tri_5_126 <|
  (fitL setting half 19 117).cut tri_5_127 <|
  (fitL setting half 19 117).cut tri_5_128 <|
  (fitL setting half 19 117).cut tri_5_129 <|
  (fitL setting half 19 117).cut tri_5_130 <|
  (fitL setting half 19 117).cut tri_5_131 <|
  (fitL setting half 19 117).cut tri_5_132 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_422_dead <|
  (fitL setting half 19 117).cut tri_5_135 <|
  (fitL setting half 19 117).cut tri_5_136 <|
  (fitL setting half 19 117).cut tri_5_137 <|
  (fitL setting half 19 117).cut tri_5_138 <|
  (fitL setting half 19 117).cut tri_5_139 <|
  (fitL setting half 19 117).cut tri_5_140 <|
  (fitL setting half 19 117).cut tri_5_141 <|
  (fitL setting half 19 117).cut tri_5_142 <|
  (fitL setting half 19 117).cut tri_5_143 <|
  (fitL setting half 19 117).cut tri_5_144 <|
  (fitL setting half 19 117).point (path := []) tri_5_at_488_dead <|
  (fitL setting half 19 117).cut tri_5_147 <|
  (fitL setting half 19 117).cut tri_5_148 <|
  (fitL setting half 19 117).cut tri_5_149 <|
  (fitL setting half 19 117).cut tri_5_150 <|
  (fitL setting half 19 117).cut tri_5_151 <|
  (fitL setting half 19 117).cut tri_5_152 <|
  (fitL setting half 19 117).cut tri_5_153 <|
  (fitL setting half 19 117).cut tri_5_154 <|
  (fitL setting half 19 117).cut tri_5_155 <|
  (fitL setting half 19 117).cut tri_5_156 <|
  (fitL setting half 19 117).cut tri_5_157 <|
  (fitL setting half 19 117).cut tri_5_158 <|
  (fitL setting half 19 117).cut tri_5_159 <|
  (fitL setting half 19 117).cut tri_5_160 <|
  (fitL setting half 19 117).cut tri_5_161 <|
  (fitL setting half 19 117).cut tri_5_162 <|
  (fitL setting half 19 117).cut tri_5_163 <|
  (fitL setting half 19 117).cut tri_5_164 <|
  (fitL setting half 19 117).cut tri_5_165 <|
  (fitL setting half 19 117).cut tri_5_166 <|
  (fitL setting half 19 117).cut tri_5_167 <|
  openL setting tri_5_second
theorem tri_6_at_8_dead : TriangleDead 4 15 [8] 0 :=
  (fitL setting half 19 4).cut tri_6_3 <|
  (fitL setting half 19 4).cut tri_6_4 <|
  (fitL setting half 19 4).stop tri_6_5
theorem tri_6_at_23_dead : TriangleDead 4 15 [23] 0 :=
  (fitL setting half 19 4).cut tri_6_11 <|
  (fitL setting half 19 4).cut tri_6_12 <|
  (fitL setting half 19 4).stop tri_6_13
theorem tri_6_at_37_dead : TriangleDead 4 15 [37] 0 :=
  (fitL setting half 19 4).cut tri_6_15 <|
  (fitL setting half 19 4).cut tri_6_16 <|
  (fitL setting half 19 4).stop tri_6_17
theorem tri_6_at_53_dead : TriangleDead 4 15 [53] 0 :=
  (fitL setting half 19 4).cut tri_6_21 <|
  (fitL setting half 19 4).cut tri_6_22 <|
  (fitL setting half 19 4).stop tri_6_23
theorem tri_6_at_108_dead : TriangleDead 4 15 [108] 0 :=
  (fitL setting half 19 4).cut tri_6_33 <|
  (fitL setting half 19 4).stop tri_6_34
theorem tri_6_at_136_dead : TriangleDead 4 15 [136] 0 :=
  (fitL setting half 19 4).cut tri_6_37 <|
  (fitL setting half 19 4).stop tri_6_38
theorem tri_6_at_166_dead : TriangleDead 4 15 [166] 0 :=
  (fitL setting half 19 4).cut tri_6_43 <|
  (fitL setting half 19 4).stop tri_6_44
theorem tri_6_at_271_dead : TriangleDead 4 15 [271] 0 :=
  (fitL setting half 19 4).cut tri_6_55 <|
  (fitL setting half 19 4).stop tri_6_56
theorem tri_6_at_275_dead : TriangleDead 4 15 [275] 0 :=
  (fitL setting half 19 4).cut tri_6_58 <|
  (fitL setting half 19 4).cut tri_6_59 <|
  (fitL setting half 19 4).stop tri_6_60
theorem tri_6_at_375_dead : TriangleDead 4 15 [375] 0 :=
  (fitL setting half 19 4).cut tri_6_79 <|
  (fitL setting half 19 4).stop tri_6_80
theorem tri_6_second : SecondDead (triangleB 4 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_6_114 <|
  (goodL setting half 19 16 _).cutZ tri_6_115 <|
  (goodL setting half 19 16 _).cutZ tri_6_116 <|
  (goodL setting half 19 16 _).cutZ tri_6_117 <|
  (goodL setting half 19 16 _).cutZ tri_6_118 <|
  (goodL setting half 19 16 _).cutZ tri_6_119 <|
  (goodL setting half 19 16 _).cutZ tri_6_120 <|
  (goodL setting half 19 16 _).cutZ tri_6_121 <|
  (goodL setting half 19 16 _).cutZ tri_6_122 <|
  (goodL setting half 19 16 _).cutZ tri_6_123 <|
  (goodL setting half 19 16 _).cutZ tri_6_124 <|
  (goodL setting half 19 16 _).cutZ tri_6_125 <|
  (goodL setting half 19 16 _).cutZ tri_6_126 <|
  (goodL setting half 19 16 _).cutZ tri_6_127 <|
  (goodL setting half 19 16 _).cutZ tri_6_128 <|
  (goodL setting half 19 16 _).cutZ tri_6_129 <|
  (goodL setting half 19 16 _).cutZ tri_6_130 <|
  (goodL setting half 19 16 _).cutZ tri_6_131 <|
  (goodL setting half 19 16 _).cutZ tri_6_132 <|
  (goodL setting half 19 16 _).cutZ tri_6_133 <|
  (goodL setting half 19 16 _).cutZ tri_6_134 <|
  (goodL setting half 19 16 _).cutZ tri_6_135 <|
  (goodL setting half 19 16 _).cutZ tri_6_136 <|
  (goodL setting half 19 16 _).cutZ tri_6_137 <|
  (goodL setting half 19 16 _).cutZ tri_6_138 <|
  (goodL setting half 19 16 _).cutZ tri_6_139 <|
  (goodL setting half 19 16 _).cutZ tri_6_140 <|
  (goodL setting half 19 16 _).cutZ tri_6_141 <|
  (goodL setting half 19 16 _).cutZ tri_6_142 <|
  (goodL setting half 19 16 _).cutZ tri_6_143 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_6_144 <|
  (goodL setting half 19 16 _).cutY tri_6_145 <|
  (goodL setting half 19 16 _).cutY tri_6_146 <|
  (goodL setting half 19 16 _).cutY tri_6_147 <|
  (goodL setting half 19 16 _).cutY tri_6_148 <|
  (goodL setting half 19 16 _).cutY tri_6_149 <|
  (goodL setting half 19 16 _).cutY tri_6_150 <|
  (goodL setting half 19 16 _).cutY tri_6_151 <|
  ColdY.none
theorem tri_6 : TriangleDead 4 16 [] 0 :=
  (fitL setting half 19 4).cut tri_6_1 <|
  (fitL setting half 19 4).cut tri_6_2 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_8_dead <|
  (fitL setting half 19 4).cut tri_6_6 <|
  (fitL setting half 19 4).cut tri_6_7 <|
  (fitL setting half 19 4).cut tri_6_8 <|
  (fitL setting half 19 4).cut tri_6_9 <|
  (fitL setting half 19 4).cut tri_6_10 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_23_dead <|
  (fitL setting half 19 4).cut tri_6_14 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_37_dead <|
  (fitL setting half 19 4).cut tri_6_18 <|
  (fitL setting half 19 4).cut tri_6_19 <|
  (fitL setting half 19 4).cut tri_6_20 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_53_dead <|
  (fitL setting half 19 4).cut tri_6_24 <|
  (fitL setting half 19 4).cut tri_6_25 <|
  (fitL setting half 19 4).cut tri_6_26 <|
  (fitL setting half 19 4).cut tri_6_27 <|
  (fitL setting half 19 4).cut tri_6_28 <|
  (fitL setting half 19 4).cut tri_6_29 <|
  (fitL setting half 19 4).cut tri_6_30 <|
  (fitL setting half 19 4).cut tri_6_31 <|
  (fitL setting half 19 4).cut tri_6_32 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_108_dead <|
  (fitL setting half 19 4).cut tri_6_35 <|
  (fitL setting half 19 4).cut tri_6_36 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_136_dead <|
  (fitL setting half 19 4).cut tri_6_39 <|
  (fitL setting half 19 4).cut tri_6_40 <|
  (fitL setting half 19 4).cut tri_6_41 <|
  (fitL setting half 19 4).cut tri_6_42 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_166_dead <|
  (fitL setting half 19 4).cut tri_6_45 <|
  (fitL setting half 19 4).cut tri_6_46 <|
  (fitL setting half 19 4).cut tri_6_47 <|
  (fitL setting half 19 4).cut tri_6_48 <|
  (fitL setting half 19 4).cut tri_6_49 <|
  (fitL setting half 19 4).cut tri_6_50 <|
  (fitL setting half 19 4).cut tri_6_51 <|
  (fitL setting half 19 4).cut tri_6_52 <|
  (fitL setting half 19 4).cut tri_6_53 <|
  (fitL setting half 19 4).cut tri_6_54 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_271_dead <|
  (fitL setting half 19 4).cut tri_6_57 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_275_dead <|
  (fitL setting half 19 4).cut tri_6_61 <|
  (fitL setting half 19 4).cut tri_6_62 <|
  (fitL setting half 19 4).cut tri_6_63 <|
  (fitL setting half 19 4).cut tri_6_64 <|
  (fitL setting half 19 4).cut tri_6_65 <|
  (fitL setting half 19 4).cut tri_6_66 <|
  (fitL setting half 19 4).cut tri_6_67 <|
  (fitL setting half 19 4).cut tri_6_68 <|
  (fitL setting half 19 4).cut tri_6_69 <|
  (fitL setting half 19 4).cut tri_6_70 <|
  (fitL setting half 19 4).cut tri_6_71 <|
  (fitL setting half 19 4).cut tri_6_72 <|
  (fitL setting half 19 4).cut tri_6_73 <|
  (fitL setting half 19 4).cut tri_6_74 <|
  (fitL setting half 19 4).cut tri_6_75 <|
  (fitL setting half 19 4).cut tri_6_76 <|
  (fitL setting half 19 4).cut tri_6_77 <|
  (fitL setting half 19 4).cut tri_6_78 <|
  (fitL setting half 19 4).point (path := []) tri_6_at_375_dead <|
  (fitL setting half 19 4).cut tri_6_81 <|
  (fitL setting half 19 4).cut tri_6_82 <|
  (fitL setting half 19 4).cut tri_6_83 <|
  (fitL setting half 19 4).cut tri_6_84 <|
  (fitL setting half 19 4).cut tri_6_85 <|
  (fitL setting half 19 4).cut tri_6_86 <|
  (fitL setting half 19 4).cut tri_6_87 <|
  (fitL setting half 19 4).cut tri_6_88 <|
  (fitL setting half 19 4).cut tri_6_89 <|
  (fitL setting half 19 4).cut tri_6_90 <|
  (fitL setting half 19 4).cut tri_6_91 <|
  (fitL setting half 19 4).cut tri_6_92 <|
  (fitL setting half 19 4).cut tri_6_93 <|
  (fitL setting half 19 4).cut tri_6_94 <|
  (fitL setting half 19 4).cut tri_6_95 <|
  (fitL setting half 19 4).cut tri_6_96 <|
  (fitL setting half 19 4).cut tri_6_97 <|
  (fitL setting half 19 4).cut tri_6_98 <|
  (fitL setting half 19 4).cut tri_6_99 <|
  (fitL setting half 19 4).cut tri_6_100 <|
  (fitL setting half 19 4).cut tri_6_101 <|
  (fitL setting half 19 4).cut tri_6_102 <|
  (fitL setting half 19 4).cut tri_6_103 <|
  (fitL setting half 19 4).cut tri_6_104 <|
  (fitL setting half 19 4).cut tri_6_105 <|
  (fitL setting half 19 4).cut tri_6_106 <|
  (fitL setting half 19 4).cut tri_6_107 <|
  (fitL setting half 19 4).cut tri_6_108 <|
  (fitL setting half 19 4).cut tri_6_109 <|
  (fitL setting half 19 4).cut tri_6_110 <|
  (fitL setting half 19 4).cut tri_6_111 <|
  (fitL setting half 19 4).cut tri_6_112 <|
  (fitL setting half 19 4).cut tri_6_113 <|
  openL setting tri_6_second
theorem tri_7_at_38_dead : TriangleDead 305 15 [38] 0 :=
  (fitL setting half 19 305).cut tri_7_7 <|
  (fitL setting half 19 305).stop tri_7_8
theorem tri_7_at_201_dead : TriangleDead 305 15 [201] 0 :=
  (fitL setting half 19 305).cut tri_7_30 <|
  (fitL setting half 19 305).stop tri_7_31
theorem tri_7_second : SecondDead (triangleB 305 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_7_80 <|
  (goodL setting half 19 16 _).cutZ tri_7_81 <|
  (goodL setting half 19 16 _).cutZ tri_7_82 <|
  (goodL setting half 19 16 _).cutZ tri_7_83 <|
  (goodL setting half 19 16 _).cutZ tri_7_84 <|
  (goodL setting half 19 16 _).cutZ tri_7_85 <|
  (goodL setting half 19 16 _).cutZ tri_7_86 <|
  (goodL setting half 19 16 _).cutZ tri_7_87 <|
  (goodL setting half 19 16 _).cutZ tri_7_88 <|
  (goodL setting half 19 16 _).cutZ tri_7_89 <|
  (goodL setting half 19 16 _).cutZ tri_7_90 <|
  (goodL setting half 19 16 _).cutZ tri_7_91 <|
  (goodL setting half 19 16 _).cutZ tri_7_92 <|
  (goodL setting half 19 16 _).cutZ tri_7_93 <|
  (goodL setting half 19 16 _).cutZ tri_7_94 <|
  (goodL setting half 19 16 _).cutZ tri_7_95 <|
  (goodL setting half 19 16 _).cutZ tri_7_96 <|
  (goodL setting half 19 16 _).cutZ tri_7_97 <|
  (goodL setting half 19 16 _).cutZ tri_7_98 <|
  (goodL setting half 19 16 _).cutZ tri_7_99 <|
  (goodL setting half 19 16 _).cutZ tri_7_100 <|
  (goodL setting half 19 16 _).cutZ tri_7_101 <|
  (goodL setting half 19 16 _).cutZ tri_7_102 <|
  (goodL setting half 19 16 _).cutZ tri_7_103 <|
  (goodL setting half 19 16 _).cutZ tri_7_104 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_7_105 <|
  (goodL setting half 19 16 _).cutY tri_7_106 <|
  (goodL setting half 19 16 _).cutY tri_7_107 <|
  (goodL setting half 19 16 _).cutY tri_7_108 <|
  (goodL setting half 19 16 _).cutY tri_7_109 <|
  (goodL setting half 19 16 _).cutY tri_7_110 <|
  (goodL setting half 19 16 _).cutY tri_7_111 <|
  ColdY.none
theorem tri_7 : TriangleDead 305 16 [] 0 :=
  (fitL setting half 19 305).cut tri_7_1 <|
  (fitL setting half 19 305).cut tri_7_2 <|
  (fitL setting half 19 305).cut tri_7_3 <|
  (fitL setting half 19 305).cut tri_7_4 <|
  (fitL setting half 19 305).cut tri_7_5 <|
  (fitL setting half 19 305).cut tri_7_6 <|
  (fitL setting half 19 305).point (path := []) tri_7_at_38_dead <|
  (fitL setting half 19 305).cut tri_7_9 <|
  (fitL setting half 19 305).cut tri_7_10 <|
  (fitL setting half 19 305).cut tri_7_11 <|
  (fitL setting half 19 305).cut tri_7_12 <|
  (fitL setting half 19 305).cut tri_7_13 <|
  (fitL setting half 19 305).cut tri_7_14 <|
  (fitL setting half 19 305).cut tri_7_15 <|
  (fitL setting half 19 305).cut tri_7_16 <|
  (fitL setting half 19 305).cut tri_7_17 <|
  (fitL setting half 19 305).cut tri_7_18 <|
  (fitL setting half 19 305).cut tri_7_19 <|
  (fitL setting half 19 305).cut tri_7_20 <|
  (fitL setting half 19 305).cut tri_7_21 <|
  (fitL setting half 19 305).cut tri_7_22 <|
  (fitL setting half 19 305).cut tri_7_23 <|
  (fitL setting half 19 305).cut tri_7_24 <|
  (fitL setting half 19 305).cut tri_7_25 <|
  (fitL setting half 19 305).cut tri_7_26 <|
  (fitL setting half 19 305).cut tri_7_27 <|
  (fitL setting half 19 305).cut tri_7_28 <|
  (fitL setting half 19 305).cut tri_7_29 <|
  (fitL setting half 19 305).point (path := []) tri_7_at_201_dead <|
  (fitL setting half 19 305).cut tri_7_32 <|
  (fitL setting half 19 305).cut tri_7_33 <|
  (fitL setting half 19 305).cut tri_7_34 <|
  (fitL setting half 19 305).cut tri_7_35 <|
  (fitL setting half 19 305).cut tri_7_36 <|
  (fitL setting half 19 305).cut tri_7_37 <|
  (fitL setting half 19 305).cut tri_7_38 <|
  (fitL setting half 19 305).cut tri_7_39 <|
  (fitL setting half 19 305).cut tri_7_40 <|
  (fitL setting half 19 305).cut tri_7_41 <|
  (fitL setting half 19 305).cut tri_7_42 <|
  (fitL setting half 19 305).cut tri_7_43 <|
  (fitL setting half 19 305).cut tri_7_44 <|
  (fitL setting half 19 305).cut tri_7_45 <|
  (fitL setting half 19 305).cut tri_7_46 <|
  (fitL setting half 19 305).cut tri_7_47 <|
  (fitL setting half 19 305).cut tri_7_48 <|
  (fitL setting half 19 305).cut tri_7_49 <|
  (fitL setting half 19 305).cut tri_7_50 <|
  (fitL setting half 19 305).cut tri_7_51 <|
  (fitL setting half 19 305).cut tri_7_52 <|
  (fitL setting half 19 305).cut tri_7_53 <|
  (fitL setting half 19 305).cut tri_7_54 <|
  (fitL setting half 19 305).cut tri_7_55 <|
  (fitL setting half 19 305).cut tri_7_56 <|
  (fitL setting half 19 305).cut tri_7_57 <|
  (fitL setting half 19 305).cut tri_7_58 <|
  (fitL setting half 19 305).cut tri_7_59 <|
  (fitL setting half 19 305).cut tri_7_60 <|
  (fitL setting half 19 305).cut tri_7_61 <|
  (fitL setting half 19 305).cut tri_7_62 <|
  (fitL setting half 19 305).cut tri_7_63 <|
  (fitL setting half 19 305).cut tri_7_64 <|
  (fitL setting half 19 305).cut tri_7_65 <|
  (fitL setting half 19 305).cut tri_7_66 <|
  (fitL setting half 19 305).cut tri_7_67 <|
  (fitL setting half 19 305).cut tri_7_68 <|
  (fitL setting half 19 305).cut tri_7_69 <|
  (fitL setting half 19 305).cut tri_7_70 <|
  (fitL setting half 19 305).cut tri_7_71 <|
  (fitL setting half 19 305).cut tri_7_72 <|
  (fitL setting half 19 305).cut tri_7_73 <|
  (fitL setting half 19 305).cut tri_7_74 <|
  (fitL setting half 19 305).cut tri_7_75 <|
  (fitL setting half 19 305).cut tri_7_76 <|
  (fitL setting half 19 305).cut tri_7_77 <|
  (fitL setting half 19 305).cut tri_7_78 <|
  (fitL setting half 19 305).cut tri_7_79 <|
  openL setting tri_7_second
theorem tri_8_second : SecondDead (triangleB 114 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_8_57 <|
  (goodL setting half 19 16 _).cutZ tri_8_58 <|
  (goodL setting half 19 16 _).cutZ tri_8_59 <|
  (goodL setting half 19 16 _).cutZ tri_8_60 <|
  (goodL setting half 19 16 _).cutZ tri_8_61 <|
  (goodL setting half 19 16 _).cutZ tri_8_62 <|
  (goodL setting half 19 16 _).cutZ tri_8_63 <|
  (goodL setting half 19 16 _).cutZ tri_8_64 <|
  (goodL setting half 19 16 _).cutZ tri_8_65 <|
  (goodL setting half 19 16 _).cutZ tri_8_66 <|
  (goodL setting half 19 16 _).cutZ tri_8_67 <|
  (goodL setting half 19 16 _).cutZ tri_8_68 <|
  (goodL setting half 19 16 _).cutZ tri_8_69 <|
  (goodL setting half 19 16 _).cutZ tri_8_70 <|
  (goodL setting half 19 16 _).cutZ tri_8_71 <|
  (goodL setting half 19 16 _).cutZ tri_8_72 <|
  (goodL setting half 19 16 _).cutZ tri_8_73 <|
  (goodL setting half 19 16 _).cutZ tri_8_74 <|
  (goodL setting half 19 16 _).cutZ tri_8_75 <|
  (goodL setting half 19 16 _).cutZ tri_8_76 <|
  (goodL setting half 19 16 _).cutZ tri_8_77 <|
  (goodL setting half 19 16 _).cutZ tri_8_78 <|
  (goodL setting half 19 16 _).cutZ tri_8_79 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_8_80 <|
  (goodL setting half 19 16 _).cutY tri_8_81 <|
  (goodL setting half 19 16 _).cutY tri_8_82 <|
  (goodL setting half 19 16 _).cutY tri_8_83 <|
  (goodL setting half 19 16 _).cutY tri_8_84 <|
  (goodL setting half 19 16 _).cutY tri_8_85 <|
  ColdY.none
theorem tri_8 : TriangleDead 114 16 [] 0 :=
  (fitL setting half 19 114).cut tri_8_1 <|
  (fitL setting half 19 114).cut tri_8_2 <|
  (fitL setting half 19 114).cut tri_8_3 <|
  (fitL setting half 19 114).cut tri_8_4 <|
  (fitL setting half 19 114).cut tri_8_5 <|
  (fitL setting half 19 114).cut tri_8_6 <|
  (fitL setting half 19 114).cut tri_8_7 <|
  (fitL setting half 19 114).cut tri_8_8 <|
  (fitL setting half 19 114).cut tri_8_9 <|
  (fitL setting half 19 114).cut tri_8_10 <|
  (fitL setting half 19 114).cut tri_8_11 <|
  (fitL setting half 19 114).cut tri_8_12 <|
  (fitL setting half 19 114).cut tri_8_13 <|
  (fitL setting half 19 114).cut tri_8_14 <|
  (fitL setting half 19 114).cut tri_8_15 <|
  (fitL setting half 19 114).cut tri_8_16 <|
  (fitL setting half 19 114).cut tri_8_17 <|
  (fitL setting half 19 114).cut tri_8_18 <|
  (fitL setting half 19 114).cut tri_8_19 <|
  (fitL setting half 19 114).cut tri_8_20 <|
  (fitL setting half 19 114).cut tri_8_21 <|
  (fitL setting half 19 114).cut tri_8_22 <|
  (fitL setting half 19 114).cut tri_8_23 <|
  (fitL setting half 19 114).cut tri_8_24 <|
  (fitL setting half 19 114).cut tri_8_25 <|
  (fitL setting half 19 114).cut tri_8_26 <|
  (fitL setting half 19 114).cut tri_8_27 <|
  (fitL setting half 19 114).cut tri_8_28 <|
  (fitL setting half 19 114).cut tri_8_29 <|
  (fitL setting half 19 114).cut tri_8_30 <|
  (fitL setting half 19 114).cut tri_8_31 <|
  (fitL setting half 19 114).cut tri_8_32 <|
  (fitL setting half 19 114).cut tri_8_33 <|
  (fitL setting half 19 114).cut tri_8_34 <|
  (fitL setting half 19 114).cut tri_8_35 <|
  (fitL setting half 19 114).cut tri_8_36 <|
  (fitL setting half 19 114).cut tri_8_37 <|
  (fitL setting half 19 114).cut tri_8_38 <|
  (fitL setting half 19 114).cut tri_8_39 <|
  (fitL setting half 19 114).cut tri_8_40 <|
  (fitL setting half 19 114).cut tri_8_41 <|
  (fitL setting half 19 114).cut tri_8_42 <|
  (fitL setting half 19 114).cut tri_8_43 <|
  (fitL setting half 19 114).cut tri_8_44 <|
  (fitL setting half 19 114).cut tri_8_45 <|
  (fitL setting half 19 114).cut tri_8_46 <|
  (fitL setting half 19 114).cut tri_8_47 <|
  (fitL setting half 19 114).cut tri_8_48 <|
  (fitL setting half 19 114).cut tri_8_49 <|
  (fitL setting half 19 114).cut tri_8_50 <|
  (fitL setting half 19 114).cut tri_8_51 <|
  (fitL setting half 19 114).cut tri_8_52 <|
  (fitL setting half 19 114).cut tri_8_53 <|
  (fitL setting half 19 114).cut tri_8_54 <|
  (fitL setting half 19 114).cut tri_8_55 <|
  (fitL setting half 19 114).cut tri_8_56 <|
  openL setting tri_8_second
theorem tri_9_second : SecondDead (triangleB 41 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_9_40 <|
  (goodL setting half 19 16 _).cutZ tri_9_41 <|
  (goodL setting half 19 16 _).cutZ tri_9_42 <|
  (goodL setting half 19 16 _).cutZ tri_9_43 <|
  (goodL setting half 19 16 _).cutZ tri_9_44 <|
  (goodL setting half 19 16 _).cutZ tri_9_45 <|
  (goodL setting half 19 16 _).cutZ tri_9_46 <|
  (goodL setting half 19 16 _).cutZ tri_9_47 <|
  (goodL setting half 19 16 _).cutZ tri_9_48 <|
  (goodL setting half 19 16 _).cutZ tri_9_49 <|
  (goodL setting half 19 16 _).cutZ tri_9_50 <|
  (goodL setting half 19 16 _).cutZ tri_9_51 <|
  (goodL setting half 19 16 _).cutZ tri_9_52 <|
  (goodL setting half 19 16 _).cutZ tri_9_53 <|
  (goodL setting half 19 16 _).cutZ tri_9_54 <|
  (goodL setting half 19 16 _).cutZ tri_9_55 <|
  (goodL setting half 19 16 _).cutZ tri_9_56 <|
  (goodL setting half 19 16 _).cutZ tri_9_57 <|
  (goodL setting half 19 16 _).cutZ tri_9_58 <|
  (goodL setting half 19 16 _).cutZ tri_9_59 <|
  (goodL setting half 19 16 _).cutZ tri_9_60 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_9_61 <|
  (goodL setting half 19 16 _).cutY tri_9_62 <|
  (goodL setting half 19 16 _).cutY tri_9_63 <|
  (goodL setting half 19 16 _).cutY tri_9_64 <|
  (goodL setting half 19 16 _).cutY tri_9_65 <|
  (goodL setting half 19 16 _).cutY tri_9_66 <|
  ColdY.none
theorem tri_9 : TriangleDead 41 16 [] 0 :=
  (fitL setting half 19 41).cut tri_9_1 <|
  (fitL setting half 19 41).cut tri_9_2 <|
  (fitL setting half 19 41).cut tri_9_3 <|
  (fitL setting half 19 41).cut tri_9_4 <|
  (fitL setting half 19 41).cut tri_9_5 <|
  (fitL setting half 19 41).cut tri_9_6 <|
  (fitL setting half 19 41).cut tri_9_7 <|
  (fitL setting half 19 41).cut tri_9_8 <|
  (fitL setting half 19 41).cut tri_9_9 <|
  (fitL setting half 19 41).cut tri_9_10 <|
  (fitL setting half 19 41).cut tri_9_11 <|
  (fitL setting half 19 41).cut tri_9_12 <|
  (fitL setting half 19 41).cut tri_9_13 <|
  (fitL setting half 19 41).cut tri_9_14 <|
  (fitL setting half 19 41).cut tri_9_15 <|
  (fitL setting half 19 41).cut tri_9_16 <|
  (fitL setting half 19 41).cut tri_9_17 <|
  (fitL setting half 19 41).cut tri_9_18 <|
  (fitL setting half 19 41).cut tri_9_19 <|
  (fitL setting half 19 41).cut tri_9_20 <|
  (fitL setting half 19 41).cut tri_9_21 <|
  (fitL setting half 19 41).cut tri_9_22 <|
  (fitL setting half 19 41).cut tri_9_23 <|
  (fitL setting half 19 41).cut tri_9_24 <|
  (fitL setting half 19 41).cut tri_9_25 <|
  (fitL setting half 19 41).cut tri_9_26 <|
  (fitL setting half 19 41).cut tri_9_27 <|
  (fitL setting half 19 41).cut tri_9_28 <|
  (fitL setting half 19 41).cut tri_9_29 <|
  (fitL setting half 19 41).cut tri_9_30 <|
  (fitL setting half 19 41).cut tri_9_31 <|
  (fitL setting half 19 41).cut tri_9_32 <|
  (fitL setting half 19 41).cut tri_9_33 <|
  (fitL setting half 19 41).cut tri_9_34 <|
  (fitL setting half 19 41).cut tri_9_35 <|
  (fitL setting half 19 41).cut tri_9_36 <|
  (fitL setting half 19 41).cut tri_9_37 <|
  (fitL setting half 19 41).cut tri_9_38 <|
  (fitL setting half 19 41).cut tri_9_39 <|
  openL setting tri_9_second
theorem tri_10_second : SecondDead (triangleB 19 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_10_27 <|
  (goodL setting half 19 16 _).cutZ tri_10_28 <|
  (goodL setting half 19 16 _).cutZ tri_10_29 <|
  (goodL setting half 19 16 _).cutZ tri_10_30 <|
  (goodL setting half 19 16 _).cutZ tri_10_31 <|
  (goodL setting half 19 16 _).cutZ tri_10_32 <|
  (goodL setting half 19 16 _).cutZ tri_10_33 <|
  (goodL setting half 19 16 _).cutZ tri_10_34 <|
  (goodL setting half 19 16 _).cutZ tri_10_35 <|
  (goodL setting half 19 16 _).cutZ tri_10_36 <|
  (goodL setting half 19 16 _).cutZ tri_10_37 <|
  (goodL setting half 19 16 _).cutZ tri_10_38 <|
  (goodL setting half 19 16 _).cutZ tri_10_39 <|
  (goodL setting half 19 16 _).cutZ tri_10_40 <|
  (goodL setting half 19 16 _).cutZ tri_10_41 <|
  (goodL setting half 19 16 _).cutZ tri_10_42 <|
  (goodL setting half 19 16 _).cutZ tri_10_43 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_10_44 <|
  (goodL setting half 19 16 _).cutY tri_10_45 <|
  (goodL setting half 19 16 _).cutY tri_10_46 <|
  (goodL setting half 19 16 _).cutY tri_10_47 <|
  (goodL setting half 19 16 _).cutY tri_10_48 <|
  ColdY.none
theorem tri_10 : TriangleDead 19 16 [] 0 :=
  (fitL setting half 19 19).cut tri_10_1 <|
  (fitL setting half 19 19).cut tri_10_2 <|
  (fitL setting half 19 19).cut tri_10_3 <|
  (fitL setting half 19 19).cut tri_10_4 <|
  (fitL setting half 19 19).cut tri_10_5 <|
  (fitL setting half 19 19).cut tri_10_6 <|
  (fitL setting half 19 19).cut tri_10_7 <|
  (fitL setting half 19 19).cut tri_10_8 <|
  (fitL setting half 19 19).cut tri_10_9 <|
  (fitL setting half 19 19).cut tri_10_10 <|
  (fitL setting half 19 19).cut tri_10_11 <|
  (fitL setting half 19 19).cut tri_10_12 <|
  (fitL setting half 19 19).cut tri_10_13 <|
  (fitL setting half 19 19).cut tri_10_14 <|
  (fitL setting half 19 19).cut tri_10_15 <|
  (fitL setting half 19 19).cut tri_10_16 <|
  (fitL setting half 19 19).cut tri_10_17 <|
  (fitL setting half 19 19).cut tri_10_18 <|
  (fitL setting half 19 19).cut tri_10_19 <|
  (fitL setting half 19 19).cut tri_10_20 <|
  (fitL setting half 19 19).cut tri_10_21 <|
  (fitL setting half 19 19).cut tri_10_22 <|
  (fitL setting half 19 19).cut tri_10_23 <|
  (fitL setting half 19 19).cut tri_10_24 <|
  (fitL setting half 19 19).cut tri_10_25 <|
  (fitL setting half 19 19).cut tri_10_26 <|
  openL setting tri_10_second
theorem tri_11_second : SecondDead (triangleB 38 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_11_19 <|
  (goodL setting half 19 16 _).cutZ tri_11_20 <|
  (goodL setting half 19 16 _).cutZ tri_11_21 <|
  (goodL setting half 19 16 _).cutZ tri_11_22 <|
  (goodL setting half 19 16 _).cutZ tri_11_23 <|
  (goodL setting half 19 16 _).cutZ tri_11_24 <|
  (goodL setting half 19 16 _).cutZ tri_11_25 <|
  (goodL setting half 19 16 _).cutZ tri_11_26 <|
  (goodL setting half 19 16 _).cutZ tri_11_27 <|
  (goodL setting half 19 16 _).cutZ tri_11_28 <|
  (goodL setting half 19 16 _).cutZ tri_11_29 <|
  (goodL setting half 19 16 _).cutZ tri_11_30 <|
  (goodL setting half 19 16 _).cutZ tri_11_31 <|
  (goodL setting half 19 16 _).cutZ tri_11_32 <|
  (goodL setting half 19 16 _).cutZ tri_11_33 <|
  (goodL setting half 19 16 _).cutZ tri_11_34 <|
  (goodL setting half 19 16 _).cutZ tri_11_35 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_11_36 <|
  (goodL setting half 19 16 _).cutY tri_11_37 <|
  (goodL setting half 19 16 _).cutY tri_11_38 <|
  (goodL setting half 19 16 _).cutY tri_11_39 <|
  (goodL setting half 19 16 _).cutY tri_11_40 <|
  ColdY.none
theorem tri_11 : TriangleDead 38 16 [] 0 :=
  (fitL setting half 19 38).cut tri_11_1 <|
  (fitL setting half 19 38).cut tri_11_2 <|
  (fitL setting half 19 38).cut tri_11_3 <|
  (fitL setting half 19 38).cut tri_11_4 <|
  (fitL setting half 19 38).cut tri_11_5 <|
  (fitL setting half 19 38).cut tri_11_6 <|
  (fitL setting half 19 38).cut tri_11_7 <|
  (fitL setting half 19 38).cut tri_11_8 <|
  (fitL setting half 19 38).cut tri_11_9 <|
  (fitL setting half 19 38).cut tri_11_10 <|
  (fitL setting half 19 38).cut tri_11_11 <|
  (fitL setting half 19 38).cut tri_11_12 <|
  (fitL setting half 19 38).cut tri_11_13 <|
  (fitL setting half 19 38).cut tri_11_14 <|
  (fitL setting half 19 38).cut tri_11_15 <|
  (fitL setting half 19 38).cut tri_11_16 <|
  (fitL setting half 19 38).cut tri_11_17 <|
  (fitL setting half 19 38).cut tri_11_18 <|
  openL setting tri_11_second
theorem tri_12_second : SecondDead (triangleB 44 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_12_13 <|
  (goodL setting half 19 16 _).cutZ tri_12_14 <|
  (goodL setting half 19 16 _).cutZ tri_12_15 <|
  (goodL setting half 19 16 _).cutZ tri_12_16 <|
  (goodL setting half 19 16 _).cutZ tri_12_17 <|
  (goodL setting half 19 16 _).cutZ tri_12_18 <|
  (goodL setting half 19 16 _).cutZ tri_12_19 <|
  (goodL setting half 19 16 _).cutZ tri_12_20 <|
  (goodL setting half 19 16 _).cutZ tri_12_21 <|
  (goodL setting half 19 16 _).cutZ tri_12_22 <|
  (goodL setting half 19 16 _).cutZ tri_12_23 <|
  (goodL setting half 19 16 _).cutZ tri_12_24 <|
  (goodL setting half 19 16 _).cutZ tri_12_25 <|
  (goodL setting half 19 16 _).cutZ tri_12_26 <|
  (goodL setting half 19 16 _).cutZ tri_12_27 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_12_28 <|
  (goodL setting half 19 16 _).cutY tri_12_29 <|
  (goodL setting half 19 16 _).cutY tri_12_30 <|
  (goodL setting half 19 16 _).cutY tri_12_31 <|
  ColdY.none
theorem tri_12 : TriangleDead 44 16 [] 0 :=
  (fitL setting half 19 44).cut tri_12_1 <|
  (fitL setting half 19 44).cut tri_12_2 <|
  (fitL setting half 19 44).cut tri_12_3 <|
  (fitL setting half 19 44).cut tri_12_4 <|
  (fitL setting half 19 44).cut tri_12_5 <|
  (fitL setting half 19 44).cut tri_12_6 <|
  (fitL setting half 19 44).cut tri_12_7 <|
  (fitL setting half 19 44).cut tri_12_8 <|
  (fitL setting half 19 44).cut tri_12_9 <|
  (fitL setting half 19 44).cut tri_12_10 <|
  (fitL setting half 19 44).cut tri_12_11 <|
  (fitL setting half 19 44).cut tri_12_12 <|
  openL setting tri_12_second
theorem tri_13_second : SecondDead (triangleB 12 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_13_10 <|
  (goodL setting half 19 16 _).cutZ tri_13_11 <|
  (goodL setting half 19 16 _).cutZ tri_13_12 <|
  (goodL setting half 19 16 _).cutZ tri_13_13 <|
  (goodL setting half 19 16 _).cutZ tri_13_14 <|
  (goodL setting half 19 16 _).cutZ tri_13_15 <|
  (goodL setting half 19 16 _).cutZ tri_13_16 <|
  (goodL setting half 19 16 _).cutZ tri_13_17 <|
  (goodL setting half 19 16 _).cutZ tri_13_18 <|
  (goodL setting half 19 16 _).cutZ tri_13_19 <|
  (goodL setting half 19 16 _).cutZ tri_13_20 <|
  (goodL setting half 19 16 _).cutZ tri_13_21 <|
  (goodL setting half 19 16 _).cutZ tri_13_22 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_13_23 <|
  (goodL setting half 19 16 _).cutY tri_13_24 <|
  (goodL setting half 19 16 _).cutY tri_13_25 <|
  (goodL setting half 19 16 _).cutY tri_13_26 <|
  ColdY.none
theorem tri_13 : TriangleDead 12 16 [] 0 :=
  (fitL setting half 19 12).cut tri_13_1 <|
  (fitL setting half 19 12).cut tri_13_2 <|
  (fitL setting half 19 12).cut tri_13_3 <|
  (fitL setting half 19 12).cut tri_13_4 <|
  (fitL setting half 19 12).cut tri_13_5 <|
  (fitL setting half 19 12).cut tri_13_6 <|
  (fitL setting half 19 12).cut tri_13_7 <|
  (fitL setting half 19 12).cut tri_13_8 <|
  (fitL setting half 19 12).cut tri_13_9 <|
  openL setting tri_13_second
theorem tri_14_second : SecondDead (triangleB 35 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_14_6 <|
  (goodL setting half 19 16 _).cutZ tri_14_7 <|
  (goodL setting half 19 16 _).cutZ tri_14_8 <|
  (goodL setting half 19 16 _).cutZ tri_14_9 <|
  (goodL setting half 19 16 _).cutZ tri_14_10 <|
  (goodL setting half 19 16 _).cutZ tri_14_11 <|
  (goodL setting half 19 16 _).cutZ tri_14_12 <|
  (goodL setting half 19 16 _).cutZ tri_14_13 <|
  (goodL setting half 19 16 _).cutZ tri_14_14 <|
  (goodL setting half 19 16 _).cutZ tri_14_15 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_14_16 <|
  (goodL setting half 19 16 _).cutY tri_14_17 <|
  (goodL setting half 19 16 _).cutY tri_14_18 <|
  ColdY.none
theorem tri_14 : TriangleDead 35 16 [] 0 :=
  (fitL setting half 19 35).cut tri_14_1 <|
  (fitL setting half 19 35).cut tri_14_2 <|
  (fitL setting half 19 35).cut tri_14_3 <|
  (fitL setting half 19 35).cut tri_14_4 <|
  (fitL setting half 19 35).cut tri_14_5 <|
  openL setting tri_14_second
theorem tri_15_second : SecondDead (triangleB 147 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_15_5 <|
  (goodL setting half 19 16 _).cutZ tri_15_6 <|
  (goodL setting half 19 16 _).cutZ tri_15_7 <|
  (goodL setting half 19 16 _).cutZ tri_15_8 <|
  (goodL setting half 19 16 _).cutZ tri_15_9 <|
  (goodL setting half 19 16 _).cutZ tri_15_10 <|
  (goodL setting half 19 16 _).cutZ tri_15_11 <|
  (goodL setting half 19 16 _).cutZ tri_15_12 <|
  (goodL setting half 19 16 _).cutZ tri_15_13 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_15_14 <|
  (goodL setting half 19 16 _).cutY tri_15_15 <|
  (goodL setting half 19 16 _).cutY tri_15_16 <|
  ColdY.none
theorem tri_15 : TriangleDead 147 16 [] 0 :=
  (fitL setting half 19 147).cut tri_15_1 <|
  (fitL setting half 19 147).cut tri_15_2 <|
  (fitL setting half 19 147).cut tri_15_3 <|
  (fitL setting half 19 147).cut tri_15_4 <|
  openL setting tri_15_second
theorem tri_16_second : SecondDead (triangleB 77 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_16_3 <|
  (goodL setting half 19 16 _).cutZ tri_16_4 <|
  (goodL setting half 19 16 _).cutZ tri_16_5 <|
  (goodL setting half 19 16 _).cutZ tri_16_6 <|
  (goodL setting half 19 16 _).cutZ tri_16_7 <|
  (goodL setting half 19 16 _).cutZ tri_16_8 <|
  (goodL setting half 19 16 _).cutZ tri_16_9 <|
  (goodL setting half 19 16 _).cutZ tri_16_10 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_16_11 <|
  (goodL setting half 19 16 _).cutY tri_16_12 <|
  ColdY.none
theorem tri_16 : TriangleDead 77 16 [] 0 :=
  (fitL setting half 19 77).cut tri_16_1 <|
  (fitL setting half 19 77).cut tri_16_2 <|
  openL setting tri_16_second
theorem tri_17_second : SecondDead (triangleB 54 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_17_3 <|
  (goodL setting half 19 16 _).cutZ tri_17_4 <|
  (goodL setting half 19 16 _).cutZ tri_17_5 <|
  (goodL setting half 19 16 _).cutZ tri_17_6 <|
  (goodL setting half 19 16 _).cutZ tri_17_7 <|
  (goodL setting half 19 16 _).cutZ tri_17_8 <|
  (goodL setting half 19 16 _).cutZ tri_17_9 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_17_10 <|
  (goodL setting half 19 16 _).cutY tri_17_11 <|
  ColdY.none
theorem tri_17 : TriangleDead 54 16 [] 0 :=
  (fitL setting half 19 54).cut tri_17_1 <|
  (fitL setting half 19 54).cut tri_17_2 <|
  openL setting tri_17_second
theorem tri_18_second : SecondDead (triangleB 24 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_18_2 <|
  (goodL setting half 19 16 _).cutZ tri_18_3 <|
  (goodL setting half 19 16 _).cutZ tri_18_4 <|
  (goodL setting half 19 16 _).cutZ tri_18_5 <|
  (goodL setting half 19 16 _).cutZ tri_18_6 <|
  (goodL setting half 19 16 _).cutZ tri_18_7 <|
  (goodL setting half 19 16 _).cutZ tri_18_8 <|
  (goodL setting half 19 16 _).cutZ tri_18_9 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_18_10 <|
  (goodL setting half 19 16 _).cutY tri_18_11 <|
  (goodL setting half 19 16 _).cutY tri_18_12 <|
  ColdY.none
theorem tri_18 : TriangleDead 24 16 [] 0 :=
  (fitL setting half 19 24).cut tri_18_1 <|
  openL setting tri_18_second
theorem tri_19_second : SecondDead (triangleB 106 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_19_2 <|
  (goodL setting half 19 16 _).cutZ tri_19_3 <|
  (goodL setting half 19 16 _).cutZ tri_19_4 <|
  (goodL setting half 19 16 _).cutZ tri_19_5 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_19_6 <|
  (goodL setting half 19 16 _).cutY tri_19_7 <|
  ColdY.none
theorem tri_19 : TriangleDead 106 16 [] 0 :=
  (fitL setting half 19 106).cut tri_19_1 <|
  openL setting tri_19_second
theorem tri_20_second : SecondDead (triangleB 169 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_20_2 <|
  (goodL setting half 19 16 _).cutZ tri_20_3 <|
  (goodL setting half 19 16 _).cutZ tri_20_4 <|
  (goodL setting half 19 16 _).cutZ tri_20_5 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_20_6 <|
  ColdY.none
theorem tri_20 : TriangleDead 169 16 [] 0 :=
  (fitL setting half 19 169).cut tri_20_1 <|
  openL setting tri_20_second
theorem tri_21_second : SecondDead (triangleB 32 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_21_2 <|
  (goodL setting half 19 16 _).cutZ tri_21_3 <|
  (goodL setting half 19 16 _).cutZ tri_21_4 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_21_5 <|
  ColdY.none
theorem tri_21 : TriangleDead 32 16 [] 0 :=
  (fitL setting half 19 32).cut tri_21_1 <|
  openL setting tri_21_second
theorem tri_22_second : SecondDead (triangleB 37 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_22_2 <|
  (goodL setting half 19 16 _).cutZ tri_22_3 <|
  (goodL setting half 19 16 _).cutZ tri_22_4 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_22_5 <|
  ColdY.none
theorem tri_22 : TriangleDead 37 16 [] 0 :=
  (fitL setting half 19 37).cut tri_22_1 <|
  openL setting tri_22_second
theorem tri_23_second : SecondDead (triangleB 81 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_23_2 <|
  (goodL setting half 19 16 _).cutZ tri_23_3 <|
  (goodL setting half 19 16 _).cutZ tri_23_4 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_23_5 <|
  ColdY.none
theorem tri_23 : TriangleDead 81 16 [] 0 :=
  (fitL setting half 19 81).cut tri_23_1 <|
  openL setting tri_23_second
theorem tri_24_second : SecondDead (triangleB 27 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_24_2 <|
  (goodL setting half 19 16 _).cutZ tri_24_3 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_24_4 <|
  ColdY.none
theorem tri_24 : TriangleDead 27 16 [] 0 :=
  (fitL setting half 19 27).cut tri_24_1 <|
  openL setting tri_24_second
theorem tri_25_second : SecondDead (triangleB 49 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_25_2 <|
  (goodL setting half 19 16 _).cutZ tri_25_3 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_25_4 <|
  ColdY.none
theorem tri_25 : TriangleDead 49 16 [] 0 :=
  (fitL setting half 19 49).cut tri_25_1 <|
  openL setting tri_25_second
theorem tri_26_second : SecondDead (triangleB 26 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_26_2 <|
  (goodL setting half 19 16 _).cutZ tri_26_3 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_26_4 <|
  ColdY.none
theorem tri_26 : TriangleDead 26 16 [] 0 :=
  (fitL setting half 19 26).cut tri_26_1 <|
  openL setting tri_26_second
theorem tri_27 : TriangleDead 158 16 [] 0 :=
  (fitL setting half 19 158).cut tri_27_1 <|
  (fitL setting half 19 158).stop tri_27_2
theorem tri_28 : TriangleDead 17 16 [] 0 :=
  (fitL setting half 19 17).cut tri_28_1 <|
  (fitL setting half 19 17).stop tri_28_2
theorem tri_29 : TriangleDead 275 16 [] 0 :=
  (fitL setting half 19 275).cut tri_29_1 <|
  (fitL setting half 19 275).stop tri_29_2
theorem tri_30 : TriangleDead 252 16 [] 0 :=
  (fitL setting half 19 252).cut tri_30_1 <|
  (fitL setting half 19 252).stop tri_30_2
theorem tri_31 : TriangleDead 288 16 [] 0 :=
  (fitL setting half 19 288).cut tri_31_1 <|
  (fitL setting half 19 288).stop tri_31_2
theorem tri_32 : TriangleDead 22 16 [] 0 :=
  (fitL setting half 19 22).cut tri_32_1 <|
  (fitL setting half 19 22).stop tri_32_2
theorem tri_33 : TriangleDead 6 16 [] 0 :=
  (fitL setting half 19 6).cut tri_33_1 <|
  (fitL setting half 19 6).stop tri_33_2
theorem tri_34 : TriangleDead 59 16 [] 0 :=
  (fitL setting half 19 59).cut tri_34_1 <|
  (fitL setting half 19 59).stop tri_34_2
theorem tri_35 : TriangleDead 11 16 [] 0 :=
  (fitL setting half 19 11).cut tri_35_1 <|
  (fitL setting half 19 11).stop tri_35_2
theorem tri_36 : TriangleDead 173 16 [] 0 :=
  (fitL setting half 19 173).cut tri_36_1 <|
  (fitL setting half 19 173).stop tri_36_2
theorem tri_37 : TriangleDead 138 16 [] 0 :=
  (fitL setting half 19 138).cut tri_37_1 <|
  (fitL setting half 19 138).stop tri_37_2
theorem tri_38 : TriangleDead 73 16 [] 0 :=
  (fitL setting half 19 73).cut tri_38_1 <|
  (fitL setting half 19 73).stop tri_38_2
theorem tri_39 : TriangleDead 8 16 [] 0 :=
  (fitL setting half 19 8).cut tri_39_1 <|
  (fitL setting half 19 8).stop tri_39_2
theorem tri_40 : TriangleDead 87 16 [] 0 :=
  (fitL setting half 19 87).cut tri_40_1 <|
  (fitL setting half 19 87).stop tri_40_2
theorem tri_41 : TriangleDead 18 16 [] 0 :=
  (fitL setting half 19 18).cut tri_41_1 <|
  (fitL setting half 19 18).stop tri_41_2
theorem tri_42 : TriangleDead 2 16 [] 0 :=
  (fitL setting half 19 2).cut tri_42_1 <|
  (fitL setting half 19 2).stop tri_42_2
theorem tri_43 : TriangleDead 171 16 [] 0 :=
  (fitL setting half 19 171).cut tri_43_1 <|
  (fitL setting half 19 171).stop tri_43_2
theorem tri_44 : TriangleDead 34 16 [] 0 :=
  (fitL setting half 19 34).cut tri_44_1 <|
  (fitL setting half 19 34).stop tri_44_2
theorem tri_45 : TriangleDead 185 16 [] 0 :=
  (fitL setting half 19 185).cut tri_45_1 <|
  (fitL setting half 19 185).stop tri_45_2
theorem tri_46 : TriangleDead 193 16 [] 0 :=
  (fitL setting half 19 193).cut tri_46_1 <|
  (fitL setting half 19 193).stop tri_46_2
theorem tri_47 : TriangleDead 92 16 [] 0 :=
  (fitL setting half 19 92).cut tri_47_1 <|
  (fitL setting half 19 92).stop tri_47_2
theorem tri_48 : TriangleDead 146 16 [] 0 :=
  (fitL setting half 19 146).cut tri_48_1 <|
  (fitL setting half 19 146).stop tri_48_2
theorem tri_49 : TriangleDead 78 16 [] 0 :=
  (fitL setting half 19 78).cut tri_49_1 <|
  (fitL setting half 19 78).stop tri_49_2
theorem tri_50 : TriangleDead 39 16 [] 0 :=
  (fitL setting half 19 39).cut tri_50_1 <|
  (fitL setting half 19 39).stop tri_50_2
theorem tri_51 : TriangleDead 136 16 [] 0 :=
  (fitL setting half 19 136).cut tri_51_1 <|
  (fitL setting half 19 136).stop tri_51_2
theorem tri_52 : TriangleDead 53 16 [] 0 :=
  (fitL setting half 19 53).cut tri_52_1 <|
  (fitL setting half 19 53).stop tri_52_2

end Copies.Q1277
