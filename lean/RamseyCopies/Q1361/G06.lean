/- q = 1361: the pieces put together, part 6 of 15. -/
import RamseyCopies.Q1361.S037
import RamseyCopies.Q1361.S038
import RamseyCopies.Q1361.S039
import RamseyCopies.Q1361.S040
import RamseyCopies.Q1361.S041
import RamseyCopies.Q1361.S042

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 152 steps

theorem tri_7_at_5_dead : TriangleDead 105 14 [5] 0 :=
  (fitL setting half 18 105).cut tri_7_2 <|
  (fitL setting half 18 105).cut tri_7_3 <|
  (fitL setting half 18 105).stop tri_7_4
theorem tri_7_at_6_dead : TriangleDead 105 14 [6] 0 :=
  (fitL setting half 18 105).cut tri_7_5 <|
  (fitL setting half 18 105).cut tri_7_6 <|
  (fitL setting half 18 105).stop tri_7_7
theorem tri_7_at_14_dead : TriangleDead 105 14 [14] 0 :=
  (fitL setting half 18 105).cut tri_7_9 <|
  (fitL setting half 18 105).cut tri_7_10 <|
  (fitL setting half 18 105).cut tri_7_11 <|
  (fitL setting half 18 105).stop tri_7_12
theorem tri_7_at_15_second : SecondDead (triangleB 105 14 [15]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_16 <|
  (goodL setting half 18 14 _).cutZ tri_7_17 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_18 <|
  ColdY.none
theorem tri_7_at_15_dead : TriangleDead 105 14 [15] 0 :=
  (fitL setting half 18 105).cut tri_7_13 <|
  (fitL setting half 18 105).cut tri_7_14 <|
  (fitL setting half 18 105).cut tri_7_15 <|
  openL setting tri_7_at_15_second
theorem tri_7_at_16_dead : TriangleDead 105 14 [16] 0 :=
  (fitL setting half 18 105).cut tri_7_19 <|
  (fitL setting half 18 105).cut tri_7_20 <|
  (fitL setting half 18 105).stop tri_7_21
theorem tri_7_at_24_dead : TriangleDead 105 14 [24] 0 :=
  (fitL setting half 18 105).cut tri_7_23 <|
  (fitL setting half 18 105).cut tri_7_24 <|
  (fitL setting half 18 105).cut tri_7_25 <|
  (fitL setting half 18 105).stop tri_7_26
theorem tri_7_at_31_dead : TriangleDead 105 14 [31] 0 :=
  (fitL setting half 18 105).cut tri_7_28 <|
  (fitL setting half 18 105).cut tri_7_29 <|
  (fitL setting half 18 105).stop tri_7_30
theorem tri_7_at_34_dead : TriangleDead 105 14 [34] 0 :=
  (fitL setting half 18 105).cut tri_7_32 <|
  (fitL setting half 18 105).cut tri_7_33 <|
  (fitL setting half 18 105).stop tri_7_34
theorem tri_7_at_35_dead : TriangleDead 105 14 [35] 0 :=
  (fitL setting half 18 105).cut tri_7_35 <|
  (fitL setting half 18 105).cut tri_7_36 <|
  (fitL setting half 18 105).stop tri_7_37
theorem tri_7_at_44_dead : TriangleDead 105 14 [44] 0 :=
  (fitL setting half 18 105).cut tri_7_39 <|
  (fitL setting half 18 105).cut tri_7_40 <|
  (fitL setting half 18 105).stop tri_7_41
theorem tri_7_at_52_dead : TriangleDead 105 14 [52] 0 :=
  (fitL setting half 18 105).cut tri_7_43 <|
  (fitL setting half 18 105).cut tri_7_44 <|
  (fitL setting half 18 105).stop tri_7_45
theorem tri_7_at_53_dead : TriangleDead 105 14 [53] 0 :=
  (fitL setting half 18 105).cut tri_7_46 <|
  (fitL setting half 18 105).cut tri_7_47 <|
  (fitL setting half 18 105).stop tri_7_48
theorem tri_7_at_61_dead : TriangleDead 105 14 [61] 0 :=
  (fitL setting half 18 105).cut tri_7_50 <|
  (fitL setting half 18 105).cut tri_7_51 <|
  (fitL setting half 18 105).stop tri_7_52
theorem tri_7_at_70_dead : TriangleDead 105 14 [70] 0 :=
  (fitL setting half 18 105).cut tri_7_54 <|
  (fitL setting half 18 105).cut tri_7_55 <|
  (fitL setting half 18 105).stop tri_7_56
theorem tri_7_at_71_dead : TriangleDead 105 14 [71] 0 :=
  (fitL setting half 18 105).cut tri_7_57 <|
  (fitL setting half 18 105).cut tri_7_58 <|
  (fitL setting half 18 105).stop tri_7_59
theorem tri_7_at_74_dead : TriangleDead 105 14 [74] 0 :=
  (fitL setting half 18 105).cut tri_7_61 <|
  (fitL setting half 18 105).cut tri_7_62 <|
  (fitL setting half 18 105).stop tri_7_63
theorem tri_7_at_81_dead : TriangleDead 105 14 [81] 0 :=
  (fitL setting half 18 105).cut tri_7_65 <|
  (fitL setting half 18 105).cut tri_7_66 <|
  (fitL setting half 18 105).stop tri_7_67
theorem tri_7_at_89_dead : TriangleDead 105 14 [89] 0 :=
  (fitL setting half 18 105).cut tri_7_69 <|
  (fitL setting half 18 105).cut tri_7_70 <|
  (fitL setting half 18 105).stop tri_7_71
theorem tri_7_at_90_dead : TriangleDead 105 14 [90] 0 :=
  (fitL setting half 18 105).cut tri_7_72 <|
  (fitL setting half 18 105).cut tri_7_73 <|
  (fitL setting half 18 105).stop tri_7_74
theorem tri_7_at_91_dead : TriangleDead 105 14 [91] 0 :=
  (fitL setting half 18 105).cut tri_7_75 <|
  (fitL setting half 18 105).cut tri_7_76 <|
  (fitL setting half 18 105).stop tri_7_77
theorem tri_7_at_99_dead : TriangleDead 105 14 [99] 0 :=
  (fitL setting half 18 105).cut tri_7_79 <|
  (fitL setting half 18 105).cut tri_7_80 <|
  (fitL setting half 18 105).stop tri_7_81
theorem tri_7_at_100_dead : TriangleDead 105 14 [100] 0 :=
  (fitL setting half 18 105).cut tri_7_82 <|
  (fitL setting half 18 105).cut tri_7_83 <|
  (fitL setting half 18 105).stop tri_7_84
theorem tri_7_at_101_second : SecondDead (triangleB 105 14 [101]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_87 <|
  (goodL setting half 18 14 _).cutZ tri_7_88 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_89 <|
  ColdY.none
theorem tri_7_at_101_dead : TriangleDead 105 14 [101] 0 :=
  (fitL setting half 18 105).cut tri_7_85 <|
  (fitL setting half 18 105).cut tri_7_86 <|
  openL setting tri_7_at_101_second
theorem tri_7_at_104_dead : TriangleDead 105 14 [104] 0 :=
  (fitL setting half 18 105).cut tri_7_91 <|
  (fitL setting half 18 105).cut tri_7_92 <|
  (fitL setting half 18 105).stop tri_7_93
theorem tri_7_at_106_dead : TriangleDead 105 14 [106] 0 :=
  (fitL setting half 18 105).cut tri_7_95 <|
  (fitL setting half 18 105).cut tri_7_96 <|
  (fitL setting half 18 105).stop tri_7_97
theorem tri_7_at_107_dead : TriangleDead 105 14 [107] 0 :=
  (fitL setting half 18 105).cut tri_7_98 <|
  (fitL setting half 18 105).cut tri_7_99 <|
  (fitL setting half 18 105).stop tri_7_100
theorem tri_7_at_117_dead : TriangleDead 105 14 [117] 0 :=
  (fitL setting half 18 105).cut tri_7_102 <|
  (fitL setting half 18 105).cut tri_7_103 <|
  (fitL setting half 18 105).stop tri_7_104
theorem tri_7_at_120_dead : TriangleDead 105 14 [120] 0 :=
  (fitL setting half 18 105).cut tri_7_106 <|
  (fitL setting half 18 105).stop tri_7_107
theorem tri_7_at_124_dead : TriangleDead 105 14 [124] 0 :=
  (fitL setting half 18 105).cut tri_7_109 <|
  (fitL setting half 18 105).cut tri_7_110 <|
  (fitL setting half 18 105).stop tri_7_111
theorem tri_7_at_138_dead : TriangleDead 105 14 [138] 0 :=
  (fitL setting half 18 105).cut tri_7_113 <|
  (fitL setting half 18 105).cut tri_7_114 <|
  (fitL setting half 18 105).stop tri_7_115
theorem tri_7_at_143_dead : TriangleDead 105 14 [143] 0 :=
  (fitL setting half 18 105).cut tri_7_117 <|
  (fitL setting half 18 105).stop tri_7_118
theorem tri_7_at_155_dead : TriangleDead 105 14 [155] 0 :=
  (fitL setting half 18 105).cut tri_7_120 <|
  (fitL setting half 18 105).cut tri_7_121 <|
  (fitL setting half 18 105).stop tri_7_122
theorem tri_7_at_179_dead : TriangleDead 105 14 [179] 0 :=
  (fitL setting half 18 105).cut tri_7_124 <|
  (fitL setting half 18 105).cut tri_7_125 <|
  (fitL setting half 18 105).stop tri_7_126
theorem tri_7_at_180_dead : TriangleDead 105 14 [180] 0 :=
  (fitL setting half 18 105).cut tri_7_127 <|
  (fitL setting half 18 105).cut tri_7_128 <|
  (fitL setting half 18 105).stop tri_7_129
theorem tri_7_at_186_dead : TriangleDead 105 14 [186] 0 :=
  (fitL setting half 18 105).cut tri_7_131 <|
  (fitL setting half 18 105).stop tri_7_132
theorem tri_7_at_191_dead : TriangleDead 105 14 [191] 0 :=
  (fitL setting half 18 105).cut tri_7_134 <|
  (fitL setting half 18 105).stop tri_7_135
theorem tri_7_at_196_dead : TriangleDead 105 14 [196] 0 :=
  (fitL setting half 18 105).cut tri_7_137 <|
  (fitL setting half 18 105).cut tri_7_138 <|
  (fitL setting half 18 105).stop tri_7_139
theorem tri_7_at_212_dead : TriangleDead 105 14 [212] 0 :=
  (fitL setting half 18 105).cut tri_7_141 <|
  (fitL setting half 18 105).cut tri_7_142 <|
  (fitL setting half 18 105).stop tri_7_143
theorem tri_7_at_216_dead : TriangleDead 105 14 [216] 0 :=
  (fitL setting half 18 105).cut tri_7_145 <|
  (fitL setting half 18 105).cut tri_7_146 <|
  (fitL setting half 18 105).stop tri_7_147
theorem tri_7_at_219_dead : TriangleDead 105 14 [219] 0 :=
  (fitL setting half 18 105).cut tri_7_149 <|
  (fitL setting half 18 105).stop tri_7_150
theorem tri_7_at_227_dead : TriangleDead 105 14 [227] 0 :=
  (fitL setting half 18 105).cut tri_7_152 <|
  (fitL setting half 18 105).stop tri_7_153
theorem tri_7_at_230_dead : TriangleDead 105 14 [230] 0 :=
  (fitL setting half 18 105).cut tri_7_155 <|
  (fitL setting half 18 105).cut tri_7_156 <|
  (fitL setting half 18 105).stop tri_7_157
theorem tri_7_at_248_dead : TriangleDead 105 14 [248] 0 :=
  (fitL setting half 18 105).cut tri_7_159 <|
  (fitL setting half 18 105).cut tri_7_160 <|
  (fitL setting half 18 105).stop tri_7_161
theorem tri_7_at_270_dead : TriangleDead 105 14 [270] 0 :=
  (fitL setting half 18 105).cut tri_7_163 <|
  (fitL setting half 18 105).cut tri_7_164 <|
  (fitL setting half 18 105).stop tri_7_165
theorem tri_7_at_272_dead : TriangleDead 105 14 [272] 0 :=
  (fitL setting half 18 105).cut tri_7_167 <|
  (fitL setting half 18 105).stop tri_7_168
theorem tri_7_at_279_dead : TriangleDead 105 14 [279] 0 :=
  (fitL setting half 18 105).cut tri_7_170 <|
  (fitL setting half 18 105).stop tri_7_171
theorem tri_7_at_291_dead : TriangleDead 105 14 [291] 0 :=
  (fitL setting half 18 105).cut tri_7_173 <|
  (fitL setting half 18 105).stop tri_7_174
theorem tri_7_at_293_dead : TriangleDead 105 14 [293] 0 :=
  (fitL setting half 18 105).cut tri_7_176 <|
  (fitL setting half 18 105).stop tri_7_177
theorem tri_7_at_299_second : SecondDead (triangleB 105 14 [299]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_181 <|
  (goodL setting half 18 14 _).cutZ tri_7_182 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_183 <|
  ColdY.none
theorem tri_7_at_299_dead : TriangleDead 105 14 [299] 0 :=
  (fitL setting half 18 105).cut tri_7_179 <|
  (fitL setting half 18 105).cut tri_7_180 <|
  openL setting tri_7_at_299_second
theorem tri_7_at_313_second : SecondDead (triangleB 105 14 [313]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_187 <|
  (goodL setting half 18 14 _).cutZ tri_7_188 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_189 <|
  ColdY.none
theorem tri_7_at_313_dead : TriangleDead 105 14 [313] 0 :=
  (fitL setting half 18 105).cut tri_7_185 <|
  (fitL setting half 18 105).cut tri_7_186 <|
  openL setting tri_7_at_313_second
theorem tri_7_at_321_dead : TriangleDead 105 14 [321] 0 :=
  (fitL setting half 18 105).cut tri_7_191 <|
  (fitL setting half 18 105).stop tri_7_192
theorem tri_7_at_338_dead : TriangleDead 105 14 [338] 0 :=
  (fitL setting half 18 105).cut tri_7_194 <|
  (fitL setting half 18 105).stop tri_7_195
theorem tri_7_at_359_dead : TriangleDead 105 14 [359] 0 :=
  (fitL setting half 18 105).cut tri_7_199 <|
  (fitL setting half 18 105).stop tri_7_200
theorem tri_7_at_365_dead : TriangleDead 105 14 [365] 0 :=
  (fitL setting half 18 105).cut tri_7_202 <|
  (fitL setting half 18 105).stop tri_7_203
theorem tri_7_at_366_second : SecondDead (triangleB 105 14 [366]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_205 <|
  (goodL setting half 18 14 _).cutZ tri_7_206 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_207 <|
  ColdY.none
theorem tri_7_at_366_dead : TriangleDead 105 14 [366] 0 :=
  (fitL setting half 18 105).cut tri_7_204 <|
  openL setting tri_7_at_366_second
theorem tri_7_at_368_second : SecondDead (triangleB 105 14 [368]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_211 <|
  (goodL setting half 18 14 _).cutZ tri_7_212 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_213 <|
  ColdY.none
theorem tri_7_at_368_dead : TriangleDead 105 14 [368] 0 :=
  (fitL setting half 18 105).cut tri_7_209 <|
  (fitL setting half 18 105).cut tri_7_210 <|
  openL setting tri_7_at_368_second
theorem tri_7_at_379_second : SecondDead (triangleB 105 14 [379]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_217 <|
  (goodL setting half 18 14 _).cutZ tri_7_218 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_219 <|
  ColdY.none
theorem tri_7_at_379_dead : TriangleDead 105 14 [379] 0 :=
  (fitL setting half 18 105).cut tri_7_215 <|
  (fitL setting half 18 105).cut tri_7_216 <|
  openL setting tri_7_at_379_second
theorem tri_7_at_387_dead : TriangleDead 105 14 [387] 0 :=
  (fitL setting half 18 105).cut tri_7_221 <|
  (fitL setting half 18 105).stop tri_7_222
theorem tri_7_at_390_dead : TriangleDead 105 14 [390] 0 :=
  (fitL setting half 18 105).cut tri_7_224 <|
  (fitL setting half 18 105).stop tri_7_225
theorem tri_7_at_401_dead : TriangleDead 105 14 [401] 0 :=
  (fitL setting half 18 105).cut tri_7_228 <|
  (fitL setting half 18 105).stop tri_7_229
theorem tri_7_at_410_dead : TriangleDead 105 14 [410] 0 :=
  (fitL setting half 18 105).cut tri_7_231 <|
  (fitL setting half 18 105).stop tri_7_232
theorem tri_7_at_464_second : SecondDead (triangleB 105 14 [464]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_239 <|
  (goodL setting half 18 14 _).cutZ tri_7_240 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_241 <|
  ColdY.none
theorem tri_7_at_464_dead : TriangleDead 105 14 [464] 0 :=
  (fitL setting half 18 105).cut tri_7_238 <|
  openL setting tri_7_at_464_second
theorem tri_7_at_500_dead : TriangleDead 105 14 [500] 0 :=
  (fitL setting half 18 105).cut tri_7_246 <|
  (fitL setting half 18 105).stop tri_7_247
theorem tri_7_at_511_second : SecondDead (triangleB 105 14 [511]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_250 <|
  (goodL setting half 18 14 _).cutZ tri_7_251 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_252 <|
  ColdY.none
theorem tri_7_at_511_dead : TriangleDead 105 14 [511] 0 :=
  (fitL setting half 18 105).cut tri_7_249 <|
  openL setting tri_7_at_511_second
theorem tri_7_at_513_second : SecondDead (triangleB 105 14 [513]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_255 <|
  (goodL setting half 18 14 _).cutZ tri_7_256 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_257 <|
  ColdY.none
theorem tri_7_at_513_dead : TriangleDead 105 14 [513] 0 :=
  (fitL setting half 18 105).cut tri_7_254 <|
  openL setting tri_7_at_513_second
theorem tri_7_at_524_second : SecondDead (triangleB 105 14 [524]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_260 <|
  (goodL setting half 18 14 _).cutZ tri_7_261 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_262 <|
  ColdY.none
theorem tri_7_at_524_dead : TriangleDead 105 14 [524] 0 :=
  (fitL setting half 18 105).cut tri_7_259 <|
  openL setting tri_7_at_524_second
theorem tri_7_at_573_second : SecondDead (triangleB 105 14 [573]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_270 <|
  (goodL setting half 18 14 _).cutZ tri_7_271 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_272 <|
  ColdY.none
theorem tri_7_at_573_dead : TriangleDead 105 14 [573] 0 :=
  (fitL setting half 18 105).cut tri_7_269 <|
  openL setting tri_7_at_573_second
theorem tri_7_at_591_second : SecondDead (triangleB 105 14 [591]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_275 <|
  (goodL setting half 18 14 _).cutZ tri_7_276 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_277 <|
  ColdY.none
theorem tri_7_at_591_dead : TriangleDead 105 14 [591] 0 :=
  (fitL setting half 18 105).cut tri_7_274 <|
  openL setting tri_7_at_591_second
theorem tri_7_at_642_second : SecondDead (triangleB 105 14 [642]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_7_285 <|
  (goodL setting half 18 14 _).cutZ tri_7_286 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_7_287 <|
  ColdY.none
theorem tri_7_at_642_dead : TriangleDead 105 14 [642] 0 :=
  (fitL setting half 18 105).cut tri_7_284 <|
  openL setting tri_7_at_642_second
theorem tri_7_second : SecondDead (triangleB 105 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_7_294 <|
  (goodL setting half 18 15 _).cutZ tri_7_295 <|
  (goodL setting half 18 15 _).cutZ tri_7_296 <|
  (goodL setting half 18 15 _).cutZ tri_7_297 <|
  (goodL setting half 18 15 _).cutZ tri_7_298 <|
  (goodL setting half 18 15 _).cutZ tri_7_299 <|
  (goodL setting half 18 15 _).cutZ tri_7_300 <|
  (goodL setting half 18 15 _).cutZ tri_7_301 <|
  (goodL setting half 18 15 _).cutZ tri_7_302 <|
  (goodL setting half 18 15 _).cutZ tri_7_303 <|
  (goodL setting half 18 15 _).cutZ tri_7_304 <|
  (goodL setting half 18 15 _).cutZ tri_7_305 <|
  (goodL setting half 18 15 _).cutZ tri_7_306 <|
  (goodL setting half 18 15 _).cutZ tri_7_307 <|
  (goodL setting half 18 15 _).cutZ tri_7_308 <|
  (goodL setting half 18 15 _).cutZ tri_7_309 <|
  (goodL setting half 18 15 _).cutZ tri_7_310 <|
  (goodL setting half 18 15 _).cutZ tri_7_311 <|
  (goodL setting half 18 15 _).cutZ tri_7_312 <|
  (goodL setting half 18 15 _).cutZ tri_7_313 <|
  (goodL setting half 18 15 _).cutZ tri_7_314 <|
  (goodL setting half 18 15 _).cutZ tri_7_315 <|
  (goodL setting half 18 15 _).cutZ tri_7_316 <|
  (goodL setting half 18 15 _).cutZ tri_7_317 <|
  (goodL setting half 18 15 _).cutZ tri_7_318 <|
  (goodL setting half 18 15 _).cutZ tri_7_319 <|
  (goodL setting half 18 15 _).cutZ tri_7_320 <|
  (goodL setting half 18 15 _).cutZ tri_7_321 <|
  (goodL setting half 18 15 _).cutZ tri_7_322 <|
  (goodL setting half 18 15 _).cutZ tri_7_323 <|
  (goodL setting half 18 15 _).cutZ tri_7_324 <|
  (goodL setting half 18 15 _).cutZ tri_7_325 <|
  (goodL setting half 18 15 _).cutZ tri_7_326 <|
  (goodL setting half 18 15 _).cutZ tri_7_327 <|
  (goodL setting half 18 15 _).cutZ tri_7_328 <|
  (goodL setting half 18 15 _).cutZ tri_7_329 <|
  (goodL setting half 18 15 _).cutZ tri_7_330 <|
  (goodL setting half 18 15 _).cutZ tri_7_331 <|
  (goodL setting half 18 15 _).cutZ tri_7_332 <|
  (goodL setting half 18 15 _).cutZ tri_7_333 <|
  (goodL setting half 18 15 _).cutZ tri_7_334 <|
  (goodL setting half 18 15 _).cutZ tri_7_335 <|
  (goodL setting half 18 15 _).cutZ tri_7_336 <|
  (goodL setting half 18 15 _).cutZ tri_7_337 <|
  (goodL setting half 18 15 _).cutZ tri_7_338 <|
  (goodL setting half 18 15 _).cutZ tri_7_339 <|
  (goodL setting half 18 15 _).cutZ tri_7_340 <|
  (goodL setting half 18 15 _).cutZ tri_7_341 <|
  (goodL setting half 18 15 _).cutZ tri_7_342 <|
  (goodL setting half 18 15 _).cutZ tri_7_343 <|
  (goodL setting half 18 15 _).cutZ tri_7_344 <|
  (goodL setting half 18 15 _).cutZ tri_7_345 <|
  (goodL setting half 18 15 _).cutZ tri_7_346 <|
  (goodL setting half 18 15 _).cutZ tri_7_347 <|
  (goodL setting half 18 15 _).cutZ tri_7_348 <|
  (goodL setting half 18 15 _).cutZ tri_7_349 <|
  (goodL setting half 18 15 _).cutZ tri_7_350 <|
  (goodL setting half 18 15 _).cutZ tri_7_351 <|
  (goodL setting half 18 15 _).cutZ tri_7_352 <|
  (goodL setting half 18 15 _).cutZ tri_7_353 <|
  (goodL setting half 18 15 _).cutZ tri_7_354 <|
  (goodL setting half 18 15 _).cutZ tri_7_355 <|
  (goodL setting half 18 15 _).cutZ tri_7_356 <|
  (goodL setting half 18 15 _).cutZ tri_7_357 <|
  (goodL setting half 18 15 _).cutZ tri_7_358 <|
  (goodL setting half 18 15 _).cutZ tri_7_359 <|
  (goodL setting half 18 15 _).cutZ tri_7_360 <|
  (goodL setting half 18 15 _).cutZ tri_7_361 <|
  (goodL setting half 18 15 _).cutZ tri_7_362 <|
  (goodL setting half 18 15 _).cutZ tri_7_363 <|
  (goodL setting half 18 15 _).cutZ tri_7_364 <|
  (goodL setting half 18 15 _).cutZ tri_7_365 <|
  (goodL setting half 18 15 _).cutZ tri_7_366 <|
  (goodL setting half 18 15 _).cutZ tri_7_367 <|
  (goodL setting half 18 15 _).cutZ tri_7_368 <|
  (goodL setting half 18 15 _).cutZ tri_7_369 <|
  (goodL setting half 18 15 _).cutZ tri_7_370 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_7_371 <|
  (goodL setting half 18 15 _).cutY tri_7_372 <|
  (goodL setting half 18 15 _).cutY tri_7_373 <|
  (goodL setting half 18 15 _).cutY tri_7_374 <|
  (goodL setting half 18 15 _).cutY tri_7_375 <|
  (goodL setting half 18 15 _).cutY tri_7_376 <|
  (goodL setting half 18 15 _).cutY tri_7_377 <|
  (goodL setting half 18 15 _).cutY tri_7_378 <|
  (goodL setting half 18 15 _).cutY tri_7_379 <|
  (goodL setting half 18 15 _).cutY tri_7_380 <|
  (goodL setting half 18 15 _).cutY tri_7_381 <|
  (goodL setting half 18 15 _).cutY tri_7_382 <|
  (goodL setting half 18 15 _).cutY tri_7_383 <|
  (goodL setting half 18 15 _).cutY tri_7_384 <|
  (goodL setting half 18 15 _).cutY tri_7_385 <|
  (goodL setting half 18 15 _).cutY tri_7_386 <|
  (goodL setting half 18 15 _).cutY tri_7_387 <|
  (goodL setting half 18 15 _).cutY tri_7_388 <|
  (goodL setting half 18 15 _).cutY tri_7_389 <|
  (goodL setting half 18 15 _).cutY tri_7_390 <|
  (goodL setting half 18 15 _).cutY tri_7_391 <|
  ColdY.none
theorem tri_7 : TriangleDead 105 15 [] 0 :=
  (fitL setting half 18 105).cut tri_7_1 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_5_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_6_dead <|
  (fitL setting half 18 105).cut tri_7_8 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_14_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_15_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_16_dead <|
  (fitL setting half 18 105).cut tri_7_22 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_24_dead <|
  (fitL setting half 18 105).cut tri_7_27 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_31_dead <|
  (fitL setting half 18 105).cut tri_7_31 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_34_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_35_dead <|
  (fitL setting half 18 105).cut tri_7_38 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_44_dead <|
  (fitL setting half 18 105).cut tri_7_42 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_52_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_53_dead <|
  (fitL setting half 18 105).cut tri_7_49 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_61_dead <|
  (fitL setting half 18 105).cut tri_7_53 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_70_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_71_dead <|
  (fitL setting half 18 105).cut tri_7_60 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_74_dead <|
  (fitL setting half 18 105).cut tri_7_64 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_81_dead <|
  (fitL setting half 18 105).cut tri_7_68 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_89_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_90_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_91_dead <|
  (fitL setting half 18 105).cut tri_7_78 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_99_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_100_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_101_dead <|
  (fitL setting half 18 105).cut tri_7_90 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_104_dead <|
  (fitL setting half 18 105).cut tri_7_94 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_106_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_107_dead <|
  (fitL setting half 18 105).cut tri_7_101 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_117_dead <|
  (fitL setting half 18 105).cut tri_7_105 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_120_dead <|
  (fitL setting half 18 105).cut tri_7_108 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_124_dead <|
  (fitL setting half 18 105).cut tri_7_112 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_138_dead <|
  (fitL setting half 18 105).cut tri_7_116 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_143_dead <|
  (fitL setting half 18 105).cut tri_7_119 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_155_dead <|
  (fitL setting half 18 105).cut tri_7_123 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_179_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_180_dead <|
  (fitL setting half 18 105).cut tri_7_130 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_186_dead <|
  (fitL setting half 18 105).cut tri_7_133 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_191_dead <|
  (fitL setting half 18 105).cut tri_7_136 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_196_dead <|
  (fitL setting half 18 105).cut tri_7_140 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_212_dead <|
  (fitL setting half 18 105).cut tri_7_144 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_216_dead <|
  (fitL setting half 18 105).cut tri_7_148 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_219_dead <|
  (fitL setting half 18 105).cut tri_7_151 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_227_dead <|
  (fitL setting half 18 105).cut tri_7_154 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_230_dead <|
  (fitL setting half 18 105).cut tri_7_158 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_248_dead <|
  (fitL setting half 18 105).cut tri_7_162 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_270_dead <|
  (fitL setting half 18 105).cut tri_7_166 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_272_dead <|
  (fitL setting half 18 105).cut tri_7_169 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_279_dead <|
  (fitL setting half 18 105).cut tri_7_172 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_291_dead <|
  (fitL setting half 18 105).cut tri_7_175 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_293_dead <|
  (fitL setting half 18 105).cut tri_7_178 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_299_dead <|
  (fitL setting half 18 105).cut tri_7_184 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_313_dead <|
  (fitL setting half 18 105).cut tri_7_190 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_321_dead <|
  (fitL setting half 18 105).cut tri_7_193 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_338_dead <|
  (fitL setting half 18 105).cut tri_7_196 <|
  (fitL setting half 18 105).cut tri_7_197 <|
  (fitL setting half 18 105).cut tri_7_198 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_359_dead <|
  (fitL setting half 18 105).cut tri_7_201 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_365_dead <|
  (fitL setting half 18 105).point (path := []) tri_7_at_366_dead <|
  (fitL setting half 18 105).cut tri_7_208 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_368_dead <|
  (fitL setting half 18 105).cut tri_7_214 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_379_dead <|
  (fitL setting half 18 105).cut tri_7_220 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_387_dead <|
  (fitL setting half 18 105).cut tri_7_223 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_390_dead <|
  (fitL setting half 18 105).cut tri_7_226 <|
  (fitL setting half 18 105).cut tri_7_227 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_401_dead <|
  (fitL setting half 18 105).cut tri_7_230 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_410_dead <|
  (fitL setting half 18 105).cut tri_7_233 <|
  (fitL setting half 18 105).cut tri_7_234 <|
  (fitL setting half 18 105).cut tri_7_235 <|
  (fitL setting half 18 105).cut tri_7_236 <|
  (fitL setting half 18 105).cut tri_7_237 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_464_dead <|
  (fitL setting half 18 105).cut tri_7_242 <|
  (fitL setting half 18 105).cut tri_7_243 <|
  (fitL setting half 18 105).cut tri_7_244 <|
  (fitL setting half 18 105).cut tri_7_245 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_500_dead <|
  (fitL setting half 18 105).cut tri_7_248 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_511_dead <|
  (fitL setting half 18 105).cut tri_7_253 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_513_dead <|
  (fitL setting half 18 105).cut tri_7_258 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_524_dead <|
  (fitL setting half 18 105).cut tri_7_263 <|
  (fitL setting half 18 105).cut tri_7_264 <|
  (fitL setting half 18 105).cut tri_7_265 <|
  (fitL setting half 18 105).cut tri_7_266 <|
  (fitL setting half 18 105).cut tri_7_267 <|
  (fitL setting half 18 105).cut tri_7_268 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_573_dead <|
  (fitL setting half 18 105).cut tri_7_273 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_591_dead <|
  (fitL setting half 18 105).cut tri_7_278 <|
  (fitL setting half 18 105).cut tri_7_279 <|
  (fitL setting half 18 105).cut tri_7_280 <|
  (fitL setting half 18 105).cut tri_7_281 <|
  (fitL setting half 18 105).cut tri_7_282 <|
  (fitL setting half 18 105).cut tri_7_283 <|
  (fitL setting half 18 105).point (path := []) tri_7_at_642_dead <|
  (fitL setting half 18 105).cut tri_7_288 <|
  (fitL setting half 18 105).cut tri_7_289 <|
  (fitL setting half 18 105).cut tri_7_290 <|
  (fitL setting half 18 105).cut tri_7_291 <|
  (fitL setting half 18 105).cut tri_7_292 <|
  (fitL setting half 18 105).cut tri_7_293 <|
  openL setting tri_7_second
theorem tri_8_at_2_dead : TriangleDead 12 14 [2] 0 :=
  (fitL setting half 18 12).cut tri_8_2 <|
  (fitL setting half 18 12).cut tri_8_3 <|
  (fitL setting half 18 12).stop tri_8_4
theorem tri_8_at_5_dead : TriangleDead 12 14 [5] 0 :=
  (fitL setting half 18 12).cut tri_8_6 <|
  (fitL setting half 18 12).cut tri_8_7 <|
  (fitL setting half 18 12).stop tri_8_8
theorem tri_8_at_6_dead : TriangleDead 12 14 [6] 0 :=
  (fitL setting half 18 12).cut tri_8_9 <|
  (fitL setting half 18 12).stop tri_8_10
theorem tri_8_at_7_dead : TriangleDead 12 14 [7] 0 :=
  (fitL setting half 18 12).cut tri_8_11 <|
  (fitL setting half 18 12).cut tri_8_12 <|
  (fitL setting half 18 12).stop tri_8_13
theorem tri_8_at_10_dead : TriangleDead 12 14 [10] 0 :=
  (fitL setting half 18 12).cut tri_8_15 <|
  (fitL setting half 18 12).cut tri_8_16 <|
  (fitL setting half 18 12).stop tri_8_17
theorem tri_8_at_11_dead : TriangleDead 12 14 [11] 0 :=
  (fitL setting half 18 12).cut tri_8_18 <|
  (fitL setting half 18 12).cut tri_8_19 <|
  (fitL setting half 18 12).stop tri_8_20
theorem tri_8_at_16_dead : TriangleDead 12 14 [16] 0 :=
  (fitL setting half 18 12).cut tri_8_22 <|
  (fitL setting half 18 12).cut tri_8_23 <|
  (fitL setting half 18 12).stop tri_8_24
theorem tri_8_at_23_dead : TriangleDead 12 14 [23] 0 :=
  (fitL setting half 18 12).cut tri_8_26 <|
  (fitL setting half 18 12).cut tri_8_27 <|
  (fitL setting half 18 12).cut tri_8_28 <|
  (fitL setting half 18 12).stop tri_8_29
theorem tri_8_at_24_dead : TriangleDead 12 14 [24] 0 :=
  (fitL setting half 18 12).cut tri_8_30 <|
  (fitL setting half 18 12).cut tri_8_31 <|
  (fitL setting half 18 12).stop tri_8_32
theorem tri_8_at_26_dead : TriangleDead 12 14 [26] 0 :=
  (fitL setting half 18 12).cut tri_8_34 <|
  (fitL setting half 18 12).stop tri_8_35
theorem tri_8_at_30_dead : TriangleDead 12 14 [30] 0 :=
  (fitL setting half 18 12).cut tri_8_37 <|
  (fitL setting half 18 12).cut tri_8_38 <|
  (fitL setting half 18 12).stop tri_8_39
theorem tri_8_at_38_dead : TriangleDead 12 14 [38] 0 :=
  (fitL setting half 18 12).cut tri_8_42 <|
  (fitL setting half 18 12).stop tri_8_43
theorem tri_8_at_64_dead : TriangleDead 12 14 [64] 0 :=
  (fitL setting half 18 12).cut tri_8_47 <|
  (fitL setting half 18 12).cut tri_8_48 <|
  (fitL setting half 18 12).stop tri_8_49
theorem tri_8_at_75_dead : TriangleDead 12 14 [75] 0 :=
  (fitL setting half 18 12).cut tri_8_51 <|
  (fitL setting half 18 12).cut tri_8_52 <|
  (fitL setting half 18 12).stop tri_8_53
theorem tri_8_at_90_dead : TriangleDead 12 14 [90] 0 :=
  (fitL setting half 18 12).cut tri_8_55 <|
  (fitL setting half 18 12).stop tri_8_56
theorem tri_8_at_96_dead : TriangleDead 12 14 [96] 0 :=
  (fitL setting half 18 12).cut tri_8_58 <|
  (fitL setting half 18 12).stop tri_8_59
theorem tri_8_at_114_dead : TriangleDead 12 14 [114] 0 :=
  (fitL setting half 18 12).cut tri_8_66 <|
  (fitL setting half 18 12).stop tri_8_67
theorem tri_8_at_155_dead : TriangleDead 12 14 [155] 0 :=
  (fitL setting half 18 12).cut tri_8_70 <|
  (fitL setting half 18 12).stop tri_8_71
theorem tri_8_at_174_dead : TriangleDead 12 14 [174] 0 :=
  (fitL setting half 18 12).cut tri_8_74 <|
  (fitL setting half 18 12).stop tri_8_75
theorem tri_8_at_226_dead : TriangleDead 12 14 [226] 0 :=
  (fitL setting half 18 12).cut tri_8_79 <|
  (fitL setting half 18 12).stop tri_8_80
theorem tri_8_at_227_dead : TriangleDead 12 14 [227] 0 :=
  (fitL setting half 18 12).cut tri_8_81 <|
  (fitL setting half 18 12).stop tri_8_82
theorem tri_8_at_284_dead : TriangleDead 12 14 [284] 0 :=
  (fitL setting half 18 12).cut tri_8_92 <|
  (fitL setting half 18 12).stop tri_8_93
theorem tri_8_at_287_dead : TriangleDead 12 14 [287] 0 :=
  (fitL setting half 18 12).cut tri_8_95 <|
  (fitL setting half 18 12).stop tri_8_96
theorem tri_8_at_297_dead : TriangleDead 12 14 [297] 0 :=
  (fitL setting half 18 12).cut tri_8_99 <|
  (fitL setting half 18 12).stop tri_8_100
theorem tri_8_at_352_second : SecondDead (triangleB 12 14 [352]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_8_105 <|
  (goodL setting half 18 14 _).cutZ tri_8_106 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_8_107 <|
  ColdY.none
theorem tri_8_at_352_dead : TriangleDead 12 14 [352] 0 :=
  (fitL setting half 18 12).cut tri_8_104 <|
  openL setting tri_8_at_352_second
theorem tri_8_at_431_dead : TriangleDead 12 14 [431] 0 :=
  (fitL setting half 18 12).cut tri_8_117 <|
  (fitL setting half 18 12).stop tri_8_118
theorem tri_8_at_464_dead : TriangleDead 12 14 [464] 0 :=
  (fitL setting half 18 12).cut tri_8_124 <|
  (fitL setting half 18 12).stop tri_8_125
theorem tri_8_at_484_dead : TriangleDead 12 14 [484] 0 :=
  (fitL setting half 18 12).cut tri_8_128 <|
  (fitL setting half 18 12).stop tri_8_129
theorem tri_8_at_533_second : SecondDead (triangleB 12 14 [533]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_8_135 <|
  (goodL setting half 18 14 _).cutZ tri_8_136 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_8_137 <|
  ColdY.none
theorem tri_8_at_533_dead : TriangleDead 12 14 [533] 0 :=
  (fitL setting half 18 12).cut tri_8_134 <|
  openL setting tri_8_at_533_second
theorem tri_8_at_629_second : SecondDead (triangleB 12 14 [629]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_8_155 <|
  (goodL setting half 18 14 _).cutZ tri_8_156 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_8_157 <|
  ColdY.none
theorem tri_8_at_629_dead : TriangleDead 12 14 [629] 0 :=
  (fitL setting half 18 12).cut tri_8_154 <|
  openL setting tri_8_at_629_second
theorem tri_8_second : SecondDead (triangleB 12 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_8_167 <|
  (goodL setting half 18 15 _).cutZ tri_8_168 <|
  (goodL setting half 18 15 _).cutZ tri_8_169 <|
  (goodL setting half 18 15 _).cutZ tri_8_170 <|
  (goodL setting half 18 15 _).cutZ tri_8_171 <|
  (goodL setting half 18 15 _).cutZ tri_8_172 <|
  (goodL setting half 18 15 _).cutZ tri_8_173 <|
  (goodL setting half 18 15 _).cutZ tri_8_174 <|
  (goodL setting half 18 15 _).cutZ tri_8_175 <|
  (goodL setting half 18 15 _).cutZ tri_8_176 <|
  (goodL setting half 18 15 _).cutZ tri_8_177 <|
  (goodL setting half 18 15 _).cutZ tri_8_178 <|
  (goodL setting half 18 15 _).cutZ tri_8_179 <|
  (goodL setting half 18 15 _).cutZ tri_8_180 <|
  (goodL setting half 18 15 _).cutZ tri_8_181 <|
  (goodL setting half 18 15 _).cutZ tri_8_182 <|
  (goodL setting half 18 15 _).cutZ tri_8_183 <|
  (goodL setting half 18 15 _).cutZ tri_8_184 <|
  (goodL setting half 18 15 _).cutZ tri_8_185 <|
  (goodL setting half 18 15 _).cutZ tri_8_186 <|
  (goodL setting half 18 15 _).cutZ tri_8_187 <|
  (goodL setting half 18 15 _).cutZ tri_8_188 <|
  (goodL setting half 18 15 _).cutZ tri_8_189 <|
  (goodL setting half 18 15 _).cutZ tri_8_190 <|
  (goodL setting half 18 15 _).cutZ tri_8_191 <|
  (goodL setting half 18 15 _).cutZ tri_8_192 <|
  (goodL setting half 18 15 _).cutZ tri_8_193 <|
  (goodL setting half 18 15 _).cutZ tri_8_194 <|
  (goodL setting half 18 15 _).cutZ tri_8_195 <|
  (goodL setting half 18 15 _).cutZ tri_8_196 <|
  (goodL setting half 18 15 _).cutZ tri_8_197 <|
  (goodL setting half 18 15 _).cutZ tri_8_198 <|
  (goodL setting half 18 15 _).cutZ tri_8_199 <|
  (goodL setting half 18 15 _).cutZ tri_8_200 <|
  (goodL setting half 18 15 _).cutZ tri_8_201 <|
  (goodL setting half 18 15 _).cutZ tri_8_202 <|
  (goodL setting half 18 15 _).cutZ tri_8_203 <|
  (goodL setting half 18 15 _).cutZ tri_8_204 <|
  (goodL setting half 18 15 _).cutZ tri_8_205 <|
  (goodL setting half 18 15 _).cutZ tri_8_206 <|
  (goodL setting half 18 15 _).cutZ tri_8_207 <|
  (goodL setting half 18 15 _).cutZ tri_8_208 <|
  (goodL setting half 18 15 _).cutZ tri_8_209 <|
  (goodL setting half 18 15 _).cutZ tri_8_210 <|
  (goodL setting half 18 15 _).cutZ tri_8_211 <|
  (goodL setting half 18 15 _).cutZ tri_8_212 <|
  (goodL setting half 18 15 _).cutZ tri_8_213 <|
  (goodL setting half 18 15 _).cutZ tri_8_214 <|
  (goodL setting half 18 15 _).cutZ tri_8_215 <|
  (goodL setting half 18 15 _).cutZ tri_8_216 <|
  (goodL setting half 18 15 _).cutZ tri_8_217 <|
  (goodL setting half 18 15 _).cutZ tri_8_218 <|
  (goodL setting half 18 15 _).cutZ tri_8_219 <|
  (goodL setting half 18 15 _).cutZ tri_8_220 <|
  (goodL setting half 18 15 _).cutZ tri_8_221 <|
  (goodL setting half 18 15 _).cutZ tri_8_222 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_8_223 <|
  (goodL setting half 18 15 _).cutY tri_8_224 <|
  (goodL setting half 18 15 _).cutY tri_8_225 <|
  (goodL setting half 18 15 _).cutY tri_8_226 <|
  (goodL setting half 18 15 _).cutY tri_8_227 <|
  (goodL setting half 18 15 _).cutY tri_8_228 <|
  (goodL setting half 18 15 _).cutY tri_8_229 <|
  (goodL setting half 18 15 _).cutY tri_8_230 <|
  (goodL setting half 18 15 _).cutY tri_8_231 <|
  (goodL setting half 18 15 _).cutY tri_8_232 <|
  (goodL setting half 18 15 _).cutY tri_8_233 <|
  (goodL setting half 18 15 _).cutY tri_8_234 <|
  (goodL setting half 18 15 _).cutY tri_8_235 <|
  (goodL setting half 18 15 _).cutY tri_8_236 <|
  (goodL setting half 18 15 _).cutY tri_8_237 <|
  ColdY.none
theorem tri_8 : TriangleDead 12 15 [] 0 :=
  (fitL setting half 18 12).cut tri_8_1 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_2_dead <|
  (fitL setting half 18 12).cut tri_8_5 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_5_dead <|
  (fitL setting half 18 12).point (path := []) tri_8_at_6_dead <|
  (fitL setting half 18 12).point (path := []) tri_8_at_7_dead <|
  (fitL setting half 18 12).cut tri_8_14 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_10_dead <|
  (fitL setting half 18 12).point (path := []) tri_8_at_11_dead <|
  (fitL setting half 18 12).cut tri_8_21 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_16_dead <|
  (fitL setting half 18 12).cut tri_8_25 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_23_dead <|
  (fitL setting half 18 12).point (path := []) tri_8_at_24_dead <|
  (fitL setting half 18 12).cut tri_8_33 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_26_dead <|
  (fitL setting half 18 12).cut tri_8_36 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_30_dead <|
  (fitL setting half 18 12).cut tri_8_40 <|
  (fitL setting half 18 12).cut tri_8_41 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_38_dead <|
  (fitL setting half 18 12).cut tri_8_44 <|
  (fitL setting half 18 12).cut tri_8_45 <|
  (fitL setting half 18 12).cut tri_8_46 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_64_dead <|
  (fitL setting half 18 12).cut tri_8_50 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_75_dead <|
  (fitL setting half 18 12).cut tri_8_54 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_90_dead <|
  (fitL setting half 18 12).cut tri_8_57 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_96_dead <|
  (fitL setting half 18 12).cut tri_8_60 <|
  (fitL setting half 18 12).cut tri_8_61 <|
  (fitL setting half 18 12).cut tri_8_62 <|
  (fitL setting half 18 12).cut tri_8_63 <|
  (fitL setting half 18 12).cut tri_8_64 <|
  (fitL setting half 18 12).cut tri_8_65 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_114_dead <|
  (fitL setting half 18 12).cut tri_8_68 <|
  (fitL setting half 18 12).cut tri_8_69 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_155_dead <|
  (fitL setting half 18 12).cut tri_8_72 <|
  (fitL setting half 18 12).cut tri_8_73 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_174_dead <|
  (fitL setting half 18 12).cut tri_8_76 <|
  (fitL setting half 18 12).cut tri_8_77 <|
  (fitL setting half 18 12).cut tri_8_78 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_226_dead <|
  (fitL setting half 18 12).point (path := []) tri_8_at_227_dead <|
  (fitL setting half 18 12).cut tri_8_83 <|
  (fitL setting half 18 12).cut tri_8_84 <|
  (fitL setting half 18 12).cut tri_8_85 <|
  (fitL setting half 18 12).cut tri_8_86 <|
  (fitL setting half 18 12).cut tri_8_87 <|
  (fitL setting half 18 12).cut tri_8_88 <|
  (fitL setting half 18 12).cut tri_8_89 <|
  (fitL setting half 18 12).cut tri_8_90 <|
  (fitL setting half 18 12).cut tri_8_91 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_284_dead <|
  (fitL setting half 18 12).cut tri_8_94 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_287_dead <|
  (fitL setting half 18 12).cut tri_8_97 <|
  (fitL setting half 18 12).cut tri_8_98 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_297_dead <|
  (fitL setting half 18 12).cut tri_8_101 <|
  (fitL setting half 18 12).cut tri_8_102 <|
  (fitL setting half 18 12).cut tri_8_103 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_352_dead <|
  (fitL setting half 18 12).cut tri_8_108 <|
  (fitL setting half 18 12).cut tri_8_109 <|
  (fitL setting half 18 12).cut tri_8_110 <|
  (fitL setting half 18 12).cut tri_8_111 <|
  (fitL setting half 18 12).cut tri_8_112 <|
  (fitL setting half 18 12).cut tri_8_113 <|
  (fitL setting half 18 12).cut tri_8_114 <|
  (fitL setting half 18 12).cut tri_8_115 <|
  (fitL setting half 18 12).cut tri_8_116 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_431_dead <|
  (fitL setting half 18 12).cut tri_8_119 <|
  (fitL setting half 18 12).cut tri_8_120 <|
  (fitL setting half 18 12).cut tri_8_121 <|
  (fitL setting half 18 12).cut tri_8_122 <|
  (fitL setting half 18 12).cut tri_8_123 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_464_dead <|
  (fitL setting half 18 12).cut tri_8_126 <|
  (fitL setting half 18 12).cut tri_8_127 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_484_dead <|
  (fitL setting half 18 12).cut tri_8_130 <|
  (fitL setting half 18 12).cut tri_8_131 <|
  (fitL setting half 18 12).cut tri_8_132 <|
  (fitL setting half 18 12).cut tri_8_133 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_533_dead <|
  (fitL setting half 18 12).cut tri_8_138 <|
  (fitL setting half 18 12).cut tri_8_139 <|
  (fitL setting half 18 12).cut tri_8_140 <|
  (fitL setting half 18 12).cut tri_8_141 <|
  (fitL setting half 18 12).cut tri_8_142 <|
  (fitL setting half 18 12).cut tri_8_143 <|
  (fitL setting half 18 12).cut tri_8_144 <|
  (fitL setting half 18 12).cut tri_8_145 <|
  (fitL setting half 18 12).cut tri_8_146 <|
  (fitL setting half 18 12).cut tri_8_147 <|
  (fitL setting half 18 12).cut tri_8_148 <|
  (fitL setting half 18 12).cut tri_8_149 <|
  (fitL setting half 18 12).cut tri_8_150 <|
  (fitL setting half 18 12).cut tri_8_151 <|
  (fitL setting half 18 12).cut tri_8_152 <|
  (fitL setting half 18 12).cut tri_8_153 <|
  (fitL setting half 18 12).point (path := []) tri_8_at_629_dead <|
  (fitL setting half 18 12).cut tri_8_158 <|
  (fitL setting half 18 12).cut tri_8_159 <|
  (fitL setting half 18 12).cut tri_8_160 <|
  (fitL setting half 18 12).cut tri_8_161 <|
  (fitL setting half 18 12).cut tri_8_162 <|
  (fitL setting half 18 12).cut tri_8_163 <|
  (fitL setting half 18 12).cut tri_8_164 <|
  (fitL setting half 18 12).cut tri_8_165 <|
  (fitL setting half 18 12).cut tri_8_166 <|
  openL setting tri_8_second
theorem tri_9_at_7_dead : TriangleDead 270 14 [7] 0 :=
  (fitL setting half 18 270).cut tri_9_2 <|
  (fitL setting half 18 270).stop tri_9_3
theorem tri_9_at_10_dead : TriangleDead 270 14 [10] 0 :=
  (fitL setting half 18 270).cut tri_9_5 <|
  (fitL setting half 18 270).stop tri_9_6
theorem tri_9_at_16_dead : TriangleDead 270 14 [16] 0 :=
  (fitL setting half 18 270).cut tri_9_8 <|
  (fitL setting half 18 270).cut tri_9_9 <|
  (fitL setting half 18 270).stop tri_9_10
theorem tri_9_at_107_dead : TriangleDead 270 14 [107] 0 :=
  (fitL setting half 18 270).cut tri_9_23 <|
  (fitL setting half 18 270).stop tri_9_24
theorem tri_9_at_165_dead : TriangleDead 270 14 [165] 0 :=
  (fitL setting half 18 270).cut tri_9_29 <|
  (fitL setting half 18 270).stop tri_9_30
theorem tri_9_at_338_dead : TriangleDead 270 14 [338] 0 :=
  (fitL setting half 18 270).cut tri_9_59 <|
  (fitL setting half 18 270).stop tri_9_60
theorem tri_9_at_432_dead : TriangleDead 270 14 [432] 0 :=
  (fitL setting half 18 270).cut tri_9_72 <|
  (fitL setting half 18 270).stop tri_9_73
theorem tri_9_at_484_dead : TriangleDead 270 14 [484] 0 :=
  (fitL setting half 18 270).cut tri_9_80 <|
  (fitL setting half 18 270).stop tri_9_81
theorem tri_9_at_610_second : SecondDead (triangleB 270 14 [610]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_9_98 <|
  (goodL setting half 18 14 _).cutZ tri_9_99 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_9_100 <|
  ColdY.none
theorem tri_9_at_610_dead : TriangleDead 270 14 [610] 0 :=
  (fitL setting half 18 270).cut tri_9_97 <|
  openL setting tri_9_at_610_second
theorem tri_9_second : SecondDead (triangleB 270 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_9_113 <|
  (goodL setting half 18 15 _).cutZ tri_9_114 <|
  (goodL setting half 18 15 _).cutZ tri_9_115 <|
  (goodL setting half 18 15 _).cutZ tri_9_116 <|
  (goodL setting half 18 15 _).cutZ tri_9_117 <|
  (goodL setting half 18 15 _).cutZ tri_9_118 <|
  (goodL setting half 18 15 _).cutZ tri_9_119 <|
  (goodL setting half 18 15 _).cutZ tri_9_120 <|
  (goodL setting half 18 15 _).cutZ tri_9_121 <|
  (goodL setting half 18 15 _).cutZ tri_9_122 <|
  (goodL setting half 18 15 _).cutZ tri_9_123 <|
  (goodL setting half 18 15 _).cutZ tri_9_124 <|
  (goodL setting half 18 15 _).cutZ tri_9_125 <|
  (goodL setting half 18 15 _).cutZ tri_9_126 <|
  (goodL setting half 18 15 _).cutZ tri_9_127 <|
  (goodL setting half 18 15 _).cutZ tri_9_128 <|
  (goodL setting half 18 15 _).cutZ tri_9_129 <|
  (goodL setting half 18 15 _).cutZ tri_9_130 <|
  (goodL setting half 18 15 _).cutZ tri_9_131 <|
  (goodL setting half 18 15 _).cutZ tri_9_132 <|
  (goodL setting half 18 15 _).cutZ tri_9_133 <|
  (goodL setting half 18 15 _).cutZ tri_9_134 <|
  (goodL setting half 18 15 _).cutZ tri_9_135 <|
  (goodL setting half 18 15 _).cutZ tri_9_136 <|
  (goodL setting half 18 15 _).cutZ tri_9_137 <|
  (goodL setting half 18 15 _).cutZ tri_9_138 <|
  (goodL setting half 18 15 _).cutZ tri_9_139 <|
  (goodL setting half 18 15 _).cutZ tri_9_140 <|
  (goodL setting half 18 15 _).cutZ tri_9_141 <|
  (goodL setting half 18 15 _).cutZ tri_9_142 <|
  (goodL setting half 18 15 _).cutZ tri_9_143 <|
  (goodL setting half 18 15 _).cutZ tri_9_144 <|
  (goodL setting half 18 15 _).cutZ tri_9_145 <|
  (goodL setting half 18 15 _).cutZ tri_9_146 <|
  (goodL setting half 18 15 _).cutZ tri_9_147 <|
  (goodL setting half 18 15 _).cutZ tri_9_148 <|
  (goodL setting half 18 15 _).cutZ tri_9_149 <|
  (goodL setting half 18 15 _).cutZ tri_9_150 <|
  (goodL setting half 18 15 _).cutZ tri_9_151 <|
  (goodL setting half 18 15 _).cutZ tri_9_152 <|
  (goodL setting half 18 15 _).cutZ tri_9_153 <|
  (goodL setting half 18 15 _).cutZ tri_9_154 <|
  (goodL setting half 18 15 _).cutZ tri_9_155 <|
  (goodL setting half 18 15 _).cutZ tri_9_156 <|
  (goodL setting half 18 15 _).cutZ tri_9_157 <|
  (goodL setting half 18 15 _).cutZ tri_9_158 <|
  (goodL setting half 18 15 _).cutZ tri_9_159 <|
  (goodL setting half 18 15 _).cutZ tri_9_160 <|
  (goodL setting half 18 15 _).cutZ tri_9_161 <|
  (goodL setting half 18 15 _).cutZ tri_9_162 <|
  (goodL setting half 18 15 _).cutZ tri_9_163 <|
  (goodL setting half 18 15 _).cutZ tri_9_164 <|
  (goodL setting half 18 15 _).cutZ tri_9_165 <|
  (goodL setting half 18 15 _).cutZ tri_9_166 <|
  (goodL setting half 18 15 _).cutZ tri_9_167 <|
  (goodL setting half 18 15 _).cutZ tri_9_168 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_9_169 <|
  (goodL setting half 18 15 _).cutY tri_9_170 <|
  (goodL setting half 18 15 _).cutY tri_9_171 <|
  (goodL setting half 18 15 _).cutY tri_9_172 <|
  (goodL setting half 18 15 _).cutY tri_9_173 <|
  (goodL setting half 18 15 _).cutY tri_9_174 <|
  (goodL setting half 18 15 _).cutY tri_9_175 <|
  (goodL setting half 18 15 _).cutY tri_9_176 <|
  (goodL setting half 18 15 _).cutY tri_9_177 <|
  (goodL setting half 18 15 _).cutY tri_9_178 <|
  (goodL setting half 18 15 _).cutY tri_9_179 <|
  (goodL setting half 18 15 _).cutY tri_9_180 <|
  (goodL setting half 18 15 _).cutY tri_9_181 <|
  (goodL setting half 18 15 _).cutY tri_9_182 <|
  (goodL setting half 18 15 _).cutY tri_9_183 <|
  (goodL setting half 18 15 _).cutY tri_9_184 <|
  ColdY.none
theorem tri_9 : TriangleDead 270 15 [] 0 :=
  (fitL setting half 18 270).cut tri_9_1 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_7_dead <|
  (fitL setting half 18 270).cut tri_9_4 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_10_dead <|
  (fitL setting half 18 270).cut tri_9_7 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_16_dead <|
  (fitL setting half 18 270).cut tri_9_11 <|
  (fitL setting half 18 270).cut tri_9_12 <|
  (fitL setting half 18 270).cut tri_9_13 <|
  (fitL setting half 18 270).cut tri_9_14 <|
  (fitL setting half 18 270).cut tri_9_15 <|
  (fitL setting half 18 270).cut tri_9_16 <|
  (fitL setting half 18 270).cut tri_9_17 <|
  (fitL setting half 18 270).cut tri_9_18 <|
  (fitL setting half 18 270).cut tri_9_19 <|
  (fitL setting half 18 270).cut tri_9_20 <|
  (fitL setting half 18 270).cut tri_9_21 <|
  (fitL setting half 18 270).cut tri_9_22 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_107_dead <|
  (fitL setting half 18 270).cut tri_9_25 <|
  (fitL setting half 18 270).cut tri_9_26 <|
  (fitL setting half 18 270).cut tri_9_27 <|
  (fitL setting half 18 270).cut tri_9_28 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_165_dead <|
  (fitL setting half 18 270).cut tri_9_31 <|
  (fitL setting half 18 270).cut tri_9_32 <|
  (fitL setting half 18 270).cut tri_9_33 <|
  (fitL setting half 18 270).cut tri_9_34 <|
  (fitL setting half 18 270).cut tri_9_35 <|
  (fitL setting half 18 270).cut tri_9_36 <|
  (fitL setting half 18 270).cut tri_9_37 <|
  (fitL setting half 18 270).cut tri_9_38 <|
  (fitL setting half 18 270).cut tri_9_39 <|
  (fitL setting half 18 270).cut tri_9_40 <|
  (fitL setting half 18 270).cut tri_9_41 <|
  (fitL setting half 18 270).cut tri_9_42 <|
  (fitL setting half 18 270).cut tri_9_43 <|
  (fitL setting half 18 270).cut tri_9_44 <|
  (fitL setting half 18 270).cut tri_9_45 <|
  (fitL setting half 18 270).cut tri_9_46 <|
  (fitL setting half 18 270).cut tri_9_47 <|
  (fitL setting half 18 270).cut tri_9_48 <|
  (fitL setting half 18 270).cut tri_9_49 <|
  (fitL setting half 18 270).cut tri_9_50 <|
  (fitL setting half 18 270).cut tri_9_51 <|
  (fitL setting half 18 270).cut tri_9_52 <|
  (fitL setting half 18 270).cut tri_9_53 <|
  (fitL setting half 18 270).cut tri_9_54 <|
  (fitL setting half 18 270).cut tri_9_55 <|
  (fitL setting half 18 270).cut tri_9_56 <|
  (fitL setting half 18 270).cut tri_9_57 <|
  (fitL setting half 18 270).cut tri_9_58 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_338_dead <|
  (fitL setting half 18 270).cut tri_9_61 <|
  (fitL setting half 18 270).cut tri_9_62 <|
  (fitL setting half 18 270).cut tri_9_63 <|
  (fitL setting half 18 270).cut tri_9_64 <|
  (fitL setting half 18 270).cut tri_9_65 <|
  (fitL setting half 18 270).cut tri_9_66 <|
  (fitL setting half 18 270).cut tri_9_67 <|
  (fitL setting half 18 270).cut tri_9_68 <|
  (fitL setting half 18 270).cut tri_9_69 <|
  (fitL setting half 18 270).cut tri_9_70 <|
  (fitL setting half 18 270).cut tri_9_71 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_432_dead <|
  (fitL setting half 18 270).cut tri_9_74 <|
  (fitL setting half 18 270).cut tri_9_75 <|
  (fitL setting half 18 270).cut tri_9_76 <|
  (fitL setting half 18 270).cut tri_9_77 <|
  (fitL setting half 18 270).cut tri_9_78 <|
  (fitL setting half 18 270).cut tri_9_79 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_484_dead <|
  (fitL setting half 18 270).cut tri_9_82 <|
  (fitL setting half 18 270).cut tri_9_83 <|
  (fitL setting half 18 270).cut tri_9_84 <|
  (fitL setting half 18 270).cut tri_9_85 <|
  (fitL setting half 18 270).cut tri_9_86 <|
  (fitL setting half 18 270).cut tri_9_87 <|
  (fitL setting half 18 270).cut tri_9_88 <|
  (fitL setting half 18 270).cut tri_9_89 <|
  (fitL setting half 18 270).cut tri_9_90 <|
  (fitL setting half 18 270).cut tri_9_91 <|
  (fitL setting half 18 270).cut tri_9_92 <|
  (fitL setting half 18 270).cut tri_9_93 <|
  (fitL setting half 18 270).cut tri_9_94 <|
  (fitL setting half 18 270).cut tri_9_95 <|
  (fitL setting half 18 270).cut tri_9_96 <|
  (fitL setting half 18 270).point (path := []) tri_9_at_610_dead <|
  (fitL setting half 18 270).cut tri_9_101 <|
  (fitL setting half 18 270).cut tri_9_102 <|
  (fitL setting half 18 270).cut tri_9_103 <|
  (fitL setting half 18 270).cut tri_9_104 <|
  (fitL setting half 18 270).cut tri_9_105 <|
  (fitL setting half 18 270).cut tri_9_106 <|
  (fitL setting half 18 270).cut tri_9_107 <|
  (fitL setting half 18 270).cut tri_9_108 <|
  (fitL setting half 18 270).cut tri_9_109 <|
  (fitL setting half 18 270).cut tri_9_110 <|
  (fitL setting half 18 270).cut tri_9_111 <|
  (fitL setting half 18 270).cut tri_9_112 <|
  openL setting tri_9_second
theorem tri_10_at_147_dead : TriangleDead 64 14 [147] 0 :=
  (fitL setting half 18 64).cut tri_10_16 <|
  (fitL setting half 18 64).stop tri_10_17
theorem tri_10_at_223_dead : TriangleDead 64 14 [223] 0 :=
  (fitL setting half 18 64).cut tri_10_29 <|
  (fitL setting half 18 64).stop tri_10_30
theorem tri_10_second : SecondDead (triangleB 64 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_10_85 <|
  (goodL setting half 18 15 _).cutZ tri_10_86 <|
  (goodL setting half 18 15 _).cutZ tri_10_87 <|
  (goodL setting half 18 15 _).cutZ tri_10_88 <|
  (goodL setting half 18 15 _).cutZ tri_10_89 <|
  (goodL setting half 18 15 _).cutZ tri_10_90 <|
  (goodL setting half 18 15 _).cutZ tri_10_91 <|
  (goodL setting half 18 15 _).cutZ tri_10_92 <|
  (goodL setting half 18 15 _).cutZ tri_10_93 <|
  (goodL setting half 18 15 _).cutZ tri_10_94 <|
  (goodL setting half 18 15 _).cutZ tri_10_95 <|
  (goodL setting half 18 15 _).cutZ tri_10_96 <|
  (goodL setting half 18 15 _).cutZ tri_10_97 <|
  (goodL setting half 18 15 _).cutZ tri_10_98 <|
  (goodL setting half 18 15 _).cutZ tri_10_99 <|
  (goodL setting half 18 15 _).cutZ tri_10_100 <|
  (goodL setting half 18 15 _).cutZ tri_10_101 <|
  (goodL setting half 18 15 _).cutZ tri_10_102 <|
  (goodL setting half 18 15 _).cutZ tri_10_103 <|
  (goodL setting half 18 15 _).cutZ tri_10_104 <|
  (goodL setting half 18 15 _).cutZ tri_10_105 <|
  (goodL setting half 18 15 _).cutZ tri_10_106 <|
  (goodL setting half 18 15 _).cutZ tri_10_107 <|
  (goodL setting half 18 15 _).cutZ tri_10_108 <|
  (goodL setting half 18 15 _).cutZ tri_10_109 <|
  (goodL setting half 18 15 _).cutZ tri_10_110 <|
  (goodL setting half 18 15 _).cutZ tri_10_111 <|
  (goodL setting half 18 15 _).cutZ tri_10_112 <|
  (goodL setting half 18 15 _).cutZ tri_10_113 <|
  (goodL setting half 18 15 _).cutZ tri_10_114 <|
  (goodL setting half 18 15 _).cutZ tri_10_115 <|
  (goodL setting half 18 15 _).cutZ tri_10_116 <|
  (goodL setting half 18 15 _).cutZ tri_10_117 <|
  (goodL setting half 18 15 _).cutZ tri_10_118 <|
  (goodL setting half 18 15 _).cutZ tri_10_119 <|
  (goodL setting half 18 15 _).cutZ tri_10_120 <|
  (goodL setting half 18 15 _).cutZ tri_10_121 <|
  (goodL setting half 18 15 _).cutZ tri_10_122 <|
  (goodL setting half 18 15 _).cutZ tri_10_123 <|
  (goodL setting half 18 15 _).cutZ tri_10_124 <|
  (goodL setting half 18 15 _).cutZ tri_10_125 <|
  (goodL setting half 18 15 _).cutZ tri_10_126 <|
  (goodL setting half 18 15 _).cutZ tri_10_127 <|
  (goodL setting half 18 15 _).cutZ tri_10_128 <|
  (goodL setting half 18 15 _).cutZ tri_10_129 <|
  (goodL setting half 18 15 _).cutZ tri_10_130 <|
  (goodL setting half 18 15 _).cutZ tri_10_131 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_10_132 <|
  (goodL setting half 18 15 _).cutY tri_10_133 <|
  (goodL setting half 18 15 _).cutY tri_10_134 <|
  (goodL setting half 18 15 _).cutY tri_10_135 <|
  (goodL setting half 18 15 _).cutY tri_10_136 <|
  (goodL setting half 18 15 _).cutY tri_10_137 <|
  (goodL setting half 18 15 _).cutY tri_10_138 <|
  (goodL setting half 18 15 _).cutY tri_10_139 <|
  (goodL setting half 18 15 _).cutY tri_10_140 <|
  (goodL setting half 18 15 _).cutY tri_10_141 <|
  (goodL setting half 18 15 _).cutY tri_10_142 <|
  (goodL setting half 18 15 _).cutY tri_10_143 <|
  (goodL setting half 18 15 _).cutY tri_10_144 <|
  ColdY.none
theorem tri_10 : TriangleDead 64 15 [] 0 :=
  (fitL setting half 18 64).cut tri_10_1 <|
  (fitL setting half 18 64).cut tri_10_2 <|
  (fitL setting half 18 64).cut tri_10_3 <|
  (fitL setting half 18 64).cut tri_10_4 <|
  (fitL setting half 18 64).cut tri_10_5 <|
  (fitL setting half 18 64).cut tri_10_6 <|
  (fitL setting half 18 64).cut tri_10_7 <|
  (fitL setting half 18 64).cut tri_10_8 <|
  (fitL setting half 18 64).cut tri_10_9 <|
  (fitL setting half 18 64).cut tri_10_10 <|
  (fitL setting half 18 64).cut tri_10_11 <|
  (fitL setting half 18 64).cut tri_10_12 <|
  (fitL setting half 18 64).cut tri_10_13 <|
  (fitL setting half 18 64).cut tri_10_14 <|
  (fitL setting half 18 64).cut tri_10_15 <|
  (fitL setting half 18 64).point (path := []) tri_10_at_147_dead <|
  (fitL setting half 18 64).cut tri_10_18 <|
  (fitL setting half 18 64).cut tri_10_19 <|
  (fitL setting half 18 64).cut tri_10_20 <|
  (fitL setting half 18 64).cut tri_10_21 <|
  (fitL setting half 18 64).cut tri_10_22 <|
  (fitL setting half 18 64).cut tri_10_23 <|
  (fitL setting half 18 64).cut tri_10_24 <|
  (fitL setting half 18 64).cut tri_10_25 <|
  (fitL setting half 18 64).cut tri_10_26 <|
  (fitL setting half 18 64).cut tri_10_27 <|
  (fitL setting half 18 64).cut tri_10_28 <|
  (fitL setting half 18 64).point (path := []) tri_10_at_223_dead <|
  (fitL setting half 18 64).cut tri_10_31 <|
  (fitL setting half 18 64).cut tri_10_32 <|
  (fitL setting half 18 64).cut tri_10_33 <|
  (fitL setting half 18 64).cut tri_10_34 <|
  (fitL setting half 18 64).cut tri_10_35 <|
  (fitL setting half 18 64).cut tri_10_36 <|
  (fitL setting half 18 64).cut tri_10_37 <|
  (fitL setting half 18 64).cut tri_10_38 <|
  (fitL setting half 18 64).cut tri_10_39 <|
  (fitL setting half 18 64).cut tri_10_40 <|
  (fitL setting half 18 64).cut tri_10_41 <|
  (fitL setting half 18 64).cut tri_10_42 <|
  (fitL setting half 18 64).cut tri_10_43 <|
  (fitL setting half 18 64).cut tri_10_44 <|
  (fitL setting half 18 64).cut tri_10_45 <|
  (fitL setting half 18 64).cut tri_10_46 <|
  (fitL setting half 18 64).cut tri_10_47 <|
  (fitL setting half 18 64).cut tri_10_48 <|
  (fitL setting half 18 64).cut tri_10_49 <|
  (fitL setting half 18 64).cut tri_10_50 <|
  (fitL setting half 18 64).cut tri_10_51 <|
  (fitL setting half 18 64).cut tri_10_52 <|
  (fitL setting half 18 64).cut tri_10_53 <|
  (fitL setting half 18 64).cut tri_10_54 <|
  (fitL setting half 18 64).cut tri_10_55 <|
  (fitL setting half 18 64).cut tri_10_56 <|
  (fitL setting half 18 64).cut tri_10_57 <|
  (fitL setting half 18 64).cut tri_10_58 <|
  (fitL setting half 18 64).cut tri_10_59 <|
  (fitL setting half 18 64).cut tri_10_60 <|
  (fitL setting half 18 64).cut tri_10_61 <|
  (fitL setting half 18 64).cut tri_10_62 <|
  (fitL setting half 18 64).cut tri_10_63 <|
  (fitL setting half 18 64).cut tri_10_64 <|
  (fitL setting half 18 64).cut tri_10_65 <|
  (fitL setting half 18 64).cut tri_10_66 <|
  (fitL setting half 18 64).cut tri_10_67 <|
  (fitL setting half 18 64).cut tri_10_68 <|
  (fitL setting half 18 64).cut tri_10_69 <|
  (fitL setting half 18 64).cut tri_10_70 <|
  (fitL setting half 18 64).cut tri_10_71 <|
  (fitL setting half 18 64).cut tri_10_72 <|
  (fitL setting half 18 64).cut tri_10_73 <|
  (fitL setting half 18 64).cut tri_10_74 <|
  (fitL setting half 18 64).cut tri_10_75 <|
  (fitL setting half 18 64).cut tri_10_76 <|
  (fitL setting half 18 64).cut tri_10_77 <|
  (fitL setting half 18 64).cut tri_10_78 <|
  (fitL setting half 18 64).cut tri_10_79 <|
  (fitL setting half 18 64).cut tri_10_80 <|
  (fitL setting half 18 64).cut tri_10_81 <|
  (fitL setting half 18 64).cut tri_10_82 <|
  (fitL setting half 18 64).cut tri_10_83 <|
  (fitL setting half 18 64).cut tri_10_84 <|
  openL setting tri_10_second
theorem tri_11_at_338_dead : TriangleDead 124 14 [338] 0 :=
  (fitL setting half 18 124).cut tri_11_37 <|
  (fitL setting half 18 124).stop tri_11_38
theorem tri_11_second : SecondDead (triangleB 124 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_11_63 <|
  (goodL setting half 18 15 _).cutZ tri_11_64 <|
  (goodL setting half 18 15 _).cutZ tri_11_65 <|
  (goodL setting half 18 15 _).cutZ tri_11_66 <|
  (goodL setting half 18 15 _).cutZ tri_11_67 <|
  (goodL setting half 18 15 _).cutZ tri_11_68 <|
  (goodL setting half 18 15 _).cutZ tri_11_69 <|
  (goodL setting half 18 15 _).cutZ tri_11_70 <|
  (goodL setting half 18 15 _).cutZ tri_11_71 <|
  (goodL setting half 18 15 _).cutZ tri_11_72 <|
  (goodL setting half 18 15 _).cutZ tri_11_73 <|
  (goodL setting half 18 15 _).cutZ tri_11_74 <|
  (goodL setting half 18 15 _).cutZ tri_11_75 <|
  (goodL setting half 18 15 _).cutZ tri_11_76 <|
  (goodL setting half 18 15 _).cutZ tri_11_77 <|
  (goodL setting half 18 15 _).cutZ tri_11_78 <|
  (goodL setting half 18 15 _).cutZ tri_11_79 <|
  (goodL setting half 18 15 _).cutZ tri_11_80 <|
  (goodL setting half 18 15 _).cutZ tri_11_81 <|
  (goodL setting half 18 15 _).cutZ tri_11_82 <|
  (goodL setting half 18 15 _).cutZ tri_11_83 <|
  (goodL setting half 18 15 _).cutZ tri_11_84 <|
  (goodL setting half 18 15 _).cutZ tri_11_85 <|
  (goodL setting half 18 15 _).cutZ tri_11_86 <|
  (goodL setting half 18 15 _).cutZ tri_11_87 <|
  (goodL setting half 18 15 _).cutZ tri_11_88 <|
  (goodL setting half 18 15 _).cutZ tri_11_89 <|
  (goodL setting half 18 15 _).cutZ tri_11_90 <|
  (goodL setting half 18 15 _).cutZ tri_11_91 <|
  (goodL setting half 18 15 _).cutZ tri_11_92 <|
  (goodL setting half 18 15 _).cutZ tri_11_93 <|
  (goodL setting half 18 15 _).cutZ tri_11_94 <|
  (goodL setting half 18 15 _).cutZ tri_11_95 <|
  (goodL setting half 18 15 _).cutZ tri_11_96 <|
  (goodL setting half 18 15 _).cutZ tri_11_97 <|
  (goodL setting half 18 15 _).cutZ tri_11_98 <|
  (goodL setting half 18 15 _).cutZ tri_11_99 <|
  (goodL setting half 18 15 _).cutZ tri_11_100 <|
  (goodL setting half 18 15 _).cutZ tri_11_101 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_11_102 <|
  (goodL setting half 18 15 _).cutY tri_11_103 <|
  (goodL setting half 18 15 _).cutY tri_11_104 <|
  (goodL setting half 18 15 _).cutY tri_11_105 <|
  (goodL setting half 18 15 _).cutY tri_11_106 <|
  (goodL setting half 18 15 _).cutY tri_11_107 <|
  (goodL setting half 18 15 _).cutY tri_11_108 <|
  (goodL setting half 18 15 _).cutY tri_11_109 <|
  (goodL setting half 18 15 _).cutY tri_11_110 <|
  (goodL setting half 18 15 _).cutY tri_11_111 <|
  ColdY.none
theorem tri_11 : TriangleDead 124 15 [] 0 :=
  (fitL setting half 18 124).cut tri_11_1 <|
  (fitL setting half 18 124).cut tri_11_2 <|
  (fitL setting half 18 124).cut tri_11_3 <|
  (fitL setting half 18 124).cut tri_11_4 <|
  (fitL setting half 18 124).cut tri_11_5 <|
  (fitL setting half 18 124).cut tri_11_6 <|
  (fitL setting half 18 124).cut tri_11_7 <|
  (fitL setting half 18 124).cut tri_11_8 <|
  (fitL setting half 18 124).cut tri_11_9 <|
  (fitL setting half 18 124).cut tri_11_10 <|
  (fitL setting half 18 124).cut tri_11_11 <|
  (fitL setting half 18 124).cut tri_11_12 <|
  (fitL setting half 18 124).cut tri_11_13 <|
  (fitL setting half 18 124).cut tri_11_14 <|
  (fitL setting half 18 124).cut tri_11_15 <|
  (fitL setting half 18 124).cut tri_11_16 <|
  (fitL setting half 18 124).cut tri_11_17 <|
  (fitL setting half 18 124).cut tri_11_18 <|
  (fitL setting half 18 124).cut tri_11_19 <|
  (fitL setting half 18 124).cut tri_11_20 <|
  (fitL setting half 18 124).cut tri_11_21 <|
  (fitL setting half 18 124).cut tri_11_22 <|
  (fitL setting half 18 124).cut tri_11_23 <|
  (fitL setting half 18 124).cut tri_11_24 <|
  (fitL setting half 18 124).cut tri_11_25 <|
  (fitL setting half 18 124).cut tri_11_26 <|
  (fitL setting half 18 124).cut tri_11_27 <|
  (fitL setting half 18 124).cut tri_11_28 <|
  (fitL setting half 18 124).cut tri_11_29 <|
  (fitL setting half 18 124).cut tri_11_30 <|
  (fitL setting half 18 124).cut tri_11_31 <|
  (fitL setting half 18 124).cut tri_11_32 <|
  (fitL setting half 18 124).cut tri_11_33 <|
  (fitL setting half 18 124).cut tri_11_34 <|
  (fitL setting half 18 124).cut tri_11_35 <|
  (fitL setting half 18 124).cut tri_11_36 <|
  (fitL setting half 18 124).point (path := []) tri_11_at_338_dead <|
  (fitL setting half 18 124).cut tri_11_39 <|
  (fitL setting half 18 124).cut tri_11_40 <|
  (fitL setting half 18 124).cut tri_11_41 <|
  (fitL setting half 18 124).cut tri_11_42 <|
  (fitL setting half 18 124).cut tri_11_43 <|
  (fitL setting half 18 124).cut tri_11_44 <|
  (fitL setting half 18 124).cut tri_11_45 <|
  (fitL setting half 18 124).cut tri_11_46 <|
  (fitL setting half 18 124).cut tri_11_47 <|
  (fitL setting half 18 124).cut tri_11_48 <|
  (fitL setting half 18 124).cut tri_11_49 <|
  (fitL setting half 18 124).cut tri_11_50 <|
  (fitL setting half 18 124).cut tri_11_51 <|
  (fitL setting half 18 124).cut tri_11_52 <|
  (fitL setting half 18 124).cut tri_11_53 <|
  (fitL setting half 18 124).cut tri_11_54 <|
  (fitL setting half 18 124).cut tri_11_55 <|
  (fitL setting half 18 124).cut tri_11_56 <|
  (fitL setting half 18 124).cut tri_11_57 <|
  (fitL setting half 18 124).cut tri_11_58 <|
  (fitL setting half 18 124).cut tri_11_59 <|
  (fitL setting half 18 124).cut tri_11_60 <|
  (fitL setting half 18 124).cut tri_11_61 <|
  (fitL setting half 18 124).cut tri_11_62 <|
  openL setting tri_11_second
theorem tri_12_second : SecondDead (triangleB 134 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_12_46 <|
  (goodL setting half 18 15 _).cutZ tri_12_47 <|
  (goodL setting half 18 15 _).cutZ tri_12_48 <|
  (goodL setting half 18 15 _).cutZ tri_12_49 <|
  (goodL setting half 18 15 _).cutZ tri_12_50 <|
  (goodL setting half 18 15 _).cutZ tri_12_51 <|
  (goodL setting half 18 15 _).cutZ tri_12_52 <|
  (goodL setting half 18 15 _).cutZ tri_12_53 <|
  (goodL setting half 18 15 _).cutZ tri_12_54 <|
  (goodL setting half 18 15 _).cutZ tri_12_55 <|
  (goodL setting half 18 15 _).cutZ tri_12_56 <|
  (goodL setting half 18 15 _).cutZ tri_12_57 <|
  (goodL setting half 18 15 _).cutZ tri_12_58 <|
  (goodL setting half 18 15 _).cutZ tri_12_59 <|
  (goodL setting half 18 15 _).cutZ tri_12_60 <|
  (goodL setting half 18 15 _).cutZ tri_12_61 <|
  (goodL setting half 18 15 _).cutZ tri_12_62 <|
  (goodL setting half 18 15 _).cutZ tri_12_63 <|
  (goodL setting half 18 15 _).cutZ tri_12_64 <|
  (goodL setting half 18 15 _).cutZ tri_12_65 <|
  (goodL setting half 18 15 _).cutZ tri_12_66 <|
  (goodL setting half 18 15 _).cutZ tri_12_67 <|
  (goodL setting half 18 15 _).cutZ tri_12_68 <|
  (goodL setting half 18 15 _).cutZ tri_12_69 <|
  (goodL setting half 18 15 _).cutZ tri_12_70 <|
  (goodL setting half 18 15 _).cutZ tri_12_71 <|
  (goodL setting half 18 15 _).cutZ tri_12_72 <|
  (goodL setting half 18 15 _).cutZ tri_12_73 <|
  (goodL setting half 18 15 _).cutZ tri_12_74 <|
  (goodL setting half 18 15 _).cutZ tri_12_75 <|
  (goodL setting half 18 15 _).cutZ tri_12_76 <|
  (goodL setting half 18 15 _).cutZ tri_12_77 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_12_78 <|
  (goodL setting half 18 15 _).cutY tri_12_79 <|
  (goodL setting half 18 15 _).cutY tri_12_80 <|
  (goodL setting half 18 15 _).cutY tri_12_81 <|
  (goodL setting half 18 15 _).cutY tri_12_82 <|
  (goodL setting half 18 15 _).cutY tri_12_83 <|
  (goodL setting half 18 15 _).cutY tri_12_84 <|
  (goodL setting half 18 15 _).cutY tri_12_85 <|
  (goodL setting half 18 15 _).cutY tri_12_86 <|
  ColdY.none
theorem tri_12 : TriangleDead 134 15 [] 0 :=
  (fitL setting half 18 134).cut tri_12_1 <|
  (fitL setting half 18 134).cut tri_12_2 <|
  (fitL setting half 18 134).cut tri_12_3 <|
  (fitL setting half 18 134).cut tri_12_4 <|
  (fitL setting half 18 134).cut tri_12_5 <|
  (fitL setting half 18 134).cut tri_12_6 <|
  (fitL setting half 18 134).cut tri_12_7 <|
  (fitL setting half 18 134).cut tri_12_8 <|
  (fitL setting half 18 134).cut tri_12_9 <|
  (fitL setting half 18 134).cut tri_12_10 <|
  (fitL setting half 18 134).cut tri_12_11 <|
  (fitL setting half 18 134).cut tri_12_12 <|
  (fitL setting half 18 134).cut tri_12_13 <|
  (fitL setting half 18 134).cut tri_12_14 <|
  (fitL setting half 18 134).cut tri_12_15 <|
  (fitL setting half 18 134).cut tri_12_16 <|
  (fitL setting half 18 134).cut tri_12_17 <|
  (fitL setting half 18 134).cut tri_12_18 <|
  (fitL setting half 18 134).cut tri_12_19 <|
  (fitL setting half 18 134).cut tri_12_20 <|
  (fitL setting half 18 134).cut tri_12_21 <|
  (fitL setting half 18 134).cut tri_12_22 <|
  (fitL setting half 18 134).cut tri_12_23 <|
  (fitL setting half 18 134).cut tri_12_24 <|
  (fitL setting half 18 134).cut tri_12_25 <|
  (fitL setting half 18 134).cut tri_12_26 <|
  (fitL setting half 18 134).cut tri_12_27 <|
  (fitL setting half 18 134).cut tri_12_28 <|
  (fitL setting half 18 134).cut tri_12_29 <|
  (fitL setting half 18 134).cut tri_12_30 <|
  (fitL setting half 18 134).cut tri_12_31 <|
  (fitL setting half 18 134).cut tri_12_32 <|
  (fitL setting half 18 134).cut tri_12_33 <|
  (fitL setting half 18 134).cut tri_12_34 <|
  (fitL setting half 18 134).cut tri_12_35 <|
  (fitL setting half 18 134).cut tri_12_36 <|
  (fitL setting half 18 134).cut tri_12_37 <|
  (fitL setting half 18 134).cut tri_12_38 <|
  (fitL setting half 18 134).cut tri_12_39 <|
  (fitL setting half 18 134).cut tri_12_40 <|
  (fitL setting half 18 134).cut tri_12_41 <|
  (fitL setting half 18 134).cut tri_12_42 <|
  (fitL setting half 18 134).cut tri_12_43 <|
  (fitL setting half 18 134).cut tri_12_44 <|
  (fitL setting half 18 134).cut tri_12_45 <|
  openL setting tri_12_second
theorem tri_13_second : SecondDead (triangleB 34 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_13_35 <|
  (goodL setting half 18 15 _).cutZ tri_13_36 <|
  (goodL setting half 18 15 _).cutZ tri_13_37 <|
  (goodL setting half 18 15 _).cutZ tri_13_38 <|
  (goodL setting half 18 15 _).cutZ tri_13_39 <|
  (goodL setting half 18 15 _).cutZ tri_13_40 <|
  (goodL setting half 18 15 _).cutZ tri_13_41 <|
  (goodL setting half 18 15 _).cutZ tri_13_42 <|
  (goodL setting half 18 15 _).cutZ tri_13_43 <|
  (goodL setting half 18 15 _).cutZ tri_13_44 <|
  (goodL setting half 18 15 _).cutZ tri_13_45 <|
  (goodL setting half 18 15 _).cutZ tri_13_46 <|
  (goodL setting half 18 15 _).cutZ tri_13_47 <|
  (goodL setting half 18 15 _).cutZ tri_13_48 <|
  (goodL setting half 18 15 _).cutZ tri_13_49 <|
  (goodL setting half 18 15 _).cutZ tri_13_50 <|
  (goodL setting half 18 15 _).cutZ tri_13_51 <|
  (goodL setting half 18 15 _).cutZ tri_13_52 <|
  (goodL setting half 18 15 _).cutZ tri_13_53 <|
  (goodL setting half 18 15 _).cutZ tri_13_54 <|
  (goodL setting half 18 15 _).cutZ tri_13_55 <|
  (goodL setting half 18 15 _).cutZ tri_13_56 <|
  (goodL setting half 18 15 _).cutZ tri_13_57 <|
  (goodL setting half 18 15 _).cutZ tri_13_58 <|
  (goodL setting half 18 15 _).cutZ tri_13_59 <|
  (goodL setting half 18 15 _).cutZ tri_13_60 <|
  (goodL setting half 18 15 _).cutZ tri_13_61 <|
  (goodL setting half 18 15 _).cutZ tri_13_62 <|
  (goodL setting half 18 15 _).cutZ tri_13_63 <|
  (goodL setting half 18 15 _).cutZ tri_13_64 <|
  (goodL setting half 18 15 _).cutZ tri_13_65 <|
  (goodL setting half 18 15 _).cutZ tri_13_66 <|
  (goodL setting half 18 15 _).cutZ tri_13_67 <|
  (goodL setting half 18 15 _).cutZ tri_13_68 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_13_69 <|
  (goodL setting half 18 15 _).cutY tri_13_70 <|
  (goodL setting half 18 15 _).cutY tri_13_71 <|
  (goodL setting half 18 15 _).cutY tri_13_72 <|
  (goodL setting half 18 15 _).cutY tri_13_73 <|
  (goodL setting half 18 15 _).cutY tri_13_74 <|
  (goodL setting half 18 15 _).cutY tri_13_75 <|
  (goodL setting half 18 15 _).cutY tri_13_76 <|
  (goodL setting half 18 15 _).cutY tri_13_77 <|
  (goodL setting half 18 15 _).cutY tri_13_78 <|
  ColdY.none
theorem tri_13 : TriangleDead 34 15 [] 0 :=
  (fitL setting half 18 34).cut tri_13_1 <|
  (fitL setting half 18 34).cut tri_13_2 <|
  (fitL setting half 18 34).cut tri_13_3 <|
  (fitL setting half 18 34).cut tri_13_4 <|
  (fitL setting half 18 34).cut tri_13_5 <|
  (fitL setting half 18 34).cut tri_13_6 <|
  (fitL setting half 18 34).cut tri_13_7 <|
  (fitL setting half 18 34).cut tri_13_8 <|
  (fitL setting half 18 34).cut tri_13_9 <|
  (fitL setting half 18 34).cut tri_13_10 <|
  (fitL setting half 18 34).cut tri_13_11 <|
  (fitL setting half 18 34).cut tri_13_12 <|
  (fitL setting half 18 34).cut tri_13_13 <|
  (fitL setting half 18 34).cut tri_13_14 <|
  (fitL setting half 18 34).cut tri_13_15 <|
  (fitL setting half 18 34).cut tri_13_16 <|
  (fitL setting half 18 34).cut tri_13_17 <|
  (fitL setting half 18 34).cut tri_13_18 <|
  (fitL setting half 18 34).cut tri_13_19 <|
  (fitL setting half 18 34).cut tri_13_20 <|
  (fitL setting half 18 34).cut tri_13_21 <|
  (fitL setting half 18 34).cut tri_13_22 <|
  (fitL setting half 18 34).cut tri_13_23 <|
  (fitL setting half 18 34).cut tri_13_24 <|
  (fitL setting half 18 34).cut tri_13_25 <|
  (fitL setting half 18 34).cut tri_13_26 <|
  (fitL setting half 18 34).cut tri_13_27 <|
  (fitL setting half 18 34).cut tri_13_28 <|
  (fitL setting half 18 34).cut tri_13_29 <|
  (fitL setting half 18 34).cut tri_13_30 <|
  (fitL setting half 18 34).cut tri_13_31 <|
  (fitL setting half 18 34).cut tri_13_32 <|
  (fitL setting half 18 34).cut tri_13_33 <|
  (fitL setting half 18 34).cut tri_13_34 <|
  openL setting tri_13_second
theorem tri_14_second : SecondDead (triangleB 162 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_14_21 <|
  (goodL setting half 18 15 _).cutZ tri_14_22 <|
  (goodL setting half 18 15 _).cutZ tri_14_23 <|
  (goodL setting half 18 15 _).cutZ tri_14_24 <|
  (goodL setting half 18 15 _).cutZ tri_14_25 <|
  (goodL setting half 18 15 _).cutZ tri_14_26 <|
  (goodL setting half 18 15 _).cutZ tri_14_27 <|
  (goodL setting half 18 15 _).cutZ tri_14_28 <|
  (goodL setting half 18 15 _).cutZ tri_14_29 <|
  (goodL setting half 18 15 _).cutZ tri_14_30 <|
  (goodL setting half 18 15 _).cutZ tri_14_31 <|
  (goodL setting half 18 15 _).cutZ tri_14_32 <|
  (goodL setting half 18 15 _).cutZ tri_14_33 <|
  (goodL setting half 18 15 _).cutZ tri_14_34 <|
  (goodL setting half 18 15 _).cutZ tri_14_35 <|
  (goodL setting half 18 15 _).cutZ tri_14_36 <|
  (goodL setting half 18 15 _).cutZ tri_14_37 <|
  (goodL setting half 18 15 _).cutZ tri_14_38 <|
  (goodL setting half 18 15 _).cutZ tri_14_39 <|
  (goodL setting half 18 15 _).cutZ tri_14_40 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_14_41 <|
  (goodL setting half 18 15 _).cutY tri_14_42 <|
  (goodL setting half 18 15 _).cutY tri_14_43 <|
  (goodL setting half 18 15 _).cutY tri_14_44 <|
  (goodL setting half 18 15 _).cutY tri_14_45 <|
  (goodL setting half 18 15 _).cutY tri_14_46 <|
  ColdY.none
theorem tri_14 : TriangleDead 162 15 [] 0 :=
  (fitL setting half 18 162).cut tri_14_1 <|
  (fitL setting half 18 162).cut tri_14_2 <|
  (fitL setting half 18 162).cut tri_14_3 <|
  (fitL setting half 18 162).cut tri_14_4 <|
  (fitL setting half 18 162).cut tri_14_5 <|
  (fitL setting half 18 162).cut tri_14_6 <|
  (fitL setting half 18 162).cut tri_14_7 <|
  (fitL setting half 18 162).cut tri_14_8 <|
  (fitL setting half 18 162).cut tri_14_9 <|
  (fitL setting half 18 162).cut tri_14_10 <|
  (fitL setting half 18 162).cut tri_14_11 <|
  (fitL setting half 18 162).cut tri_14_12 <|
  (fitL setting half 18 162).cut tri_14_13 <|
  (fitL setting half 18 162).cut tri_14_14 <|
  (fitL setting half 18 162).cut tri_14_15 <|
  (fitL setting half 18 162).cut tri_14_16 <|
  (fitL setting half 18 162).cut tri_14_17 <|
  (fitL setting half 18 162).cut tri_14_18 <|
  (fitL setting half 18 162).cut tri_14_19 <|
  (fitL setting half 18 162).cut tri_14_20 <|
  openL setting tri_14_second
theorem tri_15_second : SecondDead (triangleB 258 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_15_13 <|
  (goodL setting half 18 15 _).cutZ tri_15_14 <|
  (goodL setting half 18 15 _).cutZ tri_15_15 <|
  (goodL setting half 18 15 _).cutZ tri_15_16 <|
  (goodL setting half 18 15 _).cutZ tri_15_17 <|
  (goodL setting half 18 15 _).cutZ tri_15_18 <|
  (goodL setting half 18 15 _).cutZ tri_15_19 <|
  (goodL setting half 18 15 _).cutZ tri_15_20 <|
  (goodL setting half 18 15 _).cutZ tri_15_21 <|
  (goodL setting half 18 15 _).cutZ tri_15_22 <|
  (goodL setting half 18 15 _).cutZ tri_15_23 <|
  (goodL setting half 18 15 _).cutZ tri_15_24 <|
  (goodL setting half 18 15 _).cutZ tri_15_25 <|
  (goodL setting half 18 15 _).cutZ tri_15_26 <|
  (goodL setting half 18 15 _).cutZ tri_15_27 <|
  (goodL setting half 18 15 _).cutZ tri_15_28 <|
  (goodL setting half 18 15 _).cutZ tri_15_29 <|
  (goodL setting half 18 15 _).cutZ tri_15_30 <|
  (goodL setting half 18 15 _).cutZ tri_15_31 <|
  (goodL setting half 18 15 _).cutZ tri_15_32 <|
  (goodL setting half 18 15 _).cutZ tri_15_33 <|
  (goodL setting half 18 15 _).cutZ tri_15_34 <|
  (goodL setting half 18 15 _).cutZ tri_15_35 <|
  (goodL setting half 18 15 _).cutZ tri_15_36 <|
  (goodL setting half 18 15 _).cutZ tri_15_37 <|
  (goodL setting half 18 15 _).cutZ tri_15_38 <|
  (goodL setting half 18 15 _).cutZ tri_15_39 <|
  (goodL setting half 18 15 _).cutZ tri_15_40 <|
  (goodL setting half 18 15 _).cutZ tri_15_41 <|
  (goodL setting half 18 15 _).cutZ tri_15_42 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_15_43 <|
  (goodL setting half 18 15 _).cutY tri_15_44 <|
  (goodL setting half 18 15 _).cutY tri_15_45 <|
  (goodL setting half 18 15 _).cutY tri_15_46 <|
  (goodL setting half 18 15 _).cutY tri_15_47 <|
  (goodL setting half 18 15 _).cutY tri_15_48 <|
  (goodL setting half 18 15 _).cutY tri_15_49 <|
  (goodL setting half 18 15 _).cutY tri_15_50 <|
  (goodL setting half 18 15 _).cutY tri_15_51 <|
  (goodL setting half 18 15 _).cutY tri_15_52 <|
  ColdY.none
theorem tri_15 : TriangleDead 258 15 [] 0 :=
  (fitL setting half 18 258).cut tri_15_1 <|
  (fitL setting half 18 258).cut tri_15_2 <|
  (fitL setting half 18 258).cut tri_15_3 <|
  (fitL setting half 18 258).cut tri_15_4 <|
  (fitL setting half 18 258).cut tri_15_5 <|
  (fitL setting half 18 258).cut tri_15_6 <|
  (fitL setting half 18 258).cut tri_15_7 <|
  (fitL setting half 18 258).cut tri_15_8 <|
  (fitL setting half 18 258).cut tri_15_9 <|
  (fitL setting half 18 258).cut tri_15_10 <|
  (fitL setting half 18 258).cut tri_15_11 <|
  (fitL setting half 18 258).cut tri_15_12 <|
  openL setting tri_15_second
theorem tri_16_second : SecondDead (triangleB 29 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_16_9 <|
  (goodL setting half 18 15 _).cutZ tri_16_10 <|
  (goodL setting half 18 15 _).cutZ tri_16_11 <|
  (goodL setting half 18 15 _).cutZ tri_16_12 <|
  (goodL setting half 18 15 _).cutZ tri_16_13 <|
  (goodL setting half 18 15 _).cutZ tri_16_14 <|
  (goodL setting half 18 15 _).cutZ tri_16_15 <|
  (goodL setting half 18 15 _).cutZ tri_16_16 <|
  (goodL setting half 18 15 _).cutZ tri_16_17 <|
  (goodL setting half 18 15 _).cutZ tri_16_18 <|
  (goodL setting half 18 15 _).cutZ tri_16_19 <|
  (goodL setting half 18 15 _).cutZ tri_16_20 <|
  (goodL setting half 18 15 _).cutZ tri_16_21 <|
  (goodL setting half 18 15 _).cutZ tri_16_22 <|
  (goodL setting half 18 15 _).cutZ tri_16_23 <|
  (goodL setting half 18 15 _).cutZ tri_16_24 <|
  (goodL setting half 18 15 _).cutZ tri_16_25 <|
  (goodL setting half 18 15 _).cutZ tri_16_26 <|
  (goodL setting half 18 15 _).cutZ tri_16_27 <|
  (goodL setting half 18 15 _).cutZ tri_16_28 <|
  (goodL setting half 18 15 _).cutZ tri_16_29 <|
  (goodL setting half 18 15 _).cutZ tri_16_30 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_16_31 <|
  (goodL setting half 18 15 _).cutY tri_16_32 <|
  (goodL setting half 18 15 _).cutY tri_16_33 <|
  (goodL setting half 18 15 _).cutY tri_16_34 <|
  (goodL setting half 18 15 _).cutY tri_16_35 <|
  (goodL setting half 18 15 _).cutY tri_16_36 <|
  ColdY.none
theorem tri_16 : TriangleDead 29 15 [] 0 :=
  (fitL setting half 18 29).cut tri_16_1 <|
  (fitL setting half 18 29).cut tri_16_2 <|
  (fitL setting half 18 29).cut tri_16_3 <|
  (fitL setting half 18 29).cut tri_16_4 <|
  (fitL setting half 18 29).cut tri_16_5 <|
  (fitL setting half 18 29).cut tri_16_6 <|
  (fitL setting half 18 29).cut tri_16_7 <|
  (fitL setting half 18 29).cut tri_16_8 <|
  openL setting tri_16_second
theorem tri_17_second : SecondDead (triangleB 91 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_17_8 <|
  (goodL setting half 18 15 _).cutZ tri_17_9 <|
  (goodL setting half 18 15 _).cutZ tri_17_10 <|
  (goodL setting half 18 15 _).cutZ tri_17_11 <|
  (goodL setting half 18 15 _).cutZ tri_17_12 <|
  (goodL setting half 18 15 _).cutZ tri_17_13 <|
  (goodL setting half 18 15 _).cutZ tri_17_14 <|
  (goodL setting half 18 15 _).cutZ tri_17_15 <|
  (goodL setting half 18 15 _).cutZ tri_17_16 <|
  (goodL setting half 18 15 _).cutZ tri_17_17 <|
  (goodL setting half 18 15 _).cutZ tri_17_18 <|
  (goodL setting half 18 15 _).cutZ tri_17_19 <|
  (goodL setting half 18 15 _).cutZ tri_17_20 <|
  (goodL setting half 18 15 _).cutZ tri_17_21 <|
  (goodL setting half 18 15 _).cutZ tri_17_22 <|
  (goodL setting half 18 15 _).cutZ tri_17_23 <|
  (goodL setting half 18 15 _).cutZ tri_17_24 <|
  (goodL setting half 18 15 _).cutZ tri_17_25 <|
  (goodL setting half 18 15 _).cutZ tri_17_26 <|
  (goodL setting half 18 15 _).cutZ tri_17_27 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_17_28 <|
  (goodL setting half 18 15 _).cutY tri_17_29 <|
  (goodL setting half 18 15 _).cutY tri_17_30 <|
  (goodL setting half 18 15 _).cutY tri_17_31 <|
  (goodL setting half 18 15 _).cutY tri_17_32 <|
  (goodL setting half 18 15 _).cutY tri_17_33 <|
  (goodL setting half 18 15 _).cutY tri_17_34 <|
  (goodL setting half 18 15 _).cutY tri_17_35 <|
  ColdY.none
theorem tri_17 : TriangleDead 91 15 [] 0 :=
  (fitL setting half 18 91).cut tri_17_1 <|
  (fitL setting half 18 91).cut tri_17_2 <|
  (fitL setting half 18 91).cut tri_17_3 <|
  (fitL setting half 18 91).cut tri_17_4 <|
  (fitL setting half 18 91).cut tri_17_5 <|
  (fitL setting half 18 91).cut tri_17_6 <|
  (fitL setting half 18 91).cut tri_17_7 <|
  openL setting tri_17_second
theorem tri_18_second : SecondDead (triangleB 25 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_18_5 <|
  (goodL setting half 18 15 _).cutZ tri_18_6 <|
  (goodL setting half 18 15 _).cutZ tri_18_7 <|
  (goodL setting half 18 15 _).cutZ tri_18_8 <|
  (goodL setting half 18 15 _).cutZ tri_18_9 <|
  (goodL setting half 18 15 _).cutZ tri_18_10 <|
  (goodL setting half 18 15 _).cutZ tri_18_11 <|
  (goodL setting half 18 15 _).cutZ tri_18_12 <|
  (goodL setting half 18 15 _).cutZ tri_18_13 <|
  (goodL setting half 18 15 _).cutZ tri_18_14 <|
  (goodL setting half 18 15 _).cutZ tri_18_15 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_18_16 <|
  (goodL setting half 18 15 _).cutY tri_18_17 <|
  (goodL setting half 18 15 _).cutY tri_18_18 <|
  ColdY.none
theorem tri_18 : TriangleDead 25 15 [] 0 :=
  (fitL setting half 18 25).cut tri_18_1 <|
  (fitL setting half 18 25).cut tri_18_2 <|
  (fitL setting half 18 25).cut tri_18_3 <|
  (fitL setting half 18 25).cut tri_18_4 <|
  openL setting tri_18_second
theorem tri_19_second : SecondDead (triangleB 106 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_19_4 <|
  (goodL setting half 18 15 _).cutZ tri_19_5 <|
  (goodL setting half 18 15 _).cutZ tri_19_6 <|
  (goodL setting half 18 15 _).cutZ tri_19_7 <|
  (goodL setting half 18 15 _).cutZ tri_19_8 <|
  (goodL setting half 18 15 _).cutZ tri_19_9 <|
  (goodL setting half 18 15 _).cutZ tri_19_10 <|
  (goodL setting half 18 15 _).cutZ tri_19_11 <|
  (goodL setting half 18 15 _).cutZ tri_19_12 <|
  (goodL setting half 18 15 _).cutZ tri_19_13 <|
  (goodL setting half 18 15 _).cutZ tri_19_14 <|
  (goodL setting half 18 15 _).cutZ tri_19_15 <|
  (goodL setting half 18 15 _).cutZ tri_19_16 <|
  (goodL setting half 18 15 _).cutZ tri_19_17 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_19_18 <|
  (goodL setting half 18 15 _).cutY tri_19_19 <|
  (goodL setting half 18 15 _).cutY tri_19_20 <|
  (goodL setting half 18 15 _).cutY tri_19_21 <|
  (goodL setting half 18 15 _).cutY tri_19_22 <|
  ColdY.none
theorem tri_19 : TriangleDead 106 15 [] 0 :=
  (fitL setting half 18 106).cut tri_19_1 <|
  (fitL setting half 18 106).cut tri_19_2 <|
  (fitL setting half 18 106).cut tri_19_3 <|
  openL setting tri_19_second
theorem tri_20_second : SecondDead (triangleB 52 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_20_3 <|
  (goodL setting half 18 15 _).cutZ tri_20_4 <|
  (goodL setting half 18 15 _).cutZ tri_20_5 <|
  (goodL setting half 18 15 _).cutZ tri_20_6 <|
  (goodL setting half 18 15 _).cutZ tri_20_7 <|
  (goodL setting half 18 15 _).cutZ tri_20_8 <|
  (goodL setting half 18 15 _).cutZ tri_20_9 <|
  (goodL setting half 18 15 _).cutZ tri_20_10 <|
  (goodL setting half 18 15 _).cutZ tri_20_11 <|
  (goodL setting half 18 15 _).cutZ tri_20_12 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_20_13 <|
  (goodL setting half 18 15 _).cutY tri_20_14 <|
  (goodL setting half 18 15 _).cutY tri_20_15 <|
  ColdY.none
theorem tri_20 : TriangleDead 52 15 [] 0 :=
  (fitL setting half 18 52).cut tri_20_1 <|
  (fitL setting half 18 52).cut tri_20_2 <|
  openL setting tri_20_second
theorem tri_21_second : SecondDead (triangleB 18 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_21_3 <|
  (goodL setting half 18 15 _).cutZ tri_21_4 <|
  (goodL setting half 18 15 _).cutZ tri_21_5 <|
  (goodL setting half 18 15 _).cutZ tri_21_6 <|
  (goodL setting half 18 15 _).cutZ tri_21_7 <|
  (goodL setting half 18 15 _).cutZ tri_21_8 <|
  (goodL setting half 18 15 _).cutZ tri_21_9 <|
  (goodL setting half 18 15 _).cutZ tri_21_10 <|
  (goodL setting half 18 15 _).cutZ tri_21_11 <|
  (goodL setting half 18 15 _).cutZ tri_21_12 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_21_13 <|
  (goodL setting half 18 15 _).cutY tri_21_14 <|
  (goodL setting half 18 15 _).cutY tri_21_15 <|
  ColdY.none
theorem tri_21 : TriangleDead 18 15 [] 0 :=
  (fitL setting half 18 18).cut tri_21_1 <|
  (fitL setting half 18 18).cut tri_21_2 <|
  openL setting tri_21_second
theorem tri_22_second : SecondDead (triangleB 40 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_22_2 <|
  (goodL setting half 18 15 _).cutZ tri_22_3 <|
  (goodL setting half 18 15 _).cutZ tri_22_4 <|
  (goodL setting half 18 15 _).cutZ tri_22_5 <|
  (goodL setting half 18 15 _).cutZ tri_22_6 <|
  (goodL setting half 18 15 _).cutZ tri_22_7 <|
  (goodL setting half 18 15 _).cutZ tri_22_8 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_22_9 <|
  (goodL setting half 18 15 _).cutY tri_22_10 <|
  ColdY.none
theorem tri_22 : TriangleDead 40 15 [] 0 :=
  (fitL setting half 18 40).cut tri_22_1 <|
  openL setting tri_22_second
theorem tri_23_second : SecondDead (triangleB 144 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_23_2 <|
  (goodL setting half 18 15 _).cutZ tri_23_3 <|
  (goodL setting half 18 15 _).cutZ tri_23_4 <|
  (goodL setting half 18 15 _).cutZ tri_23_5 <|
  (goodL setting half 18 15 _).cutZ tri_23_6 <|
  (goodL setting half 18 15 _).cutZ tri_23_7 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_23_8 <|
  (goodL setting half 18 15 _).cutY tri_23_9 <|
  ColdY.none
theorem tri_23 : TriangleDead 144 15 [] 0 :=
  (fitL setting half 18 144).cut tri_23_1 <|
  openL setting tri_23_second
theorem tri_24_second : SecondDead (triangleB 11 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_24_2 <|
  (goodL setting half 18 15 _).cutZ tri_24_3 <|
  (goodL setting half 18 15 _).cutZ tri_24_4 <|
  (goodL setting half 18 15 _).cutZ tri_24_5 <|
  (goodL setting half 18 15 _).cutZ tri_24_6 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_24_7 <|
  (goodL setting half 18 15 _).cutY tri_24_8 <|
  ColdY.none
theorem tri_24 : TriangleDead 11 15 [] 0 :=
  (fitL setting half 18 11).cut tri_24_1 <|
  openL setting tri_24_second
theorem tri_25_second : SecondDead (triangleB 14 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_25_2 <|
  (goodL setting half 18 15 _).cutZ tri_25_3 <|
  (goodL setting half 18 15 _).cutZ tri_25_4 <|
  (goodL setting half 18 15 _).cutZ tri_25_5 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_25_6 <|
  (goodL setting half 18 15 _).cutY tri_25_7 <|
  ColdY.none
theorem tri_25 : TriangleDead 14 15 [] 0 :=
  (fitL setting half 18 14).cut tri_25_1 <|
  openL setting tri_25_second
theorem tri_26_second : SecondDead (triangleB 51 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_26_2 <|
  (goodL setting half 18 15 _).cutZ tri_26_3 <|
  (goodL setting half 18 15 _).cutZ tri_26_4 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_26_5 <|
  ColdY.none
theorem tri_26 : TriangleDead 51 15 [] 0 :=
  (fitL setting half 18 51).cut tri_26_1 <|
  openL setting tri_26_second
theorem tri_27_second : SecondDead (triangleB 35 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_27_2 <|
  (goodL setting half 18 15 _).cutZ tri_27_3 <|
  (goodL setting half 18 15 _).cutZ tri_27_4 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_27_5 <|
  ColdY.none
theorem tri_27 : TriangleDead 35 15 [] 0 :=
  (fitL setting half 18 35).cut tri_27_1 <|
  openL setting tri_27_second
theorem tri_28_second : SecondDead (triangleB 10 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_28_2 <|
  (goodL setting half 18 15 _).cutZ tri_28_3 <|
  (goodL setting half 18 15 _).cutZ tri_28_4 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_28_5 <|
  ColdY.none
theorem tri_28 : TriangleDead 10 15 [] 0 :=
  (fitL setting half 18 10).cut tri_28_1 <|
  openL setting tri_28_second
theorem tri_29_second : SecondDead (triangleB 15 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_29_2 <|
  (goodL setting half 18 15 _).cutZ tri_29_3 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_29_4 <|
  ColdY.none
theorem tri_29 : TriangleDead 15 15 [] 0 :=
  (fitL setting half 18 15).cut tri_29_1 <|
  openL setting tri_29_second
theorem tri_30_second : SecondDead (triangleB 19 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_30_2 <|
  (goodL setting half 18 15 _).cutZ tri_30_3 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_30_4 <|
  ColdY.none
theorem tri_30 : TriangleDead 19 15 [] 0 :=
  (fitL setting half 18 19).cut tri_30_1 <|
  openL setting tri_30_second
theorem tri_31_second : SecondDead (triangleB 120 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_31_2 <|
  (goodL setting half 18 15 _).cutZ tri_31_3 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_31_4 <|
  ColdY.none
theorem tri_31 : TriangleDead 120 15 [] 0 :=
  (fitL setting half 18 120).cut tri_31_1 <|
  openL setting tri_31_second
theorem tri_32 : TriangleDead 5 15 [] 0 :=
  (fitL setting half 18 5).cut tri_32_1 <|
  (fitL setting half 18 5).stop tri_32_2
theorem tri_33 : TriangleDead 39 15 [] 0 :=
  (fitL setting half 18 39).cut tri_33_1 <|
  (fitL setting half 18 39).stop tri_33_2
theorem tri_34 : TriangleDead 50 15 [] 0 :=
  (fitL setting half 18 50).cut tri_34_1 <|
  (fitL setting half 18 50).stop tri_34_2
theorem tri_35 : TriangleDead 2 15 [] 0 :=
  (fitL setting half 18 2).cut tri_35_1 <|
  (fitL setting half 18 2).stop tri_35_2
theorem tri_36 : TriangleDead 38 15 [] 0 :=
  (fitL setting half 18 38).cut tri_36_1 <|
  (fitL setting half 18 38).stop tri_36_2
theorem tri_37 : TriangleDead 212 15 [] 0 :=
  (fitL setting half 18 212).cut tri_37_1 <|
  (fitL setting half 18 212).stop tri_37_2
theorem tri_38 : TriangleDead 232 15 [] 0 :=
  (fitL setting half 18 232).cut tri_38_1 <|
  (fitL setting half 18 232).stop tri_38_2
theorem tri_39 : TriangleDead 89 15 [] 0 :=
  (fitL setting half 18 89).cut tri_39_1 <|
  (fitL setting half 18 89).stop tri_39_2
theorem tri_40 : TriangleDead 7 15 [] 0 :=
  (fitL setting half 18 7).cut tri_40_1 <|
  (fitL setting half 18 7).stop tri_40_2
theorem tri_41 : TriangleDead 23 15 [] 0 :=
  (fitL setting half 18 23).cut tri_41_1 <|
  (fitL setting half 18 23).stop tri_41_2
theorem tri_42 : TriangleDead 101 15 [] 0 :=
  (fitL setting half 18 101).cut tri_42_1 <|
  (fitL setting half 18 101).stop tri_42_2
theorem tri_43 : TriangleDead 31 15 [] 0 :=
  (fitL setting half 18 31).cut tri_43_1 <|
  (fitL setting half 18 31).stop tri_43_2
theorem tri_44 : TriangleDead 24 15 [] 0 :=
  (fitL setting half 18 24).cut tri_44_1 <|
  (fitL setting half 18 24).stop tri_44_2
theorem tri_45 : TriangleDead 92 15 [] 0 :=
  (fitL setting half 18 92).cut tri_45_1 <|
  (fitL setting half 18 92).stop tri_45_2
theorem tri_46 : TriangleDead 99 15 [] 0 :=
  (fitL setting half 18 99).cut tri_46_1 <|
  (fitL setting half 18 99).stop tri_46_2
theorem tri_47 : TriangleDead 122 15 [] 0 :=
  (fitL setting half 18 122).cut tri_47_1 <|
  (fitL setting half 18 122).stop tri_47_2
theorem tri_48 : TriangleDead 169 15 [] 0 :=
  (fitL setting half 18 169).cut tri_48_1 <|
  (fitL setting half 18 169).stop tri_48_2
theorem tri_49 : TriangleDead 26 15 [] 0 :=
  (fitL setting half 18 26).cut tri_49_1 <|
  (fitL setting half 18 26).stop tri_49_2
theorem tri_50 : TriangleDead 6 15 [] 0 :=
  (fitL setting half 18 6).cut tri_50_1 <|
  (fitL setting half 18 6).stop tri_50_2
theorem tri_51 : TriangleDead 30 15 [] 0 :=
  (fitL setting half 18 30).cut tri_51_1 <|
  (fitL setting half 18 30).stop tri_51_2
theorem tri_52 : TriangleDead 53 15 [] 0 :=
  (fitL setting half 18 53).cut tri_52_1 <|
  (fitL setting half 18 53).stop tri_52_2
theorem tri_53 : TriangleDead 289 15 [] 0 :=
  (fitL setting half 18 289).cut tri_53_1 <|
  (fitL setting half 18 289).stop tri_53_2
theorem tri_54 : TriangleDead 293 15 [] 0 :=
  (fitL setting half 18 293).cut tri_54_1 <|
  (fitL setting half 18 293).stop tri_54_2
theorem tri_55 : TriangleDead 16 15 [] 0 :=
  (fitL setting half 18 16).cut tri_55_1 <|
  (fitL setting half 18 16).stop tri_55_2
theorem tri_56 : TriangleDead 61 15 [] 0 :=
  (fitL setting half 18 61).cut tri_56_1 <|
  (fitL setting half 18 61).stop tri_56_2

end Copies.Q1361
