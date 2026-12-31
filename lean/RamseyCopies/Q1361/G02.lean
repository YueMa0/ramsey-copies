/- q = 1361: the pieces put together, part 2 of 15. -/
import RamseyCopies.Q1361.S012
import RamseyCopies.Q1361.S013
import RamseyCopies.Q1361.S014
import RamseyCopies.Q1361.S015
import RamseyCopies.Q1361.S016
import RamseyCopies.Q1361.S017
import RamseyCopies.Q1361.S018
import RamseyCopies.Q1361.S019

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 290 steps

theorem tri_1_at_2_second : SecondDead (triangleB 63 14 [2]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_17 <|
  (goodL setting half 18 14 _).cutZ tri_1_18 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_19 <|
  ColdY.none
theorem tri_1_at_2_dead : TriangleDead 63 14 [2] 0 :=
  (fitL setting half 18 63).cut tri_1_2 <|
  (fitL setting half 18 63).cut tri_1_3 <|
  (fitL setting half 18 63).cut tri_1_4 <|
  (fitL setting half 18 63).cut tri_1_5 <|
  (fitL setting half 18 63).cut tri_1_6 <|
  (fitL setting half 18 63).cut tri_1_7 <|
  (fitL setting half 18 63).cut tri_1_8 <|
  (fitL setting half 18 63).cut tri_1_9 <|
  (fitL setting half 18 63).cut tri_1_10 <|
  (fitL setting half 18 63).cut tri_1_11 <|
  (fitL setting half 18 63).cut tri_1_12 <|
  (fitL setting half 18 63).cut tri_1_13 <|
  (fitL setting half 18 63).cut tri_1_14 <|
  (fitL setting half 18 63).cut tri_1_15 <|
  (fitL setting half 18 63).cut tri_1_16 <|
  openL setting tri_1_at_2_second
theorem tri_1_at_10_second : SecondDead (triangleB 63 14 [10]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_35 <|
  (goodL setting half 18 14 _).cutZ tri_1_36 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_37 <|
  ColdY.none
theorem tri_1_at_10_dead : TriangleDead 63 14 [10] 0 :=
  (fitL setting half 18 63).cut tri_1_21 <|
  (fitL setting half 18 63).cut tri_1_22 <|
  (fitL setting half 18 63).cut tri_1_23 <|
  (fitL setting half 18 63).cut tri_1_24 <|
  (fitL setting half 18 63).cut tri_1_25 <|
  (fitL setting half 18 63).cut tri_1_26 <|
  (fitL setting half 18 63).cut tri_1_27 <|
  (fitL setting half 18 63).cut tri_1_28 <|
  (fitL setting half 18 63).cut tri_1_29 <|
  (fitL setting half 18 63).cut tri_1_30 <|
  (fitL setting half 18 63).cut tri_1_31 <|
  (fitL setting half 18 63).cut tri_1_32 <|
  (fitL setting half 18 63).cut tri_1_33 <|
  (fitL setting half 18 63).cut tri_1_34 <|
  openL setting tri_1_at_10_second
theorem tri_1_at_11_second : SecondDead (triangleB 63 14 [11]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_69 <|
  (goodL setting half 18 14 _).cutZ tri_1_70 <|
  (goodL setting half 18 14 _).cutZ tri_1_71 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_72 <|
  ColdY.none
theorem tri_1_at_11_dead : TriangleDead 63 14 [11] 0 :=
  (fitL setting half 18 63).cut tri_1_38 <|
  (fitL setting half 18 63).cut tri_1_39 <|
  (fitL setting half 18 63).cut tri_1_40 <|
  (fitL setting half 18 63).cut tri_1_41 <|
  (fitL setting half 18 63).cut tri_1_42 <|
  (fitL setting half 18 63).cut tri_1_43 <|
  (fitL setting half 18 63).cut tri_1_44 <|
  (fitL setting half 18 63).cut tri_1_45 <|
  (fitL setting half 18 63).cut tri_1_46 <|
  (fitL setting half 18 63).cut tri_1_47 <|
  (fitL setting half 18 63).cut tri_1_48 <|
  (fitL setting half 18 63).cut tri_1_49 <|
  (fitL setting half 18 63).cut tri_1_50 <|
  (fitL setting half 18 63).cut tri_1_51 <|
  (fitL setting half 18 63).cut tri_1_52 <|
  (fitL setting half 18 63).cut tri_1_53 <|
  (fitL setting half 18 63).cut tri_1_54 <|
  (fitL setting half 18 63).cut tri_1_55 <|
  (fitL setting half 18 63).cut tri_1_56 <|
  (fitL setting half 18 63).cut tri_1_57 <|
  (fitL setting half 18 63).cut tri_1_58 <|
  (fitL setting half 18 63).cut tri_1_59 <|
  (fitL setting half 18 63).cut tri_1_60 <|
  (fitL setting half 18 63).cut tri_1_61 <|
  (fitL setting half 18 63).cut tri_1_62 <|
  (fitL setting half 18 63).cut tri_1_63 <|
  (fitL setting half 18 63).cut tri_1_64 <|
  (fitL setting half 18 63).cut tri_1_65 <|
  (fitL setting half 18 63).cut tri_1_66 <|
  (fitL setting half 18 63).cut tri_1_67 <|
  (fitL setting half 18 63).cut tri_1_68 <|
  openL setting tri_1_at_11_second
theorem tri_1_at_12_second : SecondDead (triangleB 63 14 [12]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_94 <|
  (goodL setting half 18 14 _).cutZ tri_1_95 <|
  (goodL setting half 18 14 _).cutZ tri_1_96 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_97 <|
  ColdY.none
theorem tri_1_at_12_dead : TriangleDead 63 14 [12] 0 :=
  (fitL setting half 18 63).cut tri_1_73 <|
  (fitL setting half 18 63).cut tri_1_74 <|
  (fitL setting half 18 63).cut tri_1_75 <|
  (fitL setting half 18 63).cut tri_1_76 <|
  (fitL setting half 18 63).cut tri_1_77 <|
  (fitL setting half 18 63).cut tri_1_78 <|
  (fitL setting half 18 63).cut tri_1_79 <|
  (fitL setting half 18 63).cut tri_1_80 <|
  (fitL setting half 18 63).cut tri_1_81 <|
  (fitL setting half 18 63).cut tri_1_82 <|
  (fitL setting half 18 63).cut tri_1_83 <|
  (fitL setting half 18 63).cut tri_1_84 <|
  (fitL setting half 18 63).cut tri_1_85 <|
  (fitL setting half 18 63).cut tri_1_86 <|
  (fitL setting half 18 63).cut tri_1_87 <|
  (fitL setting half 18 63).cut tri_1_88 <|
  (fitL setting half 18 63).cut tri_1_89 <|
  (fitL setting half 18 63).cut tri_1_90 <|
  (fitL setting half 18 63).cut tri_1_91 <|
  (fitL setting half 18 63).cut tri_1_92 <|
  (fitL setting half 18 63).cut tri_1_93 <|
  openL setting tri_1_at_12_second
theorem tri_1_at_19_second : SecondDead (triangleB 63 14 [19]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_119 <|
  (goodL setting half 18 14 _).cutZ tri_1_120 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_121 <|
  ColdY.none
theorem tri_1_at_19_dead : TriangleDead 63 14 [19] 0 :=
  (fitL setting half 18 63).cut tri_1_99 <|
  (fitL setting half 18 63).cut tri_1_100 <|
  (fitL setting half 18 63).cut tri_1_101 <|
  (fitL setting half 18 63).cut tri_1_102 <|
  (fitL setting half 18 63).cut tri_1_103 <|
  (fitL setting half 18 63).cut tri_1_104 <|
  (fitL setting half 18 63).cut tri_1_105 <|
  (fitL setting half 18 63).cut tri_1_106 <|
  (fitL setting half 18 63).cut tri_1_107 <|
  (fitL setting half 18 63).cut tri_1_108 <|
  (fitL setting half 18 63).cut tri_1_109 <|
  (fitL setting half 18 63).cut tri_1_110 <|
  (fitL setting half 18 63).cut tri_1_111 <|
  (fitL setting half 18 63).cut tri_1_112 <|
  (fitL setting half 18 63).cut tri_1_113 <|
  (fitL setting half 18 63).cut tri_1_114 <|
  (fitL setting half 18 63).cut tri_1_115 <|
  (fitL setting half 18 63).cut tri_1_116 <|
  (fitL setting half 18 63).cut tri_1_117 <|
  (fitL setting half 18 63).cut tri_1_118 <|
  openL setting tri_1_at_19_second
theorem tri_1_at_23_second : SecondDead (triangleB 63 14 [23]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_146 <|
  (goodL setting half 18 14 _).cutZ tri_1_147 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_148 <|
  ColdY.none
theorem tri_1_at_23_dead : TriangleDead 63 14 [23] 0 :=
  (fitL setting half 18 63).cut tri_1_123 <|
  (fitL setting half 18 63).cut tri_1_124 <|
  (fitL setting half 18 63).cut tri_1_125 <|
  (fitL setting half 18 63).cut tri_1_126 <|
  (fitL setting half 18 63).cut tri_1_127 <|
  (fitL setting half 18 63).cut tri_1_128 <|
  (fitL setting half 18 63).cut tri_1_129 <|
  (fitL setting half 18 63).cut tri_1_130 <|
  (fitL setting half 18 63).cut tri_1_131 <|
  (fitL setting half 18 63).cut tri_1_132 <|
  (fitL setting half 18 63).cut tri_1_133 <|
  (fitL setting half 18 63).cut tri_1_134 <|
  (fitL setting half 18 63).cut tri_1_135 <|
  (fitL setting half 18 63).cut tri_1_136 <|
  (fitL setting half 18 63).cut tri_1_137 <|
  (fitL setting half 18 63).cut tri_1_138 <|
  (fitL setting half 18 63).cut tri_1_139 <|
  (fitL setting half 18 63).cut tri_1_140 <|
  (fitL setting half 18 63).cut tri_1_141 <|
  (fitL setting half 18 63).cut tri_1_142 <|
  (fitL setting half 18 63).cut tri_1_143 <|
  (fitL setting half 18 63).cut tri_1_144 <|
  (fitL setting half 18 63).cut tri_1_145 <|
  openL setting tri_1_at_23_second
theorem tri_1_at_24_second : SecondDead (triangleB 63 14 [24]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_168 <|
  (goodL setting half 18 14 _).cutZ tri_1_169 <|
  (goodL setting half 18 14 _).cutZ tri_1_170 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_171 <|
  ColdY.none
theorem tri_1_at_24_dead : TriangleDead 63 14 [24] 0 :=
  (fitL setting half 18 63).cut tri_1_149 <|
  (fitL setting half 18 63).cut tri_1_150 <|
  (fitL setting half 18 63).cut tri_1_151 <|
  (fitL setting half 18 63).cut tri_1_152 <|
  (fitL setting half 18 63).cut tri_1_153 <|
  (fitL setting half 18 63).cut tri_1_154 <|
  (fitL setting half 18 63).cut tri_1_155 <|
  (fitL setting half 18 63).cut tri_1_156 <|
  (fitL setting half 18 63).cut tri_1_157 <|
  (fitL setting half 18 63).cut tri_1_158 <|
  (fitL setting half 18 63).cut tri_1_159 <|
  (fitL setting half 18 63).cut tri_1_160 <|
  (fitL setting half 18 63).cut tri_1_161 <|
  (fitL setting half 18 63).cut tri_1_162 <|
  (fitL setting half 18 63).cut tri_1_163 <|
  (fitL setting half 18 63).cut tri_1_164 <|
  (fitL setting half 18 63).cut tri_1_165 <|
  (fitL setting half 18 63).cut tri_1_166 <|
  (fitL setting half 18 63).cut tri_1_167 <|
  openL setting tri_1_at_24_second
theorem tri_1_at_25_second : SecondDead (triangleB 63 14 [25]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_189 <|
  (goodL setting half 18 14 _).cutZ tri_1_190 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_191 <|
  ColdY.none
theorem tri_1_at_25_dead : TriangleDead 63 14 [25] 0 :=
  (fitL setting half 18 63).cut tri_1_172 <|
  (fitL setting half 18 63).cut tri_1_173 <|
  (fitL setting half 18 63).cut tri_1_174 <|
  (fitL setting half 18 63).cut tri_1_175 <|
  (fitL setting half 18 63).cut tri_1_176 <|
  (fitL setting half 18 63).cut tri_1_177 <|
  (fitL setting half 18 63).cut tri_1_178 <|
  (fitL setting half 18 63).cut tri_1_179 <|
  (fitL setting half 18 63).cut tri_1_180 <|
  (fitL setting half 18 63).cut tri_1_181 <|
  (fitL setting half 18 63).cut tri_1_182 <|
  (fitL setting half 18 63).cut tri_1_183 <|
  (fitL setting half 18 63).cut tri_1_184 <|
  (fitL setting half 18 63).cut tri_1_185 <|
  (fitL setting half 18 63).cut tri_1_186 <|
  (fitL setting half 18 63).cut tri_1_187 <|
  (fitL setting half 18 63).cut tri_1_188 <|
  openL setting tri_1_at_25_second
theorem tri_1_at_29_second : SecondDead (triangleB 63 14 [29]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_213 <|
  (goodL setting half 18 14 _).cutZ tri_1_214 <|
  (goodL setting half 18 14 _).cutZ tri_1_215 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_216 <|
  ColdY.none
theorem tri_1_at_29_dead : TriangleDead 63 14 [29] 0 :=
  (fitL setting half 18 63).cut tri_1_193 <|
  (fitL setting half 18 63).cut tri_1_194 <|
  (fitL setting half 18 63).cut tri_1_195 <|
  (fitL setting half 18 63).cut tri_1_196 <|
  (fitL setting half 18 63).cut tri_1_197 <|
  (fitL setting half 18 63).cut tri_1_198 <|
  (fitL setting half 18 63).cut tri_1_199 <|
  (fitL setting half 18 63).cut tri_1_200 <|
  (fitL setting half 18 63).cut tri_1_201 <|
  (fitL setting half 18 63).cut tri_1_202 <|
  (fitL setting half 18 63).cut tri_1_203 <|
  (fitL setting half 18 63).cut tri_1_204 <|
  (fitL setting half 18 63).cut tri_1_205 <|
  (fitL setting half 18 63).cut tri_1_206 <|
  (fitL setting half 18 63).cut tri_1_207 <|
  (fitL setting half 18 63).cut tri_1_208 <|
  (fitL setting half 18 63).cut tri_1_209 <|
  (fitL setting half 18 63).cut tri_1_210 <|
  (fitL setting half 18 63).cut tri_1_211 <|
  (fitL setting half 18 63).cut tri_1_212 <|
  openL setting tri_1_at_29_second
theorem tri_1_at_30_second : SecondDead (triangleB 63 14 [30]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_240 <|
  (goodL setting half 18 14 _).cutZ tri_1_241 <|
  (goodL setting half 18 14 _).cutZ tri_1_242 <|
  (goodL setting half 18 14 _).cutZ tri_1_243 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_244 <|
  (goodL setting half 18 14 _).cutY tri_1_245 <|
  ColdY.none
theorem tri_1_at_30_dead : TriangleDead 63 14 [30] 0 :=
  (fitL setting half 18 63).cut tri_1_217 <|
  (fitL setting half 18 63).cut tri_1_218 <|
  (fitL setting half 18 63).cut tri_1_219 <|
  (fitL setting half 18 63).cut tri_1_220 <|
  (fitL setting half 18 63).cut tri_1_221 <|
  (fitL setting half 18 63).cut tri_1_222 <|
  (fitL setting half 18 63).cut tri_1_223 <|
  (fitL setting half 18 63).cut tri_1_224 <|
  (fitL setting half 18 63).cut tri_1_225 <|
  (fitL setting half 18 63).cut tri_1_226 <|
  (fitL setting half 18 63).cut tri_1_227 <|
  (fitL setting half 18 63).cut tri_1_228 <|
  (fitL setting half 18 63).cut tri_1_229 <|
  (fitL setting half 18 63).cut tri_1_230 <|
  (fitL setting half 18 63).cut tri_1_231 <|
  (fitL setting half 18 63).cut tri_1_232 <|
  (fitL setting half 18 63).cut tri_1_233 <|
  (fitL setting half 18 63).cut tri_1_234 <|
  (fitL setting half 18 63).cut tri_1_235 <|
  (fitL setting half 18 63).cut tri_1_236 <|
  (fitL setting half 18 63).cut tri_1_237 <|
  (fitL setting half 18 63).cut tri_1_238 <|
  (fitL setting half 18 63).cut tri_1_239 <|
  openL setting tri_1_at_30_second
theorem tri_1_at_33_dead : TriangleDead 63 14 [33] 0 :=
  (fitL setting half 18 63).cut tri_1_247 <|
  (fitL setting half 18 63).cut tri_1_248 <|
  (fitL setting half 18 63).cut tri_1_249 <|
  (fitL setting half 18 63).cut tri_1_250 <|
  (fitL setting half 18 63).cut tri_1_251 <|
  (fitL setting half 18 63).cut tri_1_252 <|
  (fitL setting half 18 63).cut tri_1_253 <|
  (fitL setting half 18 63).cut tri_1_254 <|
  (fitL setting half 18 63).cut tri_1_255 <|
  (fitL setting half 18 63).cut tri_1_256 <|
  (fitL setting half 18 63).cut tri_1_257 <|
  (fitL setting half 18 63).cut tri_1_258 <|
  (fitL setting half 18 63).stop tri_1_259
theorem tri_1_at_34_second : SecondDead (triangleB 63 14 [34]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_280 <|
  (goodL setting half 18 14 _).cutZ tri_1_281 <|
  (goodL setting half 18 14 _).cutZ tri_1_282 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_283 <|
  ColdY.none
theorem tri_1_at_34_dead : TriangleDead 63 14 [34] 0 :=
  (fitL setting half 18 63).cut tri_1_260 <|
  (fitL setting half 18 63).cut tri_1_261 <|
  (fitL setting half 18 63).cut tri_1_262 <|
  (fitL setting half 18 63).cut tri_1_263 <|
  (fitL setting half 18 63).cut tri_1_264 <|
  (fitL setting half 18 63).cut tri_1_265 <|
  (fitL setting half 18 63).cut tri_1_266 <|
  (fitL setting half 18 63).cut tri_1_267 <|
  (fitL setting half 18 63).cut tri_1_268 <|
  (fitL setting half 18 63).cut tri_1_269 <|
  (fitL setting half 18 63).cut tri_1_270 <|
  (fitL setting half 18 63).cut tri_1_271 <|
  (fitL setting half 18 63).cut tri_1_272 <|
  (fitL setting half 18 63).cut tri_1_273 <|
  (fitL setting half 18 63).cut tri_1_274 <|
  (fitL setting half 18 63).cut tri_1_275 <|
  (fitL setting half 18 63).cut tri_1_276 <|
  (fitL setting half 18 63).cut tri_1_277 <|
  (fitL setting half 18 63).cut tri_1_278 <|
  (fitL setting half 18 63).cut tri_1_279 <|
  openL setting tri_1_at_34_second
theorem tri_1_at_38_second : SecondDead (triangleB 63 14 [38]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_305 <|
  (goodL setting half 18 14 _).cutZ tri_1_306 <|
  (goodL setting half 18 14 _).cutZ tri_1_307 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_308 <|
  ColdY.none
theorem tri_1_at_38_dead : TriangleDead 63 14 [38] 0 :=
  (fitL setting half 18 63).cut tri_1_285 <|
  (fitL setting half 18 63).cut tri_1_286 <|
  (fitL setting half 18 63).cut tri_1_287 <|
  (fitL setting half 18 63).cut tri_1_288 <|
  (fitL setting half 18 63).cut tri_1_289 <|
  (fitL setting half 18 63).cut tri_1_290 <|
  (fitL setting half 18 63).cut tri_1_291 <|
  (fitL setting half 18 63).cut tri_1_292 <|
  (fitL setting half 18 63).cut tri_1_293 <|
  (fitL setting half 18 63).cut tri_1_294 <|
  (fitL setting half 18 63).cut tri_1_295 <|
  (fitL setting half 18 63).cut tri_1_296 <|
  (fitL setting half 18 63).cut tri_1_297 <|
  (fitL setting half 18 63).cut tri_1_298 <|
  (fitL setting half 18 63).cut tri_1_299 <|
  (fitL setting half 18 63).cut tri_1_300 <|
  (fitL setting half 18 63).cut tri_1_301 <|
  (fitL setting half 18 63).cut tri_1_302 <|
  (fitL setting half 18 63).cut tri_1_303 <|
  (fitL setting half 18 63).cut tri_1_304 <|
  openL setting tri_1_at_38_second
theorem tri_1_at_39_second : SecondDead (triangleB 63 14 [39]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_326 <|
  (goodL setting half 18 14 _).cutZ tri_1_327 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_328 <|
  ColdY.none
theorem tri_1_at_39_dead : TriangleDead 63 14 [39] 0 :=
  (fitL setting half 18 63).cut tri_1_309 <|
  (fitL setting half 18 63).cut tri_1_310 <|
  (fitL setting half 18 63).cut tri_1_311 <|
  (fitL setting half 18 63).cut tri_1_312 <|
  (fitL setting half 18 63).cut tri_1_313 <|
  (fitL setting half 18 63).cut tri_1_314 <|
  (fitL setting half 18 63).cut tri_1_315 <|
  (fitL setting half 18 63).cut tri_1_316 <|
  (fitL setting half 18 63).cut tri_1_317 <|
  (fitL setting half 18 63).cut tri_1_318 <|
  (fitL setting half 18 63).cut tri_1_319 <|
  (fitL setting half 18 63).cut tri_1_320 <|
  (fitL setting half 18 63).cut tri_1_321 <|
  (fitL setting half 18 63).cut tri_1_322 <|
  (fitL setting half 18 63).cut tri_1_323 <|
  (fitL setting half 18 63).cut tri_1_324 <|
  (fitL setting half 18 63).cut tri_1_325 <|
  openL setting tri_1_at_39_second
theorem tri_1_at_40_second : SecondDead (triangleB 63 14 [40]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_345 <|
  (goodL setting half 18 14 _).cutZ tri_1_346 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_347 <|
  ColdY.none
theorem tri_1_at_40_dead : TriangleDead 63 14 [40] 0 :=
  (fitL setting half 18 63).cut tri_1_329 <|
  (fitL setting half 18 63).cut tri_1_330 <|
  (fitL setting half 18 63).cut tri_1_331 <|
  (fitL setting half 18 63).cut tri_1_332 <|
  (fitL setting half 18 63).cut tri_1_333 <|
  (fitL setting half 18 63).cut tri_1_334 <|
  (fitL setting half 18 63).cut tri_1_335 <|
  (fitL setting half 18 63).cut tri_1_336 <|
  (fitL setting half 18 63).cut tri_1_337 <|
  (fitL setting half 18 63).cut tri_1_338 <|
  (fitL setting half 18 63).cut tri_1_339 <|
  (fitL setting half 18 63).cut tri_1_340 <|
  (fitL setting half 18 63).cut tri_1_341 <|
  (fitL setting half 18 63).cut tri_1_342 <|
  (fitL setting half 18 63).cut tri_1_343 <|
  (fitL setting half 18 63).cut tri_1_344 <|
  openL setting tri_1_at_40_second
theorem tri_1_at_44_second : SecondDead (triangleB 63 14 [44]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_365 <|
  (goodL setting half 18 14 _).cutZ tri_1_366 <|
  (goodL setting half 18 14 _).cutZ tri_1_367 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_368 <|
  ColdY.none
theorem tri_1_at_44_dead : TriangleDead 63 14 [44] 0 :=
  (fitL setting half 18 63).cut tri_1_349 <|
  (fitL setting half 18 63).cut tri_1_350 <|
  (fitL setting half 18 63).cut tri_1_351 <|
  (fitL setting half 18 63).cut tri_1_352 <|
  (fitL setting half 18 63).cut tri_1_353 <|
  (fitL setting half 18 63).cut tri_1_354 <|
  (fitL setting half 18 63).cut tri_1_355 <|
  (fitL setting half 18 63).cut tri_1_356 <|
  (fitL setting half 18 63).cut tri_1_357 <|
  (fitL setting half 18 63).cut tri_1_358 <|
  (fitL setting half 18 63).cut tri_1_359 <|
  (fitL setting half 18 63).cut tri_1_360 <|
  (fitL setting half 18 63).cut tri_1_361 <|
  (fitL setting half 18 63).cut tri_1_362 <|
  (fitL setting half 18 63).cut tri_1_363 <|
  (fitL setting half 18 63).cut tri_1_364 <|
  openL setting tri_1_at_44_second
theorem tri_1_at_51_second : SecondDead (triangleB 63 14 [51]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_393 <|
  (goodL setting half 18 14 _).cutZ tri_1_394 <|
  (goodL setting half 18 14 _).cutZ tri_1_395 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_396 <|
  ColdY.none
theorem tri_1_at_51_dead : TriangleDead 63 14 [51] 0 :=
  (fitL setting half 18 63).cut tri_1_370 <|
  (fitL setting half 18 63).cut tri_1_371 <|
  (fitL setting half 18 63).cut tri_1_372 <|
  (fitL setting half 18 63).cut tri_1_373 <|
  (fitL setting half 18 63).cut tri_1_374 <|
  (fitL setting half 18 63).cut tri_1_375 <|
  (fitL setting half 18 63).cut tri_1_376 <|
  (fitL setting half 18 63).cut tri_1_377 <|
  (fitL setting half 18 63).cut tri_1_378 <|
  (fitL setting half 18 63).cut tri_1_379 <|
  (fitL setting half 18 63).cut tri_1_380 <|
  (fitL setting half 18 63).cut tri_1_381 <|
  (fitL setting half 18 63).cut tri_1_382 <|
  (fitL setting half 18 63).cut tri_1_383 <|
  (fitL setting half 18 63).cut tri_1_384 <|
  (fitL setting half 18 63).cut tri_1_385 <|
  (fitL setting half 18 63).cut tri_1_386 <|
  (fitL setting half 18 63).cut tri_1_387 <|
  (fitL setting half 18 63).cut tri_1_388 <|
  (fitL setting half 18 63).cut tri_1_389 <|
  (fitL setting half 18 63).cut tri_1_390 <|
  (fitL setting half 18 63).cut tri_1_391 <|
  (fitL setting half 18 63).cut tri_1_392 <|
  openL setting tri_1_at_51_second
theorem tri_1_at_52_second : SecondDead (triangleB 63 14 [52]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_417 <|
  (goodL setting half 18 14 _).cutZ tri_1_418 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_419 <|
  ColdY.none
theorem tri_1_at_52_dead : TriangleDead 63 14 [52] 0 :=
  (fitL setting half 18 63).cut tri_1_397 <|
  (fitL setting half 18 63).cut tri_1_398 <|
  (fitL setting half 18 63).cut tri_1_399 <|
  (fitL setting half 18 63).cut tri_1_400 <|
  (fitL setting half 18 63).cut tri_1_401 <|
  (fitL setting half 18 63).cut tri_1_402 <|
  (fitL setting half 18 63).cut tri_1_403 <|
  (fitL setting half 18 63).cut tri_1_404 <|
  (fitL setting half 18 63).cut tri_1_405 <|
  (fitL setting half 18 63).cut tri_1_406 <|
  (fitL setting half 18 63).cut tri_1_407 <|
  (fitL setting half 18 63).cut tri_1_408 <|
  (fitL setting half 18 63).cut tri_1_409 <|
  (fitL setting half 18 63).cut tri_1_410 <|
  (fitL setting half 18 63).cut tri_1_411 <|
  (fitL setting half 18 63).cut tri_1_412 <|
  (fitL setting half 18 63).cut tri_1_413 <|
  (fitL setting half 18 63).cut tri_1_414 <|
  (fitL setting half 18 63).cut tri_1_415 <|
  (fitL setting half 18 63).cut tri_1_416 <|
  openL setting tri_1_at_52_second
theorem tri_1_at_53_second : SecondDead (triangleB 63 14 [53]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_434 <|
  (goodL setting half 18 14 _).cutZ tri_1_435 <|
  (goodL setting half 18 14 _).cutZ tri_1_436 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_437 <|
  ColdY.none
theorem tri_1_at_53_dead : TriangleDead 63 14 [53] 0 :=
  (fitL setting half 18 63).cut tri_1_420 <|
  (fitL setting half 18 63).cut tri_1_421 <|
  (fitL setting half 18 63).cut tri_1_422 <|
  (fitL setting half 18 63).cut tri_1_423 <|
  (fitL setting half 18 63).cut tri_1_424 <|
  (fitL setting half 18 63).cut tri_1_425 <|
  (fitL setting half 18 63).cut tri_1_426 <|
  (fitL setting half 18 63).cut tri_1_427 <|
  (fitL setting half 18 63).cut tri_1_428 <|
  (fitL setting half 18 63).cut tri_1_429 <|
  (fitL setting half 18 63).cut tri_1_430 <|
  (fitL setting half 18 63).cut tri_1_431 <|
  (fitL setting half 18 63).cut tri_1_432 <|
  (fitL setting half 18 63).cut tri_1_433 <|
  openL setting tri_1_at_53_second
theorem tri_1_at_61_second : SecondDead (triangleB 63 14 [61]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_456 <|
  (goodL setting half 18 14 _).cutZ tri_1_457 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_458 <|
  ColdY.none
theorem tri_1_at_61_dead : TriangleDead 63 14 [61] 0 :=
  (fitL setting half 18 63).cut tri_1_439 <|
  (fitL setting half 18 63).cut tri_1_440 <|
  (fitL setting half 18 63).cut tri_1_441 <|
  (fitL setting half 18 63).cut tri_1_442 <|
  (fitL setting half 18 63).cut tri_1_443 <|
  (fitL setting half 18 63).cut tri_1_444 <|
  (fitL setting half 18 63).cut tri_1_445 <|
  (fitL setting half 18 63).cut tri_1_446 <|
  (fitL setting half 18 63).cut tri_1_447 <|
  (fitL setting half 18 63).cut tri_1_448 <|
  (fitL setting half 18 63).cut tri_1_449 <|
  (fitL setting half 18 63).cut tri_1_450 <|
  (fitL setting half 18 63).cut tri_1_451 <|
  (fitL setting half 18 63).cut tri_1_452 <|
  (fitL setting half 18 63).cut tri_1_453 <|
  (fitL setting half 18 63).cut tri_1_454 <|
  (fitL setting half 18 63).cut tri_1_455 <|
  openL setting tri_1_at_61_second
theorem tri_1_at_64_second : SecondDead (triangleB 63 14 [64]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_481 <|
  (goodL setting half 18 14 _).cutZ tri_1_482 <|
  (goodL setting half 18 14 _).cutZ tri_1_483 <|
  (goodL setting half 18 14 _).cutZ tri_1_484 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_485 <|
  ColdY.none
theorem tri_1_at_64_dead : TriangleDead 63 14 [64] 0 :=
  (fitL setting half 18 63).cut tri_1_460 <|
  (fitL setting half 18 63).cut tri_1_461 <|
  (fitL setting half 18 63).cut tri_1_462 <|
  (fitL setting half 18 63).cut tri_1_463 <|
  (fitL setting half 18 63).cut tri_1_464 <|
  (fitL setting half 18 63).cut tri_1_465 <|
  (fitL setting half 18 63).cut tri_1_466 <|
  (fitL setting half 18 63).cut tri_1_467 <|
  (fitL setting half 18 63).cut tri_1_468 <|
  (fitL setting half 18 63).cut tri_1_469 <|
  (fitL setting half 18 63).cut tri_1_470 <|
  (fitL setting half 18 63).cut tri_1_471 <|
  (fitL setting half 18 63).cut tri_1_472 <|
  (fitL setting half 18 63).cut tri_1_473 <|
  (fitL setting half 18 63).cut tri_1_474 <|
  (fitL setting half 18 63).cut tri_1_475 <|
  (fitL setting half 18 63).cut tri_1_476 <|
  (fitL setting half 18 63).cut tri_1_477 <|
  (fitL setting half 18 63).cut tri_1_478 <|
  (fitL setting half 18 63).cut tri_1_479 <|
  (fitL setting half 18 63).cut tri_1_480 <|
  openL setting tri_1_at_64_second
theorem tri_1_at_68_second : SecondDead (triangleB 63 14 [68]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_500 <|
  (goodL setting half 18 14 _).cutZ tri_1_501 <|
  (goodL setting half 18 14 _).cutZ tri_1_502 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_503 <|
  ColdY.none
theorem tri_1_at_68_dead : TriangleDead 63 14 [68] 0 :=
  (fitL setting half 18 63).cut tri_1_487 <|
  (fitL setting half 18 63).cut tri_1_488 <|
  (fitL setting half 18 63).cut tri_1_489 <|
  (fitL setting half 18 63).cut tri_1_490 <|
  (fitL setting half 18 63).cut tri_1_491 <|
  (fitL setting half 18 63).cut tri_1_492 <|
  (fitL setting half 18 63).cut tri_1_493 <|
  (fitL setting half 18 63).cut tri_1_494 <|
  (fitL setting half 18 63).cut tri_1_495 <|
  (fitL setting half 18 63).cut tri_1_496 <|
  (fitL setting half 18 63).cut tri_1_497 <|
  (fitL setting half 18 63).cut tri_1_498 <|
  (fitL setting half 18 63).cut tri_1_499 <|
  openL setting tri_1_at_68_second
theorem tri_1_at_70_second : SecondDead (triangleB 63 14 [70]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_520 <|
  (goodL setting half 18 14 _).cutZ tri_1_521 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_522 <|
  ColdY.none
theorem tri_1_at_70_dead : TriangleDead 63 14 [70] 0 :=
  (fitL setting half 18 63).cut tri_1_505 <|
  (fitL setting half 18 63).cut tri_1_506 <|
  (fitL setting half 18 63).cut tri_1_507 <|
  (fitL setting half 18 63).cut tri_1_508 <|
  (fitL setting half 18 63).cut tri_1_509 <|
  (fitL setting half 18 63).cut tri_1_510 <|
  (fitL setting half 18 63).cut tri_1_511 <|
  (fitL setting half 18 63).cut tri_1_512 <|
  (fitL setting half 18 63).cut tri_1_513 <|
  (fitL setting half 18 63).cut tri_1_514 <|
  (fitL setting half 18 63).cut tri_1_515 <|
  (fitL setting half 18 63).cut tri_1_516 <|
  (fitL setting half 18 63).cut tri_1_517 <|
  (fitL setting half 18 63).cut tri_1_518 <|
  (fitL setting half 18 63).cut tri_1_519 <|
  openL setting tri_1_at_70_second
theorem tri_1_at_73_second : SecondDead (triangleB 63 14 [73]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_538 <|
  (goodL setting half 18 14 _).cutZ tri_1_539 <|
  (goodL setting half 18 14 _).cutZ tri_1_540 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_541 <|
  ColdY.none
theorem tri_1_at_73_dead : TriangleDead 63 14 [73] 0 :=
  (fitL setting half 18 63).cut tri_1_524 <|
  (fitL setting half 18 63).cut tri_1_525 <|
  (fitL setting half 18 63).cut tri_1_526 <|
  (fitL setting half 18 63).cut tri_1_527 <|
  (fitL setting half 18 63).cut tri_1_528 <|
  (fitL setting half 18 63).cut tri_1_529 <|
  (fitL setting half 18 63).cut tri_1_530 <|
  (fitL setting half 18 63).cut tri_1_531 <|
  (fitL setting half 18 63).cut tri_1_532 <|
  (fitL setting half 18 63).cut tri_1_533 <|
  (fitL setting half 18 63).cut tri_1_534 <|
  (fitL setting half 18 63).cut tri_1_535 <|
  (fitL setting half 18 63).cut tri_1_536 <|
  (fitL setting half 18 63).cut tri_1_537 <|
  openL setting tri_1_at_73_second
theorem tri_1_at_74_second : SecondDead (triangleB 63 14 [74]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_560 <|
  (goodL setting half 18 14 _).cutZ tri_1_561 <|
  (goodL setting half 18 14 _).cutZ tri_1_562 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_563 <|
  ColdY.none
theorem tri_1_at_74_dead : TriangleDead 63 14 [74] 0 :=
  (fitL setting half 18 63).cut tri_1_542 <|
  (fitL setting half 18 63).cut tri_1_543 <|
  (fitL setting half 18 63).cut tri_1_544 <|
  (fitL setting half 18 63).cut tri_1_545 <|
  (fitL setting half 18 63).cut tri_1_546 <|
  (fitL setting half 18 63).cut tri_1_547 <|
  (fitL setting half 18 63).cut tri_1_548 <|
  (fitL setting half 18 63).cut tri_1_549 <|
  (fitL setting half 18 63).cut tri_1_550 <|
  (fitL setting half 18 63).cut tri_1_551 <|
  (fitL setting half 18 63).cut tri_1_552 <|
  (fitL setting half 18 63).cut tri_1_553 <|
  (fitL setting half 18 63).cut tri_1_554 <|
  (fitL setting half 18 63).cut tri_1_555 <|
  (fitL setting half 18 63).cut tri_1_556 <|
  (fitL setting half 18 63).cut tri_1_557 <|
  (fitL setting half 18 63).cut tri_1_558 <|
  (fitL setting half 18 63).cut tri_1_559 <|
  openL setting tri_1_at_74_second
theorem tri_1_at_75_second : SecondDead (triangleB 63 14 [75]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_581 <|
  (goodL setting half 18 14 _).cutZ tri_1_582 <|
  (goodL setting half 18 14 _).cutZ tri_1_583 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_584 <|
  ColdY.none
theorem tri_1_at_75_dead : TriangleDead 63 14 [75] 0 :=
  (fitL setting half 18 63).cut tri_1_564 <|
  (fitL setting half 18 63).cut tri_1_565 <|
  (fitL setting half 18 63).cut tri_1_566 <|
  (fitL setting half 18 63).cut tri_1_567 <|
  (fitL setting half 18 63).cut tri_1_568 <|
  (fitL setting half 18 63).cut tri_1_569 <|
  (fitL setting half 18 63).cut tri_1_570 <|
  (fitL setting half 18 63).cut tri_1_571 <|
  (fitL setting half 18 63).cut tri_1_572 <|
  (fitL setting half 18 63).cut tri_1_573 <|
  (fitL setting half 18 63).cut tri_1_574 <|
  (fitL setting half 18 63).cut tri_1_575 <|
  (fitL setting half 18 63).cut tri_1_576 <|
  (fitL setting half 18 63).cut tri_1_577 <|
  (fitL setting half 18 63).cut tri_1_578 <|
  (fitL setting half 18 63).cut tri_1_579 <|
  (fitL setting half 18 63).cut tri_1_580 <|
  openL setting tri_1_at_75_second
theorem tri_1_at_78_second : SecondDead (triangleB 63 14 [78]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_599 <|
  (goodL setting half 18 14 _).cutZ tri_1_600 <|
  (goodL setting half 18 14 _).cutZ tri_1_601 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_602 <|
  ColdY.none
theorem tri_1_at_78_dead : TriangleDead 63 14 [78] 0 :=
  (fitL setting half 18 63).cut tri_1_586 <|
  (fitL setting half 18 63).cut tri_1_587 <|
  (fitL setting half 18 63).cut tri_1_588 <|
  (fitL setting half 18 63).cut tri_1_589 <|
  (fitL setting half 18 63).cut tri_1_590 <|
  (fitL setting half 18 63).cut tri_1_591 <|
  (fitL setting half 18 63).cut tri_1_592 <|
  (fitL setting half 18 63).cut tri_1_593 <|
  (fitL setting half 18 63).cut tri_1_594 <|
  (fitL setting half 18 63).cut tri_1_595 <|
  (fitL setting half 18 63).cut tri_1_596 <|
  (fitL setting half 18 63).cut tri_1_597 <|
  (fitL setting half 18 63).cut tri_1_598 <|
  openL setting tri_1_at_78_second
theorem tri_1_at_81_second : SecondDead (triangleB 63 14 [81]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_622 <|
  (goodL setting half 18 14 _).cutZ tri_1_623 <|
  (goodL setting half 18 14 _).cutZ tri_1_624 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_625 <|
  ColdY.none
theorem tri_1_at_81_dead : TriangleDead 63 14 [81] 0 :=
  (fitL setting half 18 63).cut tri_1_604 <|
  (fitL setting half 18 63).cut tri_1_605 <|
  (fitL setting half 18 63).cut tri_1_606 <|
  (fitL setting half 18 63).cut tri_1_607 <|
  (fitL setting half 18 63).cut tri_1_608 <|
  (fitL setting half 18 63).cut tri_1_609 <|
  (fitL setting half 18 63).cut tri_1_610 <|
  (fitL setting half 18 63).cut tri_1_611 <|
  (fitL setting half 18 63).cut tri_1_612 <|
  (fitL setting half 18 63).cut tri_1_613 <|
  (fitL setting half 18 63).cut tri_1_614 <|
  (fitL setting half 18 63).cut tri_1_615 <|
  (fitL setting half 18 63).cut tri_1_616 <|
  (fitL setting half 18 63).cut tri_1_617 <|
  (fitL setting half 18 63).cut tri_1_618 <|
  (fitL setting half 18 63).cut tri_1_619 <|
  (fitL setting half 18 63).cut tri_1_620 <|
  (fitL setting half 18 63).cut tri_1_621 <|
  openL setting tri_1_at_81_second
theorem tri_1_at_86_second : SecondDead (triangleB 63 14 [86]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_640 <|
  (goodL setting half 18 14 _).cutZ tri_1_641 <|
  (goodL setting half 18 14 _).cutZ tri_1_642 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_643 <|
  ColdY.none
theorem tri_1_at_86_dead : TriangleDead 63 14 [86] 0 :=
  (fitL setting half 18 63).cut tri_1_627 <|
  (fitL setting half 18 63).cut tri_1_628 <|
  (fitL setting half 18 63).cut tri_1_629 <|
  (fitL setting half 18 63).cut tri_1_630 <|
  (fitL setting half 18 63).cut tri_1_631 <|
  (fitL setting half 18 63).cut tri_1_632 <|
  (fitL setting half 18 63).cut tri_1_633 <|
  (fitL setting half 18 63).cut tri_1_634 <|
  (fitL setting half 18 63).cut tri_1_635 <|
  (fitL setting half 18 63).cut tri_1_636 <|
  (fitL setting half 18 63).cut tri_1_637 <|
  (fitL setting half 18 63).cut tri_1_638 <|
  (fitL setting half 18 63).cut tri_1_639 <|
  openL setting tri_1_at_86_second
theorem tri_1_at_88_second : SecondDead (triangleB 63 14 [88]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_661 <|
  (goodL setting half 18 14 _).cutZ tri_1_662 <|
  (goodL setting half 18 14 _).cutZ tri_1_663 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_664 <|
  ColdY.none
theorem tri_1_at_88_dead : TriangleDead 63 14 [88] 0 :=
  (fitL setting half 18 63).cut tri_1_645 <|
  (fitL setting half 18 63).cut tri_1_646 <|
  (fitL setting half 18 63).cut tri_1_647 <|
  (fitL setting half 18 63).cut tri_1_648 <|
  (fitL setting half 18 63).cut tri_1_649 <|
  (fitL setting half 18 63).cut tri_1_650 <|
  (fitL setting half 18 63).cut tri_1_651 <|
  (fitL setting half 18 63).cut tri_1_652 <|
  (fitL setting half 18 63).cut tri_1_653 <|
  (fitL setting half 18 63).cut tri_1_654 <|
  (fitL setting half 18 63).cut tri_1_655 <|
  (fitL setting half 18 63).cut tri_1_656 <|
  (fitL setting half 18 63).cut tri_1_657 <|
  (fitL setting half 18 63).cut tri_1_658 <|
  (fitL setting half 18 63).cut tri_1_659 <|
  (fitL setting half 18 63).cut tri_1_660 <|
  openL setting tri_1_at_88_second
theorem tri_1_at_89_second : SecondDead (triangleB 63 14 [89]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_677 <|
  (goodL setting half 18 14 _).cutZ tri_1_678 <|
  (goodL setting half 18 14 _).cutZ tri_1_679 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_680 <|
  ColdY.none
theorem tri_1_at_89_dead : TriangleDead 63 14 [89] 0 :=
  (fitL setting half 18 63).cut tri_1_665 <|
  (fitL setting half 18 63).cut tri_1_666 <|
  (fitL setting half 18 63).cut tri_1_667 <|
  (fitL setting half 18 63).cut tri_1_668 <|
  (fitL setting half 18 63).cut tri_1_669 <|
  (fitL setting half 18 63).cut tri_1_670 <|
  (fitL setting half 18 63).cut tri_1_671 <|
  (fitL setting half 18 63).cut tri_1_672 <|
  (fitL setting half 18 63).cut tri_1_673 <|
  (fitL setting half 18 63).cut tri_1_674 <|
  (fitL setting half 18 63).cut tri_1_675 <|
  (fitL setting half 18 63).cut tri_1_676 <|
  openL setting tri_1_at_89_second
theorem tri_1_at_92_second : SecondDead (triangleB 63 14 [92]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_702 <|
  (goodL setting half 18 14 _).cutZ tri_1_703 <|
  (goodL setting half 18 14 _).cutZ tri_1_704 <|
  (goodL setting half 18 14 _).cutZ tri_1_705 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_706 <|
  (goodL setting half 18 14 _).cutY tri_1_707 <|
  ColdY.none
theorem tri_1_at_92_dead : TriangleDead 63 14 [92] 0 :=
  (fitL setting half 18 63).cut tri_1_682 <|
  (fitL setting half 18 63).cut tri_1_683 <|
  (fitL setting half 18 63).cut tri_1_684 <|
  (fitL setting half 18 63).cut tri_1_685 <|
  (fitL setting half 18 63).cut tri_1_686 <|
  (fitL setting half 18 63).cut tri_1_687 <|
  (fitL setting half 18 63).cut tri_1_688 <|
  (fitL setting half 18 63).cut tri_1_689 <|
  (fitL setting half 18 63).cut tri_1_690 <|
  (fitL setting half 18 63).cut tri_1_691 <|
  (fitL setting half 18 63).cut tri_1_692 <|
  (fitL setting half 18 63).cut tri_1_693 <|
  (fitL setting half 18 63).cut tri_1_694 <|
  (fitL setting half 18 63).cut tri_1_695 <|
  (fitL setting half 18 63).cut tri_1_696 <|
  (fitL setting half 18 63).cut tri_1_697 <|
  (fitL setting half 18 63).cut tri_1_698 <|
  (fitL setting half 18 63).cut tri_1_699 <|
  (fitL setting half 18 63).cut tri_1_700 <|
  (fitL setting half 18 63).cut tri_1_701 <|
  openL setting tri_1_at_92_second
theorem tri_1_at_96_second : SecondDead (triangleB 63 14 [96]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_731 <|
  (goodL setting half 18 14 _).cutZ tri_1_732 <|
  (goodL setting half 18 14 _).cutZ tri_1_733 <|
  (goodL setting half 18 14 _).cutZ tri_1_734 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_735 <|
  (goodL setting half 18 14 _).cutY tri_1_736 <|
  ColdY.none
theorem tri_1_at_96_dead : TriangleDead 63 14 [96] 0 :=
  (fitL setting half 18 63).cut tri_1_709 <|
  (fitL setting half 18 63).cut tri_1_710 <|
  (fitL setting half 18 63).cut tri_1_711 <|
  (fitL setting half 18 63).cut tri_1_712 <|
  (fitL setting half 18 63).cut tri_1_713 <|
  (fitL setting half 18 63).cut tri_1_714 <|
  (fitL setting half 18 63).cut tri_1_715 <|
  (fitL setting half 18 63).cut tri_1_716 <|
  (fitL setting half 18 63).cut tri_1_717 <|
  (fitL setting half 18 63).cut tri_1_718 <|
  (fitL setting half 18 63).cut tri_1_719 <|
  (fitL setting half 18 63).cut tri_1_720 <|
  (fitL setting half 18 63).cut tri_1_721 <|
  (fitL setting half 18 63).cut tri_1_722 <|
  (fitL setting half 18 63).cut tri_1_723 <|
  (fitL setting half 18 63).cut tri_1_724 <|
  (fitL setting half 18 63).cut tri_1_725 <|
  (fitL setting half 18 63).cut tri_1_726 <|
  (fitL setting half 18 63).cut tri_1_727 <|
  (fitL setting half 18 63).cut tri_1_728 <|
  (fitL setting half 18 63).cut tri_1_729 <|
  (fitL setting half 18 63).cut tri_1_730 <|
  openL setting tri_1_at_96_second
theorem tri_1_at_101_second : SecondDead (triangleB 63 14 [101]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_752 <|
  (goodL setting half 18 14 _).cutZ tri_1_753 <|
  (goodL setting half 18 14 _).cutZ tri_1_754 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_755 <|
  ColdY.none
theorem tri_1_at_101_dead : TriangleDead 63 14 [101] 0 :=
  (fitL setting half 18 63).cut tri_1_738 <|
  (fitL setting half 18 63).cut tri_1_739 <|
  (fitL setting half 18 63).cut tri_1_740 <|
  (fitL setting half 18 63).cut tri_1_741 <|
  (fitL setting half 18 63).cut tri_1_742 <|
  (fitL setting half 18 63).cut tri_1_743 <|
  (fitL setting half 18 63).cut tri_1_744 <|
  (fitL setting half 18 63).cut tri_1_745 <|
  (fitL setting half 18 63).cut tri_1_746 <|
  (fitL setting half 18 63).cut tri_1_747 <|
  (fitL setting half 18 63).cut tri_1_748 <|
  (fitL setting half 18 63).cut tri_1_749 <|
  (fitL setting half 18 63).cut tri_1_750 <|
  (fitL setting half 18 63).cut tri_1_751 <|
  openL setting tri_1_at_101_second
theorem tri_1_at_102_second : SecondDead (triangleB 63 14 [102]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_766 <|
  (goodL setting half 18 14 _).cutZ tri_1_767 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_768 <|
  ColdY.none
theorem tri_1_at_102_dead : TriangleDead 63 14 [102] 0 :=
  (fitL setting half 18 63).cut tri_1_756 <|
  (fitL setting half 18 63).cut tri_1_757 <|
  (fitL setting half 18 63).cut tri_1_758 <|
  (fitL setting half 18 63).cut tri_1_759 <|
  (fitL setting half 18 63).cut tri_1_760 <|
  (fitL setting half 18 63).cut tri_1_761 <|
  (fitL setting half 18 63).cut tri_1_762 <|
  (fitL setting half 18 63).cut tri_1_763 <|
  (fitL setting half 18 63).cut tri_1_764 <|
  (fitL setting half 18 63).cut tri_1_765 <|
  openL setting tri_1_at_102_second
theorem tri_1_at_106_second : SecondDead (triangleB 63 14 [106]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_782 <|
  (goodL setting half 18 14 _).cutZ tri_1_783 <|
  (goodL setting half 18 14 _).cutZ tri_1_784 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_785 <|
  ColdY.none
theorem tri_1_at_106_dead : TriangleDead 63 14 [106] 0 :=
  (fitL setting half 18 63).cut tri_1_770 <|
  (fitL setting half 18 63).cut tri_1_771 <|
  (fitL setting half 18 63).cut tri_1_772 <|
  (fitL setting half 18 63).cut tri_1_773 <|
  (fitL setting half 18 63).cut tri_1_774 <|
  (fitL setting half 18 63).cut tri_1_775 <|
  (fitL setting half 18 63).cut tri_1_776 <|
  (fitL setting half 18 63).cut tri_1_777 <|
  (fitL setting half 18 63).cut tri_1_778 <|
  (fitL setting half 18 63).cut tri_1_779 <|
  (fitL setting half 18 63).cut tri_1_780 <|
  (fitL setting half 18 63).cut tri_1_781 <|
  openL setting tri_1_at_106_second
theorem tri_1_at_107_second : SecondDead (triangleB 63 14 [107]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_795 <|
  (goodL setting half 18 14 _).cutZ tri_1_796 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_797 <|
  ColdY.none
theorem tri_1_at_107_dead : TriangleDead 63 14 [107] 0 :=
  (fitL setting half 18 63).cut tri_1_786 <|
  (fitL setting half 18 63).cut tri_1_787 <|
  (fitL setting half 18 63).cut tri_1_788 <|
  (fitL setting half 18 63).cut tri_1_789 <|
  (fitL setting half 18 63).cut tri_1_790 <|
  (fitL setting half 18 63).cut tri_1_791 <|
  (fitL setting half 18 63).cut tri_1_792 <|
  (fitL setting half 18 63).cut tri_1_793 <|
  (fitL setting half 18 63).cut tri_1_794 <|
  openL setting tri_1_at_107_second
theorem tri_1_at_113_second : SecondDead (triangleB 63 14 [113]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_811 <|
  (goodL setting half 18 14 _).cutZ tri_1_812 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_813 <|
  ColdY.none
theorem tri_1_at_113_dead : TriangleDead 63 14 [113] 0 :=
  (fitL setting half 18 63).cut tri_1_799 <|
  (fitL setting half 18 63).cut tri_1_800 <|
  (fitL setting half 18 63).cut tri_1_801 <|
  (fitL setting half 18 63).cut tri_1_802 <|
  (fitL setting half 18 63).cut tri_1_803 <|
  (fitL setting half 18 63).cut tri_1_804 <|
  (fitL setting half 18 63).cut tri_1_805 <|
  (fitL setting half 18 63).cut tri_1_806 <|
  (fitL setting half 18 63).cut tri_1_807 <|
  (fitL setting half 18 63).cut tri_1_808 <|
  (fitL setting half 18 63).cut tri_1_809 <|
  (fitL setting half 18 63).cut tri_1_810 <|
  openL setting tri_1_at_113_second
theorem tri_1_at_114_second : SecondDead (triangleB 63 14 [114]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_826 <|
  (goodL setting half 18 14 _).cutZ tri_1_827 <|
  (goodL setting half 18 14 _).cutZ tri_1_828 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_829 <|
  ColdY.none
theorem tri_1_at_114_dead : TriangleDead 63 14 [114] 0 :=
  (fitL setting half 18 63).cut tri_1_814 <|
  (fitL setting half 18 63).cut tri_1_815 <|
  (fitL setting half 18 63).cut tri_1_816 <|
  (fitL setting half 18 63).cut tri_1_817 <|
  (fitL setting half 18 63).cut tri_1_818 <|
  (fitL setting half 18 63).cut tri_1_819 <|
  (fitL setting half 18 63).cut tri_1_820 <|
  (fitL setting half 18 63).cut tri_1_821 <|
  (fitL setting half 18 63).cut tri_1_822 <|
  (fitL setting half 18 63).cut tri_1_823 <|
  (fitL setting half 18 63).cut tri_1_824 <|
  (fitL setting half 18 63).cut tri_1_825 <|
  openL setting tri_1_at_114_second
theorem tri_1_at_124_dead : TriangleDead 63 14 [124] 0 :=
  (fitL setting half 18 63).cut tri_1_831 <|
  (fitL setting half 18 63).cut tri_1_832 <|
  (fitL setting half 18 63).cut tri_1_833 <|
  (fitL setting half 18 63).cut tri_1_834 <|
  (fitL setting half 18 63).cut tri_1_835 <|
  (fitL setting half 18 63).cut tri_1_836 <|
  (fitL setting half 18 63).cut tri_1_837 <|
  (fitL setting half 18 63).stop tri_1_838
theorem tri_1_at_133_second : SecondDead (triangleB 63 14 [133]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_863 <|
  (goodL setting half 18 14 _).cutZ tri_1_864 <|
  (goodL setting half 18 14 _).cutZ tri_1_865 <|
  (goodL setting half 18 14 _).cutZ tri_1_866 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_867 <|
  (goodL setting half 18 14 _).cutY tri_1_868 <|
  ColdY.none
theorem tri_1_at_133_dead : TriangleDead 63 14 [133] 0 :=
  (fitL setting half 18 63).cut tri_1_840 <|
  (fitL setting half 18 63).cut tri_1_841 <|
  (fitL setting half 18 63).cut tri_1_842 <|
  (fitL setting half 18 63).cut tri_1_843 <|
  (fitL setting half 18 63).cut tri_1_844 <|
  (fitL setting half 18 63).cut tri_1_845 <|
  (fitL setting half 18 63).cut tri_1_846 <|
  (fitL setting half 18 63).cut tri_1_847 <|
  (fitL setting half 18 63).cut tri_1_848 <|
  (fitL setting half 18 63).cut tri_1_849 <|
  (fitL setting half 18 63).cut tri_1_850 <|
  (fitL setting half 18 63).cut tri_1_851 <|
  (fitL setting half 18 63).cut tri_1_852 <|
  (fitL setting half 18 63).cut tri_1_853 <|
  (fitL setting half 18 63).cut tri_1_854 <|
  (fitL setting half 18 63).cut tri_1_855 <|
  (fitL setting half 18 63).cut tri_1_856 <|
  (fitL setting half 18 63).cut tri_1_857 <|
  (fitL setting half 18 63).cut tri_1_858 <|
  (fitL setting half 18 63).cut tri_1_859 <|
  (fitL setting half 18 63).cut tri_1_860 <|
  (fitL setting half 18 63).cut tri_1_861 <|
  (fitL setting half 18 63).cut tri_1_862 <|
  openL setting tri_1_at_133_second
theorem tri_1_at_134_second : SecondDead (triangleB 63 14 [134]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_883 <|
  (goodL setting half 18 14 _).cutZ tri_1_884 <|
  (goodL setting half 18 14 _).cutZ tri_1_885 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_886 <|
  ColdY.none
theorem tri_1_at_134_dead : TriangleDead 63 14 [134] 0 :=
  (fitL setting half 18 63).cut tri_1_869 <|
  (fitL setting half 18 63).cut tri_1_870 <|
  (fitL setting half 18 63).cut tri_1_871 <|
  (fitL setting half 18 63).cut tri_1_872 <|
  (fitL setting half 18 63).cut tri_1_873 <|
  (fitL setting half 18 63).cut tri_1_874 <|
  (fitL setting half 18 63).cut tri_1_875 <|
  (fitL setting half 18 63).cut tri_1_876 <|
  (fitL setting half 18 63).cut tri_1_877 <|
  (fitL setting half 18 63).cut tri_1_878 <|
  (fitL setting half 18 63).cut tri_1_879 <|
  (fitL setting half 18 63).cut tri_1_880 <|
  (fitL setting half 18 63).cut tri_1_881 <|
  (fitL setting half 18 63).cut tri_1_882 <|
  openL setting tri_1_at_134_second
theorem tri_1_at_136_second : SecondDead (triangleB 63 14 [136]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_902 <|
  (goodL setting half 18 14 _).cutZ tri_1_903 <|
  (goodL setting half 18 14 _).cutZ tri_1_904 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_905 <|
  ColdY.none
theorem tri_1_at_136_dead : TriangleDead 63 14 [136] 0 :=
  (fitL setting half 18 63).cut tri_1_888 <|
  (fitL setting half 18 63).cut tri_1_889 <|
  (fitL setting half 18 63).cut tri_1_890 <|
  (fitL setting half 18 63).cut tri_1_891 <|
  (fitL setting half 18 63).cut tri_1_892 <|
  (fitL setting half 18 63).cut tri_1_893 <|
  (fitL setting half 18 63).cut tri_1_894 <|
  (fitL setting half 18 63).cut tri_1_895 <|
  (fitL setting half 18 63).cut tri_1_896 <|
  (fitL setting half 18 63).cut tri_1_897 <|
  (fitL setting half 18 63).cut tri_1_898 <|
  (fitL setting half 18 63).cut tri_1_899 <|
  (fitL setting half 18 63).cut tri_1_900 <|
  (fitL setting half 18 63).cut tri_1_901 <|
  openL setting tri_1_at_136_second
theorem tri_1_at_138_second : SecondDead (triangleB 63 14 [138]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_922 <|
  (goodL setting half 18 14 _).cutZ tri_1_923 <|
  (goodL setting half 18 14 _).cutZ tri_1_924 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_925 <|
  ColdY.none
theorem tri_1_at_138_dead : TriangleDead 63 14 [138] 0 :=
  (fitL setting half 18 63).cut tri_1_907 <|
  (fitL setting half 18 63).cut tri_1_908 <|
  (fitL setting half 18 63).cut tri_1_909 <|
  (fitL setting half 18 63).cut tri_1_910 <|
  (fitL setting half 18 63).cut tri_1_911 <|
  (fitL setting half 18 63).cut tri_1_912 <|
  (fitL setting half 18 63).cut tri_1_913 <|
  (fitL setting half 18 63).cut tri_1_914 <|
  (fitL setting half 18 63).cut tri_1_915 <|
  (fitL setting half 18 63).cut tri_1_916 <|
  (fitL setting half 18 63).cut tri_1_917 <|
  (fitL setting half 18 63).cut tri_1_918 <|
  (fitL setting half 18 63).cut tri_1_919 <|
  (fitL setting half 18 63).cut tri_1_920 <|
  (fitL setting half 18 63).cut tri_1_921 <|
  openL setting tri_1_at_138_second
theorem tri_1_at_144_second : SecondDead (triangleB 63 14 [144]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_937 <|
  (goodL setting half 18 14 _).cutZ tri_1_938 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_939 <|
  ColdY.none
theorem tri_1_at_144_dead : TriangleDead 63 14 [144] 0 :=
  (fitL setting half 18 63).cut tri_1_927 <|
  (fitL setting half 18 63).cut tri_1_928 <|
  (fitL setting half 18 63).cut tri_1_929 <|
  (fitL setting half 18 63).cut tri_1_930 <|
  (fitL setting half 18 63).cut tri_1_931 <|
  (fitL setting half 18 63).cut tri_1_932 <|
  (fitL setting half 18 63).cut tri_1_933 <|
  (fitL setting half 18 63).cut tri_1_934 <|
  (fitL setting half 18 63).cut tri_1_935 <|
  (fitL setting half 18 63).cut tri_1_936 <|
  openL setting tri_1_at_144_second
theorem tri_1_at_147_second : SecondDead (triangleB 63 14 [147]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_954 <|
  (goodL setting half 18 14 _).cutZ tri_1_955 <|
  (goodL setting half 18 14 _).cutZ tri_1_956 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_957 <|
  ColdY.none
theorem tri_1_at_147_dead : TriangleDead 63 14 [147] 0 :=
  (fitL setting half 18 63).cut tri_1_941 <|
  (fitL setting half 18 63).cut tri_1_942 <|
  (fitL setting half 18 63).cut tri_1_943 <|
  (fitL setting half 18 63).cut tri_1_944 <|
  (fitL setting half 18 63).cut tri_1_945 <|
  (fitL setting half 18 63).cut tri_1_946 <|
  (fitL setting half 18 63).cut tri_1_947 <|
  (fitL setting half 18 63).cut tri_1_948 <|
  (fitL setting half 18 63).cut tri_1_949 <|
  (fitL setting half 18 63).cut tri_1_950 <|
  (fitL setting half 18 63).cut tri_1_951 <|
  (fitL setting half 18 63).cut tri_1_952 <|
  (fitL setting half 18 63).cut tri_1_953 <|
  openL setting tri_1_at_147_second
theorem tri_1_at_151_second : SecondDead (triangleB 63 14 [151]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_968 <|
  (goodL setting half 18 14 _).cutZ tri_1_969 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_970 <|
  ColdY.none
theorem tri_1_at_151_dead : TriangleDead 63 14 [151] 0 :=
  (fitL setting half 18 63).cut tri_1_959 <|
  (fitL setting half 18 63).cut tri_1_960 <|
  (fitL setting half 18 63).cut tri_1_961 <|
  (fitL setting half 18 63).cut tri_1_962 <|
  (fitL setting half 18 63).cut tri_1_963 <|
  (fitL setting half 18 63).cut tri_1_964 <|
  (fitL setting half 18 63).cut tri_1_965 <|
  (fitL setting half 18 63).cut tri_1_966 <|
  (fitL setting half 18 63).cut tri_1_967 <|
  openL setting tri_1_at_151_second
theorem tri_1_at_152_second : SecondDead (triangleB 63 14 [152]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_979 <|
  (goodL setting half 18 14 _).cutZ tri_1_980 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_981 <|
  ColdY.none
theorem tri_1_at_152_dead : TriangleDead 63 14 [152] 0 :=
  (fitL setting half 18 63).cut tri_1_971 <|
  (fitL setting half 18 63).cut tri_1_972 <|
  (fitL setting half 18 63).cut tri_1_973 <|
  (fitL setting half 18 63).cut tri_1_974 <|
  (fitL setting half 18 63).cut tri_1_975 <|
  (fitL setting half 18 63).cut tri_1_976 <|
  (fitL setting half 18 63).cut tri_1_977 <|
  (fitL setting half 18 63).cut tri_1_978 <|
  openL setting tri_1_at_152_second
theorem tri_1_at_155_second : SecondDead (triangleB 63 14 [155]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_996 <|
  (goodL setting half 18 14 _).cutZ tri_1_997 <|
  (goodL setting half 18 14 _).cutZ tri_1_998 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_999 <|
  ColdY.none
theorem tri_1_at_155_dead : TriangleDead 63 14 [155] 0 :=
  (fitL setting half 18 63).cut tri_1_983 <|
  (fitL setting half 18 63).cut tri_1_984 <|
  (fitL setting half 18 63).cut tri_1_985 <|
  (fitL setting half 18 63).cut tri_1_986 <|
  (fitL setting half 18 63).cut tri_1_987 <|
  (fitL setting half 18 63).cut tri_1_988 <|
  (fitL setting half 18 63).cut tri_1_989 <|
  (fitL setting half 18 63).cut tri_1_990 <|
  (fitL setting half 18 63).cut tri_1_991 <|
  (fitL setting half 18 63).cut tri_1_992 <|
  (fitL setting half 18 63).cut tri_1_993 <|
  (fitL setting half 18 63).cut tri_1_994 <|
  (fitL setting half 18 63).cut tri_1_995 <|
  openL setting tri_1_at_155_second
theorem tri_1_at_159_dead : TriangleDead 63 14 [159] 0 :=
  (fitL setting half 18 63).cut tri_1_1001 <|
  (fitL setting half 18 63).cut tri_1_1002 <|
  (fitL setting half 18 63).cut tri_1_1003 <|
  (fitL setting half 18 63).cut tri_1_1004 <|
  (fitL setting half 18 63).cut tri_1_1005 <|
  (fitL setting half 18 63).cut tri_1_1006 <|
  (fitL setting half 18 63).cut tri_1_1007 <|
  (fitL setting half 18 63).stop tri_1_1008
theorem tri_1_at_162_dead : TriangleDead 63 14 [162] 0 :=
  (fitL setting half 18 63).cut tri_1_1010 <|
  (fitL setting half 18 63).cut tri_1_1011 <|
  (fitL setting half 18 63).cut tri_1_1012 <|
  (fitL setting half 18 63).cut tri_1_1013 <|
  (fitL setting half 18 63).cut tri_1_1014 <|
  (fitL setting half 18 63).cut tri_1_1015 <|
  (fitL setting half 18 63).cut tri_1_1016 <|
  (fitL setting half 18 63).cut tri_1_1017 <|
  (fitL setting half 18 63).stop tri_1_1018
theorem tri_1_at_163_dead : TriangleDead 63 14 [163] 0 :=
  (fitL setting half 18 63).cut tri_1_1019 <|
  (fitL setting half 18 63).cut tri_1_1020 <|
  (fitL setting half 18 63).cut tri_1_1021 <|
  (fitL setting half 18 63).cut tri_1_1022 <|
  (fitL setting half 18 63).cut tri_1_1023 <|
  (fitL setting half 18 63).cut tri_1_1024 <|
  (fitL setting half 18 63).cut tri_1_1025 <|
  (fitL setting half 18 63).stop tri_1_1026
theorem tri_1_at_165_second : SecondDead (triangleB 63 14 [165]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1042 <|
  (goodL setting half 18 14 _).cutZ tri_1_1043 <|
  (goodL setting half 18 14 _).cutZ tri_1_1044 <|
  (goodL setting half 18 14 _).cutZ tri_1_1045 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1046 <|
  ColdY.none
theorem tri_1_at_165_dead : TriangleDead 63 14 [165] 0 :=
  (fitL setting half 18 63).cut tri_1_1028 <|
  (fitL setting half 18 63).cut tri_1_1029 <|
  (fitL setting half 18 63).cut tri_1_1030 <|
  (fitL setting half 18 63).cut tri_1_1031 <|
  (fitL setting half 18 63).cut tri_1_1032 <|
  (fitL setting half 18 63).cut tri_1_1033 <|
  (fitL setting half 18 63).cut tri_1_1034 <|
  (fitL setting half 18 63).cut tri_1_1035 <|
  (fitL setting half 18 63).cut tri_1_1036 <|
  (fitL setting half 18 63).cut tri_1_1037 <|
  (fitL setting half 18 63).cut tri_1_1038 <|
  (fitL setting half 18 63).cut tri_1_1039 <|
  (fitL setting half 18 63).cut tri_1_1040 <|
  (fitL setting half 18 63).cut tri_1_1041 <|
  openL setting tri_1_at_165_second
theorem tri_1_at_167_second : SecondDead (triangleB 63 14 [167]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1055 <|
  (goodL setting half 18 14 _).cutZ tri_1_1056 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1057 <|
  ColdY.none
theorem tri_1_at_167_dead : TriangleDead 63 14 [167] 0 :=
  (fitL setting half 18 63).cut tri_1_1048 <|
  (fitL setting half 18 63).cut tri_1_1049 <|
  (fitL setting half 18 63).cut tri_1_1050 <|
  (fitL setting half 18 63).cut tri_1_1051 <|
  (fitL setting half 18 63).cut tri_1_1052 <|
  (fitL setting half 18 63).cut tri_1_1053 <|
  (fitL setting half 18 63).cut tri_1_1054 <|
  openL setting tri_1_at_167_second
theorem tri_1_at_171_second : SecondDead (triangleB 63 14 [171]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1070 <|
  (goodL setting half 18 14 _).cutZ tri_1_1071 <|
  (goodL setting half 18 14 _).cutZ tri_1_1072 <|
  (goodL setting half 18 14 _).cutZ tri_1_1073 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1074 <|
  ColdY.none
theorem tri_1_at_171_dead : TriangleDead 63 14 [171] 0 :=
  (fitL setting half 18 63).cut tri_1_1059 <|
  (fitL setting half 18 63).cut tri_1_1060 <|
  (fitL setting half 18 63).cut tri_1_1061 <|
  (fitL setting half 18 63).cut tri_1_1062 <|
  (fitL setting half 18 63).cut tri_1_1063 <|
  (fitL setting half 18 63).cut tri_1_1064 <|
  (fitL setting half 18 63).cut tri_1_1065 <|
  (fitL setting half 18 63).cut tri_1_1066 <|
  (fitL setting half 18 63).cut tri_1_1067 <|
  (fitL setting half 18 63).cut tri_1_1068 <|
  (fitL setting half 18 63).cut tri_1_1069 <|
  openL setting tri_1_at_171_second
theorem tri_1_at_174_second : SecondDead (triangleB 63 14 [174]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1088 <|
  (goodL setting half 18 14 _).cutZ tri_1_1089 <|
  (goodL setting half 18 14 _).cutZ tri_1_1090 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1091 <|
  ColdY.none
theorem tri_1_at_174_dead : TriangleDead 63 14 [174] 0 :=
  (fitL setting half 18 63).cut tri_1_1076 <|
  (fitL setting half 18 63).cut tri_1_1077 <|
  (fitL setting half 18 63).cut tri_1_1078 <|
  (fitL setting half 18 63).cut tri_1_1079 <|
  (fitL setting half 18 63).cut tri_1_1080 <|
  (fitL setting half 18 63).cut tri_1_1081 <|
  (fitL setting half 18 63).cut tri_1_1082 <|
  (fitL setting half 18 63).cut tri_1_1083 <|
  (fitL setting half 18 63).cut tri_1_1084 <|
  (fitL setting half 18 63).cut tri_1_1085 <|
  (fitL setting half 18 63).cut tri_1_1086 <|
  (fitL setting half 18 63).cut tri_1_1087 <|
  openL setting tri_1_at_174_second
theorem tri_1_at_180_second : SecondDead (triangleB 63 14 [180]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1103 <|
  (goodL setting half 18 14 _).cutZ tri_1_1104 <|
  (goodL setting half 18 14 _).cutZ tri_1_1105 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1106 <|
  ColdY.none
theorem tri_1_at_180_dead : TriangleDead 63 14 [180] 0 :=
  (fitL setting half 18 63).cut tri_1_1093 <|
  (fitL setting half 18 63).cut tri_1_1094 <|
  (fitL setting half 18 63).cut tri_1_1095 <|
  (fitL setting half 18 63).cut tri_1_1096 <|
  (fitL setting half 18 63).cut tri_1_1097 <|
  (fitL setting half 18 63).cut tri_1_1098 <|
  (fitL setting half 18 63).cut tri_1_1099 <|
  (fitL setting half 18 63).cut tri_1_1100 <|
  (fitL setting half 18 63).cut tri_1_1101 <|
  (fitL setting half 18 63).cut tri_1_1102 <|
  openL setting tri_1_at_180_second
theorem tri_1_at_188_second : SecondDead (triangleB 63 14 [188]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1121 <|
  (goodL setting half 18 14 _).cutZ tri_1_1122 <|
  (goodL setting half 18 14 _).cutZ tri_1_1123 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1124 <|
  ColdY.none
theorem tri_1_at_188_dead : TriangleDead 63 14 [188] 0 :=
  (fitL setting half 18 63).cut tri_1_1108 <|
  (fitL setting half 18 63).cut tri_1_1109 <|
  (fitL setting half 18 63).cut tri_1_1110 <|
  (fitL setting half 18 63).cut tri_1_1111 <|
  (fitL setting half 18 63).cut tri_1_1112 <|
  (fitL setting half 18 63).cut tri_1_1113 <|
  (fitL setting half 18 63).cut tri_1_1114 <|
  (fitL setting half 18 63).cut tri_1_1115 <|
  (fitL setting half 18 63).cut tri_1_1116 <|
  (fitL setting half 18 63).cut tri_1_1117 <|
  (fitL setting half 18 63).cut tri_1_1118 <|
  (fitL setting half 18 63).cut tri_1_1119 <|
  (fitL setting half 18 63).cut tri_1_1120 <|
  openL setting tri_1_at_188_second
theorem tri_1_at_196_second : SecondDead (triangleB 63 14 [196]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1134 <|
  (goodL setting half 18 14 _).cutZ tri_1_1135 <|
  (goodL setting half 18 14 _).cutZ tri_1_1136 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1137 <|
  ColdY.none
theorem tri_1_at_196_dead : TriangleDead 63 14 [196] 0 :=
  (fitL setting half 18 63).cut tri_1_1126 <|
  (fitL setting half 18 63).cut tri_1_1127 <|
  (fitL setting half 18 63).cut tri_1_1128 <|
  (fitL setting half 18 63).cut tri_1_1129 <|
  (fitL setting half 18 63).cut tri_1_1130 <|
  (fitL setting half 18 63).cut tri_1_1131 <|
  (fitL setting half 18 63).cut tri_1_1132 <|
  (fitL setting half 18 63).cut tri_1_1133 <|
  openL setting tri_1_at_196_second
theorem tri_1_at_214_second : SecondDead (triangleB 63 14 [214]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1151 <|
  (goodL setting half 18 14 _).cutZ tri_1_1152 <|
  (goodL setting half 18 14 _).cutZ tri_1_1153 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1154 <|
  ColdY.none
theorem tri_1_at_214_dead : TriangleDead 63 14 [214] 0 :=
  (fitL setting half 18 63).cut tri_1_1139 <|
  (fitL setting half 18 63).cut tri_1_1140 <|
  (fitL setting half 18 63).cut tri_1_1141 <|
  (fitL setting half 18 63).cut tri_1_1142 <|
  (fitL setting half 18 63).cut tri_1_1143 <|
  (fitL setting half 18 63).cut tri_1_1144 <|
  (fitL setting half 18 63).cut tri_1_1145 <|
  (fitL setting half 18 63).cut tri_1_1146 <|
  (fitL setting half 18 63).cut tri_1_1147 <|
  (fitL setting half 18 63).cut tri_1_1148 <|
  (fitL setting half 18 63).cut tri_1_1149 <|
  (fitL setting half 18 63).cut tri_1_1150 <|
  openL setting tri_1_at_214_second
theorem tri_1_at_215_dead : TriangleDead 63 14 [215] 0 :=
  (fitL setting half 18 63).cut tri_1_1155 <|
  (fitL setting half 18 63).cut tri_1_1156 <|
  (fitL setting half 18 63).cut tri_1_1157 <|
  (fitL setting half 18 63).cut tri_1_1158 <|
  (fitL setting half 18 63).cut tri_1_1159 <|
  (fitL setting half 18 63).cut tri_1_1160 <|
  (fitL setting half 18 63).stop tri_1_1161
theorem tri_1_at_219_second : SecondDead (triangleB 63 14 [219]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1172 <|
  (goodL setting half 18 14 _).cutZ tri_1_1173 <|
  (goodL setting half 18 14 _).cutZ tri_1_1174 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1175 <|
  ColdY.none
theorem tri_1_at_219_dead : TriangleDead 63 14 [219] 0 :=
  (fitL setting half 18 63).cut tri_1_1163 <|
  (fitL setting half 18 63).cut tri_1_1164 <|
  (fitL setting half 18 63).cut tri_1_1165 <|
  (fitL setting half 18 63).cut tri_1_1166 <|
  (fitL setting half 18 63).cut tri_1_1167 <|
  (fitL setting half 18 63).cut tri_1_1168 <|
  (fitL setting half 18 63).cut tri_1_1169 <|
  (fitL setting half 18 63).cut tri_1_1170 <|
  (fitL setting half 18 63).cut tri_1_1171 <|
  openL setting tri_1_at_219_second
theorem tri_1_at_226_second : SecondDead (triangleB 63 14 [226]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1189 <|
  (goodL setting half 18 14 _).cutZ tri_1_1190 <|
  (goodL setting half 18 14 _).cutZ tri_1_1191 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1192 <|
  ColdY.none
theorem tri_1_at_226_dead : TriangleDead 63 14 [226] 0 :=
  (fitL setting half 18 63).cut tri_1_1177 <|
  (fitL setting half 18 63).cut tri_1_1178 <|
  (fitL setting half 18 63).cut tri_1_1179 <|
  (fitL setting half 18 63).cut tri_1_1180 <|
  (fitL setting half 18 63).cut tri_1_1181 <|
  (fitL setting half 18 63).cut tri_1_1182 <|
  (fitL setting half 18 63).cut tri_1_1183 <|
  (fitL setting half 18 63).cut tri_1_1184 <|
  (fitL setting half 18 63).cut tri_1_1185 <|
  (fitL setting half 18 63).cut tri_1_1186 <|
  (fitL setting half 18 63).cut tri_1_1187 <|
  (fitL setting half 18 63).cut tri_1_1188 <|
  openL setting tri_1_at_226_second
theorem tri_1_at_228_second : SecondDead (triangleB 63 14 [228]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1204 <|
  (goodL setting half 18 14 _).cutZ tri_1_1205 <|
  (goodL setting half 18 14 _).cutZ tri_1_1206 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1207 <|
  ColdY.none
theorem tri_1_at_228_dead : TriangleDead 63 14 [228] 0 :=
  (fitL setting half 18 63).cut tri_1_1194 <|
  (fitL setting half 18 63).cut tri_1_1195 <|
  (fitL setting half 18 63).cut tri_1_1196 <|
  (fitL setting half 18 63).cut tri_1_1197 <|
  (fitL setting half 18 63).cut tri_1_1198 <|
  (fitL setting half 18 63).cut tri_1_1199 <|
  (fitL setting half 18 63).cut tri_1_1200 <|
  (fitL setting half 18 63).cut tri_1_1201 <|
  (fitL setting half 18 63).cut tri_1_1202 <|
  (fitL setting half 18 63).cut tri_1_1203 <|
  openL setting tri_1_at_228_second
theorem tri_1_at_230_second : SecondDead (triangleB 63 14 [230]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1218 <|
  (goodL setting half 18 14 _).cutZ tri_1_1219 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1220 <|
  ColdY.none
theorem tri_1_at_230_dead : TriangleDead 63 14 [230] 0 :=
  (fitL setting half 18 63).cut tri_1_1209 <|
  (fitL setting half 18 63).cut tri_1_1210 <|
  (fitL setting half 18 63).cut tri_1_1211 <|
  (fitL setting half 18 63).cut tri_1_1212 <|
  (fitL setting half 18 63).cut tri_1_1213 <|
  (fitL setting half 18 63).cut tri_1_1214 <|
  (fitL setting half 18 63).cut tri_1_1215 <|
  (fitL setting half 18 63).cut tri_1_1216 <|
  (fitL setting half 18 63).cut tri_1_1217 <|
  openL setting tri_1_at_230_second
theorem tri_1_at_232_second : SecondDead (triangleB 63 14 [232]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1228 <|
  (goodL setting half 18 14 _).cutZ tri_1_1229 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1230 <|
  ColdY.none
theorem tri_1_at_232_dead : TriangleDead 63 14 [232] 0 :=
  (fitL setting half 18 63).cut tri_1_1222 <|
  (fitL setting half 18 63).cut tri_1_1223 <|
  (fitL setting half 18 63).cut tri_1_1224 <|
  (fitL setting half 18 63).cut tri_1_1225 <|
  (fitL setting half 18 63).cut tri_1_1226 <|
  (fitL setting half 18 63).cut tri_1_1227 <|
  openL setting tri_1_at_232_second
theorem tri_1_at_234_second : SecondDead (triangleB 63 14 [234]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1238 <|
  (goodL setting half 18 14 _).cutZ tri_1_1239 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1240 <|
  ColdY.none
theorem tri_1_at_234_dead : TriangleDead 63 14 [234] 0 :=
  (fitL setting half 18 63).cut tri_1_1232 <|
  (fitL setting half 18 63).cut tri_1_1233 <|
  (fitL setting half 18 63).cut tri_1_1234 <|
  (fitL setting half 18 63).cut tri_1_1235 <|
  (fitL setting half 18 63).cut tri_1_1236 <|
  (fitL setting half 18 63).cut tri_1_1237 <|
  openL setting tri_1_at_234_second
theorem tri_1_at_236_second : SecondDead (triangleB 63 14 [236]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1255 <|
  (goodL setting half 18 14 _).cutZ tri_1_1256 <|
  (goodL setting half 18 14 _).cutZ tri_1_1257 <|
  (goodL setting half 18 14 _).cutZ tri_1_1258 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1259 <|
  ColdY.none
theorem tri_1_at_236_dead : TriangleDead 63 14 [236] 0 :=
  (fitL setting half 18 63).cut tri_1_1242 <|
  (fitL setting half 18 63).cut tri_1_1243 <|
  (fitL setting half 18 63).cut tri_1_1244 <|
  (fitL setting half 18 63).cut tri_1_1245 <|
  (fitL setting half 18 63).cut tri_1_1246 <|
  (fitL setting half 18 63).cut tri_1_1247 <|
  (fitL setting half 18 63).cut tri_1_1248 <|
  (fitL setting half 18 63).cut tri_1_1249 <|
  (fitL setting half 18 63).cut tri_1_1250 <|
  (fitL setting half 18 63).cut tri_1_1251 <|
  (fitL setting half 18 63).cut tri_1_1252 <|
  (fitL setting half 18 63).cut tri_1_1253 <|
  (fitL setting half 18 63).cut tri_1_1254 <|
  openL setting tri_1_at_236_second
theorem tri_1_at_237_second : SecondDead (triangleB 63 14 [237]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1268 <|
  (goodL setting half 18 14 _).cutZ tri_1_1269 <|
  (goodL setting half 18 14 _).cutZ tri_1_1270 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1271 <|
  ColdY.none
theorem tri_1_at_237_dead : TriangleDead 63 14 [237] 0 :=
  (fitL setting half 18 63).cut tri_1_1260 <|
  (fitL setting half 18 63).cut tri_1_1261 <|
  (fitL setting half 18 63).cut tri_1_1262 <|
  (fitL setting half 18 63).cut tri_1_1263 <|
  (fitL setting half 18 63).cut tri_1_1264 <|
  (fitL setting half 18 63).cut tri_1_1265 <|
  (fitL setting half 18 63).cut tri_1_1266 <|
  (fitL setting half 18 63).cut tri_1_1267 <|
  openL setting tri_1_at_237_second
theorem tri_1_at_249_second : SecondDead (triangleB 63 14 [249]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1283 <|
  (goodL setting half 18 14 _).cutZ tri_1_1284 <|
  (goodL setting half 18 14 _).cutZ tri_1_1285 <|
  (goodL setting half 18 14 _).cutZ tri_1_1286 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1287 <|
  ColdY.none
theorem tri_1_at_249_dead : TriangleDead 63 14 [249] 0 :=
  (fitL setting half 18 63).cut tri_1_1273 <|
  (fitL setting half 18 63).cut tri_1_1274 <|
  (fitL setting half 18 63).cut tri_1_1275 <|
  (fitL setting half 18 63).cut tri_1_1276 <|
  (fitL setting half 18 63).cut tri_1_1277 <|
  (fitL setting half 18 63).cut tri_1_1278 <|
  (fitL setting half 18 63).cut tri_1_1279 <|
  (fitL setting half 18 63).cut tri_1_1280 <|
  (fitL setting half 18 63).cut tri_1_1281 <|
  (fitL setting half 18 63).cut tri_1_1282 <|
  openL setting tri_1_at_249_second
theorem tri_1_at_254_second : SecondDead (triangleB 63 14 [254]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1296 <|
  (goodL setting half 18 14 _).cutZ tri_1_1297 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1298 <|
  ColdY.none
theorem tri_1_at_254_dead : TriangleDead 63 14 [254] 0 :=
  (fitL setting half 18 63).cut tri_1_1289 <|
  (fitL setting half 18 63).cut tri_1_1290 <|
  (fitL setting half 18 63).cut tri_1_1291 <|
  (fitL setting half 18 63).cut tri_1_1292 <|
  (fitL setting half 18 63).cut tri_1_1293 <|
  (fitL setting half 18 63).cut tri_1_1294 <|
  (fitL setting half 18 63).cut tri_1_1295 <|
  openL setting tri_1_at_254_second
theorem tri_1_at_279_second : SecondDead (triangleB 63 14 [279]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1309 <|
  (goodL setting half 18 14 _).cutZ tri_1_1310 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1311 <|
  ColdY.none
theorem tri_1_at_279_dead : TriangleDead 63 14 [279] 0 :=
  (fitL setting half 18 63).cut tri_1_1300 <|
  (fitL setting half 18 63).cut tri_1_1301 <|
  (fitL setting half 18 63).cut tri_1_1302 <|
  (fitL setting half 18 63).cut tri_1_1303 <|
  (fitL setting half 18 63).cut tri_1_1304 <|
  (fitL setting half 18 63).cut tri_1_1305 <|
  (fitL setting half 18 63).cut tri_1_1306 <|
  (fitL setting half 18 63).cut tri_1_1307 <|
  (fitL setting half 18 63).cut tri_1_1308 <|
  openL setting tri_1_at_279_second
theorem tri_1_at_282_second : SecondDead (triangleB 63 14 [282]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1319 <|
  (goodL setting half 18 14 _).cutZ tri_1_1320 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1321 <|
  ColdY.none
theorem tri_1_at_282_dead : TriangleDead 63 14 [282] 0 :=
  (fitL setting half 18 63).cut tri_1_1313 <|
  (fitL setting half 18 63).cut tri_1_1314 <|
  (fitL setting half 18 63).cut tri_1_1315 <|
  (fitL setting half 18 63).cut tri_1_1316 <|
  (fitL setting half 18 63).cut tri_1_1317 <|
  (fitL setting half 18 63).cut tri_1_1318 <|
  openL setting tri_1_at_282_second
theorem tri_1_at_289_second : SecondDead (triangleB 63 14 [289]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1330 <|
  (goodL setting half 18 14 _).cutZ tri_1_1331 <|
  (goodL setting half 18 14 _).cutZ tri_1_1332 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1333 <|
  ColdY.none
theorem tri_1_at_289_dead : TriangleDead 63 14 [289] 0 :=
  (fitL setting half 18 63).cut tri_1_1323 <|
  (fitL setting half 18 63).cut tri_1_1324 <|
  (fitL setting half 18 63).cut tri_1_1325 <|
  (fitL setting half 18 63).cut tri_1_1326 <|
  (fitL setting half 18 63).cut tri_1_1327 <|
  (fitL setting half 18 63).cut tri_1_1328 <|
  (fitL setting half 18 63).cut tri_1_1329 <|
  openL setting tri_1_at_289_second
theorem tri_1_at_290_second : SecondDead (triangleB 63 14 [290]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1342 <|
  (goodL setting half 18 14 _).cutZ tri_1_1343 <|
  (goodL setting half 18 14 _).cutZ tri_1_1344 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1345 <|
  ColdY.none
theorem tri_1_at_290_dead : TriangleDead 63 14 [290] 0 :=
  (fitL setting half 18 63).cut tri_1_1334 <|
  (fitL setting half 18 63).cut tri_1_1335 <|
  (fitL setting half 18 63).cut tri_1_1336 <|
  (fitL setting half 18 63).cut tri_1_1337 <|
  (fitL setting half 18 63).cut tri_1_1338 <|
  (fitL setting half 18 63).cut tri_1_1339 <|
  (fitL setting half 18 63).cut tri_1_1340 <|
  (fitL setting half 18 63).cut tri_1_1341 <|
  openL setting tri_1_at_290_second
theorem tri_1_at_291_second : SecondDead (triangleB 63 14 [291]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1355 <|
  (goodL setting half 18 14 _).cutZ tri_1_1356 <|
  (goodL setting half 18 14 _).cutZ tri_1_1357 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1358 <|
  ColdY.none
theorem tri_1_at_291_dead : TriangleDead 63 14 [291] 0 :=
  (fitL setting half 18 63).cut tri_1_1346 <|
  (fitL setting half 18 63).cut tri_1_1347 <|
  (fitL setting half 18 63).cut tri_1_1348 <|
  (fitL setting half 18 63).cut tri_1_1349 <|
  (fitL setting half 18 63).cut tri_1_1350 <|
  (fitL setting half 18 63).cut tri_1_1351 <|
  (fitL setting half 18 63).cut tri_1_1352 <|
  (fitL setting half 18 63).cut tri_1_1353 <|
  (fitL setting half 18 63).cut tri_1_1354 <|
  openL setting tri_1_at_291_second
theorem tri_1_at_293_second : SecondDead (triangleB 63 14 [293]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1368 <|
  (goodL setting half 18 14 _).cutZ tri_1_1369 <|
  (goodL setting half 18 14 _).cutZ tri_1_1370 <|
  (goodL setting half 18 14 _).cutZ tri_1_1371 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1372 <|
  ColdY.none
theorem tri_1_at_293_dead : TriangleDead 63 14 [293] 0 :=
  (fitL setting half 18 63).cut tri_1_1360 <|
  (fitL setting half 18 63).cut tri_1_1361 <|
  (fitL setting half 18 63).cut tri_1_1362 <|
  (fitL setting half 18 63).cut tri_1_1363 <|
  (fitL setting half 18 63).cut tri_1_1364 <|
  (fitL setting half 18 63).cut tri_1_1365 <|
  (fitL setting half 18 63).cut tri_1_1366 <|
  (fitL setting half 18 63).cut tri_1_1367 <|
  openL setting tri_1_at_293_second
theorem tri_1_at_296_second : SecondDead (triangleB 63 14 [296]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1380 <|
  (goodL setting half 18 14 _).cutZ tri_1_1381 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1382 <|
  ColdY.none
theorem tri_1_at_296_dead : TriangleDead 63 14 [296] 0 :=
  (fitL setting half 18 63).cut tri_1_1374 <|
  (fitL setting half 18 63).cut tri_1_1375 <|
  (fitL setting half 18 63).cut tri_1_1376 <|
  (fitL setting half 18 63).cut tri_1_1377 <|
  (fitL setting half 18 63).cut tri_1_1378 <|
  (fitL setting half 18 63).cut tri_1_1379 <|
  openL setting tri_1_at_296_second
theorem tri_1_at_297_second : SecondDead (triangleB 63 14 [297]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1390 <|
  (goodL setting half 18 14 _).cutZ tri_1_1391 <|
  (goodL setting half 18 14 _).cutZ tri_1_1392 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1393 <|
  ColdY.none
theorem tri_1_at_297_dead : TriangleDead 63 14 [297] 0 :=
  (fitL setting half 18 63).cut tri_1_1383 <|
  (fitL setting half 18 63).cut tri_1_1384 <|
  (fitL setting half 18 63).cut tri_1_1385 <|
  (fitL setting half 18 63).cut tri_1_1386 <|
  (fitL setting half 18 63).cut tri_1_1387 <|
  (fitL setting half 18 63).cut tri_1_1388 <|
  (fitL setting half 18 63).cut tri_1_1389 <|
  openL setting tri_1_at_297_second
theorem tri_1_at_299_second : SecondDead (triangleB 63 14 [299]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1402 <|
  (goodL setting half 18 14 _).cutZ tri_1_1403 <|
  (goodL setting half 18 14 _).cutZ tri_1_1404 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1405 <|
  ColdY.none
theorem tri_1_at_299_dead : TriangleDead 63 14 [299] 0 :=
  (fitL setting half 18 63).cut tri_1_1395 <|
  (fitL setting half 18 63).cut tri_1_1396 <|
  (fitL setting half 18 63).cut tri_1_1397 <|
  (fitL setting half 18 63).cut tri_1_1398 <|
  (fitL setting half 18 63).cut tri_1_1399 <|
  (fitL setting half 18 63).cut tri_1_1400 <|
  (fitL setting half 18 63).cut tri_1_1401 <|
  openL setting tri_1_at_299_second
theorem tri_1_at_301_second : SecondDead (triangleB 63 14 [301]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1416 <|
  (goodL setting half 18 14 _).cutZ tri_1_1417 <|
  (goodL setting half 18 14 _).cutZ tri_1_1418 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1419 <|
  ColdY.none
theorem tri_1_at_301_dead : TriangleDead 63 14 [301] 0 :=
  (fitL setting half 18 63).cut tri_1_1407 <|
  (fitL setting half 18 63).cut tri_1_1408 <|
  (fitL setting half 18 63).cut tri_1_1409 <|
  (fitL setting half 18 63).cut tri_1_1410 <|
  (fitL setting half 18 63).cut tri_1_1411 <|
  (fitL setting half 18 63).cut tri_1_1412 <|
  (fitL setting half 18 63).cut tri_1_1413 <|
  (fitL setting half 18 63).cut tri_1_1414 <|
  (fitL setting half 18 63).cut tri_1_1415 <|
  openL setting tri_1_at_301_second
theorem tri_1_at_312_second : SecondDead (triangleB 63 14 [312]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1424 <|
  (goodL setting half 18 14 _).cutZ tri_1_1425 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1426 <|
  ColdY.none
theorem tri_1_at_312_dead : TriangleDead 63 14 [312] 0 :=
  (fitL setting half 18 63).cut tri_1_1421 <|
  (fitL setting half 18 63).cut tri_1_1422 <|
  (fitL setting half 18 63).cut tri_1_1423 <|
  openL setting tri_1_at_312_second
theorem tri_1_at_313_second : SecondDead (triangleB 63 14 [313]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1433 <|
  (goodL setting half 18 14 _).cutZ tri_1_1434 <|
  (goodL setting half 18 14 _).cutZ tri_1_1435 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1436 <|
  ColdY.none
theorem tri_1_at_313_dead : TriangleDead 63 14 [313] 0 :=
  (fitL setting half 18 63).cut tri_1_1427 <|
  (fitL setting half 18 63).cut tri_1_1428 <|
  (fitL setting half 18 63).cut tri_1_1429 <|
  (fitL setting half 18 63).cut tri_1_1430 <|
  (fitL setting half 18 63).cut tri_1_1431 <|
  (fitL setting half 18 63).cut tri_1_1432 <|
  openL setting tri_1_at_313_second
theorem tri_1_at_321_second : SecondDead (triangleB 63 14 [321]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1448 <|
  (goodL setting half 18 14 _).cutZ tri_1_1449 <|
  (goodL setting half 18 14 _).cutZ tri_1_1450 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1451 <|
  ColdY.none
theorem tri_1_at_321_dead : TriangleDead 63 14 [321] 0 :=
  (fitL setting half 18 63).cut tri_1_1438 <|
  (fitL setting half 18 63).cut tri_1_1439 <|
  (fitL setting half 18 63).cut tri_1_1440 <|
  (fitL setting half 18 63).cut tri_1_1441 <|
  (fitL setting half 18 63).cut tri_1_1442 <|
  (fitL setting half 18 63).cut tri_1_1443 <|
  (fitL setting half 18 63).cut tri_1_1444 <|
  (fitL setting half 18 63).cut tri_1_1445 <|
  (fitL setting half 18 63).cut tri_1_1446 <|
  (fitL setting half 18 63).cut tri_1_1447 <|
  openL setting tri_1_at_321_second
theorem tri_1_at_325_second : SecondDead (triangleB 63 14 [325]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1462 <|
  (goodL setting half 18 14 _).cutZ tri_1_1463 <|
  (goodL setting half 18 14 _).cutZ tri_1_1464 <|
  (goodL setting half 18 14 _).cutZ tri_1_1465 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1466 <|
  (goodL setting half 18 14 _).cutY tri_1_1467 <|
  ColdY.none
theorem tri_1_at_325_dead : TriangleDead 63 14 [325] 0 :=
  (fitL setting half 18 63).cut tri_1_1453 <|
  (fitL setting half 18 63).cut tri_1_1454 <|
  (fitL setting half 18 63).cut tri_1_1455 <|
  (fitL setting half 18 63).cut tri_1_1456 <|
  (fitL setting half 18 63).cut tri_1_1457 <|
  (fitL setting half 18 63).cut tri_1_1458 <|
  (fitL setting half 18 63).cut tri_1_1459 <|
  (fitL setting half 18 63).cut tri_1_1460 <|
  (fitL setting half 18 63).cut tri_1_1461 <|
  openL setting tri_1_at_325_second
theorem tri_1_at_333_second : SecondDead (triangleB 63 14 [333]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1477 <|
  (goodL setting half 18 14 _).cutZ tri_1_1478 <|
  (goodL setting half 18 14 _).cutZ tri_1_1479 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1480 <|
  ColdY.none
theorem tri_1_at_333_dead : TriangleDead 63 14 [333] 0 :=
  (fitL setting half 18 63).cut tri_1_1469 <|
  (fitL setting half 18 63).cut tri_1_1470 <|
  (fitL setting half 18 63).cut tri_1_1471 <|
  (fitL setting half 18 63).cut tri_1_1472 <|
  (fitL setting half 18 63).cut tri_1_1473 <|
  (fitL setting half 18 63).cut tri_1_1474 <|
  (fitL setting half 18 63).cut tri_1_1475 <|
  (fitL setting half 18 63).cut tri_1_1476 <|
  openL setting tri_1_at_333_second
theorem tri_1_at_335_second : SecondDead (triangleB 63 14 [335]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1488 <|
  (goodL setting half 18 14 _).cutZ tri_1_1489 <|
  (goodL setting half 18 14 _).cutZ tri_1_1490 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1491 <|
  ColdY.none
theorem tri_1_at_335_dead : TriangleDead 63 14 [335] 0 :=
  (fitL setting half 18 63).cut tri_1_1482 <|
  (fitL setting half 18 63).cut tri_1_1483 <|
  (fitL setting half 18 63).cut tri_1_1484 <|
  (fitL setting half 18 63).cut tri_1_1485 <|
  (fitL setting half 18 63).cut tri_1_1486 <|
  (fitL setting half 18 63).cut tri_1_1487 <|
  openL setting tri_1_at_335_second
theorem tri_1_at_338_second : SecondDead (triangleB 63 14 [338]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1502 <|
  (goodL setting half 18 14 _).cutZ tri_1_1503 <|
  (goodL setting half 18 14 _).cutZ tri_1_1504 <|
  (goodL setting half 18 14 _).cutZ tri_1_1505 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1506 <|
  (goodL setting half 18 14 _).cutY tri_1_1507 <|
  ColdY.none
theorem tri_1_at_338_dead : TriangleDead 63 14 [338] 0 :=
  (fitL setting half 18 63).cut tri_1_1493 <|
  (fitL setting half 18 63).cut tri_1_1494 <|
  (fitL setting half 18 63).cut tri_1_1495 <|
  (fitL setting half 18 63).cut tri_1_1496 <|
  (fitL setting half 18 63).cut tri_1_1497 <|
  (fitL setting half 18 63).cut tri_1_1498 <|
  (fitL setting half 18 63).cut tri_1_1499 <|
  (fitL setting half 18 63).cut tri_1_1500 <|
  (fitL setting half 18 63).cut tri_1_1501 <|
  openL setting tri_1_at_338_second
theorem tri_1_at_345_second : SecondDead (triangleB 63 14 [345]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1516 <|
  (goodL setting half 18 14 _).cutZ tri_1_1517 <|
  (goodL setting half 18 14 _).cutZ tri_1_1518 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1519 <|
  ColdY.none
theorem tri_1_at_345_dead : TriangleDead 63 14 [345] 0 :=
  (fitL setting half 18 63).cut tri_1_1509 <|
  (fitL setting half 18 63).cut tri_1_1510 <|
  (fitL setting half 18 63).cut tri_1_1511 <|
  (fitL setting half 18 63).cut tri_1_1512 <|
  (fitL setting half 18 63).cut tri_1_1513 <|
  (fitL setting half 18 63).cut tri_1_1514 <|
  (fitL setting half 18 63).cut tri_1_1515 <|
  openL setting tri_1_at_345_second
theorem tri_1_at_347_second : SecondDead (triangleB 63 14 [347]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1530 <|
  (goodL setting half 18 14 _).cutZ tri_1_1531 <|
  (goodL setting half 18 14 _).cutZ tri_1_1532 <|
  (goodL setting half 18 14 _).cutZ tri_1_1533 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1534 <|
  ColdY.none
theorem tri_1_at_347_dead : TriangleDead 63 14 [347] 0 :=
  (fitL setting half 18 63).cut tri_1_1521 <|
  (fitL setting half 18 63).cut tri_1_1522 <|
  (fitL setting half 18 63).cut tri_1_1523 <|
  (fitL setting half 18 63).cut tri_1_1524 <|
  (fitL setting half 18 63).cut tri_1_1525 <|
  (fitL setting half 18 63).cut tri_1_1526 <|
  (fitL setting half 18 63).cut tri_1_1527 <|
  (fitL setting half 18 63).cut tri_1_1528 <|
  (fitL setting half 18 63).cut tri_1_1529 <|
  openL setting tri_1_at_347_second
theorem tri_1_at_352_second : SecondDead (triangleB 63 14 [352]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1539 <|
  (goodL setting half 18 14 _).cutZ tri_1_1540 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1541 <|
  ColdY.none
theorem tri_1_at_352_dead : TriangleDead 63 14 [352] 0 :=
  (fitL setting half 18 63).cut tri_1_1536 <|
  (fitL setting half 18 63).cut tri_1_1537 <|
  (fitL setting half 18 63).cut tri_1_1538 <|
  openL setting tri_1_at_352_second
theorem tri_1_at_359_second : SecondDead (triangleB 63 14 [359]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1547 <|
  (goodL setting half 18 14 _).cutZ tri_1_1548 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1549 <|
  ColdY.none
theorem tri_1_at_359_dead : TriangleDead 63 14 [359] 0 :=
  (fitL setting half 18 63).cut tri_1_1543 <|
  (fitL setting half 18 63).cut tri_1_1544 <|
  (fitL setting half 18 63).cut tri_1_1545 <|
  (fitL setting half 18 63).cut tri_1_1546 <|
  openL setting tri_1_at_359_second
theorem tri_1_at_368_second : SecondDead (triangleB 63 14 [368]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1559 <|
  (goodL setting half 18 14 _).cutZ tri_1_1560 <|
  (goodL setting half 18 14 _).cutZ tri_1_1561 <|
  (goodL setting half 18 14 _).cutZ tri_1_1562 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1563 <|
  (goodL setting half 18 14 _).cutY tri_1_1564 <|
  ColdY.none
theorem tri_1_at_368_dead : TriangleDead 63 14 [368] 0 :=
  (fitL setting half 18 63).cut tri_1_1551 <|
  (fitL setting half 18 63).cut tri_1_1552 <|
  (fitL setting half 18 63).cut tri_1_1553 <|
  (fitL setting half 18 63).cut tri_1_1554 <|
  (fitL setting half 18 63).cut tri_1_1555 <|
  (fitL setting half 18 63).cut tri_1_1556 <|
  (fitL setting half 18 63).cut tri_1_1557 <|
  (fitL setting half 18 63).cut tri_1_1558 <|
  openL setting tri_1_at_368_second
theorem tri_1_at_375_second : SecondDead (triangleB 63 14 [375]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1571 <|
  (goodL setting half 18 14 _).cutZ tri_1_1572 <|
  (goodL setting half 18 14 _).cutZ tri_1_1573 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1574 <|
  ColdY.none
theorem tri_1_at_375_dead : TriangleDead 63 14 [375] 0 :=
  (fitL setting half 18 63).cut tri_1_1566 <|
  (fitL setting half 18 63).cut tri_1_1567 <|
  (fitL setting half 18 63).cut tri_1_1568 <|
  (fitL setting half 18 63).cut tri_1_1569 <|
  (fitL setting half 18 63).cut tri_1_1570 <|
  openL setting tri_1_at_375_second
theorem tri_1_at_384_second : SecondDead (triangleB 63 14 [384]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1582 <|
  (goodL setting half 18 14 _).cutZ tri_1_1583 <|
  (goodL setting half 18 14 _).cutZ tri_1_1584 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1585 <|
  ColdY.none
theorem tri_1_at_384_dead : TriangleDead 63 14 [384] 0 :=
  (fitL setting half 18 63).cut tri_1_1576 <|
  (fitL setting half 18 63).cut tri_1_1577 <|
  (fitL setting half 18 63).cut tri_1_1578 <|
  (fitL setting half 18 63).cut tri_1_1579 <|
  (fitL setting half 18 63).cut tri_1_1580 <|
  (fitL setting half 18 63).cut tri_1_1581 <|
  openL setting tri_1_at_384_second
theorem tri_1_at_391_second : SecondDead (triangleB 63 14 [391]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1593 <|
  (goodL setting half 18 14 _).cutZ tri_1_1594 <|
  (goodL setting half 18 14 _).cutZ tri_1_1595 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1596 <|
  ColdY.none
theorem tri_1_at_391_dead : TriangleDead 63 14 [391] 0 :=
  (fitL setting half 18 63).cut tri_1_1587 <|
  (fitL setting half 18 63).cut tri_1_1588 <|
  (fitL setting half 18 63).cut tri_1_1589 <|
  (fitL setting half 18 63).cut tri_1_1590 <|
  (fitL setting half 18 63).cut tri_1_1591 <|
  (fitL setting half 18 63).cut tri_1_1592 <|
  openL setting tri_1_at_391_second
theorem tri_1_at_396_second : SecondDead (triangleB 63 14 [396]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1602 <|
  (goodL setting half 18 14 _).cutZ tri_1_1603 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1604 <|
  ColdY.none
theorem tri_1_at_396_dead : TriangleDead 63 14 [396] 0 :=
  (fitL setting half 18 63).cut tri_1_1598 <|
  (fitL setting half 18 63).cut tri_1_1599 <|
  (fitL setting half 18 63).cut tri_1_1600 <|
  (fitL setting half 18 63).cut tri_1_1601 <|
  openL setting tri_1_at_396_second
theorem tri_1_at_398_second : SecondDead (triangleB 63 14 [398]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1610 <|
  (goodL setting half 18 14 _).cutZ tri_1_1611 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1612 <|
  ColdY.none
theorem tri_1_at_398_dead : TriangleDead 63 14 [398] 0 :=
  (fitL setting half 18 63).cut tri_1_1606 <|
  (fitL setting half 18 63).cut tri_1_1607 <|
  (fitL setting half 18 63).cut tri_1_1608 <|
  (fitL setting half 18 63).cut tri_1_1609 <|
  openL setting tri_1_at_398_second
theorem tri_1_at_408_second : SecondDead (triangleB 63 14 [408]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1617 <|
  (goodL setting half 18 14 _).cutZ tri_1_1618 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1619 <|
  ColdY.none
theorem tri_1_at_408_dead : TriangleDead 63 14 [408] 0 :=
  (fitL setting half 18 63).cut tri_1_1614 <|
  (fitL setting half 18 63).cut tri_1_1615 <|
  (fitL setting half 18 63).cut tri_1_1616 <|
  openL setting tri_1_at_408_second
theorem tri_1_at_410_second : SecondDead (triangleB 63 14 [410]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1624 <|
  (goodL setting half 18 14 _).cutZ tri_1_1625 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1626 <|
  ColdY.none
theorem tri_1_at_410_dead : TriangleDead 63 14 [410] 0 :=
  (fitL setting half 18 63).cut tri_1_1621 <|
  (fitL setting half 18 63).cut tri_1_1622 <|
  (fitL setting half 18 63).cut tri_1_1623 <|
  openL setting tri_1_at_410_second
theorem tri_1_at_418_second : SecondDead (triangleB 63 14 [418]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1633 <|
  (goodL setting half 18 14 _).cutZ tri_1_1634 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1635 <|
  ColdY.none
theorem tri_1_at_418_dead : TriangleDead 63 14 [418] 0 :=
  (fitL setting half 18 63).cut tri_1_1628 <|
  (fitL setting half 18 63).cut tri_1_1629 <|
  (fitL setting half 18 63).cut tri_1_1630 <|
  (fitL setting half 18 63).cut tri_1_1631 <|
  (fitL setting half 18 63).cut tri_1_1632 <|
  openL setting tri_1_at_418_second
theorem tri_1_at_422_second : SecondDead (triangleB 63 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1642 <|
  (goodL setting half 18 14 _).cutZ tri_1_1643 <|
  (goodL setting half 18 14 _).cutZ tri_1_1644 <|
  (goodL setting half 18 14 _).cutZ tri_1_1645 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1646 <|
  (goodL setting half 18 14 _).cutY tri_1_1647 <|
  ColdY.none
theorem tri_1_at_422_dead : TriangleDead 63 14 [422] 0 :=
  (fitL setting half 18 63).cut tri_1_1637 <|
  (fitL setting half 18 63).cut tri_1_1638 <|
  (fitL setting half 18 63).cut tri_1_1639 <|
  (fitL setting half 18 63).cut tri_1_1640 <|
  (fitL setting half 18 63).cut tri_1_1641 <|
  openL setting tri_1_at_422_second
theorem tri_1_at_430_second : SecondDead (triangleB 63 14 [430]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1653 <|
  (goodL setting half 18 14 _).cutZ tri_1_1654 <|
  (goodL setting half 18 14 _).cutZ tri_1_1655 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1656 <|
  ColdY.none
theorem tri_1_at_430_dead : TriangleDead 63 14 [430] 0 :=
  (fitL setting half 18 63).cut tri_1_1649 <|
  (fitL setting half 18 63).cut tri_1_1650 <|
  (fitL setting half 18 63).cut tri_1_1651 <|
  (fitL setting half 18 63).cut tri_1_1652 <|
  openL setting tri_1_at_430_second
theorem tri_1_at_431_second : SecondDead (triangleB 63 14 [431]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1661 <|
  (goodL setting half 18 14 _).cutZ tri_1_1662 <|
  (goodL setting half 18 14 _).cutZ tri_1_1663 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1664 <|
  ColdY.none
theorem tri_1_at_431_dead : TriangleDead 63 14 [431] 0 :=
  (fitL setting half 18 63).cut tri_1_1657 <|
  (fitL setting half 18 63).cut tri_1_1658 <|
  (fitL setting half 18 63).cut tri_1_1659 <|
  (fitL setting half 18 63).cut tri_1_1660 <|
  openL setting tri_1_at_431_second
theorem tri_1_at_442_second : SecondDead (triangleB 63 14 [442]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1673 <|
  (goodL setting half 18 14 _).cutZ tri_1_1674 <|
  (goodL setting half 18 14 _).cutZ tri_1_1675 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1676 <|
  ColdY.none
theorem tri_1_at_442_dead : TriangleDead 63 14 [442] 0 :=
  (fitL setting half 18 63).cut tri_1_1666 <|
  (fitL setting half 18 63).cut tri_1_1667 <|
  (fitL setting half 18 63).cut tri_1_1668 <|
  (fitL setting half 18 63).cut tri_1_1669 <|
  (fitL setting half 18 63).cut tri_1_1670 <|
  (fitL setting half 18 63).cut tri_1_1671 <|
  (fitL setting half 18 63).cut tri_1_1672 <|
  openL setting tri_1_at_442_second
theorem tri_1_at_444_second : SecondDead (triangleB 63 14 [444]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1681 <|
  (goodL setting half 18 14 _).cutZ tri_1_1682 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1683 <|
  ColdY.none
theorem tri_1_at_444_dead : TriangleDead 63 14 [444] 0 :=
  (fitL setting half 18 63).cut tri_1_1678 <|
  (fitL setting half 18 63).cut tri_1_1679 <|
  (fitL setting half 18 63).cut tri_1_1680 <|
  openL setting tri_1_at_444_second
theorem tri_1_at_446_second : SecondDead (triangleB 63 14 [446]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1688 <|
  (goodL setting half 18 14 _).cutZ tri_1_1689 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1690 <|
  ColdY.none
theorem tri_1_at_446_dead : TriangleDead 63 14 [446] 0 :=
  (fitL setting half 18 63).cut tri_1_1685 <|
  (fitL setting half 18 63).cut tri_1_1686 <|
  (fitL setting half 18 63).cut tri_1_1687 <|
  openL setting tri_1_at_446_second
theorem tri_1_at_447_second : SecondDead (triangleB 63 14 [447]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1694 <|
  (goodL setting half 18 14 _).cutZ tri_1_1695 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1696 <|
  ColdY.none
theorem tri_1_at_447_dead : TriangleDead 63 14 [447] 0 :=
  (fitL setting half 18 63).cut tri_1_1691 <|
  (fitL setting half 18 63).cut tri_1_1692 <|
  (fitL setting half 18 63).cut tri_1_1693 <|
  openL setting tri_1_at_447_second
theorem tri_1_at_450_second : SecondDead (triangleB 63 14 [450]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1701 <|
  (goodL setting half 18 14 _).cutZ tri_1_1702 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1703 <|
  ColdY.none
theorem tri_1_at_450_dead : TriangleDead 63 14 [450] 0 :=
  (fitL setting half 18 63).cut tri_1_1698 <|
  (fitL setting half 18 63).cut tri_1_1699 <|
  (fitL setting half 18 63).cut tri_1_1700 <|
  openL setting tri_1_at_450_second
theorem tri_1_at_452_second : SecondDead (triangleB 63 14 [452]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1708 <|
  (goodL setting half 18 14 _).cutZ tri_1_1709 <|
  (goodL setting half 18 14 _).cutZ tri_1_1710 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1711 <|
  ColdY.none
theorem tri_1_at_452_dead : TriangleDead 63 14 [452] 0 :=
  (fitL setting half 18 63).cut tri_1_1705 <|
  (fitL setting half 18 63).cut tri_1_1706 <|
  (fitL setting half 18 63).cut tri_1_1707 <|
  openL setting tri_1_at_452_second
theorem tri_1_at_453_second : SecondDead (triangleB 63 14 [453]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1716 <|
  (goodL setting half 18 14 _).cutZ tri_1_1717 <|
  (goodL setting half 18 14 _).cutZ tri_1_1718 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1719 <|
  ColdY.none
theorem tri_1_at_453_dead : TriangleDead 63 14 [453] 0 :=
  (fitL setting half 18 63).cut tri_1_1712 <|
  (fitL setting half 18 63).cut tri_1_1713 <|
  (fitL setting half 18 63).cut tri_1_1714 <|
  (fitL setting half 18 63).cut tri_1_1715 <|
  openL setting tri_1_at_453_second
theorem tri_1_at_454_dead : TriangleDead 63 14 [454] 0 :=
  (fitL setting half 18 63).cut tri_1_1720 <|
  (fitL setting half 18 63).cut tri_1_1721 <|
  (fitL setting half 18 63).stop tri_1_1722
theorem tri_1_at_461_second : SecondDead (triangleB 63 14 [461]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1728 <|
  (goodL setting half 18 14 _).cutZ tri_1_1729 <|
  (goodL setting half 18 14 _).cutZ tri_1_1730 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1731 <|
  ColdY.none
theorem tri_1_at_461_dead : TriangleDead 63 14 [461] 0 :=
  (fitL setting half 18 63).cut tri_1_1724 <|
  (fitL setting half 18 63).cut tri_1_1725 <|
  (fitL setting half 18 63).cut tri_1_1726 <|
  (fitL setting half 18 63).cut tri_1_1727 <|
  openL setting tri_1_at_461_second
theorem tri_1_at_464_second : SecondDead (triangleB 63 14 [464]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1736 <|
  (goodL setting half 18 14 _).cutZ tri_1_1737 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1738 <|
  ColdY.none
theorem tri_1_at_464_dead : TriangleDead 63 14 [464] 0 :=
  (fitL setting half 18 63).cut tri_1_1733 <|
  (fitL setting half 18 63).cut tri_1_1734 <|
  (fitL setting half 18 63).cut tri_1_1735 <|
  openL setting tri_1_at_464_second
theorem tri_1_at_468_second : SecondDead (triangleB 63 14 [468]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1743 <|
  (goodL setting half 18 14 _).cutZ tri_1_1744 <|
  (goodL setting half 18 14 _).cutZ tri_1_1745 <|
  (goodL setting half 18 14 _).cutZ tri_1_1746 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1747 <|
  ColdY.none
theorem tri_1_at_468_dead : TriangleDead 63 14 [468] 0 :=
  (fitL setting half 18 63).cut tri_1_1740 <|
  (fitL setting half 18 63).cut tri_1_1741 <|
  (fitL setting half 18 63).cut tri_1_1742 <|
  openL setting tri_1_at_468_second
theorem tri_1_at_489_second : SecondDead (triangleB 63 14 [489]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1754 <|
  (goodL setting half 18 14 _).cutZ tri_1_1755 <|
  (goodL setting half 18 14 _).cutZ tri_1_1756 <|
  (goodL setting half 18 14 _).cutZ tri_1_1757 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1758 <|
  (goodL setting half 18 14 _).cutY tri_1_1759 <|
  ColdY.none
theorem tri_1_at_489_dead : TriangleDead 63 14 [489] 0 :=
  (fitL setting half 18 63).cut tri_1_1749 <|
  (fitL setting half 18 63).cut tri_1_1750 <|
  (fitL setting half 18 63).cut tri_1_1751 <|
  (fitL setting half 18 63).cut tri_1_1752 <|
  (fitL setting half 18 63).cut tri_1_1753 <|
  openL setting tri_1_at_489_second
theorem tri_1_at_494_second : SecondDead (triangleB 63 14 [494]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1764 <|
  (goodL setting half 18 14 _).cutZ tri_1_1765 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1766 <|
  ColdY.none
theorem tri_1_at_494_dead : TriangleDead 63 14 [494] 0 :=
  (fitL setting half 18 63).cut tri_1_1761 <|
  (fitL setting half 18 63).cut tri_1_1762 <|
  (fitL setting half 18 63).cut tri_1_1763 <|
  openL setting tri_1_at_494_second
theorem tri_1_at_506_second : SecondDead (triangleB 63 14 [506]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1772 <|
  (goodL setting half 18 14 _).cutZ tri_1_1773 <|
  (goodL setting half 18 14 _).cutZ tri_1_1774 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1775 <|
  ColdY.none
theorem tri_1_at_506_dead : TriangleDead 63 14 [506] 0 :=
  (fitL setting half 18 63).cut tri_1_1768 <|
  (fitL setting half 18 63).cut tri_1_1769 <|
  (fitL setting half 18 63).cut tri_1_1770 <|
  (fitL setting half 18 63).cut tri_1_1771 <|
  openL setting tri_1_at_506_second
theorem tri_1_at_509_second : SecondDead (triangleB 63 14 [509]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1780 <|
  (goodL setting half 18 14 _).cutZ tri_1_1781 <|
  (goodL setting half 18 14 _).cutZ tri_1_1782 <|
  (goodL setting half 18 14 _).cutZ tri_1_1783 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1784 <|
  ColdY.none
theorem tri_1_at_509_dead : TriangleDead 63 14 [509] 0 :=
  (fitL setting half 18 63).cut tri_1_1777 <|
  (fitL setting half 18 63).cut tri_1_1778 <|
  (fitL setting half 18 63).cut tri_1_1779 <|
  openL setting tri_1_at_509_second
theorem tri_1_at_511_second : SecondDead (triangleB 63 14 [511]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1789 <|
  (goodL setting half 18 14 _).cutZ tri_1_1790 <|
  (goodL setting half 18 14 _).cutZ tri_1_1791 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1792 <|
  ColdY.none
theorem tri_1_at_511_dead : TriangleDead 63 14 [511] 0 :=
  (fitL setting half 18 63).cut tri_1_1786 <|
  (fitL setting half 18 63).cut tri_1_1787 <|
  (fitL setting half 18 63).cut tri_1_1788 <|
  openL setting tri_1_at_511_second
theorem tri_1_at_513_second : SecondDead (triangleB 63 14 [513]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1798 <|
  (goodL setting half 18 14 _).cutZ tri_1_1799 <|
  (goodL setting half 18 14 _).cutZ tri_1_1800 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1801 <|
  ColdY.none
theorem tri_1_at_513_dead : TriangleDead 63 14 [513] 0 :=
  (fitL setting half 18 63).cut tri_1_1794 <|
  (fitL setting half 18 63).cut tri_1_1795 <|
  (fitL setting half 18 63).cut tri_1_1796 <|
  (fitL setting half 18 63).cut tri_1_1797 <|
  openL setting tri_1_at_513_second
theorem tri_1_at_515_second : SecondDead (triangleB 63 14 [515]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1805 <|
  (goodL setting half 18 14 _).cutZ tri_1_1806 <|
  (goodL setting half 18 14 _).cutZ tri_1_1807 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1808 <|
  ColdY.none
theorem tri_1_at_515_dead : TriangleDead 63 14 [515] 0 :=
  (fitL setting half 18 63).cut tri_1_1803 <|
  (fitL setting half 18 63).cut tri_1_1804 <|
  openL setting tri_1_at_515_second
theorem tri_1_at_517_second : SecondDead (triangleB 63 14 [517]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1814 <|
  (goodL setting half 18 14 _).cutZ tri_1_1815 <|
  (goodL setting half 18 14 _).cutZ tri_1_1816 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1817 <|
  ColdY.none
theorem tri_1_at_517_dead : TriangleDead 63 14 [517] 0 :=
  (fitL setting half 18 63).cut tri_1_1810 <|
  (fitL setting half 18 63).cut tri_1_1811 <|
  (fitL setting half 18 63).cut tri_1_1812 <|
  (fitL setting half 18 63).cut tri_1_1813 <|
  openL setting tri_1_at_517_second
theorem tri_1_at_524_second : SecondDead (triangleB 63 14 [524]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1821 <|
  (goodL setting half 18 14 _).cutZ tri_1_1822 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1823 <|
  ColdY.none
theorem tri_1_at_524_dead : TriangleDead 63 14 [524] 0 :=
  (fitL setting half 18 63).cut tri_1_1819 <|
  (fitL setting half 18 63).cut tri_1_1820 <|
  openL setting tri_1_at_524_second
theorem tri_1_at_528_second : SecondDead (triangleB 63 14 [528]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1829 <|
  (goodL setting half 18 14 _).cutZ tri_1_1830 <|
  (goodL setting half 18 14 _).cutZ tri_1_1831 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1832 <|
  ColdY.none
theorem tri_1_at_528_dead : TriangleDead 63 14 [528] 0 :=
  (fitL setting half 18 63).cut tri_1_1825 <|
  (fitL setting half 18 63).cut tri_1_1826 <|
  (fitL setting half 18 63).cut tri_1_1827 <|
  (fitL setting half 18 63).cut tri_1_1828 <|
  openL setting tri_1_at_528_second
theorem tri_1_at_529_second : SecondDead (triangleB 63 14 [529]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1837 <|
  (goodL setting half 18 14 _).cutZ tri_1_1838 <|
  (goodL setting half 18 14 _).cutZ tri_1_1839 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1840 <|
  ColdY.none
theorem tri_1_at_529_dead : TriangleDead 63 14 [529] 0 :=
  (fitL setting half 18 63).cut tri_1_1833 <|
  (fitL setting half 18 63).cut tri_1_1834 <|
  (fitL setting half 18 63).cut tri_1_1835 <|
  (fitL setting half 18 63).cut tri_1_1836 <|
  openL setting tri_1_at_529_second
theorem tri_1_at_547_second : SecondDead (triangleB 63 14 [547]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1844 <|
  (goodL setting half 18 14 _).cutZ tri_1_1845 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1846 <|
  ColdY.none
theorem tri_1_at_547_dead : TriangleDead 63 14 [547] 0 :=
  (fitL setting half 18 63).cut tri_1_1842 <|
  (fitL setting half 18 63).cut tri_1_1843 <|
  openL setting tri_1_at_547_second
theorem tri_1_at_555_second : SecondDead (triangleB 63 14 [555]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1852 <|
  (goodL setting half 18 14 _).cutZ tri_1_1853 <|
  (goodL setting half 18 14 _).cutZ tri_1_1854 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1855 <|
  ColdY.none
theorem tri_1_at_555_dead : TriangleDead 63 14 [555] 0 :=
  (fitL setting half 18 63).cut tri_1_1848 <|
  (fitL setting half 18 63).cut tri_1_1849 <|
  (fitL setting half 18 63).cut tri_1_1850 <|
  (fitL setting half 18 63).cut tri_1_1851 <|
  openL setting tri_1_at_555_second
theorem tri_1_at_563_second : SecondDead (triangleB 63 14 [563]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1859 <|
  (goodL setting half 18 14 _).cutZ tri_1_1860 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1861 <|
  ColdY.none
theorem tri_1_at_563_dead : TriangleDead 63 14 [563] 0 :=
  (fitL setting half 18 63).cut tri_1_1857 <|
  (fitL setting half 18 63).cut tri_1_1858 <|
  openL setting tri_1_at_563_second
theorem tri_1_at_569_second : SecondDead (triangleB 63 14 [569]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1867 <|
  (goodL setting half 18 14 _).cutZ tri_1_1868 <|
  (goodL setting half 18 14 _).cutZ tri_1_1869 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1870 <|
  ColdY.none
theorem tri_1_at_569_dead : TriangleDead 63 14 [569] 0 :=
  (fitL setting half 18 63).cut tri_1_1863 <|
  (fitL setting half 18 63).cut tri_1_1864 <|
  (fitL setting half 18 63).cut tri_1_1865 <|
  (fitL setting half 18 63).cut tri_1_1866 <|
  openL setting tri_1_at_569_second
theorem tri_1_at_576_second : SecondDead (triangleB 63 14 [576]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1875 <|
  (goodL setting half 18 14 _).cutZ tri_1_1876 <|
  (goodL setting half 18 14 _).cutZ tri_1_1877 <|
  (goodL setting half 18 14 _).cutZ tri_1_1878 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1879 <|
  ColdY.none
theorem tri_1_at_576_dead : TriangleDead 63 14 [576] 0 :=
  (fitL setting half 18 63).cut tri_1_1872 <|
  (fitL setting half 18 63).cut tri_1_1873 <|
  (fitL setting half 18 63).cut tri_1_1874 <|
  openL setting tri_1_at_576_second
theorem tri_1_at_578_second : SecondDead (triangleB 63 14 [578]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1883 <|
  (goodL setting half 18 14 _).cutZ tri_1_1884 <|
  (goodL setting half 18 14 _).cutZ tri_1_1885 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1886 <|
  ColdY.none
theorem tri_1_at_578_dead : TriangleDead 63 14 [578] 0 :=
  (fitL setting half 18 63).cut tri_1_1881 <|
  (fitL setting half 18 63).cut tri_1_1882 <|
  openL setting tri_1_at_578_second
theorem tri_1_at_580_second : SecondDead (triangleB 63 14 [580]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1890 <|
  (goodL setting half 18 14 _).cutZ tri_1_1891 <|
  (goodL setting half 18 14 _).cutZ tri_1_1892 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1893 <|
  ColdY.none
theorem tri_1_at_580_dead : TriangleDead 63 14 [580] 0 :=
  (fitL setting half 18 63).cut tri_1_1888 <|
  (fitL setting half 18 63).cut tri_1_1889 <|
  openL setting tri_1_at_580_second
theorem tri_1_at_581_second : SecondDead (triangleB 63 14 [581]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1896 <|
  (goodL setting half 18 14 _).cutZ tri_1_1897 <|
  (goodL setting half 18 14 _).cutZ tri_1_1898 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1899 <|
  ColdY.none
theorem tri_1_at_581_dead : TriangleDead 63 14 [581] 0 :=
  (fitL setting half 18 63).cut tri_1_1894 <|
  (fitL setting half 18 63).cut tri_1_1895 <|
  openL setting tri_1_at_581_second
theorem tri_1_at_584_second : SecondDead (triangleB 63 14 [584]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1904 <|
  (goodL setting half 18 14 _).cutZ tri_1_1905 <|
  (goodL setting half 18 14 _).cutZ tri_1_1906 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1907 <|
  ColdY.none
theorem tri_1_at_584_dead : TriangleDead 63 14 [584] 0 :=
  (fitL setting half 18 63).cut tri_1_1901 <|
  (fitL setting half 18 63).cut tri_1_1902 <|
  (fitL setting half 18 63).cut tri_1_1903 <|
  openL setting tri_1_at_584_second
theorem tri_1_at_588_second : SecondDead (triangleB 63 14 [588]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1910 <|
  (goodL setting half 18 14 _).cutZ tri_1_1911 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1912 <|
  ColdY.none
theorem tri_1_at_588_dead : TriangleDead 63 14 [588] 0 :=
  (fitL setting half 18 63).cut tri_1_1909 <|
  openL setting tri_1_at_588_second
theorem tri_1_at_591_second : SecondDead (triangleB 63 14 [591]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1916 <|
  (goodL setting half 18 14 _).cutZ tri_1_1917 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1918 <|
  ColdY.none
theorem tri_1_at_591_dead : TriangleDead 63 14 [591] 0 :=
  (fitL setting half 18 63).cut tri_1_1914 <|
  (fitL setting half 18 63).cut tri_1_1915 <|
  openL setting tri_1_at_591_second
theorem tri_1_at_592_second : SecondDead (triangleB 63 14 [592]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1921 <|
  (goodL setting half 18 14 _).cutZ tri_1_1922 <|
  (goodL setting half 18 14 _).cutZ tri_1_1923 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1924 <|
  ColdY.none
theorem tri_1_at_592_dead : TriangleDead 63 14 [592] 0 :=
  (fitL setting half 18 63).cut tri_1_1919 <|
  (fitL setting half 18 63).cut tri_1_1920 <|
  openL setting tri_1_at_592_second
theorem tri_1_at_596_second : SecondDead (triangleB 63 14 [596]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1927 <|
  (goodL setting half 18 14 _).cutZ tri_1_1928 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1929 <|
  ColdY.none
theorem tri_1_at_596_dead : TriangleDead 63 14 [596] 0 :=
  (fitL setting half 18 63).cut tri_1_1926 <|
  openL setting tri_1_at_596_second
theorem tri_1_at_599_second : SecondDead (triangleB 63 14 [599]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1933 <|
  (goodL setting half 18 14 _).cutZ tri_1_1934 <|
  (goodL setting half 18 14 _).cutZ tri_1_1935 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1936 <|
  ColdY.none
theorem tri_1_at_599_dead : TriangleDead 63 14 [599] 0 :=
  (fitL setting half 18 63).cut tri_1_1931 <|
  (fitL setting half 18 63).cut tri_1_1932 <|
  openL setting tri_1_at_599_second
theorem tri_1_at_605_second : SecondDead (triangleB 63 14 [605]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1940 <|
  (goodL setting half 18 14 _).cutZ tri_1_1941 <|
  (goodL setting half 18 14 _).cutZ tri_1_1942 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1943 <|
  ColdY.none
theorem tri_1_at_605_dead : TriangleDead 63 14 [605] 0 :=
  (fitL setting half 18 63).cut tri_1_1938 <|
  (fitL setting half 18 63).cut tri_1_1939 <|
  openL setting tri_1_at_605_second
theorem tri_1_at_607_second : SecondDead (triangleB 63 14 [607]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1947 <|
  (goodL setting half 18 14 _).cutZ tri_1_1948 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1949 <|
  ColdY.none
theorem tri_1_at_607_dead : TriangleDead 63 14 [607] 0 :=
  (fitL setting half 18 63).cut tri_1_1945 <|
  (fitL setting half 18 63).cut tri_1_1946 <|
  openL setting tri_1_at_607_second
theorem tri_1_at_609_second : SecondDead (triangleB 63 14 [609]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1953 <|
  (goodL setting half 18 14 _).cutZ tri_1_1954 <|
  (goodL setting half 18 14 _).cutZ tri_1_1955 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1956 <|
  ColdY.none
theorem tri_1_at_609_dead : TriangleDead 63 14 [609] 0 :=
  (fitL setting half 18 63).cut tri_1_1951 <|
  (fitL setting half 18 63).cut tri_1_1952 <|
  openL setting tri_1_at_609_second
theorem tri_1_at_610_second : SecondDead (triangleB 63 14 [610]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1958 <|
  (goodL setting half 18 14 _).cutZ tri_1_1959 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1960 <|
  ColdY.none
theorem tri_1_at_610_dead : TriangleDead 63 14 [610] 0 :=
  (fitL setting half 18 63).cut tri_1_1957 <|
  openL setting tri_1_at_610_second
theorem tri_1_at_619_second : SecondDead (triangleB 63 14 [619]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1964 <|
  (goodL setting half 18 14 _).cutZ tri_1_1965 <|
  (goodL setting half 18 14 _).cutZ tri_1_1966 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1967 <|
  ColdY.none
theorem tri_1_at_619_dead : TriangleDead 63 14 [619] 0 :=
  (fitL setting half 18 63).cut tri_1_1962 <|
  (fitL setting half 18 63).cut tri_1_1963 <|
  openL setting tri_1_at_619_second
theorem tri_1_at_629_second : SecondDead (triangleB 63 14 [629]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1970 <|
  (goodL setting half 18 14 _).cutZ tri_1_1971 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1972 <|
  ColdY.none
theorem tri_1_at_629_dead : TriangleDead 63 14 [629] 0 :=
  (fitL setting half 18 63).cut tri_1_1969 <|
  openL setting tri_1_at_629_second
theorem tri_1_at_630_second : SecondDead (triangleB 63 14 [630]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1975 <|
  (goodL setting half 18 14 _).cutZ tri_1_1976 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1977 <|
  ColdY.none
theorem tri_1_at_630_dead : TriangleDead 63 14 [630] 0 :=
  (fitL setting half 18 63).cut tri_1_1973 <|
  (fitL setting half 18 63).cut tri_1_1974 <|
  openL setting tri_1_at_630_second
theorem tri_1_at_636_second : SecondDead (triangleB 63 14 [636]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1981 <|
  (goodL setting half 18 14 _).cutZ tri_1_1982 <|
  (goodL setting half 18 14 _).cutZ tri_1_1983 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1984 <|
  ColdY.none
theorem tri_1_at_636_dead : TriangleDead 63 14 [636] 0 :=
  (fitL setting half 18 63).cut tri_1_1979 <|
  (fitL setting half 18 63).cut tri_1_1980 <|
  openL setting tri_1_at_636_second
theorem tri_1_at_637_second : SecondDead (triangleB 63 14 [637]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1987 <|
  (goodL setting half 18 14 _).cutZ tri_1_1988 <|
  (goodL setting half 18 14 _).cutZ tri_1_1989 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1990 <|
  ColdY.none
theorem tri_1_at_637_dead : TriangleDead 63 14 [637] 0 :=
  (fitL setting half 18 63).cut tri_1_1985 <|
  (fitL setting half 18 63).cut tri_1_1986 <|
  openL setting tri_1_at_637_second
theorem tri_1_at_641_second : SecondDead (triangleB 63 14 [641]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1993 <|
  (goodL setting half 18 14 _).cutZ tri_1_1994 <|
  (goodL setting half 18 14 _).cutZ tri_1_1995 <|
  (goodL setting half 18 14 _).cutZ tri_1_1996 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_1997 <|
  ColdY.none
theorem tri_1_at_641_dead : TriangleDead 63 14 [641] 0 :=
  (fitL setting half 18 63).cut tri_1_1992 <|
  openL setting tri_1_at_641_second
theorem tri_1_at_642_second : SecondDead (triangleB 63 14 [642]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_1999 <|
  (goodL setting half 18 14 _).cutZ tri_1_2000 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2001 <|
  ColdY.none
theorem tri_1_at_642_dead : TriangleDead 63 14 [642] 0 :=
  (fitL setting half 18 63).cut tri_1_1998 <|
  openL setting tri_1_at_642_second
theorem tri_1_at_647_second : SecondDead (triangleB 63 14 [647]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2004 <|
  (goodL setting half 18 14 _).cutZ tri_1_2005 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2006 <|
  ColdY.none
theorem tri_1_at_647_dead : TriangleDead 63 14 [647] 0 :=
  (fitL setting half 18 63).cut tri_1_2003 <|
  openL setting tri_1_at_647_second
theorem tri_1_at_651_second : SecondDead (triangleB 63 14 [651]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2009 <|
  (goodL setting half 18 14 _).cutZ tri_1_2010 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2011 <|
  ColdY.none
theorem tri_1_at_651_dead : TriangleDead 63 14 [651] 0 :=
  (fitL setting half 18 63).cut tri_1_2008 <|
  openL setting tri_1_at_651_second
theorem tri_1_at_654_second : SecondDead (triangleB 63 14 [654]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2014 <|
  (goodL setting half 18 14 _).cutZ tri_1_2015 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2016 <|
  ColdY.none
theorem tri_1_at_654_dead : TriangleDead 63 14 [654] 0 :=
  (fitL setting half 18 63).cut tri_1_2013 <|
  openL setting tri_1_at_654_second
theorem tri_1_at_655_second : SecondDead (triangleB 63 14 [655]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2018 <|
  (goodL setting half 18 14 _).cutZ tri_1_2019 <|
  (goodL setting half 18 14 _).cutZ tri_1_2020 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2021 <|
  ColdY.none
theorem tri_1_at_655_dead : TriangleDead 63 14 [655] 0 :=
  (fitL setting half 18 63).cut tri_1_2017 <|
  openL setting tri_1_at_655_second
theorem tri_1_at_657_second : SecondDead (triangleB 63 14 [657]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2024 <|
  (goodL setting half 18 14 _).cutZ tri_1_2025 <|
  (goodL setting half 18 14 _).cutZ tri_1_2026 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2027 <|
  ColdY.none
theorem tri_1_at_657_dead : TriangleDead 63 14 [657] 0 :=
  (fitL setting half 18 63).cut tri_1_2023 <|
  openL setting tri_1_at_657_second
theorem tri_1_at_662_second : SecondDead (triangleB 63 14 [662]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2030 <|
  (goodL setting half 18 14 _).cutZ tri_1_2031 <|
  (goodL setting half 18 14 _).cutZ tri_1_2032 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2033 <|
  ColdY.none
theorem tri_1_at_662_dead : TriangleDead 63 14 [662] 0 :=
  (fitL setting half 18 63).cut tri_1_2029 <|
  openL setting tri_1_at_662_second
theorem tri_1_at_665_second : SecondDead (triangleB 63 14 [665]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2036 <|
  (goodL setting half 18 14 _).cutZ tri_1_2037 <|
  (goodL setting half 18 14 _).cutZ tri_1_2038 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2039 <|
  ColdY.none
theorem tri_1_at_665_dead : TriangleDead 63 14 [665] 0 :=
  (fitL setting half 18 63).cut tri_1_2035 <|
  openL setting tri_1_at_665_second
theorem tri_1_at_668_second : SecondDead (triangleB 63 14 [668]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2042 <|
  (goodL setting half 18 14 _).cutZ tri_1_2043 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2044 <|
  ColdY.none
theorem tri_1_at_668_dead : TriangleDead 63 14 [668] 0 :=
  (fitL setting half 18 63).cut tri_1_2041 <|
  openL setting tri_1_at_668_second
theorem tri_1_at_669_second : SecondDead (triangleB 63 14 [669]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2046 <|
  (goodL setting half 18 14 _).cutZ tri_1_2047 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2048 <|
  ColdY.none
theorem tri_1_at_669_dead : TriangleDead 63 14 [669] 0 :=
  (fitL setting half 18 63).cut tri_1_2045 <|
  openL setting tri_1_at_669_second
theorem tri_1_at_670_second : SecondDead (triangleB 63 14 [670]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2050 <|
  (goodL setting half 18 14 _).cutZ tri_1_2051 <|
  (goodL setting half 18 14 _).cutZ tri_1_2052 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2053 <|
  ColdY.none
theorem tri_1_at_670_dead : TriangleDead 63 14 [670] 0 :=
  (fitL setting half 18 63).cut tri_1_2049 <|
  openL setting tri_1_at_670_second
theorem tri_1_at_673_second : SecondDead (triangleB 63 14 [673]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2056 <|
  (goodL setting half 18 14 _).cutZ tri_1_2057 <|
  (goodL setting half 18 14 _).cutZ tri_1_2058 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2059 <|
  ColdY.none
theorem tri_1_at_673_dead : TriangleDead 63 14 [673] 0 :=
  (fitL setting half 18 63).cut tri_1_2055 <|
  openL setting tri_1_at_673_second
theorem tri_1_at_675_second : SecondDead (triangleB 63 14 [675]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2062 <|
  (goodL setting half 18 14 _).cutZ tri_1_2063 <|
  (goodL setting half 18 14 _).cutZ tri_1_2064 <|
  (goodL setting half 18 14 _).cutZ tri_1_2065 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2066 <|
  ColdY.none
theorem tri_1_at_675_dead : TriangleDead 63 14 [675] 0 :=
  (fitL setting half 18 63).cut tri_1_2061 <|
  openL setting tri_1_at_675_second
theorem tri_1_at_679_second : SecondDead (triangleB 63 14 [679]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_1_2069 <|
  (goodL setting half 18 14 _).cutZ tri_1_2070 <|
  (goodL setting half 18 14 _).cutZ tri_1_2071 <|
  (goodL setting half 18 14 _).cutZ tri_1_2072 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_1_2073 <|
  ColdY.none
theorem tri_1_at_679_dead : TriangleDead 63 14 [679] 0 :=
  (fitL setting half 18 63).cut tri_1_2068 <|
  openL setting tri_1_at_679_second
theorem tri_1_second_a2 : SecondDead (triangleB 63 15 []) 14 [(true,2)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_1_2075 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_1_2076 <|
  ColdY.none
theorem tri_1_second : SecondDead (triangleB 63 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_1_2074 <|
  (goodL setting half 18 15 _).pointZ (ways := []) (x := 2) tri_1_second_a2 <|
  (goodL setting half 18 15 _).cutZ tri_1_2077 <|
  (goodL setting half 18 15 _).cutZ tri_1_2078 <|
  (goodL setting half 18 15 _).cutZ tri_1_2079 <|
  (goodL setting half 18 15 _).cutZ tri_1_2080 <|
  (goodL setting half 18 15 _).cutZ tri_1_2081 <|
  (goodL setting half 18 15 _).cutZ tri_1_2082 <|
  (goodL setting half 18 15 _).cutZ tri_1_2083 <|
  (goodL setting half 18 15 _).cutZ tri_1_2084 <|
  (goodL setting half 18 15 _).cutZ tri_1_2085 <|
  (goodL setting half 18 15 _).cutZ tri_1_2086 <|
  (goodL setting half 18 15 _).cutZ tri_1_2087 <|
  (goodL setting half 18 15 _).cutZ tri_1_2088 <|
  (goodL setting half 18 15 _).cutZ tri_1_2089 <|
  (goodL setting half 18 15 _).cutZ tri_1_2090 <|
  (goodL setting half 18 15 _).cutZ tri_1_2091 <|
  (goodL setting half 18 15 _).cutZ tri_1_2092 <|
  (goodL setting half 18 15 _).cutZ tri_1_2093 <|
  (goodL setting half 18 15 _).cutZ tri_1_2094 <|
  (goodL setting half 18 15 _).cutZ tri_1_2095 <|
  (goodL setting half 18 15 _).cutZ tri_1_2096 <|
  (goodL setting half 18 15 _).cutZ tri_1_2097 <|
  (goodL setting half 18 15 _).cutZ tri_1_2098 <|
  (goodL setting half 18 15 _).cutZ tri_1_2099 <|
  (goodL setting half 18 15 _).cutZ tri_1_2100 <|
  (goodL setting half 18 15 _).cutZ tri_1_2101 <|
  (goodL setting half 18 15 _).cutZ tri_1_2102 <|
  (goodL setting half 18 15 _).cutZ tri_1_2103 <|
  (goodL setting half 18 15 _).cutZ tri_1_2104 <|
  (goodL setting half 18 15 _).cutZ tri_1_2105 <|
  (goodL setting half 18 15 _).cutZ tri_1_2106 <|
  (goodL setting half 18 15 _).cutZ tri_1_2107 <|
  (goodL setting half 18 15 _).cutZ tri_1_2108 <|
  (goodL setting half 18 15 _).cutZ tri_1_2109 <|
  (goodL setting half 18 15 _).cutZ tri_1_2110 <|
  (goodL setting half 18 15 _).cutZ tri_1_2111 <|
  (goodL setting half 18 15 _).cutZ tri_1_2112 <|
  (goodL setting half 18 15 _).cutZ tri_1_2113 <|
  (goodL setting half 18 15 _).cutZ tri_1_2114 <|
  (goodL setting half 18 15 _).cutZ tri_1_2115 <|
  (goodL setting half 18 15 _).cutZ tri_1_2116 <|
  (goodL setting half 18 15 _).cutZ tri_1_2117 <|
  (goodL setting half 18 15 _).cutZ tri_1_2118 <|
  (goodL setting half 18 15 _).cutZ tri_1_2119 <|
  (goodL setting half 18 15 _).cutZ tri_1_2120 <|
  (goodL setting half 18 15 _).cutZ tri_1_2121 <|
  (goodL setting half 18 15 _).cutZ tri_1_2122 <|
  (goodL setting half 18 15 _).cutZ tri_1_2123 <|
  (goodL setting half 18 15 _).cutZ tri_1_2124 <|
  (goodL setting half 18 15 _).cutZ tri_1_2125 <|
  (goodL setting half 18 15 _).cutZ tri_1_2126 <|
  (goodL setting half 18 15 _).cutZ tri_1_2127 <|
  (goodL setting half 18 15 _).cutZ tri_1_2128 <|
  (goodL setting half 18 15 _).cutZ tri_1_2129 <|
  (goodL setting half 18 15 _).cutZ tri_1_2130 <|
  (goodL setting half 18 15 _).cutZ tri_1_2131 <|
  (goodL setting half 18 15 _).cutZ tri_1_2132 <|
  (goodL setting half 18 15 _).cutZ tri_1_2133 <|
  (goodL setting half 18 15 _).cutZ tri_1_2134 <|
  (goodL setting half 18 15 _).cutZ tri_1_2135 <|
  (goodL setting half 18 15 _).cutZ tri_1_2136 <|
  (goodL setting half 18 15 _).cutZ tri_1_2137 <|
  (goodL setting half 18 15 _).cutZ tri_1_2138 <|
  (goodL setting half 18 15 _).cutZ tri_1_2139 <|
  (goodL setting half 18 15 _).cutZ tri_1_2140 <|
  (goodL setting half 18 15 _).cutZ tri_1_2141 <|
  (goodL setting half 18 15 _).cutZ tri_1_2142 <|
  (goodL setting half 18 15 _).cutZ tri_1_2143 <|
  (goodL setting half 18 15 _).cutZ tri_1_2144 <|
  (goodL setting half 18 15 _).cutZ tri_1_2145 <|
  (goodL setting half 18 15 _).cutZ tri_1_2146 <|
  (goodL setting half 18 15 _).cutZ tri_1_2147 <|
  (goodL setting half 18 15 _).cutZ tri_1_2148 <|
  (goodL setting half 18 15 _).cutZ tri_1_2149 <|
  (goodL setting half 18 15 _).cutZ tri_1_2150 <|
  (goodL setting half 18 15 _).cutZ tri_1_2151 <|
  (goodL setting half 18 15 _).cutZ tri_1_2152 <|
  (goodL setting half 18 15 _).cutZ tri_1_2153 <|
  (goodL setting half 18 15 _).cutZ tri_1_2154 <|
  (goodL setting half 18 15 _).cutZ tri_1_2155 <|
  (goodL setting half 18 15 _).cutZ tri_1_2156 <|
  (goodL setting half 18 15 _).cutZ tri_1_2157 <|
  (goodL setting half 18 15 _).cutZ tri_1_2158 <|
  (goodL setting half 18 15 _).cutZ tri_1_2159 <|
  (goodL setting half 18 15 _).cutZ tri_1_2160 <|
  (goodL setting half 18 15 _).cutZ tri_1_2161 <|
  (goodL setting half 18 15 _).cutZ tri_1_2162 <|
  (goodL setting half 18 15 _).cutZ tri_1_2163 <|
  (goodL setting half 18 15 _).cutZ tri_1_2164 <|
  (goodL setting half 18 15 _).cutZ tri_1_2165 <|
  (goodL setting half 18 15 _).cutZ tri_1_2166 <|
  (goodL setting half 18 15 _).cutZ tri_1_2167 <|
  (goodL setting half 18 15 _).cutZ tri_1_2168 <|
  (goodL setting half 18 15 _).cutZ tri_1_2169 <|
  (goodL setting half 18 15 _).cutZ tri_1_2170 <|
  (goodL setting half 18 15 _).cutZ tri_1_2171 <|
  (goodL setting half 18 15 _).cutZ tri_1_2172 <|
  (goodL setting half 18 15 _).cutZ tri_1_2173 <|
  (goodL setting half 18 15 _).cutZ tri_1_2174 <|
  (goodL setting half 18 15 _).cutZ tri_1_2175 <|
  (goodL setting half 18 15 _).cutZ tri_1_2176 <|
  (goodL setting half 18 15 _).cutZ tri_1_2177 <|
  (goodL setting half 18 15 _).cutZ tri_1_2178 <|
  (goodL setting half 18 15 _).cutZ tri_1_2179 <|
  (goodL setting half 18 15 _).cutZ tri_1_2180 <|
  (goodL setting half 18 15 _).cutZ tri_1_2181 <|
  (goodL setting half 18 15 _).cutZ tri_1_2182 <|
  (goodL setting half 18 15 _).cutZ tri_1_2183 <|
  (goodL setting half 18 15 _).cutZ tri_1_2184 <|
  (goodL setting half 18 15 _).cutZ tri_1_2185 <|
  (goodL setting half 18 15 _).cutZ tri_1_2186 <|
  (goodL setting half 18 15 _).cutZ tri_1_2187 <|
  (goodL setting half 18 15 _).cutZ tri_1_2188 <|
  (goodL setting half 18 15 _).cutZ tri_1_2189 <|
  (goodL setting half 18 15 _).cutZ tri_1_2190 <|
  (goodL setting half 18 15 _).cutZ tri_1_2191 <|
  (goodL setting half 18 15 _).cutZ tri_1_2192 <|
  (goodL setting half 18 15 _).cutZ tri_1_2193 <|
  (goodL setting half 18 15 _).cutZ tri_1_2194 <|
  (goodL setting half 18 15 _).cutZ tri_1_2195 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_1_2196 <|
  (goodL setting half 18 15 _).cutY tri_1_2197 <|
  (goodL setting half 18 15 _).cutY tri_1_2198 <|
  (goodL setting half 18 15 _).cutY tri_1_2199 <|
  (goodL setting half 18 15 _).cutY tri_1_2200 <|
  (goodL setting half 18 15 _).cutY tri_1_2201 <|
  (goodL setting half 18 15 _).cutY tri_1_2202 <|
  (goodL setting half 18 15 _).cutY tri_1_2203 <|
  (goodL setting half 18 15 _).cutY tri_1_2204 <|
  (goodL setting half 18 15 _).cutY tri_1_2205 <|
  (goodL setting half 18 15 _).cutY tri_1_2206 <|
  (goodL setting half 18 15 _).cutY tri_1_2207 <|
  (goodL setting half 18 15 _).cutY tri_1_2208 <|
  (goodL setting half 18 15 _).cutY tri_1_2209 <|
  (goodL setting half 18 15 _).cutY tri_1_2210 <|
  (goodL setting half 18 15 _).cutY tri_1_2211 <|
  (goodL setting half 18 15 _).cutY tri_1_2212 <|
  (goodL setting half 18 15 _).cutY tri_1_2213 <|
  (goodL setting half 18 15 _).cutY tri_1_2214 <|
  (goodL setting half 18 15 _).cutY tri_1_2215 <|
  (goodL setting half 18 15 _).cutY tri_1_2216 <|
  (goodL setting half 18 15 _).cutY tri_1_2217 <|
  (goodL setting half 18 15 _).cutY tri_1_2218 <|
  (goodL setting half 18 15 _).cutY tri_1_2219 <|
  (goodL setting half 18 15 _).cutY tri_1_2220 <|
  (goodL setting half 18 15 _).cutY tri_1_2221 <|
  (goodL setting half 18 15 _).cutY tri_1_2222 <|
  (goodL setting half 18 15 _).cutY tri_1_2223 <|
  (goodL setting half 18 15 _).cutY tri_1_2224 <|
  (goodL setting half 18 15 _).cutY tri_1_2225 <|
  ColdY.none
theorem tri_1 : TriangleDead 63 15 [] 0 :=
  (fitL setting half 18 63).cut tri_1_1 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_2_dead <|
  (fitL setting half 18 63).cut tri_1_20 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_10_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_11_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_12_dead <|
  (fitL setting half 18 63).cut tri_1_98 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_19_dead <|
  (fitL setting half 18 63).cut tri_1_122 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_23_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_24_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_25_dead <|
  (fitL setting half 18 63).cut tri_1_192 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_29_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_30_dead <|
  (fitL setting half 18 63).cut tri_1_246 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_33_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_34_dead <|
  (fitL setting half 18 63).cut tri_1_284 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_38_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_39_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_40_dead <|
  (fitL setting half 18 63).cut tri_1_348 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_44_dead <|
  (fitL setting half 18 63).cut tri_1_369 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_51_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_52_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_53_dead <|
  (fitL setting half 18 63).cut tri_1_438 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_61_dead <|
  (fitL setting half 18 63).cut tri_1_459 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_64_dead <|
  (fitL setting half 18 63).cut tri_1_486 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_68_dead <|
  (fitL setting half 18 63).cut tri_1_504 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_70_dead <|
  (fitL setting half 18 63).cut tri_1_523 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_73_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_74_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_75_dead <|
  (fitL setting half 18 63).cut tri_1_585 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_78_dead <|
  (fitL setting half 18 63).cut tri_1_603 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_81_dead <|
  (fitL setting half 18 63).cut tri_1_626 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_86_dead <|
  (fitL setting half 18 63).cut tri_1_644 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_88_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_89_dead <|
  (fitL setting half 18 63).cut tri_1_681 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_92_dead <|
  (fitL setting half 18 63).cut tri_1_708 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_96_dead <|
  (fitL setting half 18 63).cut tri_1_737 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_101_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_102_dead <|
  (fitL setting half 18 63).cut tri_1_769 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_106_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_107_dead <|
  (fitL setting half 18 63).cut tri_1_798 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_113_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_114_dead <|
  (fitL setting half 18 63).cut tri_1_830 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_124_dead <|
  (fitL setting half 18 63).cut tri_1_839 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_133_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_134_dead <|
  (fitL setting half 18 63).cut tri_1_887 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_136_dead <|
  (fitL setting half 18 63).cut tri_1_906 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_138_dead <|
  (fitL setting half 18 63).cut tri_1_926 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_144_dead <|
  (fitL setting half 18 63).cut tri_1_940 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_147_dead <|
  (fitL setting half 18 63).cut tri_1_958 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_151_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_152_dead <|
  (fitL setting half 18 63).cut tri_1_982 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_155_dead <|
  (fitL setting half 18 63).cut tri_1_1000 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_159_dead <|
  (fitL setting half 18 63).cut tri_1_1009 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_162_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_163_dead <|
  (fitL setting half 18 63).cut tri_1_1027 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_165_dead <|
  (fitL setting half 18 63).cut tri_1_1047 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_167_dead <|
  (fitL setting half 18 63).cut tri_1_1058 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_171_dead <|
  (fitL setting half 18 63).cut tri_1_1075 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_174_dead <|
  (fitL setting half 18 63).cut tri_1_1092 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_180_dead <|
  (fitL setting half 18 63).cut tri_1_1107 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_188_dead <|
  (fitL setting half 18 63).cut tri_1_1125 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_196_dead <|
  (fitL setting half 18 63).cut tri_1_1138 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_214_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_215_dead <|
  (fitL setting half 18 63).cut tri_1_1162 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_219_dead <|
  (fitL setting half 18 63).cut tri_1_1176 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_226_dead <|
  (fitL setting half 18 63).cut tri_1_1193 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_228_dead <|
  (fitL setting half 18 63).cut tri_1_1208 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_230_dead <|
  (fitL setting half 18 63).cut tri_1_1221 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_232_dead <|
  (fitL setting half 18 63).cut tri_1_1231 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_234_dead <|
  (fitL setting half 18 63).cut tri_1_1241 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_236_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_237_dead <|
  (fitL setting half 18 63).cut tri_1_1272 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_249_dead <|
  (fitL setting half 18 63).cut tri_1_1288 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_254_dead <|
  (fitL setting half 18 63).cut tri_1_1299 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_279_dead <|
  (fitL setting half 18 63).cut tri_1_1312 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_282_dead <|
  (fitL setting half 18 63).cut tri_1_1322 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_289_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_290_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_291_dead <|
  (fitL setting half 18 63).cut tri_1_1359 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_293_dead <|
  (fitL setting half 18 63).cut tri_1_1373 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_296_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_297_dead <|
  (fitL setting half 18 63).cut tri_1_1394 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_299_dead <|
  (fitL setting half 18 63).cut tri_1_1406 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_301_dead <|
  (fitL setting half 18 63).cut tri_1_1420 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_312_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_313_dead <|
  (fitL setting half 18 63).cut tri_1_1437 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_321_dead <|
  (fitL setting half 18 63).cut tri_1_1452 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_325_dead <|
  (fitL setting half 18 63).cut tri_1_1468 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_333_dead <|
  (fitL setting half 18 63).cut tri_1_1481 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_335_dead <|
  (fitL setting half 18 63).cut tri_1_1492 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_338_dead <|
  (fitL setting half 18 63).cut tri_1_1508 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_345_dead <|
  (fitL setting half 18 63).cut tri_1_1520 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_347_dead <|
  (fitL setting half 18 63).cut tri_1_1535 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_352_dead <|
  (fitL setting half 18 63).cut tri_1_1542 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_359_dead <|
  (fitL setting half 18 63).cut tri_1_1550 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_368_dead <|
  (fitL setting half 18 63).cut tri_1_1565 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_375_dead <|
  (fitL setting half 18 63).cut tri_1_1575 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_384_dead <|
  (fitL setting half 18 63).cut tri_1_1586 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_391_dead <|
  (fitL setting half 18 63).cut tri_1_1597 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_396_dead <|
  (fitL setting half 18 63).cut tri_1_1605 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_398_dead <|
  (fitL setting half 18 63).cut tri_1_1613 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_408_dead <|
  (fitL setting half 18 63).cut tri_1_1620 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_410_dead <|
  (fitL setting half 18 63).cut tri_1_1627 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_418_dead <|
  (fitL setting half 18 63).cut tri_1_1636 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_422_dead <|
  (fitL setting half 18 63).cut tri_1_1648 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_430_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_431_dead <|
  (fitL setting half 18 63).cut tri_1_1665 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_442_dead <|
  (fitL setting half 18 63).cut tri_1_1677 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_444_dead <|
  (fitL setting half 18 63).cut tri_1_1684 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_446_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_447_dead <|
  (fitL setting half 18 63).cut tri_1_1697 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_450_dead <|
  (fitL setting half 18 63).cut tri_1_1704 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_452_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_453_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_454_dead <|
  (fitL setting half 18 63).cut tri_1_1723 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_461_dead <|
  (fitL setting half 18 63).cut tri_1_1732 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_464_dead <|
  (fitL setting half 18 63).cut tri_1_1739 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_468_dead <|
  (fitL setting half 18 63).cut tri_1_1748 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_489_dead <|
  (fitL setting half 18 63).cut tri_1_1760 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_494_dead <|
  (fitL setting half 18 63).cut tri_1_1767 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_506_dead <|
  (fitL setting half 18 63).cut tri_1_1776 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_509_dead <|
  (fitL setting half 18 63).cut tri_1_1785 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_511_dead <|
  (fitL setting half 18 63).cut tri_1_1793 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_513_dead <|
  (fitL setting half 18 63).cut tri_1_1802 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_515_dead <|
  (fitL setting half 18 63).cut tri_1_1809 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_517_dead <|
  (fitL setting half 18 63).cut tri_1_1818 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_524_dead <|
  (fitL setting half 18 63).cut tri_1_1824 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_528_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_529_dead <|
  (fitL setting half 18 63).cut tri_1_1841 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_547_dead <|
  (fitL setting half 18 63).cut tri_1_1847 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_555_dead <|
  (fitL setting half 18 63).cut tri_1_1856 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_563_dead <|
  (fitL setting half 18 63).cut tri_1_1862 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_569_dead <|
  (fitL setting half 18 63).cut tri_1_1871 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_576_dead <|
  (fitL setting half 18 63).cut tri_1_1880 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_578_dead <|
  (fitL setting half 18 63).cut tri_1_1887 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_580_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_581_dead <|
  (fitL setting half 18 63).cut tri_1_1900 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_584_dead <|
  (fitL setting half 18 63).cut tri_1_1908 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_588_dead <|
  (fitL setting half 18 63).cut tri_1_1913 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_591_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_592_dead <|
  (fitL setting half 18 63).cut tri_1_1925 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_596_dead <|
  (fitL setting half 18 63).cut tri_1_1930 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_599_dead <|
  (fitL setting half 18 63).cut tri_1_1937 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_605_dead <|
  (fitL setting half 18 63).cut tri_1_1944 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_607_dead <|
  (fitL setting half 18 63).cut tri_1_1950 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_609_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_610_dead <|
  (fitL setting half 18 63).cut tri_1_1961 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_619_dead <|
  (fitL setting half 18 63).cut tri_1_1968 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_629_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_630_dead <|
  (fitL setting half 18 63).cut tri_1_1978 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_636_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_637_dead <|
  (fitL setting half 18 63).cut tri_1_1991 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_641_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_642_dead <|
  (fitL setting half 18 63).cut tri_1_2002 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_647_dead <|
  (fitL setting half 18 63).cut tri_1_2007 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_651_dead <|
  (fitL setting half 18 63).cut tri_1_2012 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_654_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_655_dead <|
  (fitL setting half 18 63).cut tri_1_2022 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_657_dead <|
  (fitL setting half 18 63).cut tri_1_2028 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_662_dead <|
  (fitL setting half 18 63).cut tri_1_2034 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_665_dead <|
  (fitL setting half 18 63).cut tri_1_2040 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_668_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_669_dead <|
  (fitL setting half 18 63).point (path := []) tri_1_at_670_dead <|
  (fitL setting half 18 63).cut tri_1_2054 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_673_dead <|
  (fitL setting half 18 63).cut tri_1_2060 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_675_dead <|
  (fitL setting half 18 63).cut tri_1_2067 <|
  (fitL setting half 18 63).point (path := []) tri_1_at_679_dead <|
  openL setting tri_1_second

end Copies.Q1361
