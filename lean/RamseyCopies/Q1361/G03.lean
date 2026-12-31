/- q = 1361: the pieces put together, part 3 of 15. -/
import RamseyCopies.Q1361.S019
import RamseyCopies.Q1361.S020
import RamseyCopies.Q1361.S021
import RamseyCopies.Q1361.S022
import RamseyCopies.Q1361.S023
import RamseyCopies.Q1361.S024
import RamseyCopies.Q1361.S025

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 278 steps

theorem tri_2_at_2_second : SecondDead (triangleB 33 14 [2]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_19 <|
  (goodL setting half 18 14 _).cutZ tri_2_20 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_21 <|
  ColdY.none
theorem tri_2_at_2_dead : TriangleDead 33 14 [2] 0 :=
  (fitL setting half 18 33).cut tri_2_2 <|
  (fitL setting half 18 33).cut tri_2_3 <|
  (fitL setting half 18 33).cut tri_2_4 <|
  (fitL setting half 18 33).cut tri_2_5 <|
  (fitL setting half 18 33).cut tri_2_6 <|
  (fitL setting half 18 33).cut tri_2_7 <|
  (fitL setting half 18 33).cut tri_2_8 <|
  (fitL setting half 18 33).cut tri_2_9 <|
  (fitL setting half 18 33).cut tri_2_10 <|
  (fitL setting half 18 33).cut tri_2_11 <|
  (fitL setting half 18 33).cut tri_2_12 <|
  (fitL setting half 18 33).cut tri_2_13 <|
  (fitL setting half 18 33).cut tri_2_14 <|
  (fitL setting half 18 33).cut tri_2_15 <|
  (fitL setting half 18 33).cut tri_2_16 <|
  (fitL setting half 18 33).cut tri_2_17 <|
  (fitL setting half 18 33).cut tri_2_18 <|
  openL setting tri_2_at_2_second
theorem tri_2_at_4_second : SecondDead (triangleB 33 14 [4]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_41 <|
  (goodL setting half 18 14 _).cutZ tri_2_42 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_43 <|
  ColdY.none
theorem tri_2_at_4_dead : TriangleDead 33 14 [4] 0 :=
  (fitL setting half 18 33).cut tri_2_23 <|
  (fitL setting half 18 33).cut tri_2_24 <|
  (fitL setting half 18 33).cut tri_2_25 <|
  (fitL setting half 18 33).cut tri_2_26 <|
  (fitL setting half 18 33).cut tri_2_27 <|
  (fitL setting half 18 33).cut tri_2_28 <|
  (fitL setting half 18 33).cut tri_2_29 <|
  (fitL setting half 18 33).cut tri_2_30 <|
  (fitL setting half 18 33).cut tri_2_31 <|
  (fitL setting half 18 33).cut tri_2_32 <|
  (fitL setting half 18 33).cut tri_2_33 <|
  (fitL setting half 18 33).cut tri_2_34 <|
  (fitL setting half 18 33).cut tri_2_35 <|
  (fitL setting half 18 33).cut tri_2_36 <|
  (fitL setting half 18 33).cut tri_2_37 <|
  (fitL setting half 18 33).cut tri_2_38 <|
  (fitL setting half 18 33).cut tri_2_39 <|
  (fitL setting half 18 33).cut tri_2_40 <|
  openL setting tri_2_at_4_second
theorem tri_2_at_7_second : SecondDead (triangleB 33 14 [7]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_58 <|
  (goodL setting half 18 14 _).cutZ tri_2_59 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_60 <|
  ColdY.none
theorem tri_2_at_7_dead : TriangleDead 33 14 [7] 0 :=
  (fitL setting half 18 33).cut tri_2_45 <|
  (fitL setting half 18 33).cut tri_2_46 <|
  (fitL setting half 18 33).cut tri_2_47 <|
  (fitL setting half 18 33).cut tri_2_48 <|
  (fitL setting half 18 33).cut tri_2_49 <|
  (fitL setting half 18 33).cut tri_2_50 <|
  (fitL setting half 18 33).cut tri_2_51 <|
  (fitL setting half 18 33).cut tri_2_52 <|
  (fitL setting half 18 33).cut tri_2_53 <|
  (fitL setting half 18 33).cut tri_2_54 <|
  (fitL setting half 18 33).cut tri_2_55 <|
  (fitL setting half 18 33).cut tri_2_56 <|
  (fitL setting half 18 33).cut tri_2_57 <|
  openL setting tri_2_at_7_second
theorem tri_2_at_10_second : SecondDead (triangleB 33 14 [10]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_80 <|
  (goodL setting half 18 14 _).cutZ tri_2_81 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_82 <|
  ColdY.none
theorem tri_2_at_10_dead : TriangleDead 33 14 [10] 0 :=
  (fitL setting half 18 33).cut tri_2_62 <|
  (fitL setting half 18 33).cut tri_2_63 <|
  (fitL setting half 18 33).cut tri_2_64 <|
  (fitL setting half 18 33).cut tri_2_65 <|
  (fitL setting half 18 33).cut tri_2_66 <|
  (fitL setting half 18 33).cut tri_2_67 <|
  (fitL setting half 18 33).cut tri_2_68 <|
  (fitL setting half 18 33).cut tri_2_69 <|
  (fitL setting half 18 33).cut tri_2_70 <|
  (fitL setting half 18 33).cut tri_2_71 <|
  (fitL setting half 18 33).cut tri_2_72 <|
  (fitL setting half 18 33).cut tri_2_73 <|
  (fitL setting half 18 33).cut tri_2_74 <|
  (fitL setting half 18 33).cut tri_2_75 <|
  (fitL setting half 18 33).cut tri_2_76 <|
  (fitL setting half 18 33).cut tri_2_77 <|
  (fitL setting half 18 33).cut tri_2_78 <|
  (fitL setting half 18 33).cut tri_2_79 <|
  openL setting tri_2_at_10_second
theorem tri_2_at_14_second : SecondDead (triangleB 33 14 [14]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_101 <|
  (goodL setting half 18 14 _).cutZ tri_2_102 <|
  (goodL setting half 18 14 _).cutZ tri_2_103 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_104 <|
  ColdY.none
theorem tri_2_at_14_dead : TriangleDead 33 14 [14] 0 :=
  (fitL setting half 18 33).cut tri_2_84 <|
  (fitL setting half 18 33).cut tri_2_85 <|
  (fitL setting half 18 33).cut tri_2_86 <|
  (fitL setting half 18 33).cut tri_2_87 <|
  (fitL setting half 18 33).cut tri_2_88 <|
  (fitL setting half 18 33).cut tri_2_89 <|
  (fitL setting half 18 33).cut tri_2_90 <|
  (fitL setting half 18 33).cut tri_2_91 <|
  (fitL setting half 18 33).cut tri_2_92 <|
  (fitL setting half 18 33).cut tri_2_93 <|
  (fitL setting half 18 33).cut tri_2_94 <|
  (fitL setting half 18 33).cut tri_2_95 <|
  (fitL setting half 18 33).cut tri_2_96 <|
  (fitL setting half 18 33).cut tri_2_97 <|
  (fitL setting half 18 33).cut tri_2_98 <|
  (fitL setting half 18 33).cut tri_2_99 <|
  (fitL setting half 18 33).cut tri_2_100 <|
  openL setting tri_2_at_14_second
theorem tri_2_at_15_second : SecondDead (triangleB 33 14 [15]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_123 <|
  (goodL setting half 18 14 _).cutZ tri_2_124 <|
  (goodL setting half 18 14 _).cutZ tri_2_125 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_126 <|
  ColdY.none
theorem tri_2_at_15_dead : TriangleDead 33 14 [15] 0 :=
  (fitL setting half 18 33).cut tri_2_105 <|
  (fitL setting half 18 33).cut tri_2_106 <|
  (fitL setting half 18 33).cut tri_2_107 <|
  (fitL setting half 18 33).cut tri_2_108 <|
  (fitL setting half 18 33).cut tri_2_109 <|
  (fitL setting half 18 33).cut tri_2_110 <|
  (fitL setting half 18 33).cut tri_2_111 <|
  (fitL setting half 18 33).cut tri_2_112 <|
  (fitL setting half 18 33).cut tri_2_113 <|
  (fitL setting half 18 33).cut tri_2_114 <|
  (fitL setting half 18 33).cut tri_2_115 <|
  (fitL setting half 18 33).cut tri_2_116 <|
  (fitL setting half 18 33).cut tri_2_117 <|
  (fitL setting half 18 33).cut tri_2_118 <|
  (fitL setting half 18 33).cut tri_2_119 <|
  (fitL setting half 18 33).cut tri_2_120 <|
  (fitL setting half 18 33).cut tri_2_121 <|
  (fitL setting half 18 33).cut tri_2_122 <|
  openL setting tri_2_at_15_second
theorem tri_2_at_18_second : SecondDead (triangleB 33 14 [18]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_139 <|
  (goodL setting half 18 14 _).cutZ tri_2_140 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_141 <|
  ColdY.none
theorem tri_2_at_18_dead : TriangleDead 33 14 [18] 0 :=
  (fitL setting half 18 33).cut tri_2_128 <|
  (fitL setting half 18 33).cut tri_2_129 <|
  (fitL setting half 18 33).cut tri_2_130 <|
  (fitL setting half 18 33).cut tri_2_131 <|
  (fitL setting half 18 33).cut tri_2_132 <|
  (fitL setting half 18 33).cut tri_2_133 <|
  (fitL setting half 18 33).cut tri_2_134 <|
  (fitL setting half 18 33).cut tri_2_135 <|
  (fitL setting half 18 33).cut tri_2_136 <|
  (fitL setting half 18 33).cut tri_2_137 <|
  (fitL setting half 18 33).cut tri_2_138 <|
  openL setting tri_2_at_18_second
theorem tri_2_at_19_second : SecondDead (triangleB 33 14 [19]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_155 <|
  (goodL setting half 18 14 _).cutZ tri_2_156 <|
  (goodL setting half 18 14 _).cutZ tri_2_157 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_158 <|
  ColdY.none
theorem tri_2_at_19_dead : TriangleDead 33 14 [19] 0 :=
  (fitL setting half 18 33).cut tri_2_142 <|
  (fitL setting half 18 33).cut tri_2_143 <|
  (fitL setting half 18 33).cut tri_2_144 <|
  (fitL setting half 18 33).cut tri_2_145 <|
  (fitL setting half 18 33).cut tri_2_146 <|
  (fitL setting half 18 33).cut tri_2_147 <|
  (fitL setting half 18 33).cut tri_2_148 <|
  (fitL setting half 18 33).cut tri_2_149 <|
  (fitL setting half 18 33).cut tri_2_150 <|
  (fitL setting half 18 33).cut tri_2_151 <|
  (fitL setting half 18 33).cut tri_2_152 <|
  (fitL setting half 18 33).cut tri_2_153 <|
  (fitL setting half 18 33).cut tri_2_154 <|
  openL setting tri_2_at_19_second
theorem tri_2_at_23_second : SecondDead (triangleB 33 14 [23]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_176 <|
  (goodL setting half 18 14 _).cutZ tri_2_177 <|
  (goodL setting half 18 14 _).cutZ tri_2_178 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_179 <|
  ColdY.none
theorem tri_2_at_23_dead : TriangleDead 33 14 [23] 0 :=
  (fitL setting half 18 33).cut tri_2_160 <|
  (fitL setting half 18 33).cut tri_2_161 <|
  (fitL setting half 18 33).cut tri_2_162 <|
  (fitL setting half 18 33).cut tri_2_163 <|
  (fitL setting half 18 33).cut tri_2_164 <|
  (fitL setting half 18 33).cut tri_2_165 <|
  (fitL setting half 18 33).cut tri_2_166 <|
  (fitL setting half 18 33).cut tri_2_167 <|
  (fitL setting half 18 33).cut tri_2_168 <|
  (fitL setting half 18 33).cut tri_2_169 <|
  (fitL setting half 18 33).cut tri_2_170 <|
  (fitL setting half 18 33).cut tri_2_171 <|
  (fitL setting half 18 33).cut tri_2_172 <|
  (fitL setting half 18 33).cut tri_2_173 <|
  (fitL setting half 18 33).cut tri_2_174 <|
  (fitL setting half 18 33).cut tri_2_175 <|
  openL setting tri_2_at_23_second
theorem tri_2_at_26_second : SecondDead (triangleB 33 14 [26]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_193 <|
  (goodL setting half 18 14 _).cutZ tri_2_194 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_195 <|
  ColdY.none
theorem tri_2_at_26_dead : TriangleDead 33 14 [26] 0 :=
  (fitL setting half 18 33).cut tri_2_181 <|
  (fitL setting half 18 33).cut tri_2_182 <|
  (fitL setting half 18 33).cut tri_2_183 <|
  (fitL setting half 18 33).cut tri_2_184 <|
  (fitL setting half 18 33).cut tri_2_185 <|
  (fitL setting half 18 33).cut tri_2_186 <|
  (fitL setting half 18 33).cut tri_2_187 <|
  (fitL setting half 18 33).cut tri_2_188 <|
  (fitL setting half 18 33).cut tri_2_189 <|
  (fitL setting half 18 33).cut tri_2_190 <|
  (fitL setting half 18 33).cut tri_2_191 <|
  (fitL setting half 18 33).cut tri_2_192 <|
  openL setting tri_2_at_26_second
theorem tri_2_at_29_second : SecondDead (triangleB 33 14 [29]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_215 <|
  (goodL setting half 18 14 _).cutZ tri_2_216 <|
  (goodL setting half 18 14 _).cutZ tri_2_217 <|
  (goodL setting half 18 14 _).cutZ tri_2_218 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_219 <|
  ColdY.none
theorem tri_2_at_29_dead : TriangleDead 33 14 [29] 0 :=
  (fitL setting half 18 33).cut tri_2_197 <|
  (fitL setting half 18 33).cut tri_2_198 <|
  (fitL setting half 18 33).cut tri_2_199 <|
  (fitL setting half 18 33).cut tri_2_200 <|
  (fitL setting half 18 33).cut tri_2_201 <|
  (fitL setting half 18 33).cut tri_2_202 <|
  (fitL setting half 18 33).cut tri_2_203 <|
  (fitL setting half 18 33).cut tri_2_204 <|
  (fitL setting half 18 33).cut tri_2_205 <|
  (fitL setting half 18 33).cut tri_2_206 <|
  (fitL setting half 18 33).cut tri_2_207 <|
  (fitL setting half 18 33).cut tri_2_208 <|
  (fitL setting half 18 33).cut tri_2_209 <|
  (fitL setting half 18 33).cut tri_2_210 <|
  (fitL setting half 18 33).cut tri_2_211 <|
  (fitL setting half 18 33).cut tri_2_212 <|
  (fitL setting half 18 33).cut tri_2_213 <|
  (fitL setting half 18 33).cut tri_2_214 <|
  openL setting tri_2_at_29_second
theorem tri_2_at_31_second : SecondDead (triangleB 33 14 [31]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_237 <|
  (goodL setting half 18 14 _).cutZ tri_2_238 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_239 <|
  ColdY.none
theorem tri_2_at_31_dead : TriangleDead 33 14 [31] 0 :=
  (fitL setting half 18 33).cut tri_2_221 <|
  (fitL setting half 18 33).cut tri_2_222 <|
  (fitL setting half 18 33).cut tri_2_223 <|
  (fitL setting half 18 33).cut tri_2_224 <|
  (fitL setting half 18 33).cut tri_2_225 <|
  (fitL setting half 18 33).cut tri_2_226 <|
  (fitL setting half 18 33).cut tri_2_227 <|
  (fitL setting half 18 33).cut tri_2_228 <|
  (fitL setting half 18 33).cut tri_2_229 <|
  (fitL setting half 18 33).cut tri_2_230 <|
  (fitL setting half 18 33).cut tri_2_231 <|
  (fitL setting half 18 33).cut tri_2_232 <|
  (fitL setting half 18 33).cut tri_2_233 <|
  (fitL setting half 18 33).cut tri_2_234 <|
  (fitL setting half 18 33).cut tri_2_235 <|
  (fitL setting half 18 33).cut tri_2_236 <|
  openL setting tri_2_at_31_second
theorem tri_2_at_34_second : SecondDead (triangleB 33 14 [34]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_256 <|
  (goodL setting half 18 14 _).cutZ tri_2_257 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_258 <|
  ColdY.none
theorem tri_2_at_34_dead : TriangleDead 33 14 [34] 0 :=
  (fitL setting half 18 33).cut tri_2_241 <|
  (fitL setting half 18 33).cut tri_2_242 <|
  (fitL setting half 18 33).cut tri_2_243 <|
  (fitL setting half 18 33).cut tri_2_244 <|
  (fitL setting half 18 33).cut tri_2_245 <|
  (fitL setting half 18 33).cut tri_2_246 <|
  (fitL setting half 18 33).cut tri_2_247 <|
  (fitL setting half 18 33).cut tri_2_248 <|
  (fitL setting half 18 33).cut tri_2_249 <|
  (fitL setting half 18 33).cut tri_2_250 <|
  (fitL setting half 18 33).cut tri_2_251 <|
  (fitL setting half 18 33).cut tri_2_252 <|
  (fitL setting half 18 33).cut tri_2_253 <|
  (fitL setting half 18 33).cut tri_2_254 <|
  (fitL setting half 18 33).cut tri_2_255 <|
  openL setting tri_2_at_34_second
theorem tri_2_at_35_second : SecondDead (triangleB 33 14 [35]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_272 <|
  (goodL setting half 18 14 _).cutZ tri_2_273 <|
  (goodL setting half 18 14 _).cutZ tri_2_274 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_275 <|
  ColdY.none
theorem tri_2_at_35_dead : TriangleDead 33 14 [35] 0 :=
  (fitL setting half 18 33).cut tri_2_259 <|
  (fitL setting half 18 33).cut tri_2_260 <|
  (fitL setting half 18 33).cut tri_2_261 <|
  (fitL setting half 18 33).cut tri_2_262 <|
  (fitL setting half 18 33).cut tri_2_263 <|
  (fitL setting half 18 33).cut tri_2_264 <|
  (fitL setting half 18 33).cut tri_2_265 <|
  (fitL setting half 18 33).cut tri_2_266 <|
  (fitL setting half 18 33).cut tri_2_267 <|
  (fitL setting half 18 33).cut tri_2_268 <|
  (fitL setting half 18 33).cut tri_2_269 <|
  (fitL setting half 18 33).cut tri_2_270 <|
  (fitL setting half 18 33).cut tri_2_271 <|
  openL setting tri_2_at_35_second
theorem tri_2_at_38_second : SecondDead (triangleB 33 14 [38]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_290 <|
  (goodL setting half 18 14 _).cutZ tri_2_291 <|
  (goodL setting half 18 14 _).cutZ tri_2_292 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_293 <|
  ColdY.none
theorem tri_2_at_38_dead : TriangleDead 33 14 [38] 0 :=
  (fitL setting half 18 33).cut tri_2_277 <|
  (fitL setting half 18 33).cut tri_2_278 <|
  (fitL setting half 18 33).cut tri_2_279 <|
  (fitL setting half 18 33).cut tri_2_280 <|
  (fitL setting half 18 33).cut tri_2_281 <|
  (fitL setting half 18 33).cut tri_2_282 <|
  (fitL setting half 18 33).cut tri_2_283 <|
  (fitL setting half 18 33).cut tri_2_284 <|
  (fitL setting half 18 33).cut tri_2_285 <|
  (fitL setting half 18 33).cut tri_2_286 <|
  (fitL setting half 18 33).cut tri_2_287 <|
  (fitL setting half 18 33).cut tri_2_288 <|
  (fitL setting half 18 33).cut tri_2_289 <|
  openL setting tri_2_at_38_second
theorem tri_2_at_39_second : SecondDead (triangleB 33 14 [39]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_306 <|
  (goodL setting half 18 14 _).cutZ tri_2_307 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_308 <|
  ColdY.none
theorem tri_2_at_39_dead : TriangleDead 33 14 [39] 0 :=
  (fitL setting half 18 33).cut tri_2_294 <|
  (fitL setting half 18 33).cut tri_2_295 <|
  (fitL setting half 18 33).cut tri_2_296 <|
  (fitL setting half 18 33).cut tri_2_297 <|
  (fitL setting half 18 33).cut tri_2_298 <|
  (fitL setting half 18 33).cut tri_2_299 <|
  (fitL setting half 18 33).cut tri_2_300 <|
  (fitL setting half 18 33).cut tri_2_301 <|
  (fitL setting half 18 33).cut tri_2_302 <|
  (fitL setting half 18 33).cut tri_2_303 <|
  (fitL setting half 18 33).cut tri_2_304 <|
  (fitL setting half 18 33).cut tri_2_305 <|
  openL setting tri_2_at_39_second
theorem tri_2_at_40_second : SecondDead (triangleB 33 14 [40]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_318 <|
  (goodL setting half 18 14 _).cutZ tri_2_319 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_320 <|
  ColdY.none
theorem tri_2_at_40_dead : TriangleDead 33 14 [40] 0 :=
  (fitL setting half 18 33).cut tri_2_309 <|
  (fitL setting half 18 33).cut tri_2_310 <|
  (fitL setting half 18 33).cut tri_2_311 <|
  (fitL setting half 18 33).cut tri_2_312 <|
  (fitL setting half 18 33).cut tri_2_313 <|
  (fitL setting half 18 33).cut tri_2_314 <|
  (fitL setting half 18 33).cut tri_2_315 <|
  (fitL setting half 18 33).cut tri_2_316 <|
  (fitL setting half 18 33).cut tri_2_317 <|
  openL setting tri_2_at_40_second
theorem tri_2_at_44_second : SecondDead (triangleB 33 14 [44]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_339 <|
  (goodL setting half 18 14 _).cutZ tri_2_340 <|
  (goodL setting half 18 14 _).cutZ tri_2_341 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_342 <|
  ColdY.none
theorem tri_2_at_44_dead : TriangleDead 33 14 [44] 0 :=
  (fitL setting half 18 33).cut tri_2_322 <|
  (fitL setting half 18 33).cut tri_2_323 <|
  (fitL setting half 18 33).cut tri_2_324 <|
  (fitL setting half 18 33).cut tri_2_325 <|
  (fitL setting half 18 33).cut tri_2_326 <|
  (fitL setting half 18 33).cut tri_2_327 <|
  (fitL setting half 18 33).cut tri_2_328 <|
  (fitL setting half 18 33).cut tri_2_329 <|
  (fitL setting half 18 33).cut tri_2_330 <|
  (fitL setting half 18 33).cut tri_2_331 <|
  (fitL setting half 18 33).cut tri_2_332 <|
  (fitL setting half 18 33).cut tri_2_333 <|
  (fitL setting half 18 33).cut tri_2_334 <|
  (fitL setting half 18 33).cut tri_2_335 <|
  (fitL setting half 18 33).cut tri_2_336 <|
  (fitL setting half 18 33).cut tri_2_337 <|
  (fitL setting half 18 33).cut tri_2_338 <|
  openL setting tri_2_at_44_second
theorem tri_2_at_51_second : SecondDead (triangleB 33 14 [51]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_363 <|
  (goodL setting half 18 14 _).cutZ tri_2_364 <|
  (goodL setting half 18 14 _).cutZ tri_2_365 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_366 <|
  ColdY.none
theorem tri_2_at_51_dead : TriangleDead 33 14 [51] 0 :=
  (fitL setting half 18 33).cut tri_2_344 <|
  (fitL setting half 18 33).cut tri_2_345 <|
  (fitL setting half 18 33).cut tri_2_346 <|
  (fitL setting half 18 33).cut tri_2_347 <|
  (fitL setting half 18 33).cut tri_2_348 <|
  (fitL setting half 18 33).cut tri_2_349 <|
  (fitL setting half 18 33).cut tri_2_350 <|
  (fitL setting half 18 33).cut tri_2_351 <|
  (fitL setting half 18 33).cut tri_2_352 <|
  (fitL setting half 18 33).cut tri_2_353 <|
  (fitL setting half 18 33).cut tri_2_354 <|
  (fitL setting half 18 33).cut tri_2_355 <|
  (fitL setting half 18 33).cut tri_2_356 <|
  (fitL setting half 18 33).cut tri_2_357 <|
  (fitL setting half 18 33).cut tri_2_358 <|
  (fitL setting half 18 33).cut tri_2_359 <|
  (fitL setting half 18 33).cut tri_2_360 <|
  (fitL setting half 18 33).cut tri_2_361 <|
  (fitL setting half 18 33).cut tri_2_362 <|
  openL setting tri_2_at_51_second
theorem tri_2_at_52_second : SecondDead (triangleB 33 14 [52]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_380 <|
  (goodL setting half 18 14 _).cutZ tri_2_381 <|
  (goodL setting half 18 14 _).cutZ tri_2_382 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_383 <|
  ColdY.none
theorem tri_2_at_52_dead : TriangleDead 33 14 [52] 0 :=
  (fitL setting half 18 33).cut tri_2_367 <|
  (fitL setting half 18 33).cut tri_2_368 <|
  (fitL setting half 18 33).cut tri_2_369 <|
  (fitL setting half 18 33).cut tri_2_370 <|
  (fitL setting half 18 33).cut tri_2_371 <|
  (fitL setting half 18 33).cut tri_2_372 <|
  (fitL setting half 18 33).cut tri_2_373 <|
  (fitL setting half 18 33).cut tri_2_374 <|
  (fitL setting half 18 33).cut tri_2_375 <|
  (fitL setting half 18 33).cut tri_2_376 <|
  (fitL setting half 18 33).cut tri_2_377 <|
  (fitL setting half 18 33).cut tri_2_378 <|
  (fitL setting half 18 33).cut tri_2_379 <|
  openL setting tri_2_at_52_second
theorem tri_2_at_64_second : SecondDead (triangleB 33 14 [64]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_397 <|
  (goodL setting half 18 14 _).cutZ tri_2_398 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_399 <|
  ColdY.none
theorem tri_2_at_64_dead : TriangleDead 33 14 [64] 0 :=
  (fitL setting half 18 33).cut tri_2_385 <|
  (fitL setting half 18 33).cut tri_2_386 <|
  (fitL setting half 18 33).cut tri_2_387 <|
  (fitL setting half 18 33).cut tri_2_388 <|
  (fitL setting half 18 33).cut tri_2_389 <|
  (fitL setting half 18 33).cut tri_2_390 <|
  (fitL setting half 18 33).cut tri_2_391 <|
  (fitL setting half 18 33).cut tri_2_392 <|
  (fitL setting half 18 33).cut tri_2_393 <|
  (fitL setting half 18 33).cut tri_2_394 <|
  (fitL setting half 18 33).cut tri_2_395 <|
  (fitL setting half 18 33).cut tri_2_396 <|
  openL setting tri_2_at_64_second
theorem tri_2_at_68_second : SecondDead (triangleB 33 14 [68]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_412 <|
  (goodL setting half 18 14 _).cutZ tri_2_413 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_414 <|
  ColdY.none
theorem tri_2_at_68_dead : TriangleDead 33 14 [68] 0 :=
  (fitL setting half 18 33).cut tri_2_401 <|
  (fitL setting half 18 33).cut tri_2_402 <|
  (fitL setting half 18 33).cut tri_2_403 <|
  (fitL setting half 18 33).cut tri_2_404 <|
  (fitL setting half 18 33).cut tri_2_405 <|
  (fitL setting half 18 33).cut tri_2_406 <|
  (fitL setting half 18 33).cut tri_2_407 <|
  (fitL setting half 18 33).cut tri_2_408 <|
  (fitL setting half 18 33).cut tri_2_409 <|
  (fitL setting half 18 33).cut tri_2_410 <|
  (fitL setting half 18 33).cut tri_2_411 <|
  openL setting tri_2_at_68_second
theorem tri_2_at_71_second : SecondDead (triangleB 33 14 [71]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_427 <|
  (goodL setting half 18 14 _).cutZ tri_2_428 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_429 <|
  ColdY.none
theorem tri_2_at_71_dead : TriangleDead 33 14 [71] 0 :=
  (fitL setting half 18 33).cut tri_2_416 <|
  (fitL setting half 18 33).cut tri_2_417 <|
  (fitL setting half 18 33).cut tri_2_418 <|
  (fitL setting half 18 33).cut tri_2_419 <|
  (fitL setting half 18 33).cut tri_2_420 <|
  (fitL setting half 18 33).cut tri_2_421 <|
  (fitL setting half 18 33).cut tri_2_422 <|
  (fitL setting half 18 33).cut tri_2_423 <|
  (fitL setting half 18 33).cut tri_2_424 <|
  (fitL setting half 18 33).cut tri_2_425 <|
  (fitL setting half 18 33).cut tri_2_426 <|
  openL setting tri_2_at_71_second
theorem tri_2_at_73_second : SecondDead (triangleB 33 14 [73]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_445 <|
  (goodL setting half 18 14 _).cutZ tri_2_446 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_447 <|
  ColdY.none
theorem tri_2_at_73_dead : TriangleDead 33 14 [73] 0 :=
  (fitL setting half 18 33).cut tri_2_431 <|
  (fitL setting half 18 33).cut tri_2_432 <|
  (fitL setting half 18 33).cut tri_2_433 <|
  (fitL setting half 18 33).cut tri_2_434 <|
  (fitL setting half 18 33).cut tri_2_435 <|
  (fitL setting half 18 33).cut tri_2_436 <|
  (fitL setting half 18 33).cut tri_2_437 <|
  (fitL setting half 18 33).cut tri_2_438 <|
  (fitL setting half 18 33).cut tri_2_439 <|
  (fitL setting half 18 33).cut tri_2_440 <|
  (fitL setting half 18 33).cut tri_2_441 <|
  (fitL setting half 18 33).cut tri_2_442 <|
  (fitL setting half 18 33).cut tri_2_443 <|
  (fitL setting half 18 33).cut tri_2_444 <|
  openL setting tri_2_at_73_second
theorem tri_2_at_83_second : SecondDead (triangleB 33 14 [83]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_463 <|
  (goodL setting half 18 14 _).cutZ tri_2_464 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_465 <|
  ColdY.none
theorem tri_2_at_83_dead : TriangleDead 33 14 [83] 0 :=
  (fitL setting half 18 33).cut tri_2_449 <|
  (fitL setting half 18 33).cut tri_2_450 <|
  (fitL setting half 18 33).cut tri_2_451 <|
  (fitL setting half 18 33).cut tri_2_452 <|
  (fitL setting half 18 33).cut tri_2_453 <|
  (fitL setting half 18 33).cut tri_2_454 <|
  (fitL setting half 18 33).cut tri_2_455 <|
  (fitL setting half 18 33).cut tri_2_456 <|
  (fitL setting half 18 33).cut tri_2_457 <|
  (fitL setting half 18 33).cut tri_2_458 <|
  (fitL setting half 18 33).cut tri_2_459 <|
  (fitL setting half 18 33).cut tri_2_460 <|
  (fitL setting half 18 33).cut tri_2_461 <|
  (fitL setting half 18 33).cut tri_2_462 <|
  openL setting tri_2_at_83_second
theorem tri_2_at_84_second : SecondDead (triangleB 33 14 [84]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_479 <|
  (goodL setting half 18 14 _).cutZ tri_2_480 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_481 <|
  ColdY.none
theorem tri_2_at_84_dead : TriangleDead 33 14 [84] 0 :=
  (fitL setting half 18 33).cut tri_2_466 <|
  (fitL setting half 18 33).cut tri_2_467 <|
  (fitL setting half 18 33).cut tri_2_468 <|
  (fitL setting half 18 33).cut tri_2_469 <|
  (fitL setting half 18 33).cut tri_2_470 <|
  (fitL setting half 18 33).cut tri_2_471 <|
  (fitL setting half 18 33).cut tri_2_472 <|
  (fitL setting half 18 33).cut tri_2_473 <|
  (fitL setting half 18 33).cut tri_2_474 <|
  (fitL setting half 18 33).cut tri_2_475 <|
  (fitL setting half 18 33).cut tri_2_476 <|
  (fitL setting half 18 33).cut tri_2_477 <|
  (fitL setting half 18 33).cut tri_2_478 <|
  openL setting tri_2_at_84_second
theorem tri_2_at_86_second : SecondDead (triangleB 33 14 [86]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_492 <|
  (goodL setting half 18 14 _).cutZ tri_2_493 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_494 <|
  ColdY.none
theorem tri_2_at_86_dead : TriangleDead 33 14 [86] 0 :=
  (fitL setting half 18 33).cut tri_2_483 <|
  (fitL setting half 18 33).cut tri_2_484 <|
  (fitL setting half 18 33).cut tri_2_485 <|
  (fitL setting half 18 33).cut tri_2_486 <|
  (fitL setting half 18 33).cut tri_2_487 <|
  (fitL setting half 18 33).cut tri_2_488 <|
  (fitL setting half 18 33).cut tri_2_489 <|
  (fitL setting half 18 33).cut tri_2_490 <|
  (fitL setting half 18 33).cut tri_2_491 <|
  openL setting tri_2_at_86_second
theorem tri_2_at_96_second : SecondDead (triangleB 33 14 [96]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_513 <|
  (goodL setting half 18 14 _).cutZ tri_2_514 <|
  (goodL setting half 18 14 _).cutZ tri_2_515 <|
  (goodL setting half 18 14 _).cutZ tri_2_516 <|
  (goodL setting half 18 14 _).cutZ tri_2_517 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_518 <|
  (goodL setting half 18 14 _).cutY tri_2_519 <|
  ColdY.none
theorem tri_2_at_96_dead : TriangleDead 33 14 [96] 0 :=
  (fitL setting half 18 33).cut tri_2_496 <|
  (fitL setting half 18 33).cut tri_2_497 <|
  (fitL setting half 18 33).cut tri_2_498 <|
  (fitL setting half 18 33).cut tri_2_499 <|
  (fitL setting half 18 33).cut tri_2_500 <|
  (fitL setting half 18 33).cut tri_2_501 <|
  (fitL setting half 18 33).cut tri_2_502 <|
  (fitL setting half 18 33).cut tri_2_503 <|
  (fitL setting half 18 33).cut tri_2_504 <|
  (fitL setting half 18 33).cut tri_2_505 <|
  (fitL setting half 18 33).cut tri_2_506 <|
  (fitL setting half 18 33).cut tri_2_507 <|
  (fitL setting half 18 33).cut tri_2_508 <|
  (fitL setting half 18 33).cut tri_2_509 <|
  (fitL setting half 18 33).cut tri_2_510 <|
  (fitL setting half 18 33).cut tri_2_511 <|
  (fitL setting half 18 33).cut tri_2_512 <|
  openL setting tri_2_at_96_second
theorem tri_2_at_101_second : SecondDead (triangleB 33 14 [101]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_538 <|
  (goodL setting half 18 14 _).cutZ tri_2_539 <|
  (goodL setting half 18 14 _).cutZ tri_2_540 <|
  (goodL setting half 18 14 _).cutZ tri_2_541 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_542 <|
  (goodL setting half 18 14 _).cutY tri_2_543 <|
  ColdY.none
theorem tri_2_at_101_dead : TriangleDead 33 14 [101] 0 :=
  (fitL setting half 18 33).cut tri_2_521 <|
  (fitL setting half 18 33).cut tri_2_522 <|
  (fitL setting half 18 33).cut tri_2_523 <|
  (fitL setting half 18 33).cut tri_2_524 <|
  (fitL setting half 18 33).cut tri_2_525 <|
  (fitL setting half 18 33).cut tri_2_526 <|
  (fitL setting half 18 33).cut tri_2_527 <|
  (fitL setting half 18 33).cut tri_2_528 <|
  (fitL setting half 18 33).cut tri_2_529 <|
  (fitL setting half 18 33).cut tri_2_530 <|
  (fitL setting half 18 33).cut tri_2_531 <|
  (fitL setting half 18 33).cut tri_2_532 <|
  (fitL setting half 18 33).cut tri_2_533 <|
  (fitL setting half 18 33).cut tri_2_534 <|
  (fitL setting half 18 33).cut tri_2_535 <|
  (fitL setting half 18 33).cut tri_2_536 <|
  (fitL setting half 18 33).cut tri_2_537 <|
  openL setting tri_2_at_101_second
theorem tri_2_at_104_second : SecondDead (triangleB 33 14 [104]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_560 <|
  (goodL setting half 18 14 _).cutZ tri_2_561 <|
  (goodL setting half 18 14 _).cutZ tri_2_562 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_563 <|
  ColdY.none
theorem tri_2_at_104_dead : TriangleDead 33 14 [104] 0 :=
  (fitL setting half 18 33).cut tri_2_545 <|
  (fitL setting half 18 33).cut tri_2_546 <|
  (fitL setting half 18 33).cut tri_2_547 <|
  (fitL setting half 18 33).cut tri_2_548 <|
  (fitL setting half 18 33).cut tri_2_549 <|
  (fitL setting half 18 33).cut tri_2_550 <|
  (fitL setting half 18 33).cut tri_2_551 <|
  (fitL setting half 18 33).cut tri_2_552 <|
  (fitL setting half 18 33).cut tri_2_553 <|
  (fitL setting half 18 33).cut tri_2_554 <|
  (fitL setting half 18 33).cut tri_2_555 <|
  (fitL setting half 18 33).cut tri_2_556 <|
  (fitL setting half 18 33).cut tri_2_557 <|
  (fitL setting half 18 33).cut tri_2_558 <|
  (fitL setting half 18 33).cut tri_2_559 <|
  openL setting tri_2_at_104_second
theorem tri_2_at_106_second : SecondDead (triangleB 33 14 [106]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_580 <|
  (goodL setting half 18 14 _).cutZ tri_2_581 <|
  (goodL setting half 18 14 _).cutZ tri_2_582 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_583 <|
  ColdY.none
theorem tri_2_at_106_dead : TriangleDead 33 14 [106] 0 :=
  (fitL setting half 18 33).cut tri_2_565 <|
  (fitL setting half 18 33).cut tri_2_566 <|
  (fitL setting half 18 33).cut tri_2_567 <|
  (fitL setting half 18 33).cut tri_2_568 <|
  (fitL setting half 18 33).cut tri_2_569 <|
  (fitL setting half 18 33).cut tri_2_570 <|
  (fitL setting half 18 33).cut tri_2_571 <|
  (fitL setting half 18 33).cut tri_2_572 <|
  (fitL setting half 18 33).cut tri_2_573 <|
  (fitL setting half 18 33).cut tri_2_574 <|
  (fitL setting half 18 33).cut tri_2_575 <|
  (fitL setting half 18 33).cut tri_2_576 <|
  (fitL setting half 18 33).cut tri_2_577 <|
  (fitL setting half 18 33).cut tri_2_578 <|
  (fitL setting half 18 33).cut tri_2_579 <|
  openL setting tri_2_at_106_second
theorem tri_2_at_107_second : SecondDead (triangleB 33 14 [107]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_598 <|
  (goodL setting half 18 14 _).cutZ tri_2_599 <|
  (goodL setting half 18 14 _).cutZ tri_2_600 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_601 <|
  ColdY.none
theorem tri_2_at_107_dead : TriangleDead 33 14 [107] 0 :=
  (fitL setting half 18 33).cut tri_2_584 <|
  (fitL setting half 18 33).cut tri_2_585 <|
  (fitL setting half 18 33).cut tri_2_586 <|
  (fitL setting half 18 33).cut tri_2_587 <|
  (fitL setting half 18 33).cut tri_2_588 <|
  (fitL setting half 18 33).cut tri_2_589 <|
  (fitL setting half 18 33).cut tri_2_590 <|
  (fitL setting half 18 33).cut tri_2_591 <|
  (fitL setting half 18 33).cut tri_2_592 <|
  (fitL setting half 18 33).cut tri_2_593 <|
  (fitL setting half 18 33).cut tri_2_594 <|
  (fitL setting half 18 33).cut tri_2_595 <|
  (fitL setting half 18 33).cut tri_2_596 <|
  (fitL setting half 18 33).cut tri_2_597 <|
  openL setting tri_2_at_107_second
theorem tri_2_at_111_second : SecondDead (triangleB 33 14 [111]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_612 <|
  (goodL setting half 18 14 _).cutZ tri_2_613 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_614 <|
  ColdY.none
theorem tri_2_at_111_dead : TriangleDead 33 14 [111] 0 :=
  (fitL setting half 18 33).cut tri_2_603 <|
  (fitL setting half 18 33).cut tri_2_604 <|
  (fitL setting half 18 33).cut tri_2_605 <|
  (fitL setting half 18 33).cut tri_2_606 <|
  (fitL setting half 18 33).cut tri_2_607 <|
  (fitL setting half 18 33).cut tri_2_608 <|
  (fitL setting half 18 33).cut tri_2_609 <|
  (fitL setting half 18 33).cut tri_2_610 <|
  (fitL setting half 18 33).cut tri_2_611 <|
  openL setting tri_2_at_111_second
theorem tri_2_at_114_second : SecondDead (triangleB 33 14 [114]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_628 <|
  (goodL setting half 18 14 _).cutZ tri_2_629 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_630 <|
  ColdY.none
theorem tri_2_at_114_dead : TriangleDead 33 14 [114] 0 :=
  (fitL setting half 18 33).cut tri_2_616 <|
  (fitL setting half 18 33).cut tri_2_617 <|
  (fitL setting half 18 33).cut tri_2_618 <|
  (fitL setting half 18 33).cut tri_2_619 <|
  (fitL setting half 18 33).cut tri_2_620 <|
  (fitL setting half 18 33).cut tri_2_621 <|
  (fitL setting half 18 33).cut tri_2_622 <|
  (fitL setting half 18 33).cut tri_2_623 <|
  (fitL setting half 18 33).cut tri_2_624 <|
  (fitL setting half 18 33).cut tri_2_625 <|
  (fitL setting half 18 33).cut tri_2_626 <|
  (fitL setting half 18 33).cut tri_2_627 <|
  openL setting tri_2_at_114_second
theorem tri_2_at_122_second : SecondDead (triangleB 33 14 [122]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_640 <|
  (goodL setting half 18 14 _).cutZ tri_2_641 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_642 <|
  ColdY.none
theorem tri_2_at_122_dead : TriangleDead 33 14 [122] 0 :=
  (fitL setting half 18 33).cut tri_2_632 <|
  (fitL setting half 18 33).cut tri_2_633 <|
  (fitL setting half 18 33).cut tri_2_634 <|
  (fitL setting half 18 33).cut tri_2_635 <|
  (fitL setting half 18 33).cut tri_2_636 <|
  (fitL setting half 18 33).cut tri_2_637 <|
  (fitL setting half 18 33).cut tri_2_638 <|
  (fitL setting half 18 33).cut tri_2_639 <|
  openL setting tri_2_at_122_second
theorem tri_2_at_124_second : SecondDead (triangleB 33 14 [124]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_657 <|
  (goodL setting half 18 14 _).cutZ tri_2_658 <|
  (goodL setting half 18 14 _).cutZ tri_2_659 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_660 <|
  ColdY.none
theorem tri_2_at_124_dead : TriangleDead 33 14 [124] 0 :=
  (fitL setting half 18 33).cut tri_2_644 <|
  (fitL setting half 18 33).cut tri_2_645 <|
  (fitL setting half 18 33).cut tri_2_646 <|
  (fitL setting half 18 33).cut tri_2_647 <|
  (fitL setting half 18 33).cut tri_2_648 <|
  (fitL setting half 18 33).cut tri_2_649 <|
  (fitL setting half 18 33).cut tri_2_650 <|
  (fitL setting half 18 33).cut tri_2_651 <|
  (fitL setting half 18 33).cut tri_2_652 <|
  (fitL setting half 18 33).cut tri_2_653 <|
  (fitL setting half 18 33).cut tri_2_654 <|
  (fitL setting half 18 33).cut tri_2_655 <|
  (fitL setting half 18 33).cut tri_2_656 <|
  openL setting tri_2_at_124_second
theorem tri_2_at_125_dead : TriangleDead 33 14 [125] 0 :=
  (fitL setting half 18 33).cut tri_2_661 <|
  (fitL setting half 18 33).cut tri_2_662 <|
  (fitL setting half 18 33).cut tri_2_663 <|
  (fitL setting half 18 33).cut tri_2_664 <|
  (fitL setting half 18 33).cut tri_2_665 <|
  (fitL setting half 18 33).cut tri_2_666 <|
  (fitL setting half 18 33).cut tri_2_667 <|
  (fitL setting half 18 33).cut tri_2_668 <|
  (fitL setting half 18 33).stop tri_2_669
theorem tri_2_at_133_second : SecondDead (triangleB 33 14 [133]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_682 <|
  (goodL setting half 18 14 _).cutZ tri_2_683 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_684 <|
  ColdY.none
theorem tri_2_at_133_dead : TriangleDead 33 14 [133] 0 :=
  (fitL setting half 18 33).cut tri_2_671 <|
  (fitL setting half 18 33).cut tri_2_672 <|
  (fitL setting half 18 33).cut tri_2_673 <|
  (fitL setting half 18 33).cut tri_2_674 <|
  (fitL setting half 18 33).cut tri_2_675 <|
  (fitL setting half 18 33).cut tri_2_676 <|
  (fitL setting half 18 33).cut tri_2_677 <|
  (fitL setting half 18 33).cut tri_2_678 <|
  (fitL setting half 18 33).cut tri_2_679 <|
  (fitL setting half 18 33).cut tri_2_680 <|
  (fitL setting half 18 33).cut tri_2_681 <|
  openL setting tri_2_at_133_second
theorem tri_2_at_134_dead : TriangleDead 33 14 [134] 0 :=
  (fitL setting half 18 33).cut tri_2_685 <|
  (fitL setting half 18 33).cut tri_2_686 <|
  (fitL setting half 18 33).cut tri_2_687 <|
  (fitL setting half 18 33).cut tri_2_688 <|
  (fitL setting half 18 33).cut tri_2_689 <|
  (fitL setting half 18 33).cut tri_2_690 <|
  (fitL setting half 18 33).cut tri_2_691 <|
  (fitL setting half 18 33).stop tri_2_692
theorem tri_2_at_138_second : SecondDead (triangleB 33 14 [138]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_710 <|
  (goodL setting half 18 14 _).cutZ tri_2_711 <|
  (goodL setting half 18 14 _).cutZ tri_2_712 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_713 <|
  ColdY.none
theorem tri_2_at_138_dead : TriangleDead 33 14 [138] 0 :=
  (fitL setting half 18 33).cut tri_2_694 <|
  (fitL setting half 18 33).cut tri_2_695 <|
  (fitL setting half 18 33).cut tri_2_696 <|
  (fitL setting half 18 33).cut tri_2_697 <|
  (fitL setting half 18 33).cut tri_2_698 <|
  (fitL setting half 18 33).cut tri_2_699 <|
  (fitL setting half 18 33).cut tri_2_700 <|
  (fitL setting half 18 33).cut tri_2_701 <|
  (fitL setting half 18 33).cut tri_2_702 <|
  (fitL setting half 18 33).cut tri_2_703 <|
  (fitL setting half 18 33).cut tri_2_704 <|
  (fitL setting half 18 33).cut tri_2_705 <|
  (fitL setting half 18 33).cut tri_2_706 <|
  (fitL setting half 18 33).cut tri_2_707 <|
  (fitL setting half 18 33).cut tri_2_708 <|
  (fitL setting half 18 33).cut tri_2_709 <|
  openL setting tri_2_at_138_second
theorem tri_2_at_139_second : SecondDead (triangleB 33 14 [139]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_721 <|
  (goodL setting half 18 14 _).cutZ tri_2_722 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_723 <|
  ColdY.none
theorem tri_2_at_139_dead : TriangleDead 33 14 [139] 0 :=
  (fitL setting half 18 33).cut tri_2_714 <|
  (fitL setting half 18 33).cut tri_2_715 <|
  (fitL setting half 18 33).cut tri_2_716 <|
  (fitL setting half 18 33).cut tri_2_717 <|
  (fitL setting half 18 33).cut tri_2_718 <|
  (fitL setting half 18 33).cut tri_2_719 <|
  (fitL setting half 18 33).cut tri_2_720 <|
  openL setting tri_2_at_139_second
theorem tri_2_at_140_second : SecondDead (triangleB 33 14 [140]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_734 <|
  (goodL setting half 18 14 _).cutZ tri_2_735 <|
  (goodL setting half 18 14 _).cutZ tri_2_736 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_737 <|
  ColdY.none
theorem tri_2_at_140_dead : TriangleDead 33 14 [140] 0 :=
  (fitL setting half 18 33).cut tri_2_724 <|
  (fitL setting half 18 33).cut tri_2_725 <|
  (fitL setting half 18 33).cut tri_2_726 <|
  (fitL setting half 18 33).cut tri_2_727 <|
  (fitL setting half 18 33).cut tri_2_728 <|
  (fitL setting half 18 33).cut tri_2_729 <|
  (fitL setting half 18 33).cut tri_2_730 <|
  (fitL setting half 18 33).cut tri_2_731 <|
  (fitL setting half 18 33).cut tri_2_732 <|
  (fitL setting half 18 33).cut tri_2_733 <|
  openL setting tri_2_at_140_second
theorem tri_2_at_144_second : SecondDead (triangleB 33 14 [144]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_752 <|
  (goodL setting half 18 14 _).cutZ tri_2_753 <|
  (goodL setting half 18 14 _).cutZ tri_2_754 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_755 <|
  ColdY.none
theorem tri_2_at_144_dead : TriangleDead 33 14 [144] 0 :=
  (fitL setting half 18 33).cut tri_2_739 <|
  (fitL setting half 18 33).cut tri_2_740 <|
  (fitL setting half 18 33).cut tri_2_741 <|
  (fitL setting half 18 33).cut tri_2_742 <|
  (fitL setting half 18 33).cut tri_2_743 <|
  (fitL setting half 18 33).cut tri_2_744 <|
  (fitL setting half 18 33).cut tri_2_745 <|
  (fitL setting half 18 33).cut tri_2_746 <|
  (fitL setting half 18 33).cut tri_2_747 <|
  (fitL setting half 18 33).cut tri_2_748 <|
  (fitL setting half 18 33).cut tri_2_749 <|
  (fitL setting half 18 33).cut tri_2_750 <|
  (fitL setting half 18 33).cut tri_2_751 <|
  openL setting tri_2_at_144_second
theorem tri_2_at_147_second : SecondDead (triangleB 33 14 [147]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_765 <|
  (goodL setting half 18 14 _).cutZ tri_2_766 <|
  (goodL setting half 18 14 _).cutZ tri_2_767 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_768 <|
  ColdY.none
theorem tri_2_at_147_dead : TriangleDead 33 14 [147] 0 :=
  (fitL setting half 18 33).cut tri_2_757 <|
  (fitL setting half 18 33).cut tri_2_758 <|
  (fitL setting half 18 33).cut tri_2_759 <|
  (fitL setting half 18 33).cut tri_2_760 <|
  (fitL setting half 18 33).cut tri_2_761 <|
  (fitL setting half 18 33).cut tri_2_762 <|
  (fitL setting half 18 33).cut tri_2_763 <|
  (fitL setting half 18 33).cut tri_2_764 <|
  openL setting tri_2_at_147_second
theorem tri_2_at_155_second : SecondDead (triangleB 33 14 [155]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_780 <|
  (goodL setting half 18 14 _).cutZ tri_2_781 <|
  (goodL setting half 18 14 _).cutZ tri_2_782 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_783 <|
  ColdY.none
theorem tri_2_at_155_dead : TriangleDead 33 14 [155] 0 :=
  (fitL setting half 18 33).cut tri_2_770 <|
  (fitL setting half 18 33).cut tri_2_771 <|
  (fitL setting half 18 33).cut tri_2_772 <|
  (fitL setting half 18 33).cut tri_2_773 <|
  (fitL setting half 18 33).cut tri_2_774 <|
  (fitL setting half 18 33).cut tri_2_775 <|
  (fitL setting half 18 33).cut tri_2_776 <|
  (fitL setting half 18 33).cut tri_2_777 <|
  (fitL setting half 18 33).cut tri_2_778 <|
  (fitL setting half 18 33).cut tri_2_779 <|
  openL setting tri_2_at_155_second
theorem tri_2_at_167_second : SecondDead (triangleB 33 14 [167]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_798 <|
  (goodL setting half 18 14 _).cutZ tri_2_799 <|
  (goodL setting half 18 14 _).cutZ tri_2_800 <|
  (goodL setting half 18 14 _).cutZ tri_2_801 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_802 <|
  ColdY.none
theorem tri_2_at_167_dead : TriangleDead 33 14 [167] 0 :=
  (fitL setting half 18 33).cut tri_2_785 <|
  (fitL setting half 18 33).cut tri_2_786 <|
  (fitL setting half 18 33).cut tri_2_787 <|
  (fitL setting half 18 33).cut tri_2_788 <|
  (fitL setting half 18 33).cut tri_2_789 <|
  (fitL setting half 18 33).cut tri_2_790 <|
  (fitL setting half 18 33).cut tri_2_791 <|
  (fitL setting half 18 33).cut tri_2_792 <|
  (fitL setting half 18 33).cut tri_2_793 <|
  (fitL setting half 18 33).cut tri_2_794 <|
  (fitL setting half 18 33).cut tri_2_795 <|
  (fitL setting half 18 33).cut tri_2_796 <|
  (fitL setting half 18 33).cut tri_2_797 <|
  openL setting tri_2_at_167_second
theorem tri_2_at_169_second : SecondDead (triangleB 33 14 [169]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_811 <|
  (goodL setting half 18 14 _).cutZ tri_2_812 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_813 <|
  ColdY.none
theorem tri_2_at_169_dead : TriangleDead 33 14 [169] 0 :=
  (fitL setting half 18 33).cut tri_2_804 <|
  (fitL setting half 18 33).cut tri_2_805 <|
  (fitL setting half 18 33).cut tri_2_806 <|
  (fitL setting half 18 33).cut tri_2_807 <|
  (fitL setting half 18 33).cut tri_2_808 <|
  (fitL setting half 18 33).cut tri_2_809 <|
  (fitL setting half 18 33).cut tri_2_810 <|
  openL setting tri_2_at_169_second
theorem tri_2_at_171_second : SecondDead (triangleB 33 14 [171]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_829 <|
  (goodL setting half 18 14 _).cutZ tri_2_830 <|
  (goodL setting half 18 14 _).cutZ tri_2_831 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_832 <|
  ColdY.none
theorem tri_2_at_171_dead : TriangleDead 33 14 [171] 0 :=
  (fitL setting half 18 33).cut tri_2_815 <|
  (fitL setting half 18 33).cut tri_2_816 <|
  (fitL setting half 18 33).cut tri_2_817 <|
  (fitL setting half 18 33).cut tri_2_818 <|
  (fitL setting half 18 33).cut tri_2_819 <|
  (fitL setting half 18 33).cut tri_2_820 <|
  (fitL setting half 18 33).cut tri_2_821 <|
  (fitL setting half 18 33).cut tri_2_822 <|
  (fitL setting half 18 33).cut tri_2_823 <|
  (fitL setting half 18 33).cut tri_2_824 <|
  (fitL setting half 18 33).cut tri_2_825 <|
  (fitL setting half 18 33).cut tri_2_826 <|
  (fitL setting half 18 33).cut tri_2_827 <|
  (fitL setting half 18 33).cut tri_2_828 <|
  openL setting tri_2_at_171_second
theorem tri_2_at_172_second : SecondDead (triangleB 33 14 [172]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_839 <|
  (goodL setting half 18 14 _).cutZ tri_2_840 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_841 <|
  ColdY.none
theorem tri_2_at_172_dead : TriangleDead 33 14 [172] 0 :=
  (fitL setting half 18 33).cut tri_2_833 <|
  (fitL setting half 18 33).cut tri_2_834 <|
  (fitL setting half 18 33).cut tri_2_835 <|
  (fitL setting half 18 33).cut tri_2_836 <|
  (fitL setting half 18 33).cut tri_2_837 <|
  (fitL setting half 18 33).cut tri_2_838 <|
  openL setting tri_2_at_172_second
theorem tri_2_at_180_second : SecondDead (triangleB 33 14 [180]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_853 <|
  (goodL setting half 18 14 _).cutZ tri_2_854 <|
  (goodL setting half 18 14 _).cutZ tri_2_855 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_856 <|
  ColdY.none
theorem tri_2_at_180_dead : TriangleDead 33 14 [180] 0 :=
  (fitL setting half 18 33).cut tri_2_843 <|
  (fitL setting half 18 33).cut tri_2_844 <|
  (fitL setting half 18 33).cut tri_2_845 <|
  (fitL setting half 18 33).cut tri_2_846 <|
  (fitL setting half 18 33).cut tri_2_847 <|
  (fitL setting half 18 33).cut tri_2_848 <|
  (fitL setting half 18 33).cut tri_2_849 <|
  (fitL setting half 18 33).cut tri_2_850 <|
  (fitL setting half 18 33).cut tri_2_851 <|
  (fitL setting half 18 33).cut tri_2_852 <|
  openL setting tri_2_at_180_second
theorem tri_2_at_184_second : SecondDead (triangleB 33 14 [184]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_868 <|
  (goodL setting half 18 14 _).cutZ tri_2_869 <|
  (goodL setting half 18 14 _).cutZ tri_2_870 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_871 <|
  ColdY.none
theorem tri_2_at_184_dead : TriangleDead 33 14 [184] 0 :=
  (fitL setting half 18 33).cut tri_2_858 <|
  (fitL setting half 18 33).cut tri_2_859 <|
  (fitL setting half 18 33).cut tri_2_860 <|
  (fitL setting half 18 33).cut tri_2_861 <|
  (fitL setting half 18 33).cut tri_2_862 <|
  (fitL setting half 18 33).cut tri_2_863 <|
  (fitL setting half 18 33).cut tri_2_864 <|
  (fitL setting half 18 33).cut tri_2_865 <|
  (fitL setting half 18 33).cut tri_2_866 <|
  (fitL setting half 18 33).cut tri_2_867 <|
  openL setting tri_2_at_184_second
theorem tri_2_at_188_second : SecondDead (triangleB 33 14 [188]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_880 <|
  (goodL setting half 18 14 _).cutZ tri_2_881 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_882 <|
  ColdY.none
theorem tri_2_at_188_dead : TriangleDead 33 14 [188] 0 :=
  (fitL setting half 18 33).cut tri_2_873 <|
  (fitL setting half 18 33).cut tri_2_874 <|
  (fitL setting half 18 33).cut tri_2_875 <|
  (fitL setting half 18 33).cut tri_2_876 <|
  (fitL setting half 18 33).cut tri_2_877 <|
  (fitL setting half 18 33).cut tri_2_878 <|
  (fitL setting half 18 33).cut tri_2_879 <|
  openL setting tri_2_at_188_second
theorem tri_2_at_196_second : SecondDead (triangleB 33 14 [196]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_900 <|
  (goodL setting half 18 14 _).cutZ tri_2_901 <|
  (goodL setting half 18 14 _).cutZ tri_2_902 <|
  (goodL setting half 18 14 _).cutZ tri_2_903 <|
  (goodL setting half 18 14 _).cutZ tri_2_904 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_905 <|
  (goodL setting half 18 14 _).cutY tri_2_906 <|
  ColdY.none
theorem tri_2_at_196_dead : TriangleDead 33 14 [196] 0 :=
  (fitL setting half 18 33).cut tri_2_884 <|
  (fitL setting half 18 33).cut tri_2_885 <|
  (fitL setting half 18 33).cut tri_2_886 <|
  (fitL setting half 18 33).cut tri_2_887 <|
  (fitL setting half 18 33).cut tri_2_888 <|
  (fitL setting half 18 33).cut tri_2_889 <|
  (fitL setting half 18 33).cut tri_2_890 <|
  (fitL setting half 18 33).cut tri_2_891 <|
  (fitL setting half 18 33).cut tri_2_892 <|
  (fitL setting half 18 33).cut tri_2_893 <|
  (fitL setting half 18 33).cut tri_2_894 <|
  (fitL setting half 18 33).cut tri_2_895 <|
  (fitL setting half 18 33).cut tri_2_896 <|
  (fitL setting half 18 33).cut tri_2_897 <|
  (fitL setting half 18 33).cut tri_2_898 <|
  (fitL setting half 18 33).cut tri_2_899 <|
  openL setting tri_2_at_196_second
theorem tri_2_at_204_dead : TriangleDead 33 14 [204] 0 :=
  (fitL setting half 18 33).cut tri_2_908 <|
  (fitL setting half 18 33).cut tri_2_909 <|
  (fitL setting half 18 33).cut tri_2_910 <|
  (fitL setting half 18 33).cut tri_2_911 <|
  (fitL setting half 18 33).cut tri_2_912 <|
  (fitL setting half 18 33).cut tri_2_913 <|
  (fitL setting half 18 33).stop tri_2_914
theorem tri_2_at_212_second : SecondDead (triangleB 33 14 [212]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_924 <|
  (goodL setting half 18 14 _).cutZ tri_2_925 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_926 <|
  ColdY.none
theorem tri_2_at_212_dead : TriangleDead 33 14 [212] 0 :=
  (fitL setting half 18 33).cut tri_2_916 <|
  (fitL setting half 18 33).cut tri_2_917 <|
  (fitL setting half 18 33).cut tri_2_918 <|
  (fitL setting half 18 33).cut tri_2_919 <|
  (fitL setting half 18 33).cut tri_2_920 <|
  (fitL setting half 18 33).cut tri_2_921 <|
  (fitL setting half 18 33).cut tri_2_922 <|
  (fitL setting half 18 33).cut tri_2_923 <|
  openL setting tri_2_at_212_second
theorem tri_2_at_215_second : SecondDead (triangleB 33 14 [215]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_936 <|
  (goodL setting half 18 14 _).cutZ tri_2_937 <|
  (goodL setting half 18 14 _).cutZ tri_2_938 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_939 <|
  ColdY.none
theorem tri_2_at_215_dead : TriangleDead 33 14 [215] 0 :=
  (fitL setting half 18 33).cut tri_2_928 <|
  (fitL setting half 18 33).cut tri_2_929 <|
  (fitL setting half 18 33).cut tri_2_930 <|
  (fitL setting half 18 33).cut tri_2_931 <|
  (fitL setting half 18 33).cut tri_2_932 <|
  (fitL setting half 18 33).cut tri_2_933 <|
  (fitL setting half 18 33).cut tri_2_934 <|
  (fitL setting half 18 33).cut tri_2_935 <|
  openL setting tri_2_at_215_second
theorem tri_2_at_217_second : SecondDead (triangleB 33 14 [217]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_948 <|
  (goodL setting half 18 14 _).cutZ tri_2_949 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_950 <|
  ColdY.none
theorem tri_2_at_217_dead : TriangleDead 33 14 [217] 0 :=
  (fitL setting half 18 33).cut tri_2_941 <|
  (fitL setting half 18 33).cut tri_2_942 <|
  (fitL setting half 18 33).cut tri_2_943 <|
  (fitL setting half 18 33).cut tri_2_944 <|
  (fitL setting half 18 33).cut tri_2_945 <|
  (fitL setting half 18 33).cut tri_2_946 <|
  (fitL setting half 18 33).cut tri_2_947 <|
  openL setting tri_2_at_217_second
theorem tri_2_at_219_second : SecondDead (triangleB 33 14 [219]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_959 <|
  (goodL setting half 18 14 _).cutZ tri_2_960 <|
  (goodL setting half 18 14 _).cutZ tri_2_961 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_962 <|
  ColdY.none
theorem tri_2_at_219_dead : TriangleDead 33 14 [219] 0 :=
  (fitL setting half 18 33).cut tri_2_952 <|
  (fitL setting half 18 33).cut tri_2_953 <|
  (fitL setting half 18 33).cut tri_2_954 <|
  (fitL setting half 18 33).cut tri_2_955 <|
  (fitL setting half 18 33).cut tri_2_956 <|
  (fitL setting half 18 33).cut tri_2_957 <|
  (fitL setting half 18 33).cut tri_2_958 <|
  openL setting tri_2_at_219_second
theorem tri_2_at_227_second : SecondDead (triangleB 33 14 [227]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_973 <|
  (goodL setting half 18 14 _).cutZ tri_2_974 <|
  (goodL setting half 18 14 _).cutZ tri_2_975 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_976 <|
  ColdY.none
theorem tri_2_at_227_dead : TriangleDead 33 14 [227] 0 :=
  (fitL setting half 18 33).cut tri_2_964 <|
  (fitL setting half 18 33).cut tri_2_965 <|
  (fitL setting half 18 33).cut tri_2_966 <|
  (fitL setting half 18 33).cut tri_2_967 <|
  (fitL setting half 18 33).cut tri_2_968 <|
  (fitL setting half 18 33).cut tri_2_969 <|
  (fitL setting half 18 33).cut tri_2_970 <|
  (fitL setting half 18 33).cut tri_2_971 <|
  (fitL setting half 18 33).cut tri_2_972 <|
  openL setting tri_2_at_227_second
theorem tri_2_at_237_second : SecondDead (triangleB 33 14 [237]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_985 <|
  (goodL setting half 18 14 _).cutZ tri_2_986 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_987 <|
  ColdY.none
theorem tri_2_at_237_dead : TriangleDead 33 14 [237] 0 :=
  (fitL setting half 18 33).cut tri_2_978 <|
  (fitL setting half 18 33).cut tri_2_979 <|
  (fitL setting half 18 33).cut tri_2_980 <|
  (fitL setting half 18 33).cut tri_2_981 <|
  (fitL setting half 18 33).cut tri_2_982 <|
  (fitL setting half 18 33).cut tri_2_983 <|
  (fitL setting half 18 33).cut tri_2_984 <|
  openL setting tri_2_at_237_second
theorem tri_2_at_248_second : SecondDead (triangleB 33 14 [248]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_996 <|
  (goodL setting half 18 14 _).cutZ tri_2_997 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_998 <|
  ColdY.none
theorem tri_2_at_248_dead : TriangleDead 33 14 [248] 0 :=
  (fitL setting half 18 33).cut tri_2_989 <|
  (fitL setting half 18 33).cut tri_2_990 <|
  (fitL setting half 18 33).cut tri_2_991 <|
  (fitL setting half 18 33).cut tri_2_992 <|
  (fitL setting half 18 33).cut tri_2_993 <|
  (fitL setting half 18 33).cut tri_2_994 <|
  (fitL setting half 18 33).cut tri_2_995 <|
  openL setting tri_2_at_248_second
theorem tri_2_at_249_second : SecondDead (triangleB 33 14 [249]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1007 <|
  (goodL setting half 18 14 _).cutZ tri_2_1008 <|
  (goodL setting half 18 14 _).cutZ tri_2_1009 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1010 <|
  ColdY.none
theorem tri_2_at_249_dead : TriangleDead 33 14 [249] 0 :=
  (fitL setting half 18 33).cut tri_2_999 <|
  (fitL setting half 18 33).cut tri_2_1000 <|
  (fitL setting half 18 33).cut tri_2_1001 <|
  (fitL setting half 18 33).cut tri_2_1002 <|
  (fitL setting half 18 33).cut tri_2_1003 <|
  (fitL setting half 18 33).cut tri_2_1004 <|
  (fitL setting half 18 33).cut tri_2_1005 <|
  (fitL setting half 18 33).cut tri_2_1006 <|
  openL setting tri_2_at_249_second
theorem tri_2_at_250_dead : TriangleDead 33 14 [250] 0 :=
  (fitL setting half 18 33).cut tri_2_1011 <|
  (fitL setting half 18 33).cut tri_2_1012 <|
  (fitL setting half 18 33).cut tri_2_1013 <|
  (fitL setting half 18 33).cut tri_2_1014 <|
  (fitL setting half 18 33).stop tri_2_1015
theorem tri_2_at_259_second : SecondDead (triangleB 33 14 [259]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1027 <|
  (goodL setting half 18 14 _).cutZ tri_2_1028 <|
  (goodL setting half 18 14 _).cutZ tri_2_1029 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1030 <|
  ColdY.none
theorem tri_2_at_259_dead : TriangleDead 33 14 [259] 0 :=
  (fitL setting half 18 33).cut tri_2_1017 <|
  (fitL setting half 18 33).cut tri_2_1018 <|
  (fitL setting half 18 33).cut tri_2_1019 <|
  (fitL setting half 18 33).cut tri_2_1020 <|
  (fitL setting half 18 33).cut tri_2_1021 <|
  (fitL setting half 18 33).cut tri_2_1022 <|
  (fitL setting half 18 33).cut tri_2_1023 <|
  (fitL setting half 18 33).cut tri_2_1024 <|
  (fitL setting half 18 33).cut tri_2_1025 <|
  (fitL setting half 18 33).cut tri_2_1026 <|
  openL setting tri_2_at_259_second
theorem tri_2_at_260_second : SecondDead (triangleB 33 14 [260]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1038 <|
  (goodL setting half 18 14 _).cutZ tri_2_1039 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1040 <|
  ColdY.none
theorem tri_2_at_260_dead : TriangleDead 33 14 [260] 0 :=
  (fitL setting half 18 33).cut tri_2_1031 <|
  (fitL setting half 18 33).cut tri_2_1032 <|
  (fitL setting half 18 33).cut tri_2_1033 <|
  (fitL setting half 18 33).cut tri_2_1034 <|
  (fitL setting half 18 33).cut tri_2_1035 <|
  (fitL setting half 18 33).cut tri_2_1036 <|
  (fitL setting half 18 33).cut tri_2_1037 <|
  openL setting tri_2_at_260_second
theorem tri_2_at_261_dead : TriangleDead 33 14 [261] 0 :=
  (fitL setting half 18 33).cut tri_2_1041 <|
  (fitL setting half 18 33).cut tri_2_1042 <|
  (fitL setting half 18 33).cut tri_2_1043 <|
  (fitL setting half 18 33).cut tri_2_1044 <|
  (fitL setting half 18 33).cut tri_2_1045 <|
  (fitL setting half 18 33).stop tri_2_1046
theorem tri_2_at_263_second : SecondDead (triangleB 33 14 [263]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1055 <|
  (goodL setting half 18 14 _).cutZ tri_2_1056 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1057 <|
  ColdY.none
theorem tri_2_at_263_dead : TriangleDead 33 14 [263] 0 :=
  (fitL setting half 18 33).cut tri_2_1048 <|
  (fitL setting half 18 33).cut tri_2_1049 <|
  (fitL setting half 18 33).cut tri_2_1050 <|
  (fitL setting half 18 33).cut tri_2_1051 <|
  (fitL setting half 18 33).cut tri_2_1052 <|
  (fitL setting half 18 33).cut tri_2_1053 <|
  (fitL setting half 18 33).cut tri_2_1054 <|
  openL setting tri_2_at_263_second
theorem tri_2_at_270_second : SecondDead (triangleB 33 14 [270]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1066 <|
  (goodL setting half 18 14 _).cutZ tri_2_1067 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1068 <|
  ColdY.none
theorem tri_2_at_270_dead : TriangleDead 33 14 [270] 0 :=
  (fitL setting half 18 33).cut tri_2_1059 <|
  (fitL setting half 18 33).cut tri_2_1060 <|
  (fitL setting half 18 33).cut tri_2_1061 <|
  (fitL setting half 18 33).cut tri_2_1062 <|
  (fitL setting half 18 33).cut tri_2_1063 <|
  (fitL setting half 18 33).cut tri_2_1064 <|
  (fitL setting half 18 33).cut tri_2_1065 <|
  openL setting tri_2_at_270_second
theorem tri_2_at_281_second : SecondDead (triangleB 33 14 [281]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1078 <|
  (goodL setting half 18 14 _).cutZ tri_2_1079 <|
  (goodL setting half 18 14 _).cutZ tri_2_1080 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1081 <|
  ColdY.none
theorem tri_2_at_281_dead : TriangleDead 33 14 [281] 0 :=
  (fitL setting half 18 33).cut tri_2_1070 <|
  (fitL setting half 18 33).cut tri_2_1071 <|
  (fitL setting half 18 33).cut tri_2_1072 <|
  (fitL setting half 18 33).cut tri_2_1073 <|
  (fitL setting half 18 33).cut tri_2_1074 <|
  (fitL setting half 18 33).cut tri_2_1075 <|
  (fitL setting half 18 33).cut tri_2_1076 <|
  (fitL setting half 18 33).cut tri_2_1077 <|
  openL setting tri_2_at_281_second
theorem tri_2_at_282_dead : TriangleDead 33 14 [282] 0 :=
  (fitL setting half 18 33).cut tri_2_1082 <|
  (fitL setting half 18 33).cut tri_2_1083 <|
  (fitL setting half 18 33).cut tri_2_1084 <|
  (fitL setting half 18 33).cut tri_2_1085 <|
  (fitL setting half 18 33).stop tri_2_1086
theorem tri_2_at_287_second : SecondDead (triangleB 33 14 [287]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1096 <|
  (goodL setting half 18 14 _).cutZ tri_2_1097 <|
  (goodL setting half 18 14 _).cutZ tri_2_1098 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1099 <|
  ColdY.none
theorem tri_2_at_287_dead : TriangleDead 33 14 [287] 0 :=
  (fitL setting half 18 33).cut tri_2_1088 <|
  (fitL setting half 18 33).cut tri_2_1089 <|
  (fitL setting half 18 33).cut tri_2_1090 <|
  (fitL setting half 18 33).cut tri_2_1091 <|
  (fitL setting half 18 33).cut tri_2_1092 <|
  (fitL setting half 18 33).cut tri_2_1093 <|
  (fitL setting half 18 33).cut tri_2_1094 <|
  (fitL setting half 18 33).cut tri_2_1095 <|
  openL setting tri_2_at_287_second
theorem tri_2_at_288_second : SecondDead (triangleB 33 14 [288]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1108 <|
  (goodL setting half 18 14 _).cutZ tri_2_1109 <|
  (goodL setting half 18 14 _).cutZ tri_2_1110 <|
  (goodL setting half 18 14 _).cutZ tri_2_1111 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1112 <|
  ColdY.none
theorem tri_2_at_288_dead : TriangleDead 33 14 [288] 0 :=
  (fitL setting half 18 33).cut tri_2_1100 <|
  (fitL setting half 18 33).cut tri_2_1101 <|
  (fitL setting half 18 33).cut tri_2_1102 <|
  (fitL setting half 18 33).cut tri_2_1103 <|
  (fitL setting half 18 33).cut tri_2_1104 <|
  (fitL setting half 18 33).cut tri_2_1105 <|
  (fitL setting half 18 33).cut tri_2_1106 <|
  (fitL setting half 18 33).cut tri_2_1107 <|
  openL setting tri_2_at_288_second
theorem tri_2_at_291_second : SecondDead (triangleB 33 14 [291]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1125 <|
  (goodL setting half 18 14 _).cutZ tri_2_1126 <|
  (goodL setting half 18 14 _).cutZ tri_2_1127 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1128 <|
  ColdY.none
theorem tri_2_at_291_dead : TriangleDead 33 14 [291] 0 :=
  (fitL setting half 18 33).cut tri_2_1114 <|
  (fitL setting half 18 33).cut tri_2_1115 <|
  (fitL setting half 18 33).cut tri_2_1116 <|
  (fitL setting half 18 33).cut tri_2_1117 <|
  (fitL setting half 18 33).cut tri_2_1118 <|
  (fitL setting half 18 33).cut tri_2_1119 <|
  (fitL setting half 18 33).cut tri_2_1120 <|
  (fitL setting half 18 33).cut tri_2_1121 <|
  (fitL setting half 18 33).cut tri_2_1122 <|
  (fitL setting half 18 33).cut tri_2_1123 <|
  (fitL setting half 18 33).cut tri_2_1124 <|
  openL setting tri_2_at_291_second
theorem tri_2_at_293_second : SecondDead (triangleB 33 14 [293]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1137 <|
  (goodL setting half 18 14 _).cutZ tri_2_1138 <|
  (goodL setting half 18 14 _).cutZ tri_2_1139 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1140 <|
  ColdY.none
theorem tri_2_at_293_dead : TriangleDead 33 14 [293] 0 :=
  (fitL setting half 18 33).cut tri_2_1130 <|
  (fitL setting half 18 33).cut tri_2_1131 <|
  (fitL setting half 18 33).cut tri_2_1132 <|
  (fitL setting half 18 33).cut tri_2_1133 <|
  (fitL setting half 18 33).cut tri_2_1134 <|
  (fitL setting half 18 33).cut tri_2_1135 <|
  (fitL setting half 18 33).cut tri_2_1136 <|
  openL setting tri_2_at_293_second
theorem tri_2_at_296_second : SecondDead (triangleB 33 14 [296]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1150 <|
  (goodL setting half 18 14 _).cutZ tri_2_1151 <|
  (goodL setting half 18 14 _).cutZ tri_2_1152 <|
  (goodL setting half 18 14 _).cutZ tri_2_1153 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1154 <|
  ColdY.none
theorem tri_2_at_296_dead : TriangleDead 33 14 [296] 0 :=
  (fitL setting half 18 33).cut tri_2_1142 <|
  (fitL setting half 18 33).cut tri_2_1143 <|
  (fitL setting half 18 33).cut tri_2_1144 <|
  (fitL setting half 18 33).cut tri_2_1145 <|
  (fitL setting half 18 33).cut tri_2_1146 <|
  (fitL setting half 18 33).cut tri_2_1147 <|
  (fitL setting half 18 33).cut tri_2_1148 <|
  (fitL setting half 18 33).cut tri_2_1149 <|
  openL setting tri_2_at_296_second
theorem tri_2_at_305_second : SecondDead (triangleB 33 14 [305]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1160 <|
  (goodL setting half 18 14 _).cutZ tri_2_1161 <|
  (goodL setting half 18 14 _).cutZ tri_2_1162 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1163 <|
  ColdY.none
theorem tri_2_at_305_dead : TriangleDead 33 14 [305] 0 :=
  (fitL setting half 18 33).cut tri_2_1156 <|
  (fitL setting half 18 33).cut tri_2_1157 <|
  (fitL setting half 18 33).cut tri_2_1158 <|
  (fitL setting half 18 33).cut tri_2_1159 <|
  openL setting tri_2_at_305_second
theorem tri_2_at_312_second : SecondDead (triangleB 33 14 [312]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1170 <|
  (goodL setting half 18 14 _).cutZ tri_2_1171 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1172 <|
  ColdY.none
theorem tri_2_at_312_dead : TriangleDead 33 14 [312] 0 :=
  (fitL setting half 18 33).cut tri_2_1165 <|
  (fitL setting half 18 33).cut tri_2_1166 <|
  (fitL setting half 18 33).cut tri_2_1167 <|
  (fitL setting half 18 33).cut tri_2_1168 <|
  (fitL setting half 18 33).cut tri_2_1169 <|
  openL setting tri_2_at_312_second
theorem tri_2_at_314_second : SecondDead (triangleB 33 14 [314]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1180 <|
  (goodL setting half 18 14 _).cutZ tri_2_1181 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1182 <|
  ColdY.none
theorem tri_2_at_314_dead : TriangleDead 33 14 [314] 0 :=
  (fitL setting half 18 33).cut tri_2_1174 <|
  (fitL setting half 18 33).cut tri_2_1175 <|
  (fitL setting half 18 33).cut tri_2_1176 <|
  (fitL setting half 18 33).cut tri_2_1177 <|
  (fitL setting half 18 33).cut tri_2_1178 <|
  (fitL setting half 18 33).cut tri_2_1179 <|
  openL setting tri_2_at_314_second
theorem tri_2_at_315_second : SecondDead (triangleB 33 14 [315]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1192 <|
  (goodL setting half 18 14 _).cutZ tri_2_1193 <|
  (goodL setting half 18 14 _).cutZ tri_2_1194 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1195 <|
  ColdY.none
theorem tri_2_at_315_dead : TriangleDead 33 14 [315] 0 :=
  (fitL setting half 18 33).cut tri_2_1183 <|
  (fitL setting half 18 33).cut tri_2_1184 <|
  (fitL setting half 18 33).cut tri_2_1185 <|
  (fitL setting half 18 33).cut tri_2_1186 <|
  (fitL setting half 18 33).cut tri_2_1187 <|
  (fitL setting half 18 33).cut tri_2_1188 <|
  (fitL setting half 18 33).cut tri_2_1189 <|
  (fitL setting half 18 33).cut tri_2_1190 <|
  (fitL setting half 18 33).cut tri_2_1191 <|
  openL setting tri_2_at_315_second
theorem tri_2_at_321_second : SecondDead (triangleB 33 14 [321]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1203 <|
  (goodL setting half 18 14 _).cutZ tri_2_1204 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1205 <|
  ColdY.none
theorem tri_2_at_321_dead : TriangleDead 33 14 [321] 0 :=
  (fitL setting half 18 33).cut tri_2_1197 <|
  (fitL setting half 18 33).cut tri_2_1198 <|
  (fitL setting half 18 33).cut tri_2_1199 <|
  (fitL setting half 18 33).cut tri_2_1200 <|
  (fitL setting half 18 33).cut tri_2_1201 <|
  (fitL setting half 18 33).cut tri_2_1202 <|
  openL setting tri_2_at_321_second
theorem tri_2_at_334_second : SecondDead (triangleB 33 14 [334]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1212 <|
  (goodL setting half 18 14 _).cutZ tri_2_1213 <|
  (goodL setting half 18 14 _).cutZ tri_2_1214 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1215 <|
  ColdY.none
theorem tri_2_at_334_dead : TriangleDead 33 14 [334] 0 :=
  (fitL setting half 18 33).cut tri_2_1207 <|
  (fitL setting half 18 33).cut tri_2_1208 <|
  (fitL setting half 18 33).cut tri_2_1209 <|
  (fitL setting half 18 33).cut tri_2_1210 <|
  (fitL setting half 18 33).cut tri_2_1211 <|
  openL setting tri_2_at_334_second
theorem tri_2_at_338_second : SecondDead (triangleB 33 14 [338]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1223 <|
  (goodL setting half 18 14 _).cutZ tri_2_1224 <|
  (goodL setting half 18 14 _).cutZ tri_2_1225 <|
  (goodL setting half 18 14 _).cutZ tri_2_1226 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1227 <|
  ColdY.none
theorem tri_2_at_338_dead : TriangleDead 33 14 [338] 0 :=
  (fitL setting half 18 33).cut tri_2_1217 <|
  (fitL setting half 18 33).cut tri_2_1218 <|
  (fitL setting half 18 33).cut tri_2_1219 <|
  (fitL setting half 18 33).cut tri_2_1220 <|
  (fitL setting half 18 33).cut tri_2_1221 <|
  (fitL setting half 18 33).cut tri_2_1222 <|
  openL setting tri_2_at_338_second
theorem tri_2_at_345_second : SecondDead (triangleB 33 14 [345]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1234 <|
  (goodL setting half 18 14 _).cutZ tri_2_1235 <|
  (goodL setting half 18 14 _).cutZ tri_2_1236 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1237 <|
  ColdY.none
theorem tri_2_at_345_dead : TriangleDead 33 14 [345] 0 :=
  (fitL setting half 18 33).cut tri_2_1229 <|
  (fitL setting half 18 33).cut tri_2_1230 <|
  (fitL setting half 18 33).cut tri_2_1231 <|
  (fitL setting half 18 33).cut tri_2_1232 <|
  (fitL setting half 18 33).cut tri_2_1233 <|
  openL setting tri_2_at_345_second
theorem tri_2_at_346_second : SecondDead (triangleB 33 14 [346]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1244 <|
  (goodL setting half 18 14 _).cutZ tri_2_1245 <|
  (goodL setting half 18 14 _).cutZ tri_2_1246 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1247 <|
  ColdY.none
theorem tri_2_at_346_dead : TriangleDead 33 14 [346] 0 :=
  (fitL setting half 18 33).cut tri_2_1238 <|
  (fitL setting half 18 33).cut tri_2_1239 <|
  (fitL setting half 18 33).cut tri_2_1240 <|
  (fitL setting half 18 33).cut tri_2_1241 <|
  (fitL setting half 18 33).cut tri_2_1242 <|
  (fitL setting half 18 33).cut tri_2_1243 <|
  openL setting tri_2_at_346_second
theorem tri_2_at_347_second : SecondDead (triangleB 33 14 [347]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1255 <|
  (goodL setting half 18 14 _).cutZ tri_2_1256 <|
  (goodL setting half 18 14 _).cutZ tri_2_1257 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1258 <|
  ColdY.none
theorem tri_2_at_347_dead : TriangleDead 33 14 [347] 0 :=
  (fitL setting half 18 33).cut tri_2_1248 <|
  (fitL setting half 18 33).cut tri_2_1249 <|
  (fitL setting half 18 33).cut tri_2_1250 <|
  (fitL setting half 18 33).cut tri_2_1251 <|
  (fitL setting half 18 33).cut tri_2_1252 <|
  (fitL setting half 18 33).cut tri_2_1253 <|
  (fitL setting half 18 33).cut tri_2_1254 <|
  openL setting tri_2_at_347_second
theorem tri_2_at_352_dead : TriangleDead 33 14 [352] 0 :=
  (fitL setting half 18 33).cut tri_2_1260 <|
  (fitL setting half 18 33).cut tri_2_1261 <|
  (fitL setting half 18 33).cut tri_2_1262 <|
  (fitL setting half 18 33).stop tri_2_1263
theorem tri_2_at_361_second : SecondDead (triangleB 33 14 [361]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1271 <|
  (goodL setting half 18 14 _).cutZ tri_2_1272 <|
  (goodL setting half 18 14 _).cutZ tri_2_1273 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1274 <|
  ColdY.none
theorem tri_2_at_361_dead : TriangleDead 33 14 [361] 0 :=
  (fitL setting half 18 33).cut tri_2_1265 <|
  (fitL setting half 18 33).cut tri_2_1266 <|
  (fitL setting half 18 33).cut tri_2_1267 <|
  (fitL setting half 18 33).cut tri_2_1268 <|
  (fitL setting half 18 33).cut tri_2_1269 <|
  (fitL setting half 18 33).cut tri_2_1270 <|
  openL setting tri_2_at_361_second
theorem tri_2_at_366_second : SecondDead (triangleB 33 14 [366]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1279 <|
  (goodL setting half 18 14 _).cutZ tri_2_1280 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1281 <|
  ColdY.none
theorem tri_2_at_366_dead : TriangleDead 33 14 [366] 0 :=
  (fitL setting half 18 33).cut tri_2_1276 <|
  (fitL setting half 18 33).cut tri_2_1277 <|
  (fitL setting half 18 33).cut tri_2_1278 <|
  openL setting tri_2_at_366_second
theorem tri_2_at_367_second : SecondDead (triangleB 33 14 [367]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1285 <|
  (goodL setting half 18 14 _).cutZ tri_2_1286 <|
  (goodL setting half 18 14 _).cutZ tri_2_1287 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1288 <|
  ColdY.none
theorem tri_2_at_367_dead : TriangleDead 33 14 [367] 0 :=
  (fitL setting half 18 33).cut tri_2_1282 <|
  (fitL setting half 18 33).cut tri_2_1283 <|
  (fitL setting half 18 33).cut tri_2_1284 <|
  openL setting tri_2_at_367_second
theorem tri_2_at_368_dead : TriangleDead 33 14 [368] 0 :=
  (fitL setting half 18 33).cut tri_2_1289 <|
  (fitL setting half 18 33).cut tri_2_1290 <|
  (fitL setting half 18 33).cut tri_2_1291 <|
  (fitL setting half 18 33).cut tri_2_1292 <|
  (fitL setting half 18 33).stop tri_2_1293
theorem tri_2_at_375_dead : TriangleDead 33 14 [375] 0 :=
  (fitL setting half 18 33).cut tri_2_1295 <|
  (fitL setting half 18 33).cut tri_2_1296 <|
  (fitL setting half 18 33).cut tri_2_1297 <|
  (fitL setting half 18 33).stop tri_2_1298
theorem tri_2_at_379_dead : TriangleDead 33 14 [379] 0 :=
  (fitL setting half 18 33).cut tri_2_1300 <|
  (fitL setting half 18 33).cut tri_2_1301 <|
  (fitL setting half 18 33).cut tri_2_1302 <|
  (fitL setting half 18 33).cut tri_2_1303 <|
  (fitL setting half 18 33).stop tri_2_1304
theorem tri_2_at_392_second : SecondDead (triangleB 33 14 [392]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1310 <|
  (goodL setting half 18 14 _).cutZ tri_2_1311 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1312 <|
  ColdY.none
theorem tri_2_at_392_dead : TriangleDead 33 14 [392] 0 :=
  (fitL setting half 18 33).cut tri_2_1306 <|
  (fitL setting half 18 33).cut tri_2_1307 <|
  (fitL setting half 18 33).cut tri_2_1308 <|
  (fitL setting half 18 33).cut tri_2_1309 <|
  openL setting tri_2_at_392_second
theorem tri_2_at_398_second : SecondDead (triangleB 33 14 [398]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1319 <|
  (goodL setting half 18 14 _).cutZ tri_2_1320 <|
  (goodL setting half 18 14 _).cutZ tri_2_1321 <|
  (goodL setting half 18 14 _).cutZ tri_2_1322 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1323 <|
  ColdY.none
theorem tri_2_at_398_dead : TriangleDead 33 14 [398] 0 :=
  (fitL setting half 18 33).cut tri_2_1314 <|
  (fitL setting half 18 33).cut tri_2_1315 <|
  (fitL setting half 18 33).cut tri_2_1316 <|
  (fitL setting half 18 33).cut tri_2_1317 <|
  (fitL setting half 18 33).cut tri_2_1318 <|
  openL setting tri_2_at_398_second
theorem tri_2_at_399_second : SecondDead (triangleB 33 14 [399]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1328 <|
  (goodL setting half 18 14 _).cutZ tri_2_1329 <|
  (goodL setting half 18 14 _).cutZ tri_2_1330 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1331 <|
  ColdY.none
theorem tri_2_at_399_dead : TriangleDead 33 14 [399] 0 :=
  (fitL setting half 18 33).cut tri_2_1324 <|
  (fitL setting half 18 33).cut tri_2_1325 <|
  (fitL setting half 18 33).cut tri_2_1326 <|
  (fitL setting half 18 33).cut tri_2_1327 <|
  openL setting tri_2_at_399_second
theorem tri_2_at_401_second : SecondDead (triangleB 33 14 [401]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1338 <|
  (goodL setting half 18 14 _).cutZ tri_2_1339 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1340 <|
  ColdY.none
theorem tri_2_at_401_dead : TriangleDead 33 14 [401] 0 :=
  (fitL setting half 18 33).cut tri_2_1333 <|
  (fitL setting half 18 33).cut tri_2_1334 <|
  (fitL setting half 18 33).cut tri_2_1335 <|
  (fitL setting half 18 33).cut tri_2_1336 <|
  (fitL setting half 18 33).cut tri_2_1337 <|
  openL setting tri_2_at_401_second
theorem tri_2_at_408_second : SecondDead (triangleB 33 14 [408]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1348 <|
  (goodL setting half 18 14 _).cutZ tri_2_1349 <|
  (goodL setting half 18 14 _).cutZ tri_2_1350 <|
  (goodL setting half 18 14 _).cutZ tri_2_1351 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1352 <|
  ColdY.none
theorem tri_2_at_408_dead : TriangleDead 33 14 [408] 0 :=
  (fitL setting half 18 33).cut tri_2_1342 <|
  (fitL setting half 18 33).cut tri_2_1343 <|
  (fitL setting half 18 33).cut tri_2_1344 <|
  (fitL setting half 18 33).cut tri_2_1345 <|
  (fitL setting half 18 33).cut tri_2_1346 <|
  (fitL setting half 18 33).cut tri_2_1347 <|
  openL setting tri_2_at_408_second
theorem tri_2_at_417_second : SecondDead (triangleB 33 14 [417]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1358 <|
  (goodL setting half 18 14 _).cutZ tri_2_1359 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1360 <|
  ColdY.none
theorem tri_2_at_417_dead : TriangleDead 33 14 [417] 0 :=
  (fitL setting half 18 33).cut tri_2_1354 <|
  (fitL setting half 18 33).cut tri_2_1355 <|
  (fitL setting half 18 33).cut tri_2_1356 <|
  (fitL setting half 18 33).cut tri_2_1357 <|
  openL setting tri_2_at_417_second
theorem tri_2_at_420_dead : TriangleDead 33 14 [420] 0 :=
  (fitL setting half 18 33).cut tri_2_1362 <|
  (fitL setting half 18 33).cut tri_2_1363 <|
  (fitL setting half 18 33).cut tri_2_1364 <|
  (fitL setting half 18 33).stop tri_2_1365
theorem tri_2_at_422_second : SecondDead (triangleB 33 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1370 <|
  (goodL setting half 18 14 _).cutZ tri_2_1371 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1372 <|
  ColdY.none
theorem tri_2_at_422_dead : TriangleDead 33 14 [422] 0 :=
  (fitL setting half 18 33).cut tri_2_1367 <|
  (fitL setting half 18 33).cut tri_2_1368 <|
  (fitL setting half 18 33).cut tri_2_1369 <|
  openL setting tri_2_at_422_second
theorem tri_2_at_425_second : SecondDead (triangleB 33 14 [425]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1378 <|
  (goodL setting half 18 14 _).cutZ tri_2_1379 <|
  (goodL setting half 18 14 _).cutZ tri_2_1380 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1381 <|
  ColdY.none
theorem tri_2_at_425_dead : TriangleDead 33 14 [425] 0 :=
  (fitL setting half 18 33).cut tri_2_1374 <|
  (fitL setting half 18 33).cut tri_2_1375 <|
  (fitL setting half 18 33).cut tri_2_1376 <|
  (fitL setting half 18 33).cut tri_2_1377 <|
  openL setting tri_2_at_425_second
theorem tri_2_at_426_second : SecondDead (triangleB 33 14 [426]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1386 <|
  (goodL setting half 18 14 _).cutZ tri_2_1387 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1388 <|
  ColdY.none
theorem tri_2_at_426_dead : TriangleDead 33 14 [426] 0 :=
  (fitL setting half 18 33).cut tri_2_1382 <|
  (fitL setting half 18 33).cut tri_2_1383 <|
  (fitL setting half 18 33).cut tri_2_1384 <|
  (fitL setting half 18 33).cut tri_2_1385 <|
  openL setting tri_2_at_426_second
theorem tri_2_at_431_second : SecondDead (triangleB 33 14 [431]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1394 <|
  (goodL setting half 18 14 _).cutZ tri_2_1395 <|
  (goodL setting half 18 14 _).cutZ tri_2_1396 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1397 <|
  ColdY.none
theorem tri_2_at_431_dead : TriangleDead 33 14 [431] 0 :=
  (fitL setting half 18 33).cut tri_2_1390 <|
  (fitL setting half 18 33).cut tri_2_1391 <|
  (fitL setting half 18 33).cut tri_2_1392 <|
  (fitL setting half 18 33).cut tri_2_1393 <|
  openL setting tri_2_at_431_second
theorem tri_2_at_432_second : SecondDead (triangleB 33 14 [432]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1400 <|
  (goodL setting half 18 14 _).cutZ tri_2_1401 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1402 <|
  ColdY.none
theorem tri_2_at_432_dead : TriangleDead 33 14 [432] 0 :=
  (fitL setting half 18 33).cut tri_2_1398 <|
  (fitL setting half 18 33).cut tri_2_1399 <|
  openL setting tri_2_at_432_second
theorem tri_2_at_443_second : SecondDead (triangleB 33 14 [443]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1407 <|
  (goodL setting half 18 14 _).cutZ tri_2_1408 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1409 <|
  ColdY.none
theorem tri_2_at_443_dead : TriangleDead 33 14 [443] 0 :=
  (fitL setting half 18 33).cut tri_2_1404 <|
  (fitL setting half 18 33).cut tri_2_1405 <|
  (fitL setting half 18 33).cut tri_2_1406 <|
  openL setting tri_2_at_443_second
theorem tri_2_at_450_second : SecondDead (triangleB 33 14 [450]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1415 <|
  (goodL setting half 18 14 _).cutZ tri_2_1416 <|
  (goodL setting half 18 14 _).cutZ tri_2_1417 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1418 <|
  ColdY.none
theorem tri_2_at_450_dead : TriangleDead 33 14 [450] 0 :=
  (fitL setting half 18 33).cut tri_2_1411 <|
  (fitL setting half 18 33).cut tri_2_1412 <|
  (fitL setting half 18 33).cut tri_2_1413 <|
  (fitL setting half 18 33).cut tri_2_1414 <|
  openL setting tri_2_at_450_second
theorem tri_2_at_452_second : SecondDead (triangleB 33 14 [452]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1423 <|
  (goodL setting half 18 14 _).cutZ tri_2_1424 <|
  (goodL setting half 18 14 _).cutZ tri_2_1425 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1426 <|
  ColdY.none
theorem tri_2_at_452_dead : TriangleDead 33 14 [452] 0 :=
  (fitL setting half 18 33).cut tri_2_1420 <|
  (fitL setting half 18 33).cut tri_2_1421 <|
  (fitL setting half 18 33).cut tri_2_1422 <|
  openL setting tri_2_at_452_second
theorem tri_2_at_453_second : SecondDead (triangleB 33 14 [453]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1431 <|
  (goodL setting half 18 14 _).cutZ tri_2_1432 <|
  (goodL setting half 18 14 _).cutZ tri_2_1433 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1434 <|
  ColdY.none
theorem tri_2_at_453_dead : TriangleDead 33 14 [453] 0 :=
  (fitL setting half 18 33).cut tri_2_1427 <|
  (fitL setting half 18 33).cut tri_2_1428 <|
  (fitL setting half 18 33).cut tri_2_1429 <|
  (fitL setting half 18 33).cut tri_2_1430 <|
  openL setting tri_2_at_453_second
theorem tri_2_at_454_second : SecondDead (triangleB 33 14 [454]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1438 <|
  (goodL setting half 18 14 _).cutZ tri_2_1439 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1440 <|
  ColdY.none
theorem tri_2_at_454_dead : TriangleDead 33 14 [454] 0 :=
  (fitL setting half 18 33).cut tri_2_1435 <|
  (fitL setting half 18 33).cut tri_2_1436 <|
  (fitL setting half 18 33).cut tri_2_1437 <|
  openL setting tri_2_at_454_second
theorem tri_2_at_463_second : SecondDead (triangleB 33 14 [463]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1445 <|
  (goodL setting half 18 14 _).cutZ tri_2_1446 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1447 <|
  ColdY.none
theorem tri_2_at_463_dead : TriangleDead 33 14 [463] 0 :=
  (fitL setting half 18 33).cut tri_2_1442 <|
  (fitL setting half 18 33).cut tri_2_1443 <|
  (fitL setting half 18 33).cut tri_2_1444 <|
  openL setting tri_2_at_463_second
theorem tri_2_at_464_second : SecondDead (triangleB 33 14 [464]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1450 <|
  (goodL setting half 18 14 _).cutZ tri_2_1451 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1452 <|
  ColdY.none
theorem tri_2_at_464_dead : TriangleDead 33 14 [464] 0 :=
  (fitL setting half 18 33).cut tri_2_1448 <|
  (fitL setting half 18 33).cut tri_2_1449 <|
  openL setting tri_2_at_464_second
theorem tri_2_at_465_second : SecondDead (triangleB 33 14 [465]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1456 <|
  (goodL setting half 18 14 _).cutZ tri_2_1457 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1458 <|
  ColdY.none
theorem tri_2_at_465_dead : TriangleDead 33 14 [465] 0 :=
  (fitL setting half 18 33).cut tri_2_1453 <|
  (fitL setting half 18 33).cut tri_2_1454 <|
  (fitL setting half 18 33).cut tri_2_1455 <|
  openL setting tri_2_at_465_second
theorem tri_2_at_476_second : SecondDead (triangleB 33 14 [476]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1462 <|
  (goodL setting half 18 14 _).cutZ tri_2_1463 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1464 <|
  ColdY.none
theorem tri_2_at_476_dead : TriangleDead 33 14 [476] 0 :=
  (fitL setting half 18 33).cut tri_2_1460 <|
  (fitL setting half 18 33).cut tri_2_1461 <|
  openL setting tri_2_at_476_second
theorem tri_2_at_486_second : SecondDead (triangleB 33 14 [486]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1468 <|
  (goodL setting half 18 14 _).cutZ tri_2_1469 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1470 <|
  ColdY.none
theorem tri_2_at_486_dead : TriangleDead 33 14 [486] 0 :=
  (fitL setting half 18 33).cut tri_2_1466 <|
  (fitL setting half 18 33).cut tri_2_1467 <|
  openL setting tri_2_at_486_second
theorem tri_2_at_494_second : SecondDead (triangleB 33 14 [494]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1475 <|
  (goodL setting half 18 14 _).cutZ tri_2_1476 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1477 <|
  ColdY.none
theorem tri_2_at_494_dead : TriangleDead 33 14 [494] 0 :=
  (fitL setting half 18 33).cut tri_2_1472 <|
  (fitL setting half 18 33).cut tri_2_1473 <|
  (fitL setting half 18 33).cut tri_2_1474 <|
  openL setting tri_2_at_494_second
theorem tri_2_at_496_second : SecondDead (triangleB 33 14 [496]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1481 <|
  (goodL setting half 18 14 _).cutZ tri_2_1482 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1483 <|
  ColdY.none
theorem tri_2_at_496_dead : TriangleDead 33 14 [496] 0 :=
  (fitL setting half 18 33).cut tri_2_1479 <|
  (fitL setting half 18 33).cut tri_2_1480 <|
  openL setting tri_2_at_496_second
theorem tri_2_at_498_second : SecondDead (triangleB 33 14 [498]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1489 <|
  (goodL setting half 18 14 _).cutZ tri_2_1490 <|
  (goodL setting half 18 14 _).cutZ tri_2_1491 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1492 <|
  ColdY.none
theorem tri_2_at_498_dead : TriangleDead 33 14 [498] 0 :=
  (fitL setting half 18 33).cut tri_2_1485 <|
  (fitL setting half 18 33).cut tri_2_1486 <|
  (fitL setting half 18 33).cut tri_2_1487 <|
  (fitL setting half 18 33).cut tri_2_1488 <|
  openL setting tri_2_at_498_second
theorem tri_2_at_501_second : SecondDead (triangleB 33 14 [501]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1497 <|
  (goodL setting half 18 14 _).cutZ tri_2_1498 <|
  (goodL setting half 18 14 _).cutZ tri_2_1499 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1500 <|
  ColdY.none
theorem tri_2_at_501_dead : TriangleDead 33 14 [501] 0 :=
  (fitL setting half 18 33).cut tri_2_1494 <|
  (fitL setting half 18 33).cut tri_2_1495 <|
  (fitL setting half 18 33).cut tri_2_1496 <|
  openL setting tri_2_at_501_second
theorem tri_2_at_509_second : SecondDead (triangleB 33 14 [509]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1504 <|
  (goodL setting half 18 14 _).cutZ tri_2_1505 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1506 <|
  ColdY.none
theorem tri_2_at_509_dead : TriangleDead 33 14 [509] 0 :=
  (fitL setting half 18 33).cut tri_2_1502 <|
  (fitL setting half 18 33).cut tri_2_1503 <|
  openL setting tri_2_at_509_second
theorem tri_2_at_517_second : SecondDead (triangleB 33 14 [517]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1510 <|
  (goodL setting half 18 14 _).cutZ tri_2_1511 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1512 <|
  ColdY.none
theorem tri_2_at_517_dead : TriangleDead 33 14 [517] 0 :=
  (fitL setting half 18 33).cut tri_2_1508 <|
  (fitL setting half 18 33).cut tri_2_1509 <|
  openL setting tri_2_at_517_second
theorem tri_2_at_525_second : SecondDead (triangleB 33 14 [525]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1518 <|
  (goodL setting half 18 14 _).cutZ tri_2_1519 <|
  (goodL setting half 18 14 _).cutZ tri_2_1520 <|
  (goodL setting half 18 14 _).cutZ tri_2_1521 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1522 <|
  ColdY.none
theorem tri_2_at_525_dead : TriangleDead 33 14 [525] 0 :=
  (fitL setting half 18 33).cut tri_2_1514 <|
  (fitL setting half 18 33).cut tri_2_1515 <|
  (fitL setting half 18 33).cut tri_2_1516 <|
  (fitL setting half 18 33).cut tri_2_1517 <|
  openL setting tri_2_at_525_second
theorem tri_2_at_529_second : SecondDead (triangleB 33 14 [529]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1526 <|
  (goodL setting half 18 14 _).cutZ tri_2_1527 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1528 <|
  ColdY.none
theorem tri_2_at_529_dead : TriangleDead 33 14 [529] 0 :=
  (fitL setting half 18 33).cut tri_2_1524 <|
  (fitL setting half 18 33).cut tri_2_1525 <|
  openL setting tri_2_at_529_second
theorem tri_2_at_533_second : SecondDead (triangleB 33 14 [533]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1532 <|
  (goodL setting half 18 14 _).cutZ tri_2_1533 <|
  (goodL setting half 18 14 _).cutZ tri_2_1534 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1535 <|
  ColdY.none
theorem tri_2_at_533_dead : TriangleDead 33 14 [533] 0 :=
  (fitL setting half 18 33).cut tri_2_1530 <|
  (fitL setting half 18 33).cut tri_2_1531 <|
  openL setting tri_2_at_533_second
theorem tri_2_at_540_second : SecondDead (triangleB 33 14 [540]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1540 <|
  (goodL setting half 18 14 _).cutZ tri_2_1541 <|
  (goodL setting half 18 14 _).cutZ tri_2_1542 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1543 <|
  ColdY.none
theorem tri_2_at_540_dead : TriangleDead 33 14 [540] 0 :=
  (fitL setting half 18 33).cut tri_2_1537 <|
  (fitL setting half 18 33).cut tri_2_1538 <|
  (fitL setting half 18 33).cut tri_2_1539 <|
  openL setting tri_2_at_540_second
theorem tri_2_at_541_second : SecondDead (triangleB 33 14 [541]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1548 <|
  (goodL setting half 18 14 _).cutZ tri_2_1549 <|
  (goodL setting half 18 14 _).cutZ tri_2_1550 <|
  (goodL setting half 18 14 _).cutZ tri_2_1551 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1552 <|
  ColdY.none
theorem tri_2_at_541_dead : TriangleDead 33 14 [541] 0 :=
  (fitL setting half 18 33).cut tri_2_1544 <|
  (fitL setting half 18 33).cut tri_2_1545 <|
  (fitL setting half 18 33).cut tri_2_1546 <|
  (fitL setting half 18 33).cut tri_2_1547 <|
  openL setting tri_2_at_541_second
theorem tri_2_at_542_dead : TriangleDead 33 14 [542] 0 :=
  (fitL setting half 18 33).cut tri_2_1553 <|
  (fitL setting half 18 33).stop tri_2_1554
theorem tri_2_at_544_dead : TriangleDead 33 14 [544] 0 :=
  (fitL setting half 18 33).cut tri_2_1556 <|
  (fitL setting half 18 33).cut tri_2_1557 <|
  (fitL setting half 18 33).stop tri_2_1558
theorem tri_2_at_546_second : SecondDead (triangleB 33 14 [546]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1562 <|
  (goodL setting half 18 14 _).cutZ tri_2_1563 <|
  (goodL setting half 18 14 _).cutZ tri_2_1564 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1565 <|
  ColdY.none
theorem tri_2_at_546_dead : TriangleDead 33 14 [546] 0 :=
  (fitL setting half 18 33).cut tri_2_1560 <|
  (fitL setting half 18 33).cut tri_2_1561 <|
  openL setting tri_2_at_546_second
theorem tri_2_at_558_second : SecondDead (triangleB 33 14 [558]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1569 <|
  (goodL setting half 18 14 _).cutZ tri_2_1570 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1571 <|
  ColdY.none
theorem tri_2_at_558_dead : TriangleDead 33 14 [558] 0 :=
  (fitL setting half 18 33).cut tri_2_1567 <|
  (fitL setting half 18 33).cut tri_2_1568 <|
  openL setting tri_2_at_558_second
theorem tri_2_at_566_second : SecondDead (triangleB 33 14 [566]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1575 <|
  (goodL setting half 18 14 _).cutZ tri_2_1576 <|
  (goodL setting half 18 14 _).cutZ tri_2_1577 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1578 <|
  ColdY.none
theorem tri_2_at_566_dead : TriangleDead 33 14 [566] 0 :=
  (fitL setting half 18 33).cut tri_2_1573 <|
  (fitL setting half 18 33).cut tri_2_1574 <|
  openL setting tri_2_at_566_second
theorem tri_2_at_569_second : SecondDead (triangleB 33 14 [569]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1582 <|
  (goodL setting half 18 14 _).cutZ tri_2_1583 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1584 <|
  ColdY.none
theorem tri_2_at_569_dead : TriangleDead 33 14 [569] 0 :=
  (fitL setting half 18 33).cut tri_2_1580 <|
  (fitL setting half 18 33).cut tri_2_1581 <|
  openL setting tri_2_at_569_second
theorem tri_2_at_573_second : SecondDead (triangleB 33 14 [573]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1588 <|
  (goodL setting half 18 14 _).cutZ tri_2_1589 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1590 <|
  ColdY.none
theorem tri_2_at_573_dead : TriangleDead 33 14 [573] 0 :=
  (fitL setting half 18 33).cut tri_2_1586 <|
  (fitL setting half 18 33).cut tri_2_1587 <|
  openL setting tri_2_at_573_second
theorem tri_2_at_574_second : SecondDead (triangleB 33 14 [574]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1593 <|
  (goodL setting half 18 14 _).cutZ tri_2_1594 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1595 <|
  ColdY.none
theorem tri_2_at_574_dead : TriangleDead 33 14 [574] 0 :=
  (fitL setting half 18 33).cut tri_2_1591 <|
  (fitL setting half 18 33).cut tri_2_1592 <|
  openL setting tri_2_at_574_second
theorem tri_2_at_575_second : SecondDead (triangleB 33 14 [575]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1598 <|
  (goodL setting half 18 14 _).cutZ tri_2_1599 <|
  (goodL setting half 18 14 _).cutZ tri_2_1600 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1601 <|
  ColdY.none
theorem tri_2_at_575_dead : TriangleDead 33 14 [575] 0 :=
  (fitL setting half 18 33).cut tri_2_1596 <|
  (fitL setting half 18 33).cut tri_2_1597 <|
  openL setting tri_2_at_575_second
theorem tri_2_at_579_second : SecondDead (triangleB 33 14 [579]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1606 <|
  (goodL setting half 18 14 _).cutZ tri_2_1607 <|
  (goodL setting half 18 14 _).cutZ tri_2_1608 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1609 <|
  ColdY.none
theorem tri_2_at_579_dead : TriangleDead 33 14 [579] 0 :=
  (fitL setting half 18 33).cut tri_2_1603 <|
  (fitL setting half 18 33).cut tri_2_1604 <|
  (fitL setting half 18 33).cut tri_2_1605 <|
  openL setting tri_2_at_579_second
theorem tri_2_at_580_second : SecondDead (triangleB 33 14 [580]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1611 <|
  (goodL setting half 18 14 _).cutZ tri_2_1612 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1613 <|
  ColdY.none
theorem tri_2_at_580_dead : TriangleDead 33 14 [580] 0 :=
  (fitL setting half 18 33).cut tri_2_1610 <|
  openL setting tri_2_at_580_second
theorem tri_2_at_588_second : SecondDead (triangleB 33 14 [588]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1617 <|
  (goodL setting half 18 14 _).cutZ tri_2_1618 <|
  (goodL setting half 18 14 _).cutZ tri_2_1619 <|
  (goodL setting half 18 14 _).cutZ tri_2_1620 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1621 <|
  ColdY.none
theorem tri_2_at_588_dead : TriangleDead 33 14 [588] 0 :=
  (fitL setting half 18 33).cut tri_2_1615 <|
  (fitL setting half 18 33).cut tri_2_1616 <|
  openL setting tri_2_at_588_second
theorem tri_2_at_589_second : SecondDead (triangleB 33 14 [589]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1623 <|
  (goodL setting half 18 14 _).cutZ tri_2_1624 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1625 <|
  ColdY.none
theorem tri_2_at_589_dead : TriangleDead 33 14 [589] 0 :=
  (fitL setting half 18 33).cut tri_2_1622 <|
  openL setting tri_2_at_589_second
theorem tri_2_at_591_second : SecondDead (triangleB 33 14 [591]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1629 <|
  (goodL setting half 18 14 _).cutZ tri_2_1630 <|
  (goodL setting half 18 14 _).cutZ tri_2_1631 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1632 <|
  ColdY.none
theorem tri_2_at_591_dead : TriangleDead 33 14 [591] 0 :=
  (fitL setting half 18 33).cut tri_2_1627 <|
  (fitL setting half 18 33).cut tri_2_1628 <|
  openL setting tri_2_at_591_second
theorem tri_2_at_599_second : SecondDead (triangleB 33 14 [599]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1635 <|
  (goodL setting half 18 14 _).cutZ tri_2_1636 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1637 <|
  ColdY.none
theorem tri_2_at_599_dead : TriangleDead 33 14 [599] 0 :=
  (fitL setting half 18 33).cut tri_2_1634 <|
  openL setting tri_2_at_599_second
theorem tri_2_at_602_second : SecondDead (triangleB 33 14 [602]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1641 <|
  (goodL setting half 18 14 _).cutZ tri_2_1642 <|
  (goodL setting half 18 14 _).cutZ tri_2_1643 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1644 <|
  ColdY.none
theorem tri_2_at_602_dead : TriangleDead 33 14 [602] 0 :=
  (fitL setting half 18 33).cut tri_2_1639 <|
  (fitL setting half 18 33).cut tri_2_1640 <|
  openL setting tri_2_at_602_second
theorem tri_2_at_605_second : SecondDead (triangleB 33 14 [605]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1648 <|
  (goodL setting half 18 14 _).cutZ tri_2_1649 <|
  (goodL setting half 18 14 _).cutZ tri_2_1650 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1651 <|
  ColdY.none
theorem tri_2_at_605_dead : TriangleDead 33 14 [605] 0 :=
  (fitL setting half 18 33).cut tri_2_1646 <|
  (fitL setting half 18 33).cut tri_2_1647 <|
  openL setting tri_2_at_605_second
theorem tri_2_at_606_second : SecondDead (triangleB 33 14 [606]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1653 <|
  (goodL setting half 18 14 _).cutZ tri_2_1654 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1655 <|
  ColdY.none
theorem tri_2_at_606_dead : TriangleDead 33 14 [606] 0 :=
  (fitL setting half 18 33).cut tri_2_1652 <|
  openL setting tri_2_at_606_second
theorem tri_2_at_607_second : SecondDead (triangleB 33 14 [607]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1657 <|
  (goodL setting half 18 14 _).cutZ tri_2_1658 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1659 <|
  ColdY.none
theorem tri_2_at_607_dead : TriangleDead 33 14 [607] 0 :=
  (fitL setting half 18 33).cut tri_2_1656 <|
  openL setting tri_2_at_607_second
theorem tri_2_at_609_second : SecondDead (triangleB 33 14 [609]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1662 <|
  (goodL setting half 18 14 _).cutZ tri_2_1663 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1664 <|
  ColdY.none
theorem tri_2_at_609_dead : TriangleDead 33 14 [609] 0 :=
  (fitL setting half 18 33).cut tri_2_1661 <|
  openL setting tri_2_at_609_second
theorem tri_2_at_612_second : SecondDead (triangleB 33 14 [612]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1667 <|
  (goodL setting half 18 14 _).cutZ tri_2_1668 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1669 <|
  ColdY.none
theorem tri_2_at_612_dead : TriangleDead 33 14 [612] 0 :=
  (fitL setting half 18 33).cut tri_2_1666 <|
  openL setting tri_2_at_612_second
theorem tri_2_at_627_second : SecondDead (triangleB 33 14 [627]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1672 <|
  (goodL setting half 18 14 _).cutZ tri_2_1673 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1674 <|
  ColdY.none
theorem tri_2_at_627_dead : TriangleDead 33 14 [627] 0 :=
  (fitL setting half 18 33).cut tri_2_1671 <|
  openL setting tri_2_at_627_second
theorem tri_2_at_629_second : SecondDead (triangleB 33 14 [629]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1677 <|
  (goodL setting half 18 14 _).cutZ tri_2_1678 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1679 <|
  ColdY.none
theorem tri_2_at_629_dead : TriangleDead 33 14 [629] 0 :=
  (fitL setting half 18 33).cut tri_2_1676 <|
  openL setting tri_2_at_629_second
theorem tri_2_at_630_second : SecondDead (triangleB 33 14 [630]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1681 <|
  (goodL setting half 18 14 _).cutZ tri_2_1682 <|
  (goodL setting half 18 14 _).cutZ tri_2_1683 <|
  (goodL setting half 18 14 _).cutZ tri_2_1684 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1685 <|
  ColdY.none
theorem tri_2_at_630_dead : TriangleDead 33 14 [630] 0 :=
  (fitL setting half 18 33).cut tri_2_1680 <|
  openL setting tri_2_at_630_second
theorem tri_2_at_640_second : SecondDead (triangleB 33 14 [640]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1688 <|
  (goodL setting half 18 14 _).cutZ tri_2_1689 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1690 <|
  ColdY.none
theorem tri_2_at_640_dead : TriangleDead 33 14 [640] 0 :=
  (fitL setting half 18 33).cut tri_2_1687 <|
  openL setting tri_2_at_640_second
theorem tri_2_at_642_second : SecondDead (triangleB 33 14 [642]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1693 <|
  (goodL setting half 18 14 _).cutZ tri_2_1694 <|
  (goodL setting half 18 14 _).cutZ tri_2_1695 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1696 <|
  ColdY.none
theorem tri_2_at_642_dead : TriangleDead 33 14 [642] 0 :=
  (fitL setting half 18 33).cut tri_2_1692 <|
  openL setting tri_2_at_642_second
theorem tri_2_at_645_second : SecondDead (triangleB 33 14 [645]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1700 <|
  (goodL setting half 18 14 _).cutZ tri_2_1701 <|
  (goodL setting half 18 14 _).cutZ tri_2_1702 <|
  (goodL setting half 18 14 _).cutZ tri_2_1703 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1704 <|
  ColdY.none
theorem tri_2_at_645_dead : TriangleDead 33 14 [645] 0 :=
  (fitL setting half 18 33).cut tri_2_1698 <|
  (fitL setting half 18 33).cut tri_2_1699 <|
  openL setting tri_2_at_645_second
theorem tri_2_at_649_second : SecondDead (triangleB 33 14 [649]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1707 <|
  (goodL setting half 18 14 _).cutZ tri_2_1708 <|
  (goodL setting half 18 14 _).cutZ tri_2_1709 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1710 <|
  ColdY.none
theorem tri_2_at_649_dead : TriangleDead 33 14 [649] 0 :=
  (fitL setting half 18 33).cut tri_2_1706 <|
  openL setting tri_2_at_649_second
theorem tri_2_at_650_second : SecondDead (triangleB 33 14 [650]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1713 <|
  (goodL setting half 18 14 _).cutZ tri_2_1714 <|
  (goodL setting half 18 14 _).cutZ tri_2_1715 <|
  (goodL setting half 18 14 _).cutZ tri_2_1716 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1717 <|
  ColdY.none
theorem tri_2_at_650_dead : TriangleDead 33 14 [650] 0 :=
  (fitL setting half 18 33).cut tri_2_1711 <|
  (fitL setting half 18 33).cut tri_2_1712 <|
  openL setting tri_2_at_650_second
theorem tri_2_at_661_second : SecondDead (triangleB 33 14 [661]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1720 <|
  (goodL setting half 18 14 _).cutZ tri_2_1721 <|
  (goodL setting half 18 14 _).cutZ tri_2_1722 <|
  (goodL setting half 18 14 _).cutZ tri_2_1723 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1724 <|
  ColdY.none
theorem tri_2_at_661_dead : TriangleDead 33 14 [661] 0 :=
  (fitL setting half 18 33).cut tri_2_1719 <|
  openL setting tri_2_at_661_second
theorem tri_2_at_662_second : SecondDead (triangleB 33 14 [662]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1726 <|
  (goodL setting half 18 14 _).cutZ tri_2_1727 <|
  (goodL setting half 18 14 _).cutZ tri_2_1728 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1729 <|
  ColdY.none
theorem tri_2_at_662_dead : TriangleDead 33 14 [662] 0 :=
  (fitL setting half 18 33).cut tri_2_1725 <|
  openL setting tri_2_at_662_second
theorem tri_2_at_673_second : SecondDead (triangleB 33 14 [673]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1732 <|
  (goodL setting half 18 14 _).cutZ tri_2_1733 <|
  (goodL setting half 18 14 _).cutZ tri_2_1734 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1735 <|
  ColdY.none
theorem tri_2_at_673_dead : TriangleDead 33 14 [673] 0 :=
  (fitL setting half 18 33).cut tri_2_1731 <|
  openL setting tri_2_at_673_second
theorem tri_2_at_674_second : SecondDead (triangleB 33 14 [674]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1737 <|
  (goodL setting half 18 14 _).cutZ tri_2_1738 <|
  (goodL setting half 18 14 _).cutZ tri_2_1739 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1740 <|
  ColdY.none
theorem tri_2_at_674_dead : TriangleDead 33 14 [674] 0 :=
  (fitL setting half 18 33).cut tri_2_1736 <|
  openL setting tri_2_at_674_second
theorem tri_2_at_675_second : SecondDead (triangleB 33 14 [675]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1742 <|
  (goodL setting half 18 14 _).cutZ tri_2_1743 <|
  (goodL setting half 18 14 _).cutZ tri_2_1744 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1745 <|
  ColdY.none
theorem tri_2_at_675_dead : TriangleDead 33 14 [675] 0 :=
  (fitL setting half 18 33).cut tri_2_1741 <|
  openL setting tri_2_at_675_second
theorem tri_2_at_678_second : SecondDead (triangleB 33 14 [678]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1748 <|
  (goodL setting half 18 14 _).cutZ tri_2_1749 <|
  (goodL setting half 18 14 _).cutZ tri_2_1750 <|
  (goodL setting half 18 14 _).cutZ tri_2_1751 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1752 <|
  ColdY.none
theorem tri_2_at_678_dead : TriangleDead 33 14 [678] 0 :=
  (fitL setting half 18 33).cut tri_2_1747 <|
  openL setting tri_2_at_678_second
theorem tri_2_at_679_second : SecondDead (triangleB 33 14 [679]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_2_1754 <|
  (goodL setting half 18 14 _).cutZ tri_2_1755 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_2_1756 <|
  ColdY.none
theorem tri_2_at_679_dead : TriangleDead 33 14 [679] 0 :=
  (fitL setting half 18 33).cut tri_2_1753 <|
  openL setting tri_2_at_679_second
theorem tri_2_second_b8 : SecondDead (triangleB 33 15 []) 14 [(false,8)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_2_1878 <|
  (goodL setting half 18 15 _).cutZ tri_2_1879 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_2_1880 <|
  ColdY.none
theorem tri_2_second : SecondDead (triangleB 33 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_2_1757 <|
  (goodL setting half 18 15 _).cutZ tri_2_1758 <|
  (goodL setting half 18 15 _).cutZ tri_2_1759 <|
  (goodL setting half 18 15 _).cutZ tri_2_1760 <|
  (goodL setting half 18 15 _).cutZ tri_2_1761 <|
  (goodL setting half 18 15 _).cutZ tri_2_1762 <|
  (goodL setting half 18 15 _).cutZ tri_2_1763 <|
  (goodL setting half 18 15 _).cutZ tri_2_1764 <|
  (goodL setting half 18 15 _).cutZ tri_2_1765 <|
  (goodL setting half 18 15 _).cutZ tri_2_1766 <|
  (goodL setting half 18 15 _).cutZ tri_2_1767 <|
  (goodL setting half 18 15 _).cutZ tri_2_1768 <|
  (goodL setting half 18 15 _).cutZ tri_2_1769 <|
  (goodL setting half 18 15 _).cutZ tri_2_1770 <|
  (goodL setting half 18 15 _).cutZ tri_2_1771 <|
  (goodL setting half 18 15 _).cutZ tri_2_1772 <|
  (goodL setting half 18 15 _).cutZ tri_2_1773 <|
  (goodL setting half 18 15 _).cutZ tri_2_1774 <|
  (goodL setting half 18 15 _).cutZ tri_2_1775 <|
  (goodL setting half 18 15 _).cutZ tri_2_1776 <|
  (goodL setting half 18 15 _).cutZ tri_2_1777 <|
  (goodL setting half 18 15 _).cutZ tri_2_1778 <|
  (goodL setting half 18 15 _).cutZ tri_2_1779 <|
  (goodL setting half 18 15 _).cutZ tri_2_1780 <|
  (goodL setting half 18 15 _).cutZ tri_2_1781 <|
  (goodL setting half 18 15 _).cutZ tri_2_1782 <|
  (goodL setting half 18 15 _).cutZ tri_2_1783 <|
  (goodL setting half 18 15 _).cutZ tri_2_1784 <|
  (goodL setting half 18 15 _).cutZ tri_2_1785 <|
  (goodL setting half 18 15 _).cutZ tri_2_1786 <|
  (goodL setting half 18 15 _).cutZ tri_2_1787 <|
  (goodL setting half 18 15 _).cutZ tri_2_1788 <|
  (goodL setting half 18 15 _).cutZ tri_2_1789 <|
  (goodL setting half 18 15 _).cutZ tri_2_1790 <|
  (goodL setting half 18 15 _).cutZ tri_2_1791 <|
  (goodL setting half 18 15 _).cutZ tri_2_1792 <|
  (goodL setting half 18 15 _).cutZ tri_2_1793 <|
  (goodL setting half 18 15 _).cutZ tri_2_1794 <|
  (goodL setting half 18 15 _).cutZ tri_2_1795 <|
  (goodL setting half 18 15 _).cutZ tri_2_1796 <|
  (goodL setting half 18 15 _).cutZ tri_2_1797 <|
  (goodL setting half 18 15 _).cutZ tri_2_1798 <|
  (goodL setting half 18 15 _).cutZ tri_2_1799 <|
  (goodL setting half 18 15 _).cutZ tri_2_1800 <|
  (goodL setting half 18 15 _).cutZ tri_2_1801 <|
  (goodL setting half 18 15 _).cutZ tri_2_1802 <|
  (goodL setting half 18 15 _).cutZ tri_2_1803 <|
  (goodL setting half 18 15 _).cutZ tri_2_1804 <|
  (goodL setting half 18 15 _).cutZ tri_2_1805 <|
  (goodL setting half 18 15 _).cutZ tri_2_1806 <|
  (goodL setting half 18 15 _).cutZ tri_2_1807 <|
  (goodL setting half 18 15 _).cutZ tri_2_1808 <|
  (goodL setting half 18 15 _).cutZ tri_2_1809 <|
  (goodL setting half 18 15 _).cutZ tri_2_1810 <|
  (goodL setting half 18 15 _).cutZ tri_2_1811 <|
  (goodL setting half 18 15 _).cutZ tri_2_1812 <|
  (goodL setting half 18 15 _).cutZ tri_2_1813 <|
  (goodL setting half 18 15 _).cutZ tri_2_1814 <|
  (goodL setting half 18 15 _).cutZ tri_2_1815 <|
  (goodL setting half 18 15 _).cutZ tri_2_1816 <|
  (goodL setting half 18 15 _).cutZ tri_2_1817 <|
  (goodL setting half 18 15 _).cutZ tri_2_1818 <|
  (goodL setting half 18 15 _).cutZ tri_2_1819 <|
  (goodL setting half 18 15 _).cutZ tri_2_1820 <|
  (goodL setting half 18 15 _).cutZ tri_2_1821 <|
  (goodL setting half 18 15 _).cutZ tri_2_1822 <|
  (goodL setting half 18 15 _).cutZ tri_2_1823 <|
  (goodL setting half 18 15 _).cutZ tri_2_1824 <|
  (goodL setting half 18 15 _).cutZ tri_2_1825 <|
  (goodL setting half 18 15 _).cutZ tri_2_1826 <|
  (goodL setting half 18 15 _).cutZ tri_2_1827 <|
  (goodL setting half 18 15 _).cutZ tri_2_1828 <|
  (goodL setting half 18 15 _).cutZ tri_2_1829 <|
  (goodL setting half 18 15 _).cutZ tri_2_1830 <|
  (goodL setting half 18 15 _).cutZ tri_2_1831 <|
  (goodL setting half 18 15 _).cutZ tri_2_1832 <|
  (goodL setting half 18 15 _).cutZ tri_2_1833 <|
  (goodL setting half 18 15 _).cutZ tri_2_1834 <|
  (goodL setting half 18 15 _).cutZ tri_2_1835 <|
  (goodL setting half 18 15 _).cutZ tri_2_1836 <|
  (goodL setting half 18 15 _).cutZ tri_2_1837 <|
  (goodL setting half 18 15 _).cutZ tri_2_1838 <|
  (goodL setting half 18 15 _).cutZ tri_2_1839 <|
  (goodL setting half 18 15 _).cutZ tri_2_1840 <|
  (goodL setting half 18 15 _).cutZ tri_2_1841 <|
  (goodL setting half 18 15 _).cutZ tri_2_1842 <|
  (goodL setting half 18 15 _).cutZ tri_2_1843 <|
  (goodL setting half 18 15 _).cutZ tri_2_1844 <|
  (goodL setting half 18 15 _).cutZ tri_2_1845 <|
  (goodL setting half 18 15 _).cutZ tri_2_1846 <|
  (goodL setting half 18 15 _).cutZ tri_2_1847 <|
  (goodL setting half 18 15 _).cutZ tri_2_1848 <|
  (goodL setting half 18 15 _).cutZ tri_2_1849 <|
  (goodL setting half 18 15 _).cutZ tri_2_1850 <|
  (goodL setting half 18 15 _).cutZ tri_2_1851 <|
  (goodL setting half 18 15 _).cutZ tri_2_1852 <|
  (goodL setting half 18 15 _).cutZ tri_2_1853 <|
  (goodL setting half 18 15 _).cutZ tri_2_1854 <|
  (goodL setting half 18 15 _).cutZ tri_2_1855 <|
  (goodL setting half 18 15 _).cutZ tri_2_1856 <|
  (goodL setting half 18 15 _).cutZ tri_2_1857 <|
  (goodL setting half 18 15 _).cutZ tri_2_1858 <|
  (goodL setting half 18 15 _).cutZ tri_2_1859 <|
  (goodL setting half 18 15 _).cutZ tri_2_1860 <|
  (goodL setting half 18 15 _).cutZ tri_2_1861 <|
  (goodL setting half 18 15 _).cutZ tri_2_1862 <|
  (goodL setting half 18 15 _).cutZ tri_2_1863 <|
  (goodL setting half 18 15 _).cutZ tri_2_1864 <|
  (goodL setting half 18 15 _).cutZ tri_2_1865 <|
  (goodL setting half 18 15 _).cutZ tri_2_1866 <|
  (goodL setting half 18 15 _).cutZ tri_2_1867 <|
  (goodL setting half 18 15 _).cutZ tri_2_1868 <|
  (goodL setting half 18 15 _).cutZ tri_2_1869 <|
  (goodL setting half 18 15 _).cutZ tri_2_1870 <|
  (goodL setting half 18 15 _).cutZ tri_2_1871 <|
  (goodL setting half 18 15 _).cutZ tri_2_1872 <|
  (goodL setting half 18 15 _).cutZ tri_2_1873 <|
  (goodL setting half 18 15 _).cutZ tri_2_1874 <|
  (goodL setting half 18 15 _).cutZ tri_2_1875 <|
  (goodL setting half 18 15 _).cutZ tri_2_1876 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_2_1877 <|
  (goodL setting half 18 15 _).pointY (ways := []) (x := 8) tri_2_second_b8 <|
  (goodL setting half 18 15 _).cutY tri_2_1881 <|
  (goodL setting half 18 15 _).cutY tri_2_1882 <|
  (goodL setting half 18 15 _).cutY tri_2_1883 <|
  (goodL setting half 18 15 _).cutY tri_2_1884 <|
  (goodL setting half 18 15 _).cutY tri_2_1885 <|
  (goodL setting half 18 15 _).cutY tri_2_1886 <|
  (goodL setting half 18 15 _).cutY tri_2_1887 <|
  (goodL setting half 18 15 _).cutY tri_2_1888 <|
  (goodL setting half 18 15 _).cutY tri_2_1889 <|
  (goodL setting half 18 15 _).cutY tri_2_1890 <|
  (goodL setting half 18 15 _).cutY tri_2_1891 <|
  (goodL setting half 18 15 _).cutY tri_2_1892 <|
  (goodL setting half 18 15 _).cutY tri_2_1893 <|
  (goodL setting half 18 15 _).cutY tri_2_1894 <|
  (goodL setting half 18 15 _).cutY tri_2_1895 <|
  (goodL setting half 18 15 _).cutY tri_2_1896 <|
  (goodL setting half 18 15 _).cutY tri_2_1897 <|
  (goodL setting half 18 15 _).cutY tri_2_1898 <|
  (goodL setting half 18 15 _).cutY tri_2_1899 <|
  (goodL setting half 18 15 _).cutY tri_2_1900 <|
  (goodL setting half 18 15 _).cutY tri_2_1901 <|
  (goodL setting half 18 15 _).cutY tri_2_1902 <|
  (goodL setting half 18 15 _).cutY tri_2_1903 <|
  (goodL setting half 18 15 _).cutY tri_2_1904 <|
  (goodL setting half 18 15 _).cutY tri_2_1905 <|
  (goodL setting half 18 15 _).cutY tri_2_1906 <|
  ColdY.none
theorem tri_2 : TriangleDead 33 15 [] 0 :=
  (fitL setting half 18 33).cut tri_2_1 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_2_dead <|
  (fitL setting half 18 33).cut tri_2_22 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_4_dead <|
  (fitL setting half 18 33).cut tri_2_44 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_7_dead <|
  (fitL setting half 18 33).cut tri_2_61 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_10_dead <|
  (fitL setting half 18 33).cut tri_2_83 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_14_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_15_dead <|
  (fitL setting half 18 33).cut tri_2_127 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_18_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_19_dead <|
  (fitL setting half 18 33).cut tri_2_159 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_23_dead <|
  (fitL setting half 18 33).cut tri_2_180 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_26_dead <|
  (fitL setting half 18 33).cut tri_2_196 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_29_dead <|
  (fitL setting half 18 33).cut tri_2_220 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_31_dead <|
  (fitL setting half 18 33).cut tri_2_240 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_34_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_35_dead <|
  (fitL setting half 18 33).cut tri_2_276 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_38_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_39_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_40_dead <|
  (fitL setting half 18 33).cut tri_2_321 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_44_dead <|
  (fitL setting half 18 33).cut tri_2_343 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_51_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_52_dead <|
  (fitL setting half 18 33).cut tri_2_384 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_64_dead <|
  (fitL setting half 18 33).cut tri_2_400 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_68_dead <|
  (fitL setting half 18 33).cut tri_2_415 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_71_dead <|
  (fitL setting half 18 33).cut tri_2_430 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_73_dead <|
  (fitL setting half 18 33).cut tri_2_448 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_83_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_84_dead <|
  (fitL setting half 18 33).cut tri_2_482 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_86_dead <|
  (fitL setting half 18 33).cut tri_2_495 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_96_dead <|
  (fitL setting half 18 33).cut tri_2_520 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_101_dead <|
  (fitL setting half 18 33).cut tri_2_544 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_104_dead <|
  (fitL setting half 18 33).cut tri_2_564 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_106_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_107_dead <|
  (fitL setting half 18 33).cut tri_2_602 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_111_dead <|
  (fitL setting half 18 33).cut tri_2_615 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_114_dead <|
  (fitL setting half 18 33).cut tri_2_631 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_122_dead <|
  (fitL setting half 18 33).cut tri_2_643 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_124_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_125_dead <|
  (fitL setting half 18 33).cut tri_2_670 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_133_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_134_dead <|
  (fitL setting half 18 33).cut tri_2_693 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_138_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_139_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_140_dead <|
  (fitL setting half 18 33).cut tri_2_738 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_144_dead <|
  (fitL setting half 18 33).cut tri_2_756 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_147_dead <|
  (fitL setting half 18 33).cut tri_2_769 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_155_dead <|
  (fitL setting half 18 33).cut tri_2_784 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_167_dead <|
  (fitL setting half 18 33).cut tri_2_803 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_169_dead <|
  (fitL setting half 18 33).cut tri_2_814 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_171_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_172_dead <|
  (fitL setting half 18 33).cut tri_2_842 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_180_dead <|
  (fitL setting half 18 33).cut tri_2_857 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_184_dead <|
  (fitL setting half 18 33).cut tri_2_872 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_188_dead <|
  (fitL setting half 18 33).cut tri_2_883 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_196_dead <|
  (fitL setting half 18 33).cut tri_2_907 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_204_dead <|
  (fitL setting half 18 33).cut tri_2_915 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_212_dead <|
  (fitL setting half 18 33).cut tri_2_927 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_215_dead <|
  (fitL setting half 18 33).cut tri_2_940 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_217_dead <|
  (fitL setting half 18 33).cut tri_2_951 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_219_dead <|
  (fitL setting half 18 33).cut tri_2_963 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_227_dead <|
  (fitL setting half 18 33).cut tri_2_977 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_237_dead <|
  (fitL setting half 18 33).cut tri_2_988 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_248_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_249_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_250_dead <|
  (fitL setting half 18 33).cut tri_2_1016 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_259_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_260_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_261_dead <|
  (fitL setting half 18 33).cut tri_2_1047 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_263_dead <|
  (fitL setting half 18 33).cut tri_2_1058 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_270_dead <|
  (fitL setting half 18 33).cut tri_2_1069 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_281_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_282_dead <|
  (fitL setting half 18 33).cut tri_2_1087 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_287_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_288_dead <|
  (fitL setting half 18 33).cut tri_2_1113 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_291_dead <|
  (fitL setting half 18 33).cut tri_2_1129 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_293_dead <|
  (fitL setting half 18 33).cut tri_2_1141 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_296_dead <|
  (fitL setting half 18 33).cut tri_2_1155 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_305_dead <|
  (fitL setting half 18 33).cut tri_2_1164 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_312_dead <|
  (fitL setting half 18 33).cut tri_2_1173 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_314_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_315_dead <|
  (fitL setting half 18 33).cut tri_2_1196 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_321_dead <|
  (fitL setting half 18 33).cut tri_2_1206 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_334_dead <|
  (fitL setting half 18 33).cut tri_2_1216 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_338_dead <|
  (fitL setting half 18 33).cut tri_2_1228 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_345_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_346_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_347_dead <|
  (fitL setting half 18 33).cut tri_2_1259 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_352_dead <|
  (fitL setting half 18 33).cut tri_2_1264 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_361_dead <|
  (fitL setting half 18 33).cut tri_2_1275 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_366_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_367_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_368_dead <|
  (fitL setting half 18 33).cut tri_2_1294 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_375_dead <|
  (fitL setting half 18 33).cut tri_2_1299 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_379_dead <|
  (fitL setting half 18 33).cut tri_2_1305 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_392_dead <|
  (fitL setting half 18 33).cut tri_2_1313 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_398_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_399_dead <|
  (fitL setting half 18 33).cut tri_2_1332 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_401_dead <|
  (fitL setting half 18 33).cut tri_2_1341 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_408_dead <|
  (fitL setting half 18 33).cut tri_2_1353 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_417_dead <|
  (fitL setting half 18 33).cut tri_2_1361 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_420_dead <|
  (fitL setting half 18 33).cut tri_2_1366 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_422_dead <|
  (fitL setting half 18 33).cut tri_2_1373 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_425_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_426_dead <|
  (fitL setting half 18 33).cut tri_2_1389 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_431_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_432_dead <|
  (fitL setting half 18 33).cut tri_2_1403 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_443_dead <|
  (fitL setting half 18 33).cut tri_2_1410 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_450_dead <|
  (fitL setting half 18 33).cut tri_2_1419 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_452_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_453_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_454_dead <|
  (fitL setting half 18 33).cut tri_2_1441 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_463_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_464_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_465_dead <|
  (fitL setting half 18 33).cut tri_2_1459 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_476_dead <|
  (fitL setting half 18 33).cut tri_2_1465 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_486_dead <|
  (fitL setting half 18 33).cut tri_2_1471 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_494_dead <|
  (fitL setting half 18 33).cut tri_2_1478 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_496_dead <|
  (fitL setting half 18 33).cut tri_2_1484 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_498_dead <|
  (fitL setting half 18 33).cut tri_2_1493 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_501_dead <|
  (fitL setting half 18 33).cut tri_2_1501 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_509_dead <|
  (fitL setting half 18 33).cut tri_2_1507 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_517_dead <|
  (fitL setting half 18 33).cut tri_2_1513 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_525_dead <|
  (fitL setting half 18 33).cut tri_2_1523 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_529_dead <|
  (fitL setting half 18 33).cut tri_2_1529 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_533_dead <|
  (fitL setting half 18 33).cut tri_2_1536 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_540_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_541_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_542_dead <|
  (fitL setting half 18 33).cut tri_2_1555 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_544_dead <|
  (fitL setting half 18 33).cut tri_2_1559 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_546_dead <|
  (fitL setting half 18 33).cut tri_2_1566 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_558_dead <|
  (fitL setting half 18 33).cut tri_2_1572 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_566_dead <|
  (fitL setting half 18 33).cut tri_2_1579 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_569_dead <|
  (fitL setting half 18 33).cut tri_2_1585 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_573_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_574_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_575_dead <|
  (fitL setting half 18 33).cut tri_2_1602 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_579_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_580_dead <|
  (fitL setting half 18 33).cut tri_2_1614 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_588_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_589_dead <|
  (fitL setting half 18 33).cut tri_2_1626 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_591_dead <|
  (fitL setting half 18 33).cut tri_2_1633 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_599_dead <|
  (fitL setting half 18 33).cut tri_2_1638 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_602_dead <|
  (fitL setting half 18 33).cut tri_2_1645 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_605_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_606_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_607_dead <|
  (fitL setting half 18 33).cut tri_2_1660 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_609_dead <|
  (fitL setting half 18 33).cut tri_2_1665 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_612_dead <|
  (fitL setting half 18 33).cut tri_2_1670 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_627_dead <|
  (fitL setting half 18 33).cut tri_2_1675 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_629_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_630_dead <|
  (fitL setting half 18 33).cut tri_2_1686 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_640_dead <|
  (fitL setting half 18 33).cut tri_2_1691 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_642_dead <|
  (fitL setting half 18 33).cut tri_2_1697 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_645_dead <|
  (fitL setting half 18 33).cut tri_2_1705 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_649_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_650_dead <|
  (fitL setting half 18 33).cut tri_2_1718 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_661_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_662_dead <|
  (fitL setting half 18 33).cut tri_2_1730 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_673_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_674_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_675_dead <|
  (fitL setting half 18 33).cut tri_2_1746 <|
  (fitL setting half 18 33).point (path := []) tri_2_at_678_dead <|
  (fitL setting half 18 33).point (path := []) tri_2_at_679_dead <|
  openL setting tri_2_second

end Copies.Q1361
