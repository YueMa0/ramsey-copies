/- q = 1361: the pieces put together, part 1 of 15. -/
import RamseyCopies.Q1361.S001
import RamseyCopies.Q1361.S002
import RamseyCopies.Q1361.S003
import RamseyCopies.Q1361.S004
import RamseyCopies.Q1361.S005
import RamseyCopies.Q1361.S006
import RamseyCopies.Q1361.S007
import RamseyCopies.Q1361.S008
import RamseyCopies.Q1361.S009
import RamseyCopies.Q1361.S010
import RamseyCopies.Q1361.S011
import RamseyCopies.Q1361.S012

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 300 steps

theorem tri_0_at_1_second : SecondDead (triangleB 108 14 [1]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_42 <|
  (goodL setting half 18 14 _).cutZ tri_0_43 <|
  (goodL setting half 18 14 _).cutZ tri_0_44 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_45 <|
  ColdY.none
theorem tri_0_at_1_dead : TriangleDead 108 14 [1] 0 :=
  (fitL setting half 18 108).cut tri_0_2 <|
  (fitL setting half 18 108).cut tri_0_3 <|
  (fitL setting half 18 108).cut tri_0_4 <|
  (fitL setting half 18 108).cut tri_0_5 <|
  (fitL setting half 18 108).cut tri_0_6 <|
  (fitL setting half 18 108).cut tri_0_7 <|
  (fitL setting half 18 108).cut tri_0_8 <|
  (fitL setting half 18 108).cut tri_0_9 <|
  (fitL setting half 18 108).cut tri_0_10 <|
  (fitL setting half 18 108).cut tri_0_11 <|
  (fitL setting half 18 108).cut tri_0_12 <|
  (fitL setting half 18 108).cut tri_0_13 <|
  (fitL setting half 18 108).cut tri_0_14 <|
  (fitL setting half 18 108).cut tri_0_15 <|
  (fitL setting half 18 108).cut tri_0_16 <|
  (fitL setting half 18 108).cut tri_0_17 <|
  (fitL setting half 18 108).cut tri_0_18 <|
  (fitL setting half 18 108).cut tri_0_19 <|
  (fitL setting half 18 108).cut tri_0_20 <|
  (fitL setting half 18 108).cut tri_0_21 <|
  (fitL setting half 18 108).cut tri_0_22 <|
  (fitL setting half 18 108).cut tri_0_23 <|
  (fitL setting half 18 108).cut tri_0_24 <|
  (fitL setting half 18 108).cut tri_0_25 <|
  (fitL setting half 18 108).cut tri_0_26 <|
  (fitL setting half 18 108).cut tri_0_27 <|
  (fitL setting half 18 108).cut tri_0_28 <|
  (fitL setting half 18 108).cut tri_0_29 <|
  (fitL setting half 18 108).cut tri_0_30 <|
  (fitL setting half 18 108).cut tri_0_31 <|
  (fitL setting half 18 108).cut tri_0_32 <|
  (fitL setting half 18 108).cut tri_0_33 <|
  (fitL setting half 18 108).cut tri_0_34 <|
  (fitL setting half 18 108).cut tri_0_35 <|
  (fitL setting half 18 108).cut tri_0_36 <|
  (fitL setting half 18 108).cut tri_0_37 <|
  (fitL setting half 18 108).cut tri_0_38 <|
  (fitL setting half 18 108).cut tri_0_39 <|
  (fitL setting half 18 108).cut tri_0_40 <|
  (fitL setting half 18 108).cut tri_0_41 <|
  openL setting tri_0_at_1_second
theorem tri_0_at_2_second : SecondDead (triangleB 108 14 [2]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_81 <|
  (goodL setting half 18 14 _).cutZ tri_0_82 <|
  (goodL setting half 18 14 _).cutZ tri_0_83 <|
  (goodL setting half 18 14 _).cutZ tri_0_84 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_85 <|
  ColdY.none
theorem tri_0_at_2_dead : TriangleDead 108 14 [2] 0 :=
  (fitL setting half 18 108).cut tri_0_46 <|
  (fitL setting half 18 108).cut tri_0_47 <|
  (fitL setting half 18 108).cut tri_0_48 <|
  (fitL setting half 18 108).cut tri_0_49 <|
  (fitL setting half 18 108).cut tri_0_50 <|
  (fitL setting half 18 108).cut tri_0_51 <|
  (fitL setting half 18 108).cut tri_0_52 <|
  (fitL setting half 18 108).cut tri_0_53 <|
  (fitL setting half 18 108).cut tri_0_54 <|
  (fitL setting half 18 108).cut tri_0_55 <|
  (fitL setting half 18 108).cut tri_0_56 <|
  (fitL setting half 18 108).cut tri_0_57 <|
  (fitL setting half 18 108).cut tri_0_58 <|
  (fitL setting half 18 108).cut tri_0_59 <|
  (fitL setting half 18 108).cut tri_0_60 <|
  (fitL setting half 18 108).cut tri_0_61 <|
  (fitL setting half 18 108).cut tri_0_62 <|
  (fitL setting half 18 108).cut tri_0_63 <|
  (fitL setting half 18 108).cut tri_0_64 <|
  (fitL setting half 18 108).cut tri_0_65 <|
  (fitL setting half 18 108).cut tri_0_66 <|
  (fitL setting half 18 108).cut tri_0_67 <|
  (fitL setting half 18 108).cut tri_0_68 <|
  (fitL setting half 18 108).cut tri_0_69 <|
  (fitL setting half 18 108).cut tri_0_70 <|
  (fitL setting half 18 108).cut tri_0_71 <|
  (fitL setting half 18 108).cut tri_0_72 <|
  (fitL setting half 18 108).cut tri_0_73 <|
  (fitL setting half 18 108).cut tri_0_74 <|
  (fitL setting half 18 108).cut tri_0_75 <|
  (fitL setting half 18 108).cut tri_0_76 <|
  (fitL setting half 18 108).cut tri_0_77 <|
  (fitL setting half 18 108).cut tri_0_78 <|
  (fitL setting half 18 108).cut tri_0_79 <|
  (fitL setting half 18 108).cut tri_0_80 <|
  openL setting tri_0_at_2_second
theorem tri_0_at_4_second : SecondDead (triangleB 108 14 [4]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_113 <|
  (goodL setting half 18 14 _).cutZ tri_0_114 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_115 <|
  ColdY.none
theorem tri_0_at_4_dead : TriangleDead 108 14 [4] 0 :=
  (fitL setting half 18 108).cut tri_0_87 <|
  (fitL setting half 18 108).cut tri_0_88 <|
  (fitL setting half 18 108).cut tri_0_89 <|
  (fitL setting half 18 108).cut tri_0_90 <|
  (fitL setting half 18 108).cut tri_0_91 <|
  (fitL setting half 18 108).cut tri_0_92 <|
  (fitL setting half 18 108).cut tri_0_93 <|
  (fitL setting half 18 108).cut tri_0_94 <|
  (fitL setting half 18 108).cut tri_0_95 <|
  (fitL setting half 18 108).cut tri_0_96 <|
  (fitL setting half 18 108).cut tri_0_97 <|
  (fitL setting half 18 108).cut tri_0_98 <|
  (fitL setting half 18 108).cut tri_0_99 <|
  (fitL setting half 18 108).cut tri_0_100 <|
  (fitL setting half 18 108).cut tri_0_101 <|
  (fitL setting half 18 108).cut tri_0_102 <|
  (fitL setting half 18 108).cut tri_0_103 <|
  (fitL setting half 18 108).cut tri_0_104 <|
  (fitL setting half 18 108).cut tri_0_105 <|
  (fitL setting half 18 108).cut tri_0_106 <|
  (fitL setting half 18 108).cut tri_0_107 <|
  (fitL setting half 18 108).cut tri_0_108 <|
  (fitL setting half 18 108).cut tri_0_109 <|
  (fitL setting half 18 108).cut tri_0_110 <|
  (fitL setting half 18 108).cut tri_0_111 <|
  (fitL setting half 18 108).cut tri_0_112 <|
  openL setting tri_0_at_4_second
theorem tri_0_at_6_second : SecondDead (triangleB 108 14 [6]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_162 <|
  (goodL setting half 18 14 _).cutZ tri_0_163 <|
  (goodL setting half 18 14 _).cutZ tri_0_164 <|
  (goodL setting half 18 14 _).cutZ tri_0_165 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_166 <|
  ColdY.none
theorem tri_0_at_6_dead : TriangleDead 108 14 [6] 0 :=
  (fitL setting half 18 108).cut tri_0_117 <|
  (fitL setting half 18 108).cut tri_0_118 <|
  (fitL setting half 18 108).cut tri_0_119 <|
  (fitL setting half 18 108).cut tri_0_120 <|
  (fitL setting half 18 108).cut tri_0_121 <|
  (fitL setting half 18 108).cut tri_0_122 <|
  (fitL setting half 18 108).cut tri_0_123 <|
  (fitL setting half 18 108).cut tri_0_124 <|
  (fitL setting half 18 108).cut tri_0_125 <|
  (fitL setting half 18 108).cut tri_0_126 <|
  (fitL setting half 18 108).cut tri_0_127 <|
  (fitL setting half 18 108).cut tri_0_128 <|
  (fitL setting half 18 108).cut tri_0_129 <|
  (fitL setting half 18 108).cut tri_0_130 <|
  (fitL setting half 18 108).cut tri_0_131 <|
  (fitL setting half 18 108).cut tri_0_132 <|
  (fitL setting half 18 108).cut tri_0_133 <|
  (fitL setting half 18 108).cut tri_0_134 <|
  (fitL setting half 18 108).cut tri_0_135 <|
  (fitL setting half 18 108).cut tri_0_136 <|
  (fitL setting half 18 108).cut tri_0_137 <|
  (fitL setting half 18 108).cut tri_0_138 <|
  (fitL setting half 18 108).cut tri_0_139 <|
  (fitL setting half 18 108).cut tri_0_140 <|
  (fitL setting half 18 108).cut tri_0_141 <|
  (fitL setting half 18 108).cut tri_0_142 <|
  (fitL setting half 18 108).cut tri_0_143 <|
  (fitL setting half 18 108).cut tri_0_144 <|
  (fitL setting half 18 108).cut tri_0_145 <|
  (fitL setting half 18 108).cut tri_0_146 <|
  (fitL setting half 18 108).cut tri_0_147 <|
  (fitL setting half 18 108).cut tri_0_148 <|
  (fitL setting half 18 108).cut tri_0_149 <|
  (fitL setting half 18 108).cut tri_0_150 <|
  (fitL setting half 18 108).cut tri_0_151 <|
  (fitL setting half 18 108).cut tri_0_152 <|
  (fitL setting half 18 108).cut tri_0_153 <|
  (fitL setting half 18 108).cut tri_0_154 <|
  (fitL setting half 18 108).cut tri_0_155 <|
  (fitL setting half 18 108).cut tri_0_156 <|
  (fitL setting half 18 108).cut tri_0_157 <|
  (fitL setting half 18 108).cut tri_0_158 <|
  (fitL setting half 18 108).cut tri_0_159 <|
  (fitL setting half 18 108).cut tri_0_160 <|
  (fitL setting half 18 108).cut tri_0_161 <|
  openL setting tri_0_at_6_second
theorem tri_0_at_7_second : SecondDead (triangleB 108 14 [7]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_194 <|
  (goodL setting half 18 14 _).cutZ tri_0_195 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_196 <|
  ColdY.none
theorem tri_0_at_7_dead : TriangleDead 108 14 [7] 0 :=
  (fitL setting half 18 108).cut tri_0_167 <|
  (fitL setting half 18 108).cut tri_0_168 <|
  (fitL setting half 18 108).cut tri_0_169 <|
  (fitL setting half 18 108).cut tri_0_170 <|
  (fitL setting half 18 108).cut tri_0_171 <|
  (fitL setting half 18 108).cut tri_0_172 <|
  (fitL setting half 18 108).cut tri_0_173 <|
  (fitL setting half 18 108).cut tri_0_174 <|
  (fitL setting half 18 108).cut tri_0_175 <|
  (fitL setting half 18 108).cut tri_0_176 <|
  (fitL setting half 18 108).cut tri_0_177 <|
  (fitL setting half 18 108).cut tri_0_178 <|
  (fitL setting half 18 108).cut tri_0_179 <|
  (fitL setting half 18 108).cut tri_0_180 <|
  (fitL setting half 18 108).cut tri_0_181 <|
  (fitL setting half 18 108).cut tri_0_182 <|
  (fitL setting half 18 108).cut tri_0_183 <|
  (fitL setting half 18 108).cut tri_0_184 <|
  (fitL setting half 18 108).cut tri_0_185 <|
  (fitL setting half 18 108).cut tri_0_186 <|
  (fitL setting half 18 108).cut tri_0_187 <|
  (fitL setting half 18 108).cut tri_0_188 <|
  (fitL setting half 18 108).cut tri_0_189 <|
  (fitL setting half 18 108).cut tri_0_190 <|
  (fitL setting half 18 108).cut tri_0_191 <|
  (fitL setting half 18 108).cut tri_0_192 <|
  (fitL setting half 18 108).cut tri_0_193 <|
  openL setting tri_0_at_7_second
theorem tri_0_at_12_dead : TriangleDead 108 14 [12] 0 :=
  (fitL setting half 18 108).cut tri_0_198 <|
  (fitL setting half 18 108).cut tri_0_199 <|
  (fitL setting half 18 108).cut tri_0_200 <|
  (fitL setting half 18 108).cut tri_0_201 <|
  (fitL setting half 18 108).cut tri_0_202 <|
  (fitL setting half 18 108).cut tri_0_203 <|
  (fitL setting half 18 108).cut tri_0_204 <|
  (fitL setting half 18 108).cut tri_0_205 <|
  (fitL setting half 18 108).cut tri_0_206 <|
  (fitL setting half 18 108).cut tri_0_207 <|
  (fitL setting half 18 108).cut tri_0_208 <|
  (fitL setting half 18 108).cut tri_0_209 <|
  (fitL setting half 18 108).cut tri_0_210 <|
  (fitL setting half 18 108).cut tri_0_211 <|
  (fitL setting half 18 108).cut tri_0_212 <|
  (fitL setting half 18 108).cut tri_0_213 <|
  (fitL setting half 18 108).cut tri_0_214 <|
  (fitL setting half 18 108).cut tri_0_215 <|
  (fitL setting half 18 108).cut tri_0_216 <|
  (fitL setting half 18 108).stop tri_0_217
theorem tri_0_at_16_second : SecondDead (triangleB 108 14 [16]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_246 <|
  (goodL setting half 18 14 _).cutZ tri_0_247 <|
  (goodL setting half 18 14 _).cutZ tri_0_248 <|
  (goodL setting half 18 14 _).cutZ tri_0_249 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_250 <|
  ColdY.none
theorem tri_0_at_16_dead : TriangleDead 108 14 [16] 0 :=
  (fitL setting half 18 108).cut tri_0_219 <|
  (fitL setting half 18 108).cut tri_0_220 <|
  (fitL setting half 18 108).cut tri_0_221 <|
  (fitL setting half 18 108).cut tri_0_222 <|
  (fitL setting half 18 108).cut tri_0_223 <|
  (fitL setting half 18 108).cut tri_0_224 <|
  (fitL setting half 18 108).cut tri_0_225 <|
  (fitL setting half 18 108).cut tri_0_226 <|
  (fitL setting half 18 108).cut tri_0_227 <|
  (fitL setting half 18 108).cut tri_0_228 <|
  (fitL setting half 18 108).cut tri_0_229 <|
  (fitL setting half 18 108).cut tri_0_230 <|
  (fitL setting half 18 108).cut tri_0_231 <|
  (fitL setting half 18 108).cut tri_0_232 <|
  (fitL setting half 18 108).cut tri_0_233 <|
  (fitL setting half 18 108).cut tri_0_234 <|
  (fitL setting half 18 108).cut tri_0_235 <|
  (fitL setting half 18 108).cut tri_0_236 <|
  (fitL setting half 18 108).cut tri_0_237 <|
  (fitL setting half 18 108).cut tri_0_238 <|
  (fitL setting half 18 108).cut tri_0_239 <|
  (fitL setting half 18 108).cut tri_0_240 <|
  (fitL setting half 18 108).cut tri_0_241 <|
  (fitL setting half 18 108).cut tri_0_242 <|
  (fitL setting half 18 108).cut tri_0_243 <|
  (fitL setting half 18 108).cut tri_0_244 <|
  (fitL setting half 18 108).cut tri_0_245 <|
  openL setting tri_0_at_16_second
theorem tri_0_at_18_second : SecondDead (triangleB 108 14 [18]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_285 <|
  (goodL setting half 18 14 _).cutZ tri_0_286 <|
  (goodL setting half 18 14 _).cutZ tri_0_287 <|
  (goodL setting half 18 14 _).cutZ tri_0_288 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_289 <|
  ColdY.none
theorem tri_0_at_18_dead : TriangleDead 108 14 [18] 0 :=
  (fitL setting half 18 108).cut tri_0_252 <|
  (fitL setting half 18 108).cut tri_0_253 <|
  (fitL setting half 18 108).cut tri_0_254 <|
  (fitL setting half 18 108).cut tri_0_255 <|
  (fitL setting half 18 108).cut tri_0_256 <|
  (fitL setting half 18 108).cut tri_0_257 <|
  (fitL setting half 18 108).cut tri_0_258 <|
  (fitL setting half 18 108).cut tri_0_259 <|
  (fitL setting half 18 108).cut tri_0_260 <|
  (fitL setting half 18 108).cut tri_0_261 <|
  (fitL setting half 18 108).cut tri_0_262 <|
  (fitL setting half 18 108).cut tri_0_263 <|
  (fitL setting half 18 108).cut tri_0_264 <|
  (fitL setting half 18 108).cut tri_0_265 <|
  (fitL setting half 18 108).cut tri_0_266 <|
  (fitL setting half 18 108).cut tri_0_267 <|
  (fitL setting half 18 108).cut tri_0_268 <|
  (fitL setting half 18 108).cut tri_0_269 <|
  (fitL setting half 18 108).cut tri_0_270 <|
  (fitL setting half 18 108).cut tri_0_271 <|
  (fitL setting half 18 108).cut tri_0_272 <|
  (fitL setting half 18 108).cut tri_0_273 <|
  (fitL setting half 18 108).cut tri_0_274 <|
  (fitL setting half 18 108).cut tri_0_275 <|
  (fitL setting half 18 108).cut tri_0_276 <|
  (fitL setting half 18 108).cut tri_0_277 <|
  (fitL setting half 18 108).cut tri_0_278 <|
  (fitL setting half 18 108).cut tri_0_279 <|
  (fitL setting half 18 108).cut tri_0_280 <|
  (fitL setting half 18 108).cut tri_0_281 <|
  (fitL setting half 18 108).cut tri_0_282 <|
  (fitL setting half 18 108).cut tri_0_283 <|
  (fitL setting half 18 108).cut tri_0_284 <|
  openL setting tri_0_at_18_second
theorem tri_0_at_19_second : SecondDead (triangleB 108 14 [19]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_322 <|
  (goodL setting half 18 14 _).cutZ tri_0_323 <|
  (goodL setting half 18 14 _).cutZ tri_0_324 <|
  (goodL setting half 18 14 _).cutZ tri_0_325 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_326 <|
  (goodL setting half 18 14 _).cutY tri_0_327 <|
  ColdY.none
theorem tri_0_at_19_dead : TriangleDead 108 14 [19] 0 :=
  (fitL setting half 18 108).cut tri_0_290 <|
  (fitL setting half 18 108).cut tri_0_291 <|
  (fitL setting half 18 108).cut tri_0_292 <|
  (fitL setting half 18 108).cut tri_0_293 <|
  (fitL setting half 18 108).cut tri_0_294 <|
  (fitL setting half 18 108).cut tri_0_295 <|
  (fitL setting half 18 108).cut tri_0_296 <|
  (fitL setting half 18 108).cut tri_0_297 <|
  (fitL setting half 18 108).cut tri_0_298 <|
  (fitL setting half 18 108).cut tri_0_299 <|
  (fitL setting half 18 108).cut tri_0_300 <|
  (fitL setting half 18 108).cut tri_0_301 <|
  (fitL setting half 18 108).cut tri_0_302 <|
  (fitL setting half 18 108).cut tri_0_303 <|
  (fitL setting half 18 108).cut tri_0_304 <|
  (fitL setting half 18 108).cut tri_0_305 <|
  (fitL setting half 18 108).cut tri_0_306 <|
  (fitL setting half 18 108).cut tri_0_307 <|
  (fitL setting half 18 108).cut tri_0_308 <|
  (fitL setting half 18 108).cut tri_0_309 <|
  (fitL setting half 18 108).cut tri_0_310 <|
  (fitL setting half 18 108).cut tri_0_311 <|
  (fitL setting half 18 108).cut tri_0_312 <|
  (fitL setting half 18 108).cut tri_0_313 <|
  (fitL setting half 18 108).cut tri_0_314 <|
  (fitL setting half 18 108).cut tri_0_315 <|
  (fitL setting half 18 108).cut tri_0_316 <|
  (fitL setting half 18 108).cut tri_0_317 <|
  (fitL setting half 18 108).cut tri_0_318 <|
  (fitL setting half 18 108).cut tri_0_319 <|
  (fitL setting half 18 108).cut tri_0_320 <|
  (fitL setting half 18 108).cut tri_0_321 <|
  openL setting tri_0_at_19_second
theorem tri_0_at_24_second : SecondDead (triangleB 108 14 [24]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_360 <|
  (goodL setting half 18 14 _).cutZ tri_0_361 <|
  (goodL setting half 18 14 _).cutZ tri_0_362 <|
  (goodL setting half 18 14 _).cutZ tri_0_363 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_364 <|
  ColdY.none
theorem tri_0_at_24_dead : TriangleDead 108 14 [24] 0 :=
  (fitL setting half 18 108).cut tri_0_329 <|
  (fitL setting half 18 108).cut tri_0_330 <|
  (fitL setting half 18 108).cut tri_0_331 <|
  (fitL setting half 18 108).cut tri_0_332 <|
  (fitL setting half 18 108).cut tri_0_333 <|
  (fitL setting half 18 108).cut tri_0_334 <|
  (fitL setting half 18 108).cut tri_0_335 <|
  (fitL setting half 18 108).cut tri_0_336 <|
  (fitL setting half 18 108).cut tri_0_337 <|
  (fitL setting half 18 108).cut tri_0_338 <|
  (fitL setting half 18 108).cut tri_0_339 <|
  (fitL setting half 18 108).cut tri_0_340 <|
  (fitL setting half 18 108).cut tri_0_341 <|
  (fitL setting half 18 108).cut tri_0_342 <|
  (fitL setting half 18 108).cut tri_0_343 <|
  (fitL setting half 18 108).cut tri_0_344 <|
  (fitL setting half 18 108).cut tri_0_345 <|
  (fitL setting half 18 108).cut tri_0_346 <|
  (fitL setting half 18 108).cut tri_0_347 <|
  (fitL setting half 18 108).cut tri_0_348 <|
  (fitL setting half 18 108).cut tri_0_349 <|
  (fitL setting half 18 108).cut tri_0_350 <|
  (fitL setting half 18 108).cut tri_0_351 <|
  (fitL setting half 18 108).cut tri_0_352 <|
  (fitL setting half 18 108).cut tri_0_353 <|
  (fitL setting half 18 108).cut tri_0_354 <|
  (fitL setting half 18 108).cut tri_0_355 <|
  (fitL setting half 18 108).cut tri_0_356 <|
  (fitL setting half 18 108).cut tri_0_357 <|
  (fitL setting half 18 108).cut tri_0_358 <|
  (fitL setting half 18 108).cut tri_0_359 <|
  openL setting tri_0_at_24_second
theorem tri_0_at_25_second : SecondDead (triangleB 108 14 [25]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_400 <|
  (goodL setting half 18 14 _).cutZ tri_0_401 <|
  (goodL setting half 18 14 _).cutZ tri_0_402 <|
  (goodL setting half 18 14 _).cutZ tri_0_403 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_404 <|
  ColdY.none
theorem tri_0_at_25_dead : TriangleDead 108 14 [25] 0 :=
  (fitL setting half 18 108).cut tri_0_365 <|
  (fitL setting half 18 108).cut tri_0_366 <|
  (fitL setting half 18 108).cut tri_0_367 <|
  (fitL setting half 18 108).cut tri_0_368 <|
  (fitL setting half 18 108).cut tri_0_369 <|
  (fitL setting half 18 108).cut tri_0_370 <|
  (fitL setting half 18 108).cut tri_0_371 <|
  (fitL setting half 18 108).cut tri_0_372 <|
  (fitL setting half 18 108).cut tri_0_373 <|
  (fitL setting half 18 108).cut tri_0_374 <|
  (fitL setting half 18 108).cut tri_0_375 <|
  (fitL setting half 18 108).cut tri_0_376 <|
  (fitL setting half 18 108).cut tri_0_377 <|
  (fitL setting half 18 108).cut tri_0_378 <|
  (fitL setting half 18 108).cut tri_0_379 <|
  (fitL setting half 18 108).cut tri_0_380 <|
  (fitL setting half 18 108).cut tri_0_381 <|
  (fitL setting half 18 108).cut tri_0_382 <|
  (fitL setting half 18 108).cut tri_0_383 <|
  (fitL setting half 18 108).cut tri_0_384 <|
  (fitL setting half 18 108).cut tri_0_385 <|
  (fitL setting half 18 108).cut tri_0_386 <|
  (fitL setting half 18 108).cut tri_0_387 <|
  (fitL setting half 18 108).cut tri_0_388 <|
  (fitL setting half 18 108).cut tri_0_389 <|
  (fitL setting half 18 108).cut tri_0_390 <|
  (fitL setting half 18 108).cut tri_0_391 <|
  (fitL setting half 18 108).cut tri_0_392 <|
  (fitL setting half 18 108).cut tri_0_393 <|
  (fitL setting half 18 108).cut tri_0_394 <|
  (fitL setting half 18 108).cut tri_0_395 <|
  (fitL setting half 18 108).cut tri_0_396 <|
  (fitL setting half 18 108).cut tri_0_397 <|
  (fitL setting half 18 108).cut tri_0_398 <|
  (fitL setting half 18 108).cut tri_0_399 <|
  openL setting tri_0_at_25_second
theorem tri_0_at_30_second : SecondDead (triangleB 108 14 [30]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_432 <|
  (goodL setting half 18 14 _).cutZ tri_0_433 <|
  (goodL setting half 18 14 _).cutZ tri_0_434 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_435 <|
  ColdY.none
theorem tri_0_at_30_dead : TriangleDead 108 14 [30] 0 :=
  (fitL setting half 18 108).cut tri_0_406 <|
  (fitL setting half 18 108).cut tri_0_407 <|
  (fitL setting half 18 108).cut tri_0_408 <|
  (fitL setting half 18 108).cut tri_0_409 <|
  (fitL setting half 18 108).cut tri_0_410 <|
  (fitL setting half 18 108).cut tri_0_411 <|
  (fitL setting half 18 108).cut tri_0_412 <|
  (fitL setting half 18 108).cut tri_0_413 <|
  (fitL setting half 18 108).cut tri_0_414 <|
  (fitL setting half 18 108).cut tri_0_415 <|
  (fitL setting half 18 108).cut tri_0_416 <|
  (fitL setting half 18 108).cut tri_0_417 <|
  (fitL setting half 18 108).cut tri_0_418 <|
  (fitL setting half 18 108).cut tri_0_419 <|
  (fitL setting half 18 108).cut tri_0_420 <|
  (fitL setting half 18 108).cut tri_0_421 <|
  (fitL setting half 18 108).cut tri_0_422 <|
  (fitL setting half 18 108).cut tri_0_423 <|
  (fitL setting half 18 108).cut tri_0_424 <|
  (fitL setting half 18 108).cut tri_0_425 <|
  (fitL setting half 18 108).cut tri_0_426 <|
  (fitL setting half 18 108).cut tri_0_427 <|
  (fitL setting half 18 108).cut tri_0_428 <|
  (fitL setting half 18 108).cut tri_0_429 <|
  (fitL setting half 18 108).cut tri_0_430 <|
  (fitL setting half 18 108).cut tri_0_431 <|
  openL setting tri_0_at_30_second
theorem tri_0_at_33_second : SecondDead (triangleB 108 14 [33]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_470 <|
  (goodL setting half 18 14 _).cutZ tri_0_471 <|
  (goodL setting half 18 14 _).cutZ tri_0_472 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_473 <|
  ColdY.none
theorem tri_0_at_33_dead : TriangleDead 108 14 [33] 0 :=
  (fitL setting half 18 108).cut tri_0_437 <|
  (fitL setting half 18 108).cut tri_0_438 <|
  (fitL setting half 18 108).cut tri_0_439 <|
  (fitL setting half 18 108).cut tri_0_440 <|
  (fitL setting half 18 108).cut tri_0_441 <|
  (fitL setting half 18 108).cut tri_0_442 <|
  (fitL setting half 18 108).cut tri_0_443 <|
  (fitL setting half 18 108).cut tri_0_444 <|
  (fitL setting half 18 108).cut tri_0_445 <|
  (fitL setting half 18 108).cut tri_0_446 <|
  (fitL setting half 18 108).cut tri_0_447 <|
  (fitL setting half 18 108).cut tri_0_448 <|
  (fitL setting half 18 108).cut tri_0_449 <|
  (fitL setting half 18 108).cut tri_0_450 <|
  (fitL setting half 18 108).cut tri_0_451 <|
  (fitL setting half 18 108).cut tri_0_452 <|
  (fitL setting half 18 108).cut tri_0_453 <|
  (fitL setting half 18 108).cut tri_0_454 <|
  (fitL setting half 18 108).cut tri_0_455 <|
  (fitL setting half 18 108).cut tri_0_456 <|
  (fitL setting half 18 108).cut tri_0_457 <|
  (fitL setting half 18 108).cut tri_0_458 <|
  (fitL setting half 18 108).cut tri_0_459 <|
  (fitL setting half 18 108).cut tri_0_460 <|
  (fitL setting half 18 108).cut tri_0_461 <|
  (fitL setting half 18 108).cut tri_0_462 <|
  (fitL setting half 18 108).cut tri_0_463 <|
  (fitL setting half 18 108).cut tri_0_464 <|
  (fitL setting half 18 108).cut tri_0_465 <|
  (fitL setting half 18 108).cut tri_0_466 <|
  (fitL setting half 18 108).cut tri_0_467 <|
  (fitL setting half 18 108).cut tri_0_468 <|
  (fitL setting half 18 108).cut tri_0_469 <|
  openL setting tri_0_at_33_second
theorem tri_0_at_34_second : SecondDead (triangleB 108 14 [34]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_513 <|
  (goodL setting half 18 14 _).cutZ tri_0_514 <|
  (goodL setting half 18 14 _).cutZ tri_0_515 <|
  (goodL setting half 18 14 _).cutZ tri_0_516 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_517 <|
  ColdY.none
theorem tri_0_at_34_dead : TriangleDead 108 14 [34] 0 :=
  (fitL setting half 18 108).cut tri_0_474 <|
  (fitL setting half 18 108).cut tri_0_475 <|
  (fitL setting half 18 108).cut tri_0_476 <|
  (fitL setting half 18 108).cut tri_0_477 <|
  (fitL setting half 18 108).cut tri_0_478 <|
  (fitL setting half 18 108).cut tri_0_479 <|
  (fitL setting half 18 108).cut tri_0_480 <|
  (fitL setting half 18 108).cut tri_0_481 <|
  (fitL setting half 18 108).cut tri_0_482 <|
  (fitL setting half 18 108).cut tri_0_483 <|
  (fitL setting half 18 108).cut tri_0_484 <|
  (fitL setting half 18 108).cut tri_0_485 <|
  (fitL setting half 18 108).cut tri_0_486 <|
  (fitL setting half 18 108).cut tri_0_487 <|
  (fitL setting half 18 108).cut tri_0_488 <|
  (fitL setting half 18 108).cut tri_0_489 <|
  (fitL setting half 18 108).cut tri_0_490 <|
  (fitL setting half 18 108).cut tri_0_491 <|
  (fitL setting half 18 108).cut tri_0_492 <|
  (fitL setting half 18 108).cut tri_0_493 <|
  (fitL setting half 18 108).cut tri_0_494 <|
  (fitL setting half 18 108).cut tri_0_495 <|
  (fitL setting half 18 108).cut tri_0_496 <|
  (fitL setting half 18 108).cut tri_0_497 <|
  (fitL setting half 18 108).cut tri_0_498 <|
  (fitL setting half 18 108).cut tri_0_499 <|
  (fitL setting half 18 108).cut tri_0_500 <|
  (fitL setting half 18 108).cut tri_0_501 <|
  (fitL setting half 18 108).cut tri_0_502 <|
  (fitL setting half 18 108).cut tri_0_503 <|
  (fitL setting half 18 108).cut tri_0_504 <|
  (fitL setting half 18 108).cut tri_0_505 <|
  (fitL setting half 18 108).cut tri_0_506 <|
  (fitL setting half 18 108).cut tri_0_507 <|
  (fitL setting half 18 108).cut tri_0_508 <|
  (fitL setting half 18 108).cut tri_0_509 <|
  (fitL setting half 18 108).cut tri_0_510 <|
  (fitL setting half 18 108).cut tri_0_511 <|
  (fitL setting half 18 108).cut tri_0_512 <|
  openL setting tri_0_at_34_second
theorem tri_0_at_35_second : SecondDead (triangleB 108 14 [35]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_549 <|
  (goodL setting half 18 14 _).cutZ tri_0_550 <|
  (goodL setting half 18 14 _).cutZ tri_0_551 <|
  (goodL setting half 18 14 _).cutZ tri_0_552 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_553 <|
  ColdY.none
theorem tri_0_at_35_dead : TriangleDead 108 14 [35] 0 :=
  (fitL setting half 18 108).cut tri_0_518 <|
  (fitL setting half 18 108).cut tri_0_519 <|
  (fitL setting half 18 108).cut tri_0_520 <|
  (fitL setting half 18 108).cut tri_0_521 <|
  (fitL setting half 18 108).cut tri_0_522 <|
  (fitL setting half 18 108).cut tri_0_523 <|
  (fitL setting half 18 108).cut tri_0_524 <|
  (fitL setting half 18 108).cut tri_0_525 <|
  (fitL setting half 18 108).cut tri_0_526 <|
  (fitL setting half 18 108).cut tri_0_527 <|
  (fitL setting half 18 108).cut tri_0_528 <|
  (fitL setting half 18 108).cut tri_0_529 <|
  (fitL setting half 18 108).cut tri_0_530 <|
  (fitL setting half 18 108).cut tri_0_531 <|
  (fitL setting half 18 108).cut tri_0_532 <|
  (fitL setting half 18 108).cut tri_0_533 <|
  (fitL setting half 18 108).cut tri_0_534 <|
  (fitL setting half 18 108).cut tri_0_535 <|
  (fitL setting half 18 108).cut tri_0_536 <|
  (fitL setting half 18 108).cut tri_0_537 <|
  (fitL setting half 18 108).cut tri_0_538 <|
  (fitL setting half 18 108).cut tri_0_539 <|
  (fitL setting half 18 108).cut tri_0_540 <|
  (fitL setting half 18 108).cut tri_0_541 <|
  (fitL setting half 18 108).cut tri_0_542 <|
  (fitL setting half 18 108).cut tri_0_543 <|
  (fitL setting half 18 108).cut tri_0_544 <|
  (fitL setting half 18 108).cut tri_0_545 <|
  (fitL setting half 18 108).cut tri_0_546 <|
  (fitL setting half 18 108).cut tri_0_547 <|
  (fitL setting half 18 108).cut tri_0_548 <|
  openL setting tri_0_at_35_second
theorem tri_0_at_38_second : SecondDead (triangleB 108 14 [38]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_586 <|
  (goodL setting half 18 14 _).cutZ tri_0_587 <|
  (goodL setting half 18 14 _).cutZ tri_0_588 <|
  (goodL setting half 18 14 _).cutZ tri_0_589 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_590 <|
  ColdY.none
theorem tri_0_at_38_dead : TriangleDead 108 14 [38] 0 :=
  (fitL setting half 18 108).cut tri_0_555 <|
  (fitL setting half 18 108).cut tri_0_556 <|
  (fitL setting half 18 108).cut tri_0_557 <|
  (fitL setting half 18 108).cut tri_0_558 <|
  (fitL setting half 18 108).cut tri_0_559 <|
  (fitL setting half 18 108).cut tri_0_560 <|
  (fitL setting half 18 108).cut tri_0_561 <|
  (fitL setting half 18 108).cut tri_0_562 <|
  (fitL setting half 18 108).cut tri_0_563 <|
  (fitL setting half 18 108).cut tri_0_564 <|
  (fitL setting half 18 108).cut tri_0_565 <|
  (fitL setting half 18 108).cut tri_0_566 <|
  (fitL setting half 18 108).cut tri_0_567 <|
  (fitL setting half 18 108).cut tri_0_568 <|
  (fitL setting half 18 108).cut tri_0_569 <|
  (fitL setting half 18 108).cut tri_0_570 <|
  (fitL setting half 18 108).cut tri_0_571 <|
  (fitL setting half 18 108).cut tri_0_572 <|
  (fitL setting half 18 108).cut tri_0_573 <|
  (fitL setting half 18 108).cut tri_0_574 <|
  (fitL setting half 18 108).cut tri_0_575 <|
  (fitL setting half 18 108).cut tri_0_576 <|
  (fitL setting half 18 108).cut tri_0_577 <|
  (fitL setting half 18 108).cut tri_0_578 <|
  (fitL setting half 18 108).cut tri_0_579 <|
  (fitL setting half 18 108).cut tri_0_580 <|
  (fitL setting half 18 108).cut tri_0_581 <|
  (fitL setting half 18 108).cut tri_0_582 <|
  (fitL setting half 18 108).cut tri_0_583 <|
  (fitL setting half 18 108).cut tri_0_584 <|
  (fitL setting half 18 108).cut tri_0_585 <|
  openL setting tri_0_at_38_second
theorem tri_0_at_40_second : SecondDead (triangleB 108 14 [40]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_625 <|
  (goodL setting half 18 14 _).cutZ tri_0_626 <|
  (goodL setting half 18 14 _).cutZ tri_0_627 <|
  (goodL setting half 18 14 _).cutZ tri_0_628 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_629 <|
  ColdY.none
theorem tri_0_at_40_dead : TriangleDead 108 14 [40] 0 :=
  (fitL setting half 18 108).cut tri_0_592 <|
  (fitL setting half 18 108).cut tri_0_593 <|
  (fitL setting half 18 108).cut tri_0_594 <|
  (fitL setting half 18 108).cut tri_0_595 <|
  (fitL setting half 18 108).cut tri_0_596 <|
  (fitL setting half 18 108).cut tri_0_597 <|
  (fitL setting half 18 108).cut tri_0_598 <|
  (fitL setting half 18 108).cut tri_0_599 <|
  (fitL setting half 18 108).cut tri_0_600 <|
  (fitL setting half 18 108).cut tri_0_601 <|
  (fitL setting half 18 108).cut tri_0_602 <|
  (fitL setting half 18 108).cut tri_0_603 <|
  (fitL setting half 18 108).cut tri_0_604 <|
  (fitL setting half 18 108).cut tri_0_605 <|
  (fitL setting half 18 108).cut tri_0_606 <|
  (fitL setting half 18 108).cut tri_0_607 <|
  (fitL setting half 18 108).cut tri_0_608 <|
  (fitL setting half 18 108).cut tri_0_609 <|
  (fitL setting half 18 108).cut tri_0_610 <|
  (fitL setting half 18 108).cut tri_0_611 <|
  (fitL setting half 18 108).cut tri_0_612 <|
  (fitL setting half 18 108).cut tri_0_613 <|
  (fitL setting half 18 108).cut tri_0_614 <|
  (fitL setting half 18 108).cut tri_0_615 <|
  (fitL setting half 18 108).cut tri_0_616 <|
  (fitL setting half 18 108).cut tri_0_617 <|
  (fitL setting half 18 108).cut tri_0_618 <|
  (fitL setting half 18 108).cut tri_0_619 <|
  (fitL setting half 18 108).cut tri_0_620 <|
  (fitL setting half 18 108).cut tri_0_621 <|
  (fitL setting half 18 108).cut tri_0_622 <|
  (fitL setting half 18 108).cut tri_0_623 <|
  (fitL setting half 18 108).cut tri_0_624 <|
  openL setting tri_0_at_40_second
theorem tri_0_at_44_second : SecondDead (triangleB 108 14 [44]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_664 <|
  (goodL setting half 18 14 _).cutZ tri_0_665 <|
  (goodL setting half 18 14 _).cutZ tri_0_666 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_667 <|
  ColdY.none
theorem tri_0_at_44_dead : TriangleDead 108 14 [44] 0 :=
  (fitL setting half 18 108).cut tri_0_631 <|
  (fitL setting half 18 108).cut tri_0_632 <|
  (fitL setting half 18 108).cut tri_0_633 <|
  (fitL setting half 18 108).cut tri_0_634 <|
  (fitL setting half 18 108).cut tri_0_635 <|
  (fitL setting half 18 108).cut tri_0_636 <|
  (fitL setting half 18 108).cut tri_0_637 <|
  (fitL setting half 18 108).cut tri_0_638 <|
  (fitL setting half 18 108).cut tri_0_639 <|
  (fitL setting half 18 108).cut tri_0_640 <|
  (fitL setting half 18 108).cut tri_0_641 <|
  (fitL setting half 18 108).cut tri_0_642 <|
  (fitL setting half 18 108).cut tri_0_643 <|
  (fitL setting half 18 108).cut tri_0_644 <|
  (fitL setting half 18 108).cut tri_0_645 <|
  (fitL setting half 18 108).cut tri_0_646 <|
  (fitL setting half 18 108).cut tri_0_647 <|
  (fitL setting half 18 108).cut tri_0_648 <|
  (fitL setting half 18 108).cut tri_0_649 <|
  (fitL setting half 18 108).cut tri_0_650 <|
  (fitL setting half 18 108).cut tri_0_651 <|
  (fitL setting half 18 108).cut tri_0_652 <|
  (fitL setting half 18 108).cut tri_0_653 <|
  (fitL setting half 18 108).cut tri_0_654 <|
  (fitL setting half 18 108).cut tri_0_655 <|
  (fitL setting half 18 108).cut tri_0_656 <|
  (fitL setting half 18 108).cut tri_0_657 <|
  (fitL setting half 18 108).cut tri_0_658 <|
  (fitL setting half 18 108).cut tri_0_659 <|
  (fitL setting half 18 108).cut tri_0_660 <|
  (fitL setting half 18 108).cut tri_0_661 <|
  (fitL setting half 18 108).cut tri_0_662 <|
  (fitL setting half 18 108).cut tri_0_663 <|
  openL setting tri_0_at_44_second
theorem tri_0_at_64_second : SecondDead (triangleB 108 14 [64]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_691 <|
  (goodL setting half 18 14 _).cutZ tri_0_692 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_693 <|
  ColdY.none
theorem tri_0_at_64_dead : TriangleDead 108 14 [64] 0 :=
  (fitL setting half 18 108).cut tri_0_669 <|
  (fitL setting half 18 108).cut tri_0_670 <|
  (fitL setting half 18 108).cut tri_0_671 <|
  (fitL setting half 18 108).cut tri_0_672 <|
  (fitL setting half 18 108).cut tri_0_673 <|
  (fitL setting half 18 108).cut tri_0_674 <|
  (fitL setting half 18 108).cut tri_0_675 <|
  (fitL setting half 18 108).cut tri_0_676 <|
  (fitL setting half 18 108).cut tri_0_677 <|
  (fitL setting half 18 108).cut tri_0_678 <|
  (fitL setting half 18 108).cut tri_0_679 <|
  (fitL setting half 18 108).cut tri_0_680 <|
  (fitL setting half 18 108).cut tri_0_681 <|
  (fitL setting half 18 108).cut tri_0_682 <|
  (fitL setting half 18 108).cut tri_0_683 <|
  (fitL setting half 18 108).cut tri_0_684 <|
  (fitL setting half 18 108).cut tri_0_685 <|
  (fitL setting half 18 108).cut tri_0_686 <|
  (fitL setting half 18 108).cut tri_0_687 <|
  (fitL setting half 18 108).cut tri_0_688 <|
  (fitL setting half 18 108).cut tri_0_689 <|
  (fitL setting half 18 108).cut tri_0_690 <|
  openL setting tri_0_at_64_second
theorem tri_0_at_68_second : SecondDead (triangleB 108 14 [68]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_722 <|
  (goodL setting half 18 14 _).cutZ tri_0_723 <|
  (goodL setting half 18 14 _).cutZ tri_0_724 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_725 <|
  ColdY.none
theorem tri_0_at_68_dead : TriangleDead 108 14 [68] 0 :=
  (fitL setting half 18 108).cut tri_0_695 <|
  (fitL setting half 18 108).cut tri_0_696 <|
  (fitL setting half 18 108).cut tri_0_697 <|
  (fitL setting half 18 108).cut tri_0_698 <|
  (fitL setting half 18 108).cut tri_0_699 <|
  (fitL setting half 18 108).cut tri_0_700 <|
  (fitL setting half 18 108).cut tri_0_701 <|
  (fitL setting half 18 108).cut tri_0_702 <|
  (fitL setting half 18 108).cut tri_0_703 <|
  (fitL setting half 18 108).cut tri_0_704 <|
  (fitL setting half 18 108).cut tri_0_705 <|
  (fitL setting half 18 108).cut tri_0_706 <|
  (fitL setting half 18 108).cut tri_0_707 <|
  (fitL setting half 18 108).cut tri_0_708 <|
  (fitL setting half 18 108).cut tri_0_709 <|
  (fitL setting half 18 108).cut tri_0_710 <|
  (fitL setting half 18 108).cut tri_0_711 <|
  (fitL setting half 18 108).cut tri_0_712 <|
  (fitL setting half 18 108).cut tri_0_713 <|
  (fitL setting half 18 108).cut tri_0_714 <|
  (fitL setting half 18 108).cut tri_0_715 <|
  (fitL setting half 18 108).cut tri_0_716 <|
  (fitL setting half 18 108).cut tri_0_717 <|
  (fitL setting half 18 108).cut tri_0_718 <|
  (fitL setting half 18 108).cut tri_0_719 <|
  (fitL setting half 18 108).cut tri_0_720 <|
  (fitL setting half 18 108).cut tri_0_721 <|
  openL setting tri_0_at_68_second
theorem tri_0_at_70_second : SecondDead (triangleB 108 14 [70]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_751 <|
  (goodL setting half 18 14 _).cutZ tri_0_752 <|
  (goodL setting half 18 14 _).cutZ tri_0_753 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_754 <|
  ColdY.none
theorem tri_0_at_70_dead : TriangleDead 108 14 [70] 0 :=
  (fitL setting half 18 108).cut tri_0_727 <|
  (fitL setting half 18 108).cut tri_0_728 <|
  (fitL setting half 18 108).cut tri_0_729 <|
  (fitL setting half 18 108).cut tri_0_730 <|
  (fitL setting half 18 108).cut tri_0_731 <|
  (fitL setting half 18 108).cut tri_0_732 <|
  (fitL setting half 18 108).cut tri_0_733 <|
  (fitL setting half 18 108).cut tri_0_734 <|
  (fitL setting half 18 108).cut tri_0_735 <|
  (fitL setting half 18 108).cut tri_0_736 <|
  (fitL setting half 18 108).cut tri_0_737 <|
  (fitL setting half 18 108).cut tri_0_738 <|
  (fitL setting half 18 108).cut tri_0_739 <|
  (fitL setting half 18 108).cut tri_0_740 <|
  (fitL setting half 18 108).cut tri_0_741 <|
  (fitL setting half 18 108).cut tri_0_742 <|
  (fitL setting half 18 108).cut tri_0_743 <|
  (fitL setting half 18 108).cut tri_0_744 <|
  (fitL setting half 18 108).cut tri_0_745 <|
  (fitL setting half 18 108).cut tri_0_746 <|
  (fitL setting half 18 108).cut tri_0_747 <|
  (fitL setting half 18 108).cut tri_0_748 <|
  (fitL setting half 18 108).cut tri_0_749 <|
  (fitL setting half 18 108).cut tri_0_750 <|
  openL setting tri_0_at_70_second
theorem tri_0_at_73_second : SecondDead (triangleB 108 14 [73]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_783 <|
  (goodL setting half 18 14 _).cutZ tri_0_784 <|
  (goodL setting half 18 14 _).cutZ tri_0_785 <|
  (goodL setting half 18 14 _).cutZ tri_0_786 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_787 <|
  ColdY.none
theorem tri_0_at_73_dead : TriangleDead 108 14 [73] 0 :=
  (fitL setting half 18 108).cut tri_0_756 <|
  (fitL setting half 18 108).cut tri_0_757 <|
  (fitL setting half 18 108).cut tri_0_758 <|
  (fitL setting half 18 108).cut tri_0_759 <|
  (fitL setting half 18 108).cut tri_0_760 <|
  (fitL setting half 18 108).cut tri_0_761 <|
  (fitL setting half 18 108).cut tri_0_762 <|
  (fitL setting half 18 108).cut tri_0_763 <|
  (fitL setting half 18 108).cut tri_0_764 <|
  (fitL setting half 18 108).cut tri_0_765 <|
  (fitL setting half 18 108).cut tri_0_766 <|
  (fitL setting half 18 108).cut tri_0_767 <|
  (fitL setting half 18 108).cut tri_0_768 <|
  (fitL setting half 18 108).cut tri_0_769 <|
  (fitL setting half 18 108).cut tri_0_770 <|
  (fitL setting half 18 108).cut tri_0_771 <|
  (fitL setting half 18 108).cut tri_0_772 <|
  (fitL setting half 18 108).cut tri_0_773 <|
  (fitL setting half 18 108).cut tri_0_774 <|
  (fitL setting half 18 108).cut tri_0_775 <|
  (fitL setting half 18 108).cut tri_0_776 <|
  (fitL setting half 18 108).cut tri_0_777 <|
  (fitL setting half 18 108).cut tri_0_778 <|
  (fitL setting half 18 108).cut tri_0_779 <|
  (fitL setting half 18 108).cut tri_0_780 <|
  (fitL setting half 18 108).cut tri_0_781 <|
  (fitL setting half 18 108).cut tri_0_782 <|
  openL setting tri_0_at_73_second
theorem tri_0_at_74_second : SecondDead (triangleB 108 14 [74]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_819 <|
  (goodL setting half 18 14 _).cutZ tri_0_820 <|
  (goodL setting half 18 14 _).cutZ tri_0_821 <|
  (goodL setting half 18 14 _).cutZ tri_0_822 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_823 <|
  ColdY.none
theorem tri_0_at_74_dead : TriangleDead 108 14 [74] 0 :=
  (fitL setting half 18 108).cut tri_0_788 <|
  (fitL setting half 18 108).cut tri_0_789 <|
  (fitL setting half 18 108).cut tri_0_790 <|
  (fitL setting half 18 108).cut tri_0_791 <|
  (fitL setting half 18 108).cut tri_0_792 <|
  (fitL setting half 18 108).cut tri_0_793 <|
  (fitL setting half 18 108).cut tri_0_794 <|
  (fitL setting half 18 108).cut tri_0_795 <|
  (fitL setting half 18 108).cut tri_0_796 <|
  (fitL setting half 18 108).cut tri_0_797 <|
  (fitL setting half 18 108).cut tri_0_798 <|
  (fitL setting half 18 108).cut tri_0_799 <|
  (fitL setting half 18 108).cut tri_0_800 <|
  (fitL setting half 18 108).cut tri_0_801 <|
  (fitL setting half 18 108).cut tri_0_802 <|
  (fitL setting half 18 108).cut tri_0_803 <|
  (fitL setting half 18 108).cut tri_0_804 <|
  (fitL setting half 18 108).cut tri_0_805 <|
  (fitL setting half 18 108).cut tri_0_806 <|
  (fitL setting half 18 108).cut tri_0_807 <|
  (fitL setting half 18 108).cut tri_0_808 <|
  (fitL setting half 18 108).cut tri_0_809 <|
  (fitL setting half 18 108).cut tri_0_810 <|
  (fitL setting half 18 108).cut tri_0_811 <|
  (fitL setting half 18 108).cut tri_0_812 <|
  (fitL setting half 18 108).cut tri_0_813 <|
  (fitL setting half 18 108).cut tri_0_814 <|
  (fitL setting half 18 108).cut tri_0_815 <|
  (fitL setting half 18 108).cut tri_0_816 <|
  (fitL setting half 18 108).cut tri_0_817 <|
  (fitL setting half 18 108).cut tri_0_818 <|
  openL setting tri_0_at_74_second
theorem tri_0_at_75_second : SecondDead (triangleB 108 14 [75]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_852 <|
  (goodL setting half 18 14 _).cutZ tri_0_853 <|
  (goodL setting half 18 14 _).cutZ tri_0_854 <|
  (goodL setting half 18 14 _).cutZ tri_0_855 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_856 <|
  ColdY.none
theorem tri_0_at_75_dead : TriangleDead 108 14 [75] 0 :=
  (fitL setting half 18 108).cut tri_0_824 <|
  (fitL setting half 18 108).cut tri_0_825 <|
  (fitL setting half 18 108).cut tri_0_826 <|
  (fitL setting half 18 108).cut tri_0_827 <|
  (fitL setting half 18 108).cut tri_0_828 <|
  (fitL setting half 18 108).cut tri_0_829 <|
  (fitL setting half 18 108).cut tri_0_830 <|
  (fitL setting half 18 108).cut tri_0_831 <|
  (fitL setting half 18 108).cut tri_0_832 <|
  (fitL setting half 18 108).cut tri_0_833 <|
  (fitL setting half 18 108).cut tri_0_834 <|
  (fitL setting half 18 108).cut tri_0_835 <|
  (fitL setting half 18 108).cut tri_0_836 <|
  (fitL setting half 18 108).cut tri_0_837 <|
  (fitL setting half 18 108).cut tri_0_838 <|
  (fitL setting half 18 108).cut tri_0_839 <|
  (fitL setting half 18 108).cut tri_0_840 <|
  (fitL setting half 18 108).cut tri_0_841 <|
  (fitL setting half 18 108).cut tri_0_842 <|
  (fitL setting half 18 108).cut tri_0_843 <|
  (fitL setting half 18 108).cut tri_0_844 <|
  (fitL setting half 18 108).cut tri_0_845 <|
  (fitL setting half 18 108).cut tri_0_846 <|
  (fitL setting half 18 108).cut tri_0_847 <|
  (fitL setting half 18 108).cut tri_0_848 <|
  (fitL setting half 18 108).cut tri_0_849 <|
  (fitL setting half 18 108).cut tri_0_850 <|
  (fitL setting half 18 108).cut tri_0_851 <|
  openL setting tri_0_at_75_second
theorem tri_0_at_78_second : SecondDead (triangleB 108 14 [78]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_876 <|
  (goodL setting half 18 14 _).cutZ tri_0_877 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_878 <|
  ColdY.none
theorem tri_0_at_78_dead : TriangleDead 108 14 [78] 0 :=
  (fitL setting half 18 108).cut tri_0_858 <|
  (fitL setting half 18 108).cut tri_0_859 <|
  (fitL setting half 18 108).cut tri_0_860 <|
  (fitL setting half 18 108).cut tri_0_861 <|
  (fitL setting half 18 108).cut tri_0_862 <|
  (fitL setting half 18 108).cut tri_0_863 <|
  (fitL setting half 18 108).cut tri_0_864 <|
  (fitL setting half 18 108).cut tri_0_865 <|
  (fitL setting half 18 108).cut tri_0_866 <|
  (fitL setting half 18 108).cut tri_0_867 <|
  (fitL setting half 18 108).cut tri_0_868 <|
  (fitL setting half 18 108).cut tri_0_869 <|
  (fitL setting half 18 108).cut tri_0_870 <|
  (fitL setting half 18 108).cut tri_0_871 <|
  (fitL setting half 18 108).cut tri_0_872 <|
  (fitL setting half 18 108).cut tri_0_873 <|
  (fitL setting half 18 108).cut tri_0_874 <|
  (fitL setting half 18 108).cut tri_0_875 <|
  openL setting tri_0_at_78_second
theorem tri_0_at_83_second : SecondDead (triangleB 108 14 [83]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_908 <|
  (goodL setting half 18 14 _).cutZ tri_0_909 <|
  (goodL setting half 18 14 _).cutZ tri_0_910 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_911 <|
  ColdY.none
theorem tri_0_at_83_dead : TriangleDead 108 14 [83] 0 :=
  (fitL setting half 18 108).cut tri_0_880 <|
  (fitL setting half 18 108).cut tri_0_881 <|
  (fitL setting half 18 108).cut tri_0_882 <|
  (fitL setting half 18 108).cut tri_0_883 <|
  (fitL setting half 18 108).cut tri_0_884 <|
  (fitL setting half 18 108).cut tri_0_885 <|
  (fitL setting half 18 108).cut tri_0_886 <|
  (fitL setting half 18 108).cut tri_0_887 <|
  (fitL setting half 18 108).cut tri_0_888 <|
  (fitL setting half 18 108).cut tri_0_889 <|
  (fitL setting half 18 108).cut tri_0_890 <|
  (fitL setting half 18 108).cut tri_0_891 <|
  (fitL setting half 18 108).cut tri_0_892 <|
  (fitL setting half 18 108).cut tri_0_893 <|
  (fitL setting half 18 108).cut tri_0_894 <|
  (fitL setting half 18 108).cut tri_0_895 <|
  (fitL setting half 18 108).cut tri_0_896 <|
  (fitL setting half 18 108).cut tri_0_897 <|
  (fitL setting half 18 108).cut tri_0_898 <|
  (fitL setting half 18 108).cut tri_0_899 <|
  (fitL setting half 18 108).cut tri_0_900 <|
  (fitL setting half 18 108).cut tri_0_901 <|
  (fitL setting half 18 108).cut tri_0_902 <|
  (fitL setting half 18 108).cut tri_0_903 <|
  (fitL setting half 18 108).cut tri_0_904 <|
  (fitL setting half 18 108).cut tri_0_905 <|
  (fitL setting half 18 108).cut tri_0_906 <|
  (fitL setting half 18 108).cut tri_0_907 <|
  openL setting tri_0_at_83_second
theorem tri_0_at_84_second : SecondDead (triangleB 108 14 [84]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_934 <|
  (goodL setting half 18 14 _).cutZ tri_0_935 <|
  (goodL setting half 18 14 _).cutZ tri_0_936 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_937 <|
  ColdY.none
theorem tri_0_at_84_dead : TriangleDead 108 14 [84] 0 :=
  (fitL setting half 18 108).cut tri_0_912 <|
  (fitL setting half 18 108).cut tri_0_913 <|
  (fitL setting half 18 108).cut tri_0_914 <|
  (fitL setting half 18 108).cut tri_0_915 <|
  (fitL setting half 18 108).cut tri_0_916 <|
  (fitL setting half 18 108).cut tri_0_917 <|
  (fitL setting half 18 108).cut tri_0_918 <|
  (fitL setting half 18 108).cut tri_0_919 <|
  (fitL setting half 18 108).cut tri_0_920 <|
  (fitL setting half 18 108).cut tri_0_921 <|
  (fitL setting half 18 108).cut tri_0_922 <|
  (fitL setting half 18 108).cut tri_0_923 <|
  (fitL setting half 18 108).cut tri_0_924 <|
  (fitL setting half 18 108).cut tri_0_925 <|
  (fitL setting half 18 108).cut tri_0_926 <|
  (fitL setting half 18 108).cut tri_0_927 <|
  (fitL setting half 18 108).cut tri_0_928 <|
  (fitL setting half 18 108).cut tri_0_929 <|
  (fitL setting half 18 108).cut tri_0_930 <|
  (fitL setting half 18 108).cut tri_0_931 <|
  (fitL setting half 18 108).cut tri_0_932 <|
  (fitL setting half 18 108).cut tri_0_933 <|
  openL setting tri_0_at_84_second
theorem tri_0_at_89_second : SecondDead (triangleB 108 14 [89]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_961 <|
  (goodL setting half 18 14 _).cutZ tri_0_962 <|
  (goodL setting half 18 14 _).cutZ tri_0_963 <|
  (goodL setting half 18 14 _).cutZ tri_0_964 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_965 <|
  (goodL setting half 18 14 _).cutY tri_0_966 <|
  ColdY.none
theorem tri_0_at_89_dead : TriangleDead 108 14 [89] 0 :=
  (fitL setting half 18 108).cut tri_0_939 <|
  (fitL setting half 18 108).cut tri_0_940 <|
  (fitL setting half 18 108).cut tri_0_941 <|
  (fitL setting half 18 108).cut tri_0_942 <|
  (fitL setting half 18 108).cut tri_0_943 <|
  (fitL setting half 18 108).cut tri_0_944 <|
  (fitL setting half 18 108).cut tri_0_945 <|
  (fitL setting half 18 108).cut tri_0_946 <|
  (fitL setting half 18 108).cut tri_0_947 <|
  (fitL setting half 18 108).cut tri_0_948 <|
  (fitL setting half 18 108).cut tri_0_949 <|
  (fitL setting half 18 108).cut tri_0_950 <|
  (fitL setting half 18 108).cut tri_0_951 <|
  (fitL setting half 18 108).cut tri_0_952 <|
  (fitL setting half 18 108).cut tri_0_953 <|
  (fitL setting half 18 108).cut tri_0_954 <|
  (fitL setting half 18 108).cut tri_0_955 <|
  (fitL setting half 18 108).cut tri_0_956 <|
  (fitL setting half 18 108).cut tri_0_957 <|
  (fitL setting half 18 108).cut tri_0_958 <|
  (fitL setting half 18 108).cut tri_0_959 <|
  (fitL setting half 18 108).cut tri_0_960 <|
  openL setting tri_0_at_89_second
theorem tri_0_at_90_second : SecondDead (triangleB 108 14 [90]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_991 <|
  (goodL setting half 18 14 _).cutZ tri_0_992 <|
  (goodL setting half 18 14 _).cutZ tri_0_993 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_994 <|
  ColdY.none
theorem tri_0_at_90_dead : TriangleDead 108 14 [90] 0 :=
  (fitL setting half 18 108).cut tri_0_967 <|
  (fitL setting half 18 108).cut tri_0_968 <|
  (fitL setting half 18 108).cut tri_0_969 <|
  (fitL setting half 18 108).cut tri_0_970 <|
  (fitL setting half 18 108).cut tri_0_971 <|
  (fitL setting half 18 108).cut tri_0_972 <|
  (fitL setting half 18 108).cut tri_0_973 <|
  (fitL setting half 18 108).cut tri_0_974 <|
  (fitL setting half 18 108).cut tri_0_975 <|
  (fitL setting half 18 108).cut tri_0_976 <|
  (fitL setting half 18 108).cut tri_0_977 <|
  (fitL setting half 18 108).cut tri_0_978 <|
  (fitL setting half 18 108).cut tri_0_979 <|
  (fitL setting half 18 108).cut tri_0_980 <|
  (fitL setting half 18 108).cut tri_0_981 <|
  (fitL setting half 18 108).cut tri_0_982 <|
  (fitL setting half 18 108).cut tri_0_983 <|
  (fitL setting half 18 108).cut tri_0_984 <|
  (fitL setting half 18 108).cut tri_0_985 <|
  (fitL setting half 18 108).cut tri_0_986 <|
  (fitL setting half 18 108).cut tri_0_987 <|
  (fitL setting half 18 108).cut tri_0_988 <|
  (fitL setting half 18 108).cut tri_0_989 <|
  (fitL setting half 18 108).cut tri_0_990 <|
  openL setting tri_0_at_90_second
theorem tri_0_at_92_second : SecondDead (triangleB 108 14 [92]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1013 <|
  (goodL setting half 18 14 _).cutZ tri_0_1014 <|
  (goodL setting half 18 14 _).cutZ tri_0_1015 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1016 <|
  ColdY.none
theorem tri_0_at_92_dead : TriangleDead 108 14 [92] 0 :=
  (fitL setting half 18 108).cut tri_0_996 <|
  (fitL setting half 18 108).cut tri_0_997 <|
  (fitL setting half 18 108).cut tri_0_998 <|
  (fitL setting half 18 108).cut tri_0_999 <|
  (fitL setting half 18 108).cut tri_0_1000 <|
  (fitL setting half 18 108).cut tri_0_1001 <|
  (fitL setting half 18 108).cut tri_0_1002 <|
  (fitL setting half 18 108).cut tri_0_1003 <|
  (fitL setting half 18 108).cut tri_0_1004 <|
  (fitL setting half 18 108).cut tri_0_1005 <|
  (fitL setting half 18 108).cut tri_0_1006 <|
  (fitL setting half 18 108).cut tri_0_1007 <|
  (fitL setting half 18 108).cut tri_0_1008 <|
  (fitL setting half 18 108).cut tri_0_1009 <|
  (fitL setting half 18 108).cut tri_0_1010 <|
  (fitL setting half 18 108).cut tri_0_1011 <|
  (fitL setting half 18 108).cut tri_0_1012 <|
  openL setting tri_0_at_92_second
theorem tri_0_at_96_second : SecondDead (triangleB 108 14 [96]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1049 <|
  (goodL setting half 18 14 _).cutZ tri_0_1050 <|
  (goodL setting half 18 14 _).cutZ tri_0_1051 <|
  (goodL setting half 18 14 _).cutZ tri_0_1052 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1053 <|
  ColdY.none
theorem tri_0_at_96_dead : TriangleDead 108 14 [96] 0 :=
  (fitL setting half 18 108).cut tri_0_1018 <|
  (fitL setting half 18 108).cut tri_0_1019 <|
  (fitL setting half 18 108).cut tri_0_1020 <|
  (fitL setting half 18 108).cut tri_0_1021 <|
  (fitL setting half 18 108).cut tri_0_1022 <|
  (fitL setting half 18 108).cut tri_0_1023 <|
  (fitL setting half 18 108).cut tri_0_1024 <|
  (fitL setting half 18 108).cut tri_0_1025 <|
  (fitL setting half 18 108).cut tri_0_1026 <|
  (fitL setting half 18 108).cut tri_0_1027 <|
  (fitL setting half 18 108).cut tri_0_1028 <|
  (fitL setting half 18 108).cut tri_0_1029 <|
  (fitL setting half 18 108).cut tri_0_1030 <|
  (fitL setting half 18 108).cut tri_0_1031 <|
  (fitL setting half 18 108).cut tri_0_1032 <|
  (fitL setting half 18 108).cut tri_0_1033 <|
  (fitL setting half 18 108).cut tri_0_1034 <|
  (fitL setting half 18 108).cut tri_0_1035 <|
  (fitL setting half 18 108).cut tri_0_1036 <|
  (fitL setting half 18 108).cut tri_0_1037 <|
  (fitL setting half 18 108).cut tri_0_1038 <|
  (fitL setting half 18 108).cut tri_0_1039 <|
  (fitL setting half 18 108).cut tri_0_1040 <|
  (fitL setting half 18 108).cut tri_0_1041 <|
  (fitL setting half 18 108).cut tri_0_1042 <|
  (fitL setting half 18 108).cut tri_0_1043 <|
  (fitL setting half 18 108).cut tri_0_1044 <|
  (fitL setting half 18 108).cut tri_0_1045 <|
  (fitL setting half 18 108).cut tri_0_1046 <|
  (fitL setting half 18 108).cut tri_0_1047 <|
  (fitL setting half 18 108).cut tri_0_1048 <|
  openL setting tri_0_at_96_second
theorem tri_0_at_101_second : SecondDead (triangleB 108 14 [101]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1072 <|
  (goodL setting half 18 14 _).cutZ tri_0_1073 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1074 <|
  ColdY.none
theorem tri_0_at_101_dead : TriangleDead 108 14 [101] 0 :=
  (fitL setting half 18 108).cut tri_0_1055 <|
  (fitL setting half 18 108).cut tri_0_1056 <|
  (fitL setting half 18 108).cut tri_0_1057 <|
  (fitL setting half 18 108).cut tri_0_1058 <|
  (fitL setting half 18 108).cut tri_0_1059 <|
  (fitL setting half 18 108).cut tri_0_1060 <|
  (fitL setting half 18 108).cut tri_0_1061 <|
  (fitL setting half 18 108).cut tri_0_1062 <|
  (fitL setting half 18 108).cut tri_0_1063 <|
  (fitL setting half 18 108).cut tri_0_1064 <|
  (fitL setting half 18 108).cut tri_0_1065 <|
  (fitL setting half 18 108).cut tri_0_1066 <|
  (fitL setting half 18 108).cut tri_0_1067 <|
  (fitL setting half 18 108).cut tri_0_1068 <|
  (fitL setting half 18 108).cut tri_0_1069 <|
  (fitL setting half 18 108).cut tri_0_1070 <|
  (fitL setting half 18 108).cut tri_0_1071 <|
  openL setting tri_0_at_101_second
theorem tri_0_at_102_second : SecondDead (triangleB 108 14 [102]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1091 <|
  (goodL setting half 18 14 _).cutZ tri_0_1092 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1093 <|
  ColdY.none
theorem tri_0_at_102_dead : TriangleDead 108 14 [102] 0 :=
  (fitL setting half 18 108).cut tri_0_1075 <|
  (fitL setting half 18 108).cut tri_0_1076 <|
  (fitL setting half 18 108).cut tri_0_1077 <|
  (fitL setting half 18 108).cut tri_0_1078 <|
  (fitL setting half 18 108).cut tri_0_1079 <|
  (fitL setting half 18 108).cut tri_0_1080 <|
  (fitL setting half 18 108).cut tri_0_1081 <|
  (fitL setting half 18 108).cut tri_0_1082 <|
  (fitL setting half 18 108).cut tri_0_1083 <|
  (fitL setting half 18 108).cut tri_0_1084 <|
  (fitL setting half 18 108).cut tri_0_1085 <|
  (fitL setting half 18 108).cut tri_0_1086 <|
  (fitL setting half 18 108).cut tri_0_1087 <|
  (fitL setting half 18 108).cut tri_0_1088 <|
  (fitL setting half 18 108).cut tri_0_1089 <|
  (fitL setting half 18 108).cut tri_0_1090 <|
  openL setting tri_0_at_102_second
theorem tri_0_at_104_second : SecondDead (triangleB 108 14 [104]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1120 <|
  (goodL setting half 18 14 _).cutZ tri_0_1121 <|
  (goodL setting half 18 14 _).cutZ tri_0_1122 <|
  (goodL setting half 18 14 _).cutZ tri_0_1123 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1124 <|
  ColdY.none
theorem tri_0_at_104_dead : TriangleDead 108 14 [104] 0 :=
  (fitL setting half 18 108).cut tri_0_1095 <|
  (fitL setting half 18 108).cut tri_0_1096 <|
  (fitL setting half 18 108).cut tri_0_1097 <|
  (fitL setting half 18 108).cut tri_0_1098 <|
  (fitL setting half 18 108).cut tri_0_1099 <|
  (fitL setting half 18 108).cut tri_0_1100 <|
  (fitL setting half 18 108).cut tri_0_1101 <|
  (fitL setting half 18 108).cut tri_0_1102 <|
  (fitL setting half 18 108).cut tri_0_1103 <|
  (fitL setting half 18 108).cut tri_0_1104 <|
  (fitL setting half 18 108).cut tri_0_1105 <|
  (fitL setting half 18 108).cut tri_0_1106 <|
  (fitL setting half 18 108).cut tri_0_1107 <|
  (fitL setting half 18 108).cut tri_0_1108 <|
  (fitL setting half 18 108).cut tri_0_1109 <|
  (fitL setting half 18 108).cut tri_0_1110 <|
  (fitL setting half 18 108).cut tri_0_1111 <|
  (fitL setting half 18 108).cut tri_0_1112 <|
  (fitL setting half 18 108).cut tri_0_1113 <|
  (fitL setting half 18 108).cut tri_0_1114 <|
  (fitL setting half 18 108).cut tri_0_1115 <|
  (fitL setting half 18 108).cut tri_0_1116 <|
  (fitL setting half 18 108).cut tri_0_1117 <|
  (fitL setting half 18 108).cut tri_0_1118 <|
  (fitL setting half 18 108).cut tri_0_1119 <|
  openL setting tri_0_at_104_second
theorem tri_0_at_106_second : SecondDead (triangleB 108 14 [106]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1143 <|
  (goodL setting half 18 14 _).cutZ tri_0_1144 <|
  (goodL setting half 18 14 _).cutZ tri_0_1145 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1146 <|
  ColdY.none
theorem tri_0_at_106_dead : TriangleDead 108 14 [106] 0 :=
  (fitL setting half 18 108).cut tri_0_1126 <|
  (fitL setting half 18 108).cut tri_0_1127 <|
  (fitL setting half 18 108).cut tri_0_1128 <|
  (fitL setting half 18 108).cut tri_0_1129 <|
  (fitL setting half 18 108).cut tri_0_1130 <|
  (fitL setting half 18 108).cut tri_0_1131 <|
  (fitL setting half 18 108).cut tri_0_1132 <|
  (fitL setting half 18 108).cut tri_0_1133 <|
  (fitL setting half 18 108).cut tri_0_1134 <|
  (fitL setting half 18 108).cut tri_0_1135 <|
  (fitL setting half 18 108).cut tri_0_1136 <|
  (fitL setting half 18 108).cut tri_0_1137 <|
  (fitL setting half 18 108).cut tri_0_1138 <|
  (fitL setting half 18 108).cut tri_0_1139 <|
  (fitL setting half 18 108).cut tri_0_1140 <|
  (fitL setting half 18 108).cut tri_0_1141 <|
  (fitL setting half 18 108).cut tri_0_1142 <|
  openL setting tri_0_at_106_second
theorem tri_0_at_107_second : SecondDead (triangleB 108 14 [107]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1176 <|
  (goodL setting half 18 14 _).cutZ tri_0_1177 <|
  (goodL setting half 18 14 _).cutZ tri_0_1178 <|
  (goodL setting half 18 14 _).cutZ tri_0_1179 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1180 <|
  ColdY.none
theorem tri_0_at_107_dead : TriangleDead 108 14 [107] 0 :=
  (fitL setting half 18 108).cut tri_0_1147 <|
  (fitL setting half 18 108).cut tri_0_1148 <|
  (fitL setting half 18 108).cut tri_0_1149 <|
  (fitL setting half 18 108).cut tri_0_1150 <|
  (fitL setting half 18 108).cut tri_0_1151 <|
  (fitL setting half 18 108).cut tri_0_1152 <|
  (fitL setting half 18 108).cut tri_0_1153 <|
  (fitL setting half 18 108).cut tri_0_1154 <|
  (fitL setting half 18 108).cut tri_0_1155 <|
  (fitL setting half 18 108).cut tri_0_1156 <|
  (fitL setting half 18 108).cut tri_0_1157 <|
  (fitL setting half 18 108).cut tri_0_1158 <|
  (fitL setting half 18 108).cut tri_0_1159 <|
  (fitL setting half 18 108).cut tri_0_1160 <|
  (fitL setting half 18 108).cut tri_0_1161 <|
  (fitL setting half 18 108).cut tri_0_1162 <|
  (fitL setting half 18 108).cut tri_0_1163 <|
  (fitL setting half 18 108).cut tri_0_1164 <|
  (fitL setting half 18 108).cut tri_0_1165 <|
  (fitL setting half 18 108).cut tri_0_1166 <|
  (fitL setting half 18 108).cut tri_0_1167 <|
  (fitL setting half 18 108).cut tri_0_1168 <|
  (fitL setting half 18 108).cut tri_0_1169 <|
  (fitL setting half 18 108).cut tri_0_1170 <|
  (fitL setting half 18 108).cut tri_0_1171 <|
  (fitL setting half 18 108).cut tri_0_1172 <|
  (fitL setting half 18 108).cut tri_0_1173 <|
  (fitL setting half 18 108).cut tri_0_1174 <|
  (fitL setting half 18 108).cut tri_0_1175 <|
  openL setting tri_0_at_107_second
theorem tri_0_at_113_second : SecondDead (triangleB 108 14 [113]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1195 <|
  (goodL setting half 18 14 _).cutZ tri_0_1196 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1197 <|
  ColdY.none
theorem tri_0_at_113_dead : TriangleDead 108 14 [113] 0 :=
  (fitL setting half 18 108).cut tri_0_1182 <|
  (fitL setting half 18 108).cut tri_0_1183 <|
  (fitL setting half 18 108).cut tri_0_1184 <|
  (fitL setting half 18 108).cut tri_0_1185 <|
  (fitL setting half 18 108).cut tri_0_1186 <|
  (fitL setting half 18 108).cut tri_0_1187 <|
  (fitL setting half 18 108).cut tri_0_1188 <|
  (fitL setting half 18 108).cut tri_0_1189 <|
  (fitL setting half 18 108).cut tri_0_1190 <|
  (fitL setting half 18 108).cut tri_0_1191 <|
  (fitL setting half 18 108).cut tri_0_1192 <|
  (fitL setting half 18 108).cut tri_0_1193 <|
  (fitL setting half 18 108).cut tri_0_1194 <|
  openL setting tri_0_at_113_second
theorem tri_0_at_114_second : SecondDead (triangleB 108 14 [114]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1212 <|
  (goodL setting half 18 14 _).cutZ tri_0_1213 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1214 <|
  ColdY.none
theorem tri_0_at_114_dead : TriangleDead 108 14 [114] 0 :=
  (fitL setting half 18 108).cut tri_0_1198 <|
  (fitL setting half 18 108).cut tri_0_1199 <|
  (fitL setting half 18 108).cut tri_0_1200 <|
  (fitL setting half 18 108).cut tri_0_1201 <|
  (fitL setting half 18 108).cut tri_0_1202 <|
  (fitL setting half 18 108).cut tri_0_1203 <|
  (fitL setting half 18 108).cut tri_0_1204 <|
  (fitL setting half 18 108).cut tri_0_1205 <|
  (fitL setting half 18 108).cut tri_0_1206 <|
  (fitL setting half 18 108).cut tri_0_1207 <|
  (fitL setting half 18 108).cut tri_0_1208 <|
  (fitL setting half 18 108).cut tri_0_1209 <|
  (fitL setting half 18 108).cut tri_0_1210 <|
  (fitL setting half 18 108).cut tri_0_1211 <|
  openL setting tri_0_at_114_second
theorem tri_0_at_120_second : SecondDead (triangleB 108 14 [120]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1243 <|
  (goodL setting half 18 14 _).cutZ tri_0_1244 <|
  (goodL setting half 18 14 _).cutZ tri_0_1245 <|
  (goodL setting half 18 14 _).cutZ tri_0_1246 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1247 <|
  ColdY.none
theorem tri_0_at_120_dead : TriangleDead 108 14 [120] 0 :=
  (fitL setting half 18 108).cut tri_0_1216 <|
  (fitL setting half 18 108).cut tri_0_1217 <|
  (fitL setting half 18 108).cut tri_0_1218 <|
  (fitL setting half 18 108).cut tri_0_1219 <|
  (fitL setting half 18 108).cut tri_0_1220 <|
  (fitL setting half 18 108).cut tri_0_1221 <|
  (fitL setting half 18 108).cut tri_0_1222 <|
  (fitL setting half 18 108).cut tri_0_1223 <|
  (fitL setting half 18 108).cut tri_0_1224 <|
  (fitL setting half 18 108).cut tri_0_1225 <|
  (fitL setting half 18 108).cut tri_0_1226 <|
  (fitL setting half 18 108).cut tri_0_1227 <|
  (fitL setting half 18 108).cut tri_0_1228 <|
  (fitL setting half 18 108).cut tri_0_1229 <|
  (fitL setting half 18 108).cut tri_0_1230 <|
  (fitL setting half 18 108).cut tri_0_1231 <|
  (fitL setting half 18 108).cut tri_0_1232 <|
  (fitL setting half 18 108).cut tri_0_1233 <|
  (fitL setting half 18 108).cut tri_0_1234 <|
  (fitL setting half 18 108).cut tri_0_1235 <|
  (fitL setting half 18 108).cut tri_0_1236 <|
  (fitL setting half 18 108).cut tri_0_1237 <|
  (fitL setting half 18 108).cut tri_0_1238 <|
  (fitL setting half 18 108).cut tri_0_1239 <|
  (fitL setting half 18 108).cut tri_0_1240 <|
  (fitL setting half 18 108).cut tri_0_1241 <|
  (fitL setting half 18 108).cut tri_0_1242 <|
  openL setting tri_0_at_120_second
theorem tri_0_at_122_second : SecondDead (triangleB 108 14 [122]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1270 <|
  (goodL setting half 18 14 _).cutZ tri_0_1271 <|
  (goodL setting half 18 14 _).cutZ tri_0_1272 <|
  (goodL setting half 18 14 _).cutZ tri_0_1273 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1274 <|
  (goodL setting half 18 14 _).cutY tri_0_1275 <|
  ColdY.none
theorem tri_0_at_122_dead : TriangleDead 108 14 [122] 0 :=
  (fitL setting half 18 108).cut tri_0_1249 <|
  (fitL setting half 18 108).cut tri_0_1250 <|
  (fitL setting half 18 108).cut tri_0_1251 <|
  (fitL setting half 18 108).cut tri_0_1252 <|
  (fitL setting half 18 108).cut tri_0_1253 <|
  (fitL setting half 18 108).cut tri_0_1254 <|
  (fitL setting half 18 108).cut tri_0_1255 <|
  (fitL setting half 18 108).cut tri_0_1256 <|
  (fitL setting half 18 108).cut tri_0_1257 <|
  (fitL setting half 18 108).cut tri_0_1258 <|
  (fitL setting half 18 108).cut tri_0_1259 <|
  (fitL setting half 18 108).cut tri_0_1260 <|
  (fitL setting half 18 108).cut tri_0_1261 <|
  (fitL setting half 18 108).cut tri_0_1262 <|
  (fitL setting half 18 108).cut tri_0_1263 <|
  (fitL setting half 18 108).cut tri_0_1264 <|
  (fitL setting half 18 108).cut tri_0_1265 <|
  (fitL setting half 18 108).cut tri_0_1266 <|
  (fitL setting half 18 108).cut tri_0_1267 <|
  (fitL setting half 18 108).cut tri_0_1268 <|
  (fitL setting half 18 108).cut tri_0_1269 <|
  openL setting tri_0_at_122_second
theorem tri_0_at_124_second : SecondDead (triangleB 108 14 [124]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1287 <|
  (goodL setting half 18 14 _).cutZ tri_0_1288 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1289 <|
  ColdY.none
theorem tri_0_at_124_dead : TriangleDead 108 14 [124] 0 :=
  (fitL setting half 18 108).cut tri_0_1277 <|
  (fitL setting half 18 108).cut tri_0_1278 <|
  (fitL setting half 18 108).cut tri_0_1279 <|
  (fitL setting half 18 108).cut tri_0_1280 <|
  (fitL setting half 18 108).cut tri_0_1281 <|
  (fitL setting half 18 108).cut tri_0_1282 <|
  (fitL setting half 18 108).cut tri_0_1283 <|
  (fitL setting half 18 108).cut tri_0_1284 <|
  (fitL setting half 18 108).cut tri_0_1285 <|
  (fitL setting half 18 108).cut tri_0_1286 <|
  openL setting tri_0_at_124_second
theorem tri_0_at_133_second : SecondDead (triangleB 108 14 [133]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1317 <|
  (goodL setting half 18 14 _).cutZ tri_0_1318 <|
  (goodL setting half 18 14 _).cutZ tri_0_1319 <|
  (goodL setting half 18 14 _).cutZ tri_0_1320 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1321 <|
  ColdY.none
theorem tri_0_at_133_dead : TriangleDead 108 14 [133] 0 :=
  (fitL setting half 18 108).cut tri_0_1291 <|
  (fitL setting half 18 108).cut tri_0_1292 <|
  (fitL setting half 18 108).cut tri_0_1293 <|
  (fitL setting half 18 108).cut tri_0_1294 <|
  (fitL setting half 18 108).cut tri_0_1295 <|
  (fitL setting half 18 108).cut tri_0_1296 <|
  (fitL setting half 18 108).cut tri_0_1297 <|
  (fitL setting half 18 108).cut tri_0_1298 <|
  (fitL setting half 18 108).cut tri_0_1299 <|
  (fitL setting half 18 108).cut tri_0_1300 <|
  (fitL setting half 18 108).cut tri_0_1301 <|
  (fitL setting half 18 108).cut tri_0_1302 <|
  (fitL setting half 18 108).cut tri_0_1303 <|
  (fitL setting half 18 108).cut tri_0_1304 <|
  (fitL setting half 18 108).cut tri_0_1305 <|
  (fitL setting half 18 108).cut tri_0_1306 <|
  (fitL setting half 18 108).cut tri_0_1307 <|
  (fitL setting half 18 108).cut tri_0_1308 <|
  (fitL setting half 18 108).cut tri_0_1309 <|
  (fitL setting half 18 108).cut tri_0_1310 <|
  (fitL setting half 18 108).cut tri_0_1311 <|
  (fitL setting half 18 108).cut tri_0_1312 <|
  (fitL setting half 18 108).cut tri_0_1313 <|
  (fitL setting half 18 108).cut tri_0_1314 <|
  (fitL setting half 18 108).cut tri_0_1315 <|
  (fitL setting half 18 108).cut tri_0_1316 <|
  openL setting tri_0_at_133_second
theorem tri_0_at_134_second : SecondDead (triangleB 108 14 [134]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1338 <|
  (goodL setting half 18 14 _).cutZ tri_0_1339 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1340 <|
  ColdY.none
theorem tri_0_at_134_dead : TriangleDead 108 14 [134] 0 :=
  (fitL setting half 18 108).cut tri_0_1322 <|
  (fitL setting half 18 108).cut tri_0_1323 <|
  (fitL setting half 18 108).cut tri_0_1324 <|
  (fitL setting half 18 108).cut tri_0_1325 <|
  (fitL setting half 18 108).cut tri_0_1326 <|
  (fitL setting half 18 108).cut tri_0_1327 <|
  (fitL setting half 18 108).cut tri_0_1328 <|
  (fitL setting half 18 108).cut tri_0_1329 <|
  (fitL setting half 18 108).cut tri_0_1330 <|
  (fitL setting half 18 108).cut tri_0_1331 <|
  (fitL setting half 18 108).cut tri_0_1332 <|
  (fitL setting half 18 108).cut tri_0_1333 <|
  (fitL setting half 18 108).cut tri_0_1334 <|
  (fitL setting half 18 108).cut tri_0_1335 <|
  (fitL setting half 18 108).cut tri_0_1336 <|
  (fitL setting half 18 108).cut tri_0_1337 <|
  openL setting tri_0_at_134_second
theorem tri_0_at_138_second : SecondDead (triangleB 108 14 [138]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1354 <|
  (goodL setting half 18 14 _).cutZ tri_0_1355 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1356 <|
  ColdY.none
theorem tri_0_at_138_dead : TriangleDead 108 14 [138] 0 :=
  (fitL setting half 18 108).cut tri_0_1342 <|
  (fitL setting half 18 108).cut tri_0_1343 <|
  (fitL setting half 18 108).cut tri_0_1344 <|
  (fitL setting half 18 108).cut tri_0_1345 <|
  (fitL setting half 18 108).cut tri_0_1346 <|
  (fitL setting half 18 108).cut tri_0_1347 <|
  (fitL setting half 18 108).cut tri_0_1348 <|
  (fitL setting half 18 108).cut tri_0_1349 <|
  (fitL setting half 18 108).cut tri_0_1350 <|
  (fitL setting half 18 108).cut tri_0_1351 <|
  (fitL setting half 18 108).cut tri_0_1352 <|
  (fitL setting half 18 108).cut tri_0_1353 <|
  openL setting tri_0_at_138_second
theorem tri_0_at_139_second : SecondDead (triangleB 108 14 [139]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1375 <|
  (goodL setting half 18 14 _).cutZ tri_0_1376 <|
  (goodL setting half 18 14 _).cutZ tri_0_1377 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1378 <|
  ColdY.none
theorem tri_0_at_139_dead : TriangleDead 108 14 [139] 0 :=
  (fitL setting half 18 108).cut tri_0_1357 <|
  (fitL setting half 18 108).cut tri_0_1358 <|
  (fitL setting half 18 108).cut tri_0_1359 <|
  (fitL setting half 18 108).cut tri_0_1360 <|
  (fitL setting half 18 108).cut tri_0_1361 <|
  (fitL setting half 18 108).cut tri_0_1362 <|
  (fitL setting half 18 108).cut tri_0_1363 <|
  (fitL setting half 18 108).cut tri_0_1364 <|
  (fitL setting half 18 108).cut tri_0_1365 <|
  (fitL setting half 18 108).cut tri_0_1366 <|
  (fitL setting half 18 108).cut tri_0_1367 <|
  (fitL setting half 18 108).cut tri_0_1368 <|
  (fitL setting half 18 108).cut tri_0_1369 <|
  (fitL setting half 18 108).cut tri_0_1370 <|
  (fitL setting half 18 108).cut tri_0_1371 <|
  (fitL setting half 18 108).cut tri_0_1372 <|
  (fitL setting half 18 108).cut tri_0_1373 <|
  (fitL setting half 18 108).cut tri_0_1374 <|
  openL setting tri_0_at_139_second
theorem tri_0_at_143_second : SecondDead (triangleB 108 14 [143]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1398 <|
  (goodL setting half 18 14 _).cutZ tri_0_1399 <|
  (goodL setting half 18 14 _).cutZ tri_0_1400 <|
  (goodL setting half 18 14 _).cutZ tri_0_1401 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1402 <|
  ColdY.none
theorem tri_0_at_143_dead : TriangleDead 108 14 [143] 0 :=
  (fitL setting half 18 108).cut tri_0_1380 <|
  (fitL setting half 18 108).cut tri_0_1381 <|
  (fitL setting half 18 108).cut tri_0_1382 <|
  (fitL setting half 18 108).cut tri_0_1383 <|
  (fitL setting half 18 108).cut tri_0_1384 <|
  (fitL setting half 18 108).cut tri_0_1385 <|
  (fitL setting half 18 108).cut tri_0_1386 <|
  (fitL setting half 18 108).cut tri_0_1387 <|
  (fitL setting half 18 108).cut tri_0_1388 <|
  (fitL setting half 18 108).cut tri_0_1389 <|
  (fitL setting half 18 108).cut tri_0_1390 <|
  (fitL setting half 18 108).cut tri_0_1391 <|
  (fitL setting half 18 108).cut tri_0_1392 <|
  (fitL setting half 18 108).cut tri_0_1393 <|
  (fitL setting half 18 108).cut tri_0_1394 <|
  (fitL setting half 18 108).cut tri_0_1395 <|
  (fitL setting half 18 108).cut tri_0_1396 <|
  (fitL setting half 18 108).cut tri_0_1397 <|
  openL setting tri_0_at_143_second
theorem tri_0_at_147_second : SecondDead (triangleB 108 14 [147]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1423 <|
  (goodL setting half 18 14 _).cutZ tri_0_1424 <|
  (goodL setting half 18 14 _).cutZ tri_0_1425 <|
  (goodL setting half 18 14 _).cutZ tri_0_1426 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1427 <|
  (goodL setting half 18 14 _).cutY tri_0_1428 <|
  ColdY.none
theorem tri_0_at_147_dead : TriangleDead 108 14 [147] 0 :=
  (fitL setting half 18 108).cut tri_0_1404 <|
  (fitL setting half 18 108).cut tri_0_1405 <|
  (fitL setting half 18 108).cut tri_0_1406 <|
  (fitL setting half 18 108).cut tri_0_1407 <|
  (fitL setting half 18 108).cut tri_0_1408 <|
  (fitL setting half 18 108).cut tri_0_1409 <|
  (fitL setting half 18 108).cut tri_0_1410 <|
  (fitL setting half 18 108).cut tri_0_1411 <|
  (fitL setting half 18 108).cut tri_0_1412 <|
  (fitL setting half 18 108).cut tri_0_1413 <|
  (fitL setting half 18 108).cut tri_0_1414 <|
  (fitL setting half 18 108).cut tri_0_1415 <|
  (fitL setting half 18 108).cut tri_0_1416 <|
  (fitL setting half 18 108).cut tri_0_1417 <|
  (fitL setting half 18 108).cut tri_0_1418 <|
  (fitL setting half 18 108).cut tri_0_1419 <|
  (fitL setting half 18 108).cut tri_0_1420 <|
  (fitL setting half 18 108).cut tri_0_1421 <|
  (fitL setting half 18 108).cut tri_0_1422 <|
  openL setting tri_0_at_147_second
theorem tri_0_at_151_second : SecondDead (triangleB 108 14 [151]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1445 <|
  (goodL setting half 18 14 _).cutZ tri_0_1446 <|
  (goodL setting half 18 14 _).cutZ tri_0_1447 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1448 <|
  ColdY.none
theorem tri_0_at_151_dead : TriangleDead 108 14 [151] 0 :=
  (fitL setting half 18 108).cut tri_0_1430 <|
  (fitL setting half 18 108).cut tri_0_1431 <|
  (fitL setting half 18 108).cut tri_0_1432 <|
  (fitL setting half 18 108).cut tri_0_1433 <|
  (fitL setting half 18 108).cut tri_0_1434 <|
  (fitL setting half 18 108).cut tri_0_1435 <|
  (fitL setting half 18 108).cut tri_0_1436 <|
  (fitL setting half 18 108).cut tri_0_1437 <|
  (fitL setting half 18 108).cut tri_0_1438 <|
  (fitL setting half 18 108).cut tri_0_1439 <|
  (fitL setting half 18 108).cut tri_0_1440 <|
  (fitL setting half 18 108).cut tri_0_1441 <|
  (fitL setting half 18 108).cut tri_0_1442 <|
  (fitL setting half 18 108).cut tri_0_1443 <|
  (fitL setting half 18 108).cut tri_0_1444 <|
  openL setting tri_0_at_151_second
theorem tri_0_at_152_second : SecondDead (triangleB 108 14 [152]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1467 <|
  (goodL setting half 18 14 _).cutZ tri_0_1468 <|
  (goodL setting half 18 14 _).cutZ tri_0_1469 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1470 <|
  ColdY.none
theorem tri_0_at_152_dead : TriangleDead 108 14 [152] 0 :=
  (fitL setting half 18 108).cut tri_0_1449 <|
  (fitL setting half 18 108).cut tri_0_1450 <|
  (fitL setting half 18 108).cut tri_0_1451 <|
  (fitL setting half 18 108).cut tri_0_1452 <|
  (fitL setting half 18 108).cut tri_0_1453 <|
  (fitL setting half 18 108).cut tri_0_1454 <|
  (fitL setting half 18 108).cut tri_0_1455 <|
  (fitL setting half 18 108).cut tri_0_1456 <|
  (fitL setting half 18 108).cut tri_0_1457 <|
  (fitL setting half 18 108).cut tri_0_1458 <|
  (fitL setting half 18 108).cut tri_0_1459 <|
  (fitL setting half 18 108).cut tri_0_1460 <|
  (fitL setting half 18 108).cut tri_0_1461 <|
  (fitL setting half 18 108).cut tri_0_1462 <|
  (fitL setting half 18 108).cut tri_0_1463 <|
  (fitL setting half 18 108).cut tri_0_1464 <|
  (fitL setting half 18 108).cut tri_0_1465 <|
  (fitL setting half 18 108).cut tri_0_1466 <|
  openL setting tri_0_at_152_second
theorem tri_0_at_159_second : SecondDead (triangleB 108 14 [159]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1489 <|
  (goodL setting half 18 14 _).cutZ tri_0_1490 <|
  (goodL setting half 18 14 _).cutZ tri_0_1491 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1492 <|
  ColdY.none
theorem tri_0_at_159_dead : TriangleDead 108 14 [159] 0 :=
  (fitL setting half 18 108).cut tri_0_1472 <|
  (fitL setting half 18 108).cut tri_0_1473 <|
  (fitL setting half 18 108).cut tri_0_1474 <|
  (fitL setting half 18 108).cut tri_0_1475 <|
  (fitL setting half 18 108).cut tri_0_1476 <|
  (fitL setting half 18 108).cut tri_0_1477 <|
  (fitL setting half 18 108).cut tri_0_1478 <|
  (fitL setting half 18 108).cut tri_0_1479 <|
  (fitL setting half 18 108).cut tri_0_1480 <|
  (fitL setting half 18 108).cut tri_0_1481 <|
  (fitL setting half 18 108).cut tri_0_1482 <|
  (fitL setting half 18 108).cut tri_0_1483 <|
  (fitL setting half 18 108).cut tri_0_1484 <|
  (fitL setting half 18 108).cut tri_0_1485 <|
  (fitL setting half 18 108).cut tri_0_1486 <|
  (fitL setting half 18 108).cut tri_0_1487 <|
  (fitL setting half 18 108).cut tri_0_1488 <|
  openL setting tri_0_at_159_second
theorem tri_0_at_169_second : SecondDead (triangleB 108 14 [169]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1506 <|
  (goodL setting half 18 14 _).cutZ tri_0_1507 <|
  (goodL setting half 18 14 _).cutZ tri_0_1508 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1509 <|
  ColdY.none
theorem tri_0_at_169_dead : TriangleDead 108 14 [169] 0 :=
  (fitL setting half 18 108).cut tri_0_1494 <|
  (fitL setting half 18 108).cut tri_0_1495 <|
  (fitL setting half 18 108).cut tri_0_1496 <|
  (fitL setting half 18 108).cut tri_0_1497 <|
  (fitL setting half 18 108).cut tri_0_1498 <|
  (fitL setting half 18 108).cut tri_0_1499 <|
  (fitL setting half 18 108).cut tri_0_1500 <|
  (fitL setting half 18 108).cut tri_0_1501 <|
  (fitL setting half 18 108).cut tri_0_1502 <|
  (fitL setting half 18 108).cut tri_0_1503 <|
  (fitL setting half 18 108).cut tri_0_1504 <|
  (fitL setting half 18 108).cut tri_0_1505 <|
  openL setting tri_0_at_169_second
theorem tri_0_at_171_second : SecondDead (triangleB 108 14 [171]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1533 <|
  (goodL setting half 18 14 _).cutZ tri_0_1534 <|
  (goodL setting half 18 14 _).cutZ tri_0_1535 <|
  (goodL setting half 18 14 _).cutZ tri_0_1536 <|
  (goodL setting half 18 14 _).cutZ tri_0_1537 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1538 <|
  (goodL setting half 18 14 _).cutY tri_0_1539 <|
  ColdY.none
theorem tri_0_at_171_dead : TriangleDead 108 14 [171] 0 :=
  (fitL setting half 18 108).cut tri_0_1511 <|
  (fitL setting half 18 108).cut tri_0_1512 <|
  (fitL setting half 18 108).cut tri_0_1513 <|
  (fitL setting half 18 108).cut tri_0_1514 <|
  (fitL setting half 18 108).cut tri_0_1515 <|
  (fitL setting half 18 108).cut tri_0_1516 <|
  (fitL setting half 18 108).cut tri_0_1517 <|
  (fitL setting half 18 108).cut tri_0_1518 <|
  (fitL setting half 18 108).cut tri_0_1519 <|
  (fitL setting half 18 108).cut tri_0_1520 <|
  (fitL setting half 18 108).cut tri_0_1521 <|
  (fitL setting half 18 108).cut tri_0_1522 <|
  (fitL setting half 18 108).cut tri_0_1523 <|
  (fitL setting half 18 108).cut tri_0_1524 <|
  (fitL setting half 18 108).cut tri_0_1525 <|
  (fitL setting half 18 108).cut tri_0_1526 <|
  (fitL setting half 18 108).cut tri_0_1527 <|
  (fitL setting half 18 108).cut tri_0_1528 <|
  (fitL setting half 18 108).cut tri_0_1529 <|
  (fitL setting half 18 108).cut tri_0_1530 <|
  (fitL setting half 18 108).cut tri_0_1531 <|
  (fitL setting half 18 108).cut tri_0_1532 <|
  openL setting tri_0_at_171_second
theorem tri_0_at_172_second : SecondDead (triangleB 108 14 [172]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1560 <|
  (goodL setting half 18 14 _).cutZ tri_0_1561 <|
  (goodL setting half 18 14 _).cutZ tri_0_1562 <|
  (goodL setting half 18 14 _).cutZ tri_0_1563 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1564 <|
  ColdY.none
theorem tri_0_at_172_dead : TriangleDead 108 14 [172] 0 :=
  (fitL setting half 18 108).cut tri_0_1540 <|
  (fitL setting half 18 108).cut tri_0_1541 <|
  (fitL setting half 18 108).cut tri_0_1542 <|
  (fitL setting half 18 108).cut tri_0_1543 <|
  (fitL setting half 18 108).cut tri_0_1544 <|
  (fitL setting half 18 108).cut tri_0_1545 <|
  (fitL setting half 18 108).cut tri_0_1546 <|
  (fitL setting half 18 108).cut tri_0_1547 <|
  (fitL setting half 18 108).cut tri_0_1548 <|
  (fitL setting half 18 108).cut tri_0_1549 <|
  (fitL setting half 18 108).cut tri_0_1550 <|
  (fitL setting half 18 108).cut tri_0_1551 <|
  (fitL setting half 18 108).cut tri_0_1552 <|
  (fitL setting half 18 108).cut tri_0_1553 <|
  (fitL setting half 18 108).cut tri_0_1554 <|
  (fitL setting half 18 108).cut tri_0_1555 <|
  (fitL setting half 18 108).cut tri_0_1556 <|
  (fitL setting half 18 108).cut tri_0_1557 <|
  (fitL setting half 18 108).cut tri_0_1558 <|
  (fitL setting half 18 108).cut tri_0_1559 <|
  openL setting tri_0_at_172_second
theorem tri_0_at_179_second : SecondDead (triangleB 108 14 [179]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1589 <|
  (goodL setting half 18 14 _).cutZ tri_0_1590 <|
  (goodL setting half 18 14 _).cutZ tri_0_1591 <|
  (goodL setting half 18 14 _).cutZ tri_0_1592 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1593 <|
  ColdY.none
theorem tri_0_at_179_dead : TriangleDead 108 14 [179] 0 :=
  (fitL setting half 18 108).cut tri_0_1566 <|
  (fitL setting half 18 108).cut tri_0_1567 <|
  (fitL setting half 18 108).cut tri_0_1568 <|
  (fitL setting half 18 108).cut tri_0_1569 <|
  (fitL setting half 18 108).cut tri_0_1570 <|
  (fitL setting half 18 108).cut tri_0_1571 <|
  (fitL setting half 18 108).cut tri_0_1572 <|
  (fitL setting half 18 108).cut tri_0_1573 <|
  (fitL setting half 18 108).cut tri_0_1574 <|
  (fitL setting half 18 108).cut tri_0_1575 <|
  (fitL setting half 18 108).cut tri_0_1576 <|
  (fitL setting half 18 108).cut tri_0_1577 <|
  (fitL setting half 18 108).cut tri_0_1578 <|
  (fitL setting half 18 108).cut tri_0_1579 <|
  (fitL setting half 18 108).cut tri_0_1580 <|
  (fitL setting half 18 108).cut tri_0_1581 <|
  (fitL setting half 18 108).cut tri_0_1582 <|
  (fitL setting half 18 108).cut tri_0_1583 <|
  (fitL setting half 18 108).cut tri_0_1584 <|
  (fitL setting half 18 108).cut tri_0_1585 <|
  (fitL setting half 18 108).cut tri_0_1586 <|
  (fitL setting half 18 108).cut tri_0_1587 <|
  (fitL setting half 18 108).cut tri_0_1588 <|
  openL setting tri_0_at_179_second
theorem tri_0_at_182_second : SecondDead (triangleB 108 14 [182]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1613 <|
  (goodL setting half 18 14 _).cutZ tri_0_1614 <|
  (goodL setting half 18 14 _).cutZ tri_0_1615 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1616 <|
  ColdY.none
theorem tri_0_at_182_dead : TriangleDead 108 14 [182] 0 :=
  (fitL setting half 18 108).cut tri_0_1595 <|
  (fitL setting half 18 108).cut tri_0_1596 <|
  (fitL setting half 18 108).cut tri_0_1597 <|
  (fitL setting half 18 108).cut tri_0_1598 <|
  (fitL setting half 18 108).cut tri_0_1599 <|
  (fitL setting half 18 108).cut tri_0_1600 <|
  (fitL setting half 18 108).cut tri_0_1601 <|
  (fitL setting half 18 108).cut tri_0_1602 <|
  (fitL setting half 18 108).cut tri_0_1603 <|
  (fitL setting half 18 108).cut tri_0_1604 <|
  (fitL setting half 18 108).cut tri_0_1605 <|
  (fitL setting half 18 108).cut tri_0_1606 <|
  (fitL setting half 18 108).cut tri_0_1607 <|
  (fitL setting half 18 108).cut tri_0_1608 <|
  (fitL setting half 18 108).cut tri_0_1609 <|
  (fitL setting half 18 108).cut tri_0_1610 <|
  (fitL setting half 18 108).cut tri_0_1611 <|
  (fitL setting half 18 108).cut tri_0_1612 <|
  openL setting tri_0_at_182_second
theorem tri_0_at_186_second : SecondDead (triangleB 108 14 [186]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1631 <|
  (goodL setting half 18 14 _).cutZ tri_0_1632 <|
  (goodL setting half 18 14 _).cutZ tri_0_1633 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1634 <|
  ColdY.none
theorem tri_0_at_186_dead : TriangleDead 108 14 [186] 0 :=
  (fitL setting half 18 108).cut tri_0_1618 <|
  (fitL setting half 18 108).cut tri_0_1619 <|
  (fitL setting half 18 108).cut tri_0_1620 <|
  (fitL setting half 18 108).cut tri_0_1621 <|
  (fitL setting half 18 108).cut tri_0_1622 <|
  (fitL setting half 18 108).cut tri_0_1623 <|
  (fitL setting half 18 108).cut tri_0_1624 <|
  (fitL setting half 18 108).cut tri_0_1625 <|
  (fitL setting half 18 108).cut tri_0_1626 <|
  (fitL setting half 18 108).cut tri_0_1627 <|
  (fitL setting half 18 108).cut tri_0_1628 <|
  (fitL setting half 18 108).cut tri_0_1629 <|
  (fitL setting half 18 108).cut tri_0_1630 <|
  openL setting tri_0_at_186_second
theorem tri_0_at_191_second : SecondDead (triangleB 108 14 [191]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1656 <|
  (goodL setting half 18 14 _).cutZ tri_0_1657 <|
  (goodL setting half 18 14 _).cutZ tri_0_1658 <|
  (goodL setting half 18 14 _).cutZ tri_0_1659 <|
  (goodL setting half 18 14 _).cutZ tri_0_1660 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1661 <|
  ColdY.none
theorem tri_0_at_191_dead : TriangleDead 108 14 [191] 0 :=
  (fitL setting half 18 108).cut tri_0_1636 <|
  (fitL setting half 18 108).cut tri_0_1637 <|
  (fitL setting half 18 108).cut tri_0_1638 <|
  (fitL setting half 18 108).cut tri_0_1639 <|
  (fitL setting half 18 108).cut tri_0_1640 <|
  (fitL setting half 18 108).cut tri_0_1641 <|
  (fitL setting half 18 108).cut tri_0_1642 <|
  (fitL setting half 18 108).cut tri_0_1643 <|
  (fitL setting half 18 108).cut tri_0_1644 <|
  (fitL setting half 18 108).cut tri_0_1645 <|
  (fitL setting half 18 108).cut tri_0_1646 <|
  (fitL setting half 18 108).cut tri_0_1647 <|
  (fitL setting half 18 108).cut tri_0_1648 <|
  (fitL setting half 18 108).cut tri_0_1649 <|
  (fitL setting half 18 108).cut tri_0_1650 <|
  (fitL setting half 18 108).cut tri_0_1651 <|
  (fitL setting half 18 108).cut tri_0_1652 <|
  (fitL setting half 18 108).cut tri_0_1653 <|
  (fitL setting half 18 108).cut tri_0_1654 <|
  (fitL setting half 18 108).cut tri_0_1655 <|
  openL setting tri_0_at_191_second
theorem tri_0_at_194_second : SecondDead (triangleB 108 14 [194]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1678 <|
  (goodL setting half 18 14 _).cutZ tri_0_1679 <|
  (goodL setting half 18 14 _).cutZ tri_0_1680 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1681 <|
  ColdY.none
theorem tri_0_at_194_dead : TriangleDead 108 14 [194] 0 :=
  (fitL setting half 18 108).cut tri_0_1663 <|
  (fitL setting half 18 108).cut tri_0_1664 <|
  (fitL setting half 18 108).cut tri_0_1665 <|
  (fitL setting half 18 108).cut tri_0_1666 <|
  (fitL setting half 18 108).cut tri_0_1667 <|
  (fitL setting half 18 108).cut tri_0_1668 <|
  (fitL setting half 18 108).cut tri_0_1669 <|
  (fitL setting half 18 108).cut tri_0_1670 <|
  (fitL setting half 18 108).cut tri_0_1671 <|
  (fitL setting half 18 108).cut tri_0_1672 <|
  (fitL setting half 18 108).cut tri_0_1673 <|
  (fitL setting half 18 108).cut tri_0_1674 <|
  (fitL setting half 18 108).cut tri_0_1675 <|
  (fitL setting half 18 108).cut tri_0_1676 <|
  (fitL setting half 18 108).cut tri_0_1677 <|
  openL setting tri_0_at_194_second
theorem tri_0_at_196_second : SecondDead (triangleB 108 14 [196]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1695 <|
  (goodL setting half 18 14 _).cutZ tri_0_1696 <|
  (goodL setting half 18 14 _).cutZ tri_0_1697 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1698 <|
  ColdY.none
theorem tri_0_at_196_dead : TriangleDead 108 14 [196] 0 :=
  (fitL setting half 18 108).cut tri_0_1683 <|
  (fitL setting half 18 108).cut tri_0_1684 <|
  (fitL setting half 18 108).cut tri_0_1685 <|
  (fitL setting half 18 108).cut tri_0_1686 <|
  (fitL setting half 18 108).cut tri_0_1687 <|
  (fitL setting half 18 108).cut tri_0_1688 <|
  (fitL setting half 18 108).cut tri_0_1689 <|
  (fitL setting half 18 108).cut tri_0_1690 <|
  (fitL setting half 18 108).cut tri_0_1691 <|
  (fitL setting half 18 108).cut tri_0_1692 <|
  (fitL setting half 18 108).cut tri_0_1693 <|
  (fitL setting half 18 108).cut tri_0_1694 <|
  openL setting tri_0_at_196_second
theorem tri_0_at_204_second : SecondDead (triangleB 108 14 [204]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1712 <|
  (goodL setting half 18 14 _).cutZ tri_0_1713 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1714 <|
  ColdY.none
theorem tri_0_at_204_dead : TriangleDead 108 14 [204] 0 :=
  (fitL setting half 18 108).cut tri_0_1700 <|
  (fitL setting half 18 108).cut tri_0_1701 <|
  (fitL setting half 18 108).cut tri_0_1702 <|
  (fitL setting half 18 108).cut tri_0_1703 <|
  (fitL setting half 18 108).cut tri_0_1704 <|
  (fitL setting half 18 108).cut tri_0_1705 <|
  (fitL setting half 18 108).cut tri_0_1706 <|
  (fitL setting half 18 108).cut tri_0_1707 <|
  (fitL setting half 18 108).cut tri_0_1708 <|
  (fitL setting half 18 108).cut tri_0_1709 <|
  (fitL setting half 18 108).cut tri_0_1710 <|
  (fitL setting half 18 108).cut tri_0_1711 <|
  openL setting tri_0_at_204_second
theorem tri_0_at_208_second : SecondDead (triangleB 108 14 [208]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1727 <|
  (goodL setting half 18 14 _).cutZ tri_0_1728 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1729 <|
  ColdY.none
theorem tri_0_at_208_dead : TriangleDead 108 14 [208] 0 :=
  (fitL setting half 18 108).cut tri_0_1716 <|
  (fitL setting half 18 108).cut tri_0_1717 <|
  (fitL setting half 18 108).cut tri_0_1718 <|
  (fitL setting half 18 108).cut tri_0_1719 <|
  (fitL setting half 18 108).cut tri_0_1720 <|
  (fitL setting half 18 108).cut tri_0_1721 <|
  (fitL setting half 18 108).cut tri_0_1722 <|
  (fitL setting half 18 108).cut tri_0_1723 <|
  (fitL setting half 18 108).cut tri_0_1724 <|
  (fitL setting half 18 108).cut tri_0_1725 <|
  (fitL setting half 18 108).cut tri_0_1726 <|
  openL setting tri_0_at_208_second
theorem tri_0_at_212_second : SecondDead (triangleB 108 14 [212]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1744 <|
  (goodL setting half 18 14 _).cutZ tri_0_1745 <|
  (goodL setting half 18 14 _).cutZ tri_0_1746 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1747 <|
  ColdY.none
theorem tri_0_at_212_dead : TriangleDead 108 14 [212] 0 :=
  (fitL setting half 18 108).cut tri_0_1731 <|
  (fitL setting half 18 108).cut tri_0_1732 <|
  (fitL setting half 18 108).cut tri_0_1733 <|
  (fitL setting half 18 108).cut tri_0_1734 <|
  (fitL setting half 18 108).cut tri_0_1735 <|
  (fitL setting half 18 108).cut tri_0_1736 <|
  (fitL setting half 18 108).cut tri_0_1737 <|
  (fitL setting half 18 108).cut tri_0_1738 <|
  (fitL setting half 18 108).cut tri_0_1739 <|
  (fitL setting half 18 108).cut tri_0_1740 <|
  (fitL setting half 18 108).cut tri_0_1741 <|
  (fitL setting half 18 108).cut tri_0_1742 <|
  (fitL setting half 18 108).cut tri_0_1743 <|
  openL setting tri_0_at_212_second
theorem tri_0_at_214_second : SecondDead (triangleB 108 14 [214]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1763 <|
  (goodL setting half 18 14 _).cutZ tri_0_1764 <|
  (goodL setting half 18 14 _).cutZ tri_0_1765 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1766 <|
  ColdY.none
theorem tri_0_at_214_dead : TriangleDead 108 14 [214] 0 :=
  (fitL setting half 18 108).cut tri_0_1749 <|
  (fitL setting half 18 108).cut tri_0_1750 <|
  (fitL setting half 18 108).cut tri_0_1751 <|
  (fitL setting half 18 108).cut tri_0_1752 <|
  (fitL setting half 18 108).cut tri_0_1753 <|
  (fitL setting half 18 108).cut tri_0_1754 <|
  (fitL setting half 18 108).cut tri_0_1755 <|
  (fitL setting half 18 108).cut tri_0_1756 <|
  (fitL setting half 18 108).cut tri_0_1757 <|
  (fitL setting half 18 108).cut tri_0_1758 <|
  (fitL setting half 18 108).cut tri_0_1759 <|
  (fitL setting half 18 108).cut tri_0_1760 <|
  (fitL setting half 18 108).cut tri_0_1761 <|
  (fitL setting half 18 108).cut tri_0_1762 <|
  openL setting tri_0_at_214_second
theorem tri_0_at_215_second : SecondDead (triangleB 108 14 [215]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1783 <|
  (goodL setting half 18 14 _).cutZ tri_0_1784 <|
  (goodL setting half 18 14 _).cutZ tri_0_1785 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1786 <|
  ColdY.none
theorem tri_0_at_215_dead : TriangleDead 108 14 [215] 0 :=
  (fitL setting half 18 108).cut tri_0_1767 <|
  (fitL setting half 18 108).cut tri_0_1768 <|
  (fitL setting half 18 108).cut tri_0_1769 <|
  (fitL setting half 18 108).cut tri_0_1770 <|
  (fitL setting half 18 108).cut tri_0_1771 <|
  (fitL setting half 18 108).cut tri_0_1772 <|
  (fitL setting half 18 108).cut tri_0_1773 <|
  (fitL setting half 18 108).cut tri_0_1774 <|
  (fitL setting half 18 108).cut tri_0_1775 <|
  (fitL setting half 18 108).cut tri_0_1776 <|
  (fitL setting half 18 108).cut tri_0_1777 <|
  (fitL setting half 18 108).cut tri_0_1778 <|
  (fitL setting half 18 108).cut tri_0_1779 <|
  (fitL setting half 18 108).cut tri_0_1780 <|
  (fitL setting half 18 108).cut tri_0_1781 <|
  (fitL setting half 18 108).cut tri_0_1782 <|
  openL setting tri_0_at_215_second
theorem tri_0_at_216_second : SecondDead (triangleB 108 14 [216]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1808 <|
  (goodL setting half 18 14 _).cutZ tri_0_1809 <|
  (goodL setting half 18 14 _).cutZ tri_0_1810 <|
  (goodL setting half 18 14 _).cutZ tri_0_1811 <|
  (goodL setting half 18 14 _).cutZ tri_0_1812 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1813 <|
  (goodL setting half 18 14 _).cutY tri_0_1814 <|
  ColdY.none
theorem tri_0_at_216_dead : TriangleDead 108 14 [216] 0 :=
  (fitL setting half 18 108).cut tri_0_1787 <|
  (fitL setting half 18 108).cut tri_0_1788 <|
  (fitL setting half 18 108).cut tri_0_1789 <|
  (fitL setting half 18 108).cut tri_0_1790 <|
  (fitL setting half 18 108).cut tri_0_1791 <|
  (fitL setting half 18 108).cut tri_0_1792 <|
  (fitL setting half 18 108).cut tri_0_1793 <|
  (fitL setting half 18 108).cut tri_0_1794 <|
  (fitL setting half 18 108).cut tri_0_1795 <|
  (fitL setting half 18 108).cut tri_0_1796 <|
  (fitL setting half 18 108).cut tri_0_1797 <|
  (fitL setting half 18 108).cut tri_0_1798 <|
  (fitL setting half 18 108).cut tri_0_1799 <|
  (fitL setting half 18 108).cut tri_0_1800 <|
  (fitL setting half 18 108).cut tri_0_1801 <|
  (fitL setting half 18 108).cut tri_0_1802 <|
  (fitL setting half 18 108).cut tri_0_1803 <|
  (fitL setting half 18 108).cut tri_0_1804 <|
  (fitL setting half 18 108).cut tri_0_1805 <|
  (fitL setting half 18 108).cut tri_0_1806 <|
  (fitL setting half 18 108).cut tri_0_1807 <|
  openL setting tri_0_at_216_second
theorem tri_0_at_219_second : SecondDead (triangleB 108 14 [219]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1837 <|
  (goodL setting half 18 14 _).cutZ tri_0_1838 <|
  (goodL setting half 18 14 _).cutZ tri_0_1839 <|
  (goodL setting half 18 14 _).cutZ tri_0_1840 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1841 <|
  ColdY.none
theorem tri_0_at_219_dead : TriangleDead 108 14 [219] 0 :=
  (fitL setting half 18 108).cut tri_0_1816 <|
  (fitL setting half 18 108).cut tri_0_1817 <|
  (fitL setting half 18 108).cut tri_0_1818 <|
  (fitL setting half 18 108).cut tri_0_1819 <|
  (fitL setting half 18 108).cut tri_0_1820 <|
  (fitL setting half 18 108).cut tri_0_1821 <|
  (fitL setting half 18 108).cut tri_0_1822 <|
  (fitL setting half 18 108).cut tri_0_1823 <|
  (fitL setting half 18 108).cut tri_0_1824 <|
  (fitL setting half 18 108).cut tri_0_1825 <|
  (fitL setting half 18 108).cut tri_0_1826 <|
  (fitL setting half 18 108).cut tri_0_1827 <|
  (fitL setting half 18 108).cut tri_0_1828 <|
  (fitL setting half 18 108).cut tri_0_1829 <|
  (fitL setting half 18 108).cut tri_0_1830 <|
  (fitL setting half 18 108).cut tri_0_1831 <|
  (fitL setting half 18 108).cut tri_0_1832 <|
  (fitL setting half 18 108).cut tri_0_1833 <|
  (fitL setting half 18 108).cut tri_0_1834 <|
  (fitL setting half 18 108).cut tri_0_1835 <|
  (fitL setting half 18 108).cut tri_0_1836 <|
  openL setting tri_0_at_219_second
theorem tri_0_at_228_second : SecondDead (triangleB 108 14 [228]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1859 <|
  (goodL setting half 18 14 _).cutZ tri_0_1860 <|
  (goodL setting half 18 14 _).cutZ tri_0_1861 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1862 <|
  ColdY.none
theorem tri_0_at_228_dead : TriangleDead 108 14 [228] 0 :=
  (fitL setting half 18 108).cut tri_0_1843 <|
  (fitL setting half 18 108).cut tri_0_1844 <|
  (fitL setting half 18 108).cut tri_0_1845 <|
  (fitL setting half 18 108).cut tri_0_1846 <|
  (fitL setting half 18 108).cut tri_0_1847 <|
  (fitL setting half 18 108).cut tri_0_1848 <|
  (fitL setting half 18 108).cut tri_0_1849 <|
  (fitL setting half 18 108).cut tri_0_1850 <|
  (fitL setting half 18 108).cut tri_0_1851 <|
  (fitL setting half 18 108).cut tri_0_1852 <|
  (fitL setting half 18 108).cut tri_0_1853 <|
  (fitL setting half 18 108).cut tri_0_1854 <|
  (fitL setting half 18 108).cut tri_0_1855 <|
  (fitL setting half 18 108).cut tri_0_1856 <|
  (fitL setting half 18 108).cut tri_0_1857 <|
  (fitL setting half 18 108).cut tri_0_1858 <|
  openL setting tri_0_at_228_second
theorem tri_0_at_230_second : SecondDead (triangleB 108 14 [230]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1872 <|
  (goodL setting half 18 14 _).cutZ tri_0_1873 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1874 <|
  ColdY.none
theorem tri_0_at_230_dead : TriangleDead 108 14 [230] 0 :=
  (fitL setting half 18 108).cut tri_0_1864 <|
  (fitL setting half 18 108).cut tri_0_1865 <|
  (fitL setting half 18 108).cut tri_0_1866 <|
  (fitL setting half 18 108).cut tri_0_1867 <|
  (fitL setting half 18 108).cut tri_0_1868 <|
  (fitL setting half 18 108).cut tri_0_1869 <|
  (fitL setting half 18 108).cut tri_0_1870 <|
  (fitL setting half 18 108).cut tri_0_1871 <|
  openL setting tri_0_at_230_second
theorem tri_0_at_232_second : SecondDead (triangleB 108 14 [232]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1895 <|
  (goodL setting half 18 14 _).cutZ tri_0_1896 <|
  (goodL setting half 18 14 _).cutZ tri_0_1897 <|
  (goodL setting half 18 14 _).cutZ tri_0_1898 <|
  (goodL setting half 18 14 _).cutZ tri_0_1899 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1900 <|
  (goodL setting half 18 14 _).cutY tri_0_1901 <|
  ColdY.none
theorem tri_0_at_232_dead : TriangleDead 108 14 [232] 0 :=
  (fitL setting half 18 108).cut tri_0_1876 <|
  (fitL setting half 18 108).cut tri_0_1877 <|
  (fitL setting half 18 108).cut tri_0_1878 <|
  (fitL setting half 18 108).cut tri_0_1879 <|
  (fitL setting half 18 108).cut tri_0_1880 <|
  (fitL setting half 18 108).cut tri_0_1881 <|
  (fitL setting half 18 108).cut tri_0_1882 <|
  (fitL setting half 18 108).cut tri_0_1883 <|
  (fitL setting half 18 108).cut tri_0_1884 <|
  (fitL setting half 18 108).cut tri_0_1885 <|
  (fitL setting half 18 108).cut tri_0_1886 <|
  (fitL setting half 18 108).cut tri_0_1887 <|
  (fitL setting half 18 108).cut tri_0_1888 <|
  (fitL setting half 18 108).cut tri_0_1889 <|
  (fitL setting half 18 108).cut tri_0_1890 <|
  (fitL setting half 18 108).cut tri_0_1891 <|
  (fitL setting half 18 108).cut tri_0_1892 <|
  (fitL setting half 18 108).cut tri_0_1893 <|
  (fitL setting half 18 108).cut tri_0_1894 <|
  openL setting tri_0_at_232_second
theorem tri_0_at_233_second : SecondDead (triangleB 108 14 [233]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1920 <|
  (goodL setting half 18 14 _).cutZ tri_0_1921 <|
  (goodL setting half 18 14 _).cutZ tri_0_1922 <|
  (goodL setting half 18 14 _).cutZ tri_0_1923 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1924 <|
  (goodL setting half 18 14 _).cutY tri_0_1925 <|
  ColdY.none
theorem tri_0_at_233_dead : TriangleDead 108 14 [233] 0 :=
  (fitL setting half 18 108).cut tri_0_1902 <|
  (fitL setting half 18 108).cut tri_0_1903 <|
  (fitL setting half 18 108).cut tri_0_1904 <|
  (fitL setting half 18 108).cut tri_0_1905 <|
  (fitL setting half 18 108).cut tri_0_1906 <|
  (fitL setting half 18 108).cut tri_0_1907 <|
  (fitL setting half 18 108).cut tri_0_1908 <|
  (fitL setting half 18 108).cut tri_0_1909 <|
  (fitL setting half 18 108).cut tri_0_1910 <|
  (fitL setting half 18 108).cut tri_0_1911 <|
  (fitL setting half 18 108).cut tri_0_1912 <|
  (fitL setting half 18 108).cut tri_0_1913 <|
  (fitL setting half 18 108).cut tri_0_1914 <|
  (fitL setting half 18 108).cut tri_0_1915 <|
  (fitL setting half 18 108).cut tri_0_1916 <|
  (fitL setting half 18 108).cut tri_0_1917 <|
  (fitL setting half 18 108).cut tri_0_1918 <|
  (fitL setting half 18 108).cut tri_0_1919 <|
  openL setting tri_0_at_233_second
theorem tri_0_at_248_second : SecondDead (triangleB 108 14 [248]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1939 <|
  (goodL setting half 18 14 _).cutZ tri_0_1940 <|
  (goodL setting half 18 14 _).cutZ tri_0_1941 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1942 <|
  ColdY.none
theorem tri_0_at_248_dead : TriangleDead 108 14 [248] 0 :=
  (fitL setting half 18 108).cut tri_0_1927 <|
  (fitL setting half 18 108).cut tri_0_1928 <|
  (fitL setting half 18 108).cut tri_0_1929 <|
  (fitL setting half 18 108).cut tri_0_1930 <|
  (fitL setting half 18 108).cut tri_0_1931 <|
  (fitL setting half 18 108).cut tri_0_1932 <|
  (fitL setting half 18 108).cut tri_0_1933 <|
  (fitL setting half 18 108).cut tri_0_1934 <|
  (fitL setting half 18 108).cut tri_0_1935 <|
  (fitL setting half 18 108).cut tri_0_1936 <|
  (fitL setting half 18 108).cut tri_0_1937 <|
  (fitL setting half 18 108).cut tri_0_1938 <|
  openL setting tri_0_at_248_second
theorem tri_0_at_255_second : SecondDead (triangleB 108 14 [255]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1952 <|
  (goodL setting half 18 14 _).cutZ tri_0_1953 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1954 <|
  ColdY.none
theorem tri_0_at_255_dead : TriangleDead 108 14 [255] 0 :=
  (fitL setting half 18 108).cut tri_0_1944 <|
  (fitL setting half 18 108).cut tri_0_1945 <|
  (fitL setting half 18 108).cut tri_0_1946 <|
  (fitL setting half 18 108).cut tri_0_1947 <|
  (fitL setting half 18 108).cut tri_0_1948 <|
  (fitL setting half 18 108).cut tri_0_1949 <|
  (fitL setting half 18 108).cut tri_0_1950 <|
  (fitL setting half 18 108).cut tri_0_1951 <|
  openL setting tri_0_at_255_second
theorem tri_0_at_259_second : SecondDead (triangleB 108 14 [259]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1975 <|
  (goodL setting half 18 14 _).cutZ tri_0_1976 <|
  (goodL setting half 18 14 _).cutZ tri_0_1977 <|
  (goodL setting half 18 14 _).cutZ tri_0_1978 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1979 <|
  ColdY.none
theorem tri_0_at_259_dead : TriangleDead 108 14 [259] 0 :=
  (fitL setting half 18 108).cut tri_0_1956 <|
  (fitL setting half 18 108).cut tri_0_1957 <|
  (fitL setting half 18 108).cut tri_0_1958 <|
  (fitL setting half 18 108).cut tri_0_1959 <|
  (fitL setting half 18 108).cut tri_0_1960 <|
  (fitL setting half 18 108).cut tri_0_1961 <|
  (fitL setting half 18 108).cut tri_0_1962 <|
  (fitL setting half 18 108).cut tri_0_1963 <|
  (fitL setting half 18 108).cut tri_0_1964 <|
  (fitL setting half 18 108).cut tri_0_1965 <|
  (fitL setting half 18 108).cut tri_0_1966 <|
  (fitL setting half 18 108).cut tri_0_1967 <|
  (fitL setting half 18 108).cut tri_0_1968 <|
  (fitL setting half 18 108).cut tri_0_1969 <|
  (fitL setting half 18 108).cut tri_0_1970 <|
  (fitL setting half 18 108).cut tri_0_1971 <|
  (fitL setting half 18 108).cut tri_0_1972 <|
  (fitL setting half 18 108).cut tri_0_1973 <|
  (fitL setting half 18 108).cut tri_0_1974 <|
  openL setting tri_0_at_259_second
theorem tri_0_at_260_second : SecondDead (triangleB 108 14 [260]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_1987 <|
  (goodL setting half 18 14 _).cutZ tri_0_1988 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_1989 <|
  ColdY.none
theorem tri_0_at_260_dead : TriangleDead 108 14 [260] 0 :=
  (fitL setting half 18 108).cut tri_0_1980 <|
  (fitL setting half 18 108).cut tri_0_1981 <|
  (fitL setting half 18 108).cut tri_0_1982 <|
  (fitL setting half 18 108).cut tri_0_1983 <|
  (fitL setting half 18 108).cut tri_0_1984 <|
  (fitL setting half 18 108).cut tri_0_1985 <|
  (fitL setting half 18 108).cut tri_0_1986 <|
  openL setting tri_0_at_260_second
theorem tri_0_at_263_second : SecondDead (triangleB 108 14 [263]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2000 <|
  (goodL setting half 18 14 _).cutZ tri_0_2001 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2002 <|
  ColdY.none
theorem tri_0_at_263_dead : TriangleDead 108 14 [263] 0 :=
  (fitL setting half 18 108).cut tri_0_1991 <|
  (fitL setting half 18 108).cut tri_0_1992 <|
  (fitL setting half 18 108).cut tri_0_1993 <|
  (fitL setting half 18 108).cut tri_0_1994 <|
  (fitL setting half 18 108).cut tri_0_1995 <|
  (fitL setting half 18 108).cut tri_0_1996 <|
  (fitL setting half 18 108).cut tri_0_1997 <|
  (fitL setting half 18 108).cut tri_0_1998 <|
  (fitL setting half 18 108).cut tri_0_1999 <|
  openL setting tri_0_at_263_second
theorem tri_0_at_270_second : SecondDead (triangleB 108 14 [270]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2026 <|
  (goodL setting half 18 14 _).cutZ tri_0_2027 <|
  (goodL setting half 18 14 _).cutZ tri_0_2028 <|
  (goodL setting half 18 14 _).cutZ tri_0_2029 <|
  (goodL setting half 18 14 _).cutZ tri_0_2030 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2031 <|
  (goodL setting half 18 14 _).cutY tri_0_2032 <|
  ColdY.none
theorem tri_0_at_270_dead : TriangleDead 108 14 [270] 0 :=
  (fitL setting half 18 108).cut tri_0_2004 <|
  (fitL setting half 18 108).cut tri_0_2005 <|
  (fitL setting half 18 108).cut tri_0_2006 <|
  (fitL setting half 18 108).cut tri_0_2007 <|
  (fitL setting half 18 108).cut tri_0_2008 <|
  (fitL setting half 18 108).cut tri_0_2009 <|
  (fitL setting half 18 108).cut tri_0_2010 <|
  (fitL setting half 18 108).cut tri_0_2011 <|
  (fitL setting half 18 108).cut tri_0_2012 <|
  (fitL setting half 18 108).cut tri_0_2013 <|
  (fitL setting half 18 108).cut tri_0_2014 <|
  (fitL setting half 18 108).cut tri_0_2015 <|
  (fitL setting half 18 108).cut tri_0_2016 <|
  (fitL setting half 18 108).cut tri_0_2017 <|
  (fitL setting half 18 108).cut tri_0_2018 <|
  (fitL setting half 18 108).cut tri_0_2019 <|
  (fitL setting half 18 108).cut tri_0_2020 <|
  (fitL setting half 18 108).cut tri_0_2021 <|
  (fitL setting half 18 108).cut tri_0_2022 <|
  (fitL setting half 18 108).cut tri_0_2023 <|
  (fitL setting half 18 108).cut tri_0_2024 <|
  (fitL setting half 18 108).cut tri_0_2025 <|
  openL setting tri_0_at_270_second
theorem tri_0_at_275_second : SecondDead (triangleB 108 14 [275]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2049 <|
  (goodL setting half 18 14 _).cutZ tri_0_2050 <|
  (goodL setting half 18 14 _).cutZ tri_0_2051 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2052 <|
  ColdY.none
theorem tri_0_at_275_dead : TriangleDead 108 14 [275] 0 :=
  (fitL setting half 18 108).cut tri_0_2034 <|
  (fitL setting half 18 108).cut tri_0_2035 <|
  (fitL setting half 18 108).cut tri_0_2036 <|
  (fitL setting half 18 108).cut tri_0_2037 <|
  (fitL setting half 18 108).cut tri_0_2038 <|
  (fitL setting half 18 108).cut tri_0_2039 <|
  (fitL setting half 18 108).cut tri_0_2040 <|
  (fitL setting half 18 108).cut tri_0_2041 <|
  (fitL setting half 18 108).cut tri_0_2042 <|
  (fitL setting half 18 108).cut tri_0_2043 <|
  (fitL setting half 18 108).cut tri_0_2044 <|
  (fitL setting half 18 108).cut tri_0_2045 <|
  (fitL setting half 18 108).cut tri_0_2046 <|
  (fitL setting half 18 108).cut tri_0_2047 <|
  (fitL setting half 18 108).cut tri_0_2048 <|
  openL setting tri_0_at_275_second
theorem tri_0_at_279_second : SecondDead (triangleB 108 14 [279]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2063 <|
  (goodL setting half 18 14 _).cutZ tri_0_2064 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2065 <|
  ColdY.none
theorem tri_0_at_279_dead : TriangleDead 108 14 [279] 0 :=
  (fitL setting half 18 108).cut tri_0_2054 <|
  (fitL setting half 18 108).cut tri_0_2055 <|
  (fitL setting half 18 108).cut tri_0_2056 <|
  (fitL setting half 18 108).cut tri_0_2057 <|
  (fitL setting half 18 108).cut tri_0_2058 <|
  (fitL setting half 18 108).cut tri_0_2059 <|
  (fitL setting half 18 108).cut tri_0_2060 <|
  (fitL setting half 18 108).cut tri_0_2061 <|
  (fitL setting half 18 108).cut tri_0_2062 <|
  openL setting tri_0_at_279_second
theorem tri_0_at_281_second : SecondDead (triangleB 108 14 [281]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2085 <|
  (goodL setting half 18 14 _).cutZ tri_0_2086 <|
  (goodL setting half 18 14 _).cutZ tri_0_2087 <|
  (goodL setting half 18 14 _).cutZ tri_0_2088 <|
  (goodL setting half 18 14 _).cutZ tri_0_2089 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2090 <|
  ColdY.none
theorem tri_0_at_281_dead : TriangleDead 108 14 [281] 0 :=
  (fitL setting half 18 108).cut tri_0_2067 <|
  (fitL setting half 18 108).cut tri_0_2068 <|
  (fitL setting half 18 108).cut tri_0_2069 <|
  (fitL setting half 18 108).cut tri_0_2070 <|
  (fitL setting half 18 108).cut tri_0_2071 <|
  (fitL setting half 18 108).cut tri_0_2072 <|
  (fitL setting half 18 108).cut tri_0_2073 <|
  (fitL setting half 18 108).cut tri_0_2074 <|
  (fitL setting half 18 108).cut tri_0_2075 <|
  (fitL setting half 18 108).cut tri_0_2076 <|
  (fitL setting half 18 108).cut tri_0_2077 <|
  (fitL setting half 18 108).cut tri_0_2078 <|
  (fitL setting half 18 108).cut tri_0_2079 <|
  (fitL setting half 18 108).cut tri_0_2080 <|
  (fitL setting half 18 108).cut tri_0_2081 <|
  (fitL setting half 18 108).cut tri_0_2082 <|
  (fitL setting half 18 108).cut tri_0_2083 <|
  (fitL setting half 18 108).cut tri_0_2084 <|
  openL setting tri_0_at_281_second
theorem tri_0_at_282_second : SecondDead (triangleB 108 14 [282]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2103 <|
  (goodL setting half 18 14 _).cutZ tri_0_2104 <|
  (goodL setting half 18 14 _).cutZ tri_0_2105 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2106 <|
  ColdY.none
theorem tri_0_at_282_dead : TriangleDead 108 14 [282] 0 :=
  (fitL setting half 18 108).cut tri_0_2091 <|
  (fitL setting half 18 108).cut tri_0_2092 <|
  (fitL setting half 18 108).cut tri_0_2093 <|
  (fitL setting half 18 108).cut tri_0_2094 <|
  (fitL setting half 18 108).cut tri_0_2095 <|
  (fitL setting half 18 108).cut tri_0_2096 <|
  (fitL setting half 18 108).cut tri_0_2097 <|
  (fitL setting half 18 108).cut tri_0_2098 <|
  (fitL setting half 18 108).cut tri_0_2099 <|
  (fitL setting half 18 108).cut tri_0_2100 <|
  (fitL setting half 18 108).cut tri_0_2101 <|
  (fitL setting half 18 108).cut tri_0_2102 <|
  openL setting tri_0_at_282_second
theorem tri_0_at_287_second : SecondDead (triangleB 108 14 [287]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2120 <|
  (goodL setting half 18 14 _).cutZ tri_0_2121 <|
  (goodL setting half 18 14 _).cutZ tri_0_2122 <|
  (goodL setting half 18 14 _).cutZ tri_0_2123 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2124 <|
  ColdY.none
theorem tri_0_at_287_dead : TriangleDead 108 14 [287] 0 :=
  (fitL setting half 18 108).cut tri_0_2108 <|
  (fitL setting half 18 108).cut tri_0_2109 <|
  (fitL setting half 18 108).cut tri_0_2110 <|
  (fitL setting half 18 108).cut tri_0_2111 <|
  (fitL setting half 18 108).cut tri_0_2112 <|
  (fitL setting half 18 108).cut tri_0_2113 <|
  (fitL setting half 18 108).cut tri_0_2114 <|
  (fitL setting half 18 108).cut tri_0_2115 <|
  (fitL setting half 18 108).cut tri_0_2116 <|
  (fitL setting half 18 108).cut tri_0_2117 <|
  (fitL setting half 18 108).cut tri_0_2118 <|
  (fitL setting half 18 108).cut tri_0_2119 <|
  openL setting tri_0_at_287_second
theorem tri_0_at_288_second : SecondDead (triangleB 108 14 [288]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2136 <|
  (goodL setting half 18 14 _).cutZ tri_0_2137 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2138 <|
  ColdY.none
theorem tri_0_at_288_dead : TriangleDead 108 14 [288] 0 :=
  (fitL setting half 18 108).cut tri_0_2125 <|
  (fitL setting half 18 108).cut tri_0_2126 <|
  (fitL setting half 18 108).cut tri_0_2127 <|
  (fitL setting half 18 108).cut tri_0_2128 <|
  (fitL setting half 18 108).cut tri_0_2129 <|
  (fitL setting half 18 108).cut tri_0_2130 <|
  (fitL setting half 18 108).cut tri_0_2131 <|
  (fitL setting half 18 108).cut tri_0_2132 <|
  (fitL setting half 18 108).cut tri_0_2133 <|
  (fitL setting half 18 108).cut tri_0_2134 <|
  (fitL setting half 18 108).cut tri_0_2135 <|
  openL setting tri_0_at_288_second
theorem tri_0_at_290_second : SecondDead (triangleB 108 14 [290]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2150 <|
  (goodL setting half 18 14 _).cutZ tri_0_2151 <|
  (goodL setting half 18 14 _).cutZ tri_0_2152 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2153 <|
  ColdY.none
theorem tri_0_at_290_dead : TriangleDead 108 14 [290] 0 :=
  (fitL setting half 18 108).cut tri_0_2140 <|
  (fitL setting half 18 108).cut tri_0_2141 <|
  (fitL setting half 18 108).cut tri_0_2142 <|
  (fitL setting half 18 108).cut tri_0_2143 <|
  (fitL setting half 18 108).cut tri_0_2144 <|
  (fitL setting half 18 108).cut tri_0_2145 <|
  (fitL setting half 18 108).cut tri_0_2146 <|
  (fitL setting half 18 108).cut tri_0_2147 <|
  (fitL setting half 18 108).cut tri_0_2148 <|
  (fitL setting half 18 108).cut tri_0_2149 <|
  openL setting tri_0_at_290_second
theorem tri_0_at_296_second : SecondDead (triangleB 108 14 [296]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2170 <|
  (goodL setting half 18 14 _).cutZ tri_0_2171 <|
  (goodL setting half 18 14 _).cutZ tri_0_2172 <|
  (goodL setting half 18 14 _).cutZ tri_0_2173 <|
  (goodL setting half 18 14 _).cutZ tri_0_2174 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2175 <|
  ColdY.none
theorem tri_0_at_296_dead : TriangleDead 108 14 [296] 0 :=
  (fitL setting half 18 108).cut tri_0_2155 <|
  (fitL setting half 18 108).cut tri_0_2156 <|
  (fitL setting half 18 108).cut tri_0_2157 <|
  (fitL setting half 18 108).cut tri_0_2158 <|
  (fitL setting half 18 108).cut tri_0_2159 <|
  (fitL setting half 18 108).cut tri_0_2160 <|
  (fitL setting half 18 108).cut tri_0_2161 <|
  (fitL setting half 18 108).cut tri_0_2162 <|
  (fitL setting half 18 108).cut tri_0_2163 <|
  (fitL setting half 18 108).cut tri_0_2164 <|
  (fitL setting half 18 108).cut tri_0_2165 <|
  (fitL setting half 18 108).cut tri_0_2166 <|
  (fitL setting half 18 108).cut tri_0_2167 <|
  (fitL setting half 18 108).cut tri_0_2168 <|
  (fitL setting half 18 108).cut tri_0_2169 <|
  openL setting tri_0_at_296_second
theorem tri_0_at_299_second : SecondDead (triangleB 108 14 [299]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2186 <|
  (goodL setting half 18 14 _).cutZ tri_0_2187 <|
  (goodL setting half 18 14 _).cutZ tri_0_2188 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2189 <|
  ColdY.none
theorem tri_0_at_299_dead : TriangleDead 108 14 [299] 0 :=
  (fitL setting half 18 108).cut tri_0_2177 <|
  (fitL setting half 18 108).cut tri_0_2178 <|
  (fitL setting half 18 108).cut tri_0_2179 <|
  (fitL setting half 18 108).cut tri_0_2180 <|
  (fitL setting half 18 108).cut tri_0_2181 <|
  (fitL setting half 18 108).cut tri_0_2182 <|
  (fitL setting half 18 108).cut tri_0_2183 <|
  (fitL setting half 18 108).cut tri_0_2184 <|
  (fitL setting half 18 108).cut tri_0_2185 <|
  openL setting tri_0_at_299_second
theorem tri_0_at_304_second : SecondDead (triangleB 108 14 [304]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2198 <|
  (goodL setting half 18 14 _).cutZ tri_0_2199 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2200 <|
  ColdY.none
theorem tri_0_at_304_dead : TriangleDead 108 14 [304] 0 :=
  (fitL setting half 18 108).cut tri_0_2191 <|
  (fitL setting half 18 108).cut tri_0_2192 <|
  (fitL setting half 18 108).cut tri_0_2193 <|
  (fitL setting half 18 108).cut tri_0_2194 <|
  (fitL setting half 18 108).cut tri_0_2195 <|
  (fitL setting half 18 108).cut tri_0_2196 <|
  (fitL setting half 18 108).cut tri_0_2197 <|
  openL setting tri_0_at_304_second
theorem tri_0_at_312_second : SecondDead (triangleB 108 14 [312]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2210 <|
  (goodL setting half 18 14 _).cutZ tri_0_2211 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2212 <|
  ColdY.none
theorem tri_0_at_312_dead : TriangleDead 108 14 [312] 0 :=
  (fitL setting half 18 108).cut tri_0_2202 <|
  (fitL setting half 18 108).cut tri_0_2203 <|
  (fitL setting half 18 108).cut tri_0_2204 <|
  (fitL setting half 18 108).cut tri_0_2205 <|
  (fitL setting half 18 108).cut tri_0_2206 <|
  (fitL setting half 18 108).cut tri_0_2207 <|
  (fitL setting half 18 108).cut tri_0_2208 <|
  (fitL setting half 18 108).cut tri_0_2209 <|
  openL setting tri_0_at_312_second
theorem tri_0_at_325_second : SecondDead (triangleB 108 14 [325]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2221 <|
  (goodL setting half 18 14 _).cutZ tri_0_2222 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2223 <|
  ColdY.none
theorem tri_0_at_325_dead : TriangleDead 108 14 [325] 0 :=
  (fitL setting half 18 108).cut tri_0_2214 <|
  (fitL setting half 18 108).cut tri_0_2215 <|
  (fitL setting half 18 108).cut tri_0_2216 <|
  (fitL setting half 18 108).cut tri_0_2217 <|
  (fitL setting half 18 108).cut tri_0_2218 <|
  (fitL setting half 18 108).cut tri_0_2219 <|
  (fitL setting half 18 108).cut tri_0_2220 <|
  openL setting tri_0_at_325_second
theorem tri_0_at_334_second : SecondDead (triangleB 108 14 [334]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2235 <|
  (goodL setting half 18 14 _).cutZ tri_0_2236 <|
  (goodL setting half 18 14 _).cutZ tri_0_2237 <|
  (goodL setting half 18 14 _).cutZ tri_0_2238 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2239 <|
  ColdY.none
theorem tri_0_at_334_dead : TriangleDead 108 14 [334] 0 :=
  (fitL setting half 18 108).cut tri_0_2225 <|
  (fitL setting half 18 108).cut tri_0_2226 <|
  (fitL setting half 18 108).cut tri_0_2227 <|
  (fitL setting half 18 108).cut tri_0_2228 <|
  (fitL setting half 18 108).cut tri_0_2229 <|
  (fitL setting half 18 108).cut tri_0_2230 <|
  (fitL setting half 18 108).cut tri_0_2231 <|
  (fitL setting half 18 108).cut tri_0_2232 <|
  (fitL setting half 18 108).cut tri_0_2233 <|
  (fitL setting half 18 108).cut tri_0_2234 <|
  openL setting tri_0_at_334_second
theorem tri_0_at_335_second : SecondDead (triangleB 108 14 [335]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2252 <|
  (goodL setting half 18 14 _).cutZ tri_0_2253 <|
  (goodL setting half 18 14 _).cutZ tri_0_2254 <|
  (goodL setting half 18 14 _).cutZ tri_0_2255 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2256 <|
  ColdY.none
theorem tri_0_at_335_dead : TriangleDead 108 14 [335] 0 :=
  (fitL setting half 18 108).cut tri_0_2240 <|
  (fitL setting half 18 108).cut tri_0_2241 <|
  (fitL setting half 18 108).cut tri_0_2242 <|
  (fitL setting half 18 108).cut tri_0_2243 <|
  (fitL setting half 18 108).cut tri_0_2244 <|
  (fitL setting half 18 108).cut tri_0_2245 <|
  (fitL setting half 18 108).cut tri_0_2246 <|
  (fitL setting half 18 108).cut tri_0_2247 <|
  (fitL setting half 18 108).cut tri_0_2248 <|
  (fitL setting half 18 108).cut tri_0_2249 <|
  (fitL setting half 18 108).cut tri_0_2250 <|
  (fitL setting half 18 108).cut tri_0_2251 <|
  openL setting tri_0_at_335_second
theorem tri_0_at_338_second : SecondDead (triangleB 108 14 [338]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2267 <|
  (goodL setting half 18 14 _).cutZ tri_0_2268 <|
  (goodL setting half 18 14 _).cutZ tri_0_2269 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2270 <|
  ColdY.none
theorem tri_0_at_338_dead : TriangleDead 108 14 [338] 0 :=
  (fitL setting half 18 108).cut tri_0_2258 <|
  (fitL setting half 18 108).cut tri_0_2259 <|
  (fitL setting half 18 108).cut tri_0_2260 <|
  (fitL setting half 18 108).cut tri_0_2261 <|
  (fitL setting half 18 108).cut tri_0_2262 <|
  (fitL setting half 18 108).cut tri_0_2263 <|
  (fitL setting half 18 108).cut tri_0_2264 <|
  (fitL setting half 18 108).cut tri_0_2265 <|
  (fitL setting half 18 108).cut tri_0_2266 <|
  openL setting tri_0_at_338_second
theorem tri_0_at_339_second : SecondDead (triangleB 108 14 [339]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2279 <|
  (goodL setting half 18 14 _).cutZ tri_0_2280 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2281 <|
  ColdY.none
theorem tri_0_at_339_dead : TriangleDead 108 14 [339] 0 :=
  (fitL setting half 18 108).cut tri_0_2271 <|
  (fitL setting half 18 108).cut tri_0_2272 <|
  (fitL setting half 18 108).cut tri_0_2273 <|
  (fitL setting half 18 108).cut tri_0_2274 <|
  (fitL setting half 18 108).cut tri_0_2275 <|
  (fitL setting half 18 108).cut tri_0_2276 <|
  (fitL setting half 18 108).cut tri_0_2277 <|
  (fitL setting half 18 108).cut tri_0_2278 <|
  openL setting tri_0_at_339_second
theorem tri_0_at_340_second : SecondDead (triangleB 108 14 [340]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2293 <|
  (goodL setting half 18 14 _).cutZ tri_0_2294 <|
  (goodL setting half 18 14 _).cutZ tri_0_2295 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2296 <|
  ColdY.none
theorem tri_0_at_340_dead : TriangleDead 108 14 [340] 0 :=
  (fitL setting half 18 108).cut tri_0_2282 <|
  (fitL setting half 18 108).cut tri_0_2283 <|
  (fitL setting half 18 108).cut tri_0_2284 <|
  (fitL setting half 18 108).cut tri_0_2285 <|
  (fitL setting half 18 108).cut tri_0_2286 <|
  (fitL setting half 18 108).cut tri_0_2287 <|
  (fitL setting half 18 108).cut tri_0_2288 <|
  (fitL setting half 18 108).cut tri_0_2289 <|
  (fitL setting half 18 108).cut tri_0_2290 <|
  (fitL setting half 18 108).cut tri_0_2291 <|
  (fitL setting half 18 108).cut tri_0_2292 <|
  openL setting tri_0_at_340_second
theorem tri_0_at_341_second : SecondDead (triangleB 108 14 [341]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2304 <|
  (goodL setting half 18 14 _).cutZ tri_0_2305 <|
  (goodL setting half 18 14 _).cutZ tri_0_2306 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2307 <|
  ColdY.none
theorem tri_0_at_341_dead : TriangleDead 108 14 [341] 0 :=
  (fitL setting half 18 108).cut tri_0_2297 <|
  (fitL setting half 18 108).cut tri_0_2298 <|
  (fitL setting half 18 108).cut tri_0_2299 <|
  (fitL setting half 18 108).cut tri_0_2300 <|
  (fitL setting half 18 108).cut tri_0_2301 <|
  (fitL setting half 18 108).cut tri_0_2302 <|
  (fitL setting half 18 108).cut tri_0_2303 <|
  openL setting tri_0_at_341_second
theorem tri_0_at_342_second : SecondDead (triangleB 108 14 [342]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2321 <|
  (goodL setting half 18 14 _).cutZ tri_0_2322 <|
  (goodL setting half 18 14 _).cutZ tri_0_2323 <|
  (goodL setting half 18 14 _).cutZ tri_0_2324 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2325 <|
  ColdY.none
theorem tri_0_at_342_dead : TriangleDead 108 14 [342] 0 :=
  (fitL setting half 18 108).cut tri_0_2308 <|
  (fitL setting half 18 108).cut tri_0_2309 <|
  (fitL setting half 18 108).cut tri_0_2310 <|
  (fitL setting half 18 108).cut tri_0_2311 <|
  (fitL setting half 18 108).cut tri_0_2312 <|
  (fitL setting half 18 108).cut tri_0_2313 <|
  (fitL setting half 18 108).cut tri_0_2314 <|
  (fitL setting half 18 108).cut tri_0_2315 <|
  (fitL setting half 18 108).cut tri_0_2316 <|
  (fitL setting half 18 108).cut tri_0_2317 <|
  (fitL setting half 18 108).cut tri_0_2318 <|
  (fitL setting half 18 108).cut tri_0_2319 <|
  (fitL setting half 18 108).cut tri_0_2320 <|
  openL setting tri_0_at_342_second
theorem tri_0_at_345_second : SecondDead (triangleB 108 14 [345]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2335 <|
  (goodL setting half 18 14 _).cutZ tri_0_2336 <|
  (goodL setting half 18 14 _).cutZ tri_0_2337 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2338 <|
  ColdY.none
theorem tri_0_at_345_dead : TriangleDead 108 14 [345] 0 :=
  (fitL setting half 18 108).cut tri_0_2327 <|
  (fitL setting half 18 108).cut tri_0_2328 <|
  (fitL setting half 18 108).cut tri_0_2329 <|
  (fitL setting half 18 108).cut tri_0_2330 <|
  (fitL setting half 18 108).cut tri_0_2331 <|
  (fitL setting half 18 108).cut tri_0_2332 <|
  (fitL setting half 18 108).cut tri_0_2333 <|
  (fitL setting half 18 108).cut tri_0_2334 <|
  openL setting tri_0_at_345_second
theorem tri_0_at_346_second : SecondDead (triangleB 108 14 [346]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2350 <|
  (goodL setting half 18 14 _).cutZ tri_0_2351 <|
  (goodL setting half 18 14 _).cutZ tri_0_2352 <|
  (goodL setting half 18 14 _).cutZ tri_0_2353 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2354 <|
  ColdY.none
theorem tri_0_at_346_dead : TriangleDead 108 14 [346] 0 :=
  (fitL setting half 18 108).cut tri_0_2339 <|
  (fitL setting half 18 108).cut tri_0_2340 <|
  (fitL setting half 18 108).cut tri_0_2341 <|
  (fitL setting half 18 108).cut tri_0_2342 <|
  (fitL setting half 18 108).cut tri_0_2343 <|
  (fitL setting half 18 108).cut tri_0_2344 <|
  (fitL setting half 18 108).cut tri_0_2345 <|
  (fitL setting half 18 108).cut tri_0_2346 <|
  (fitL setting half 18 108).cut tri_0_2347 <|
  (fitL setting half 18 108).cut tri_0_2348 <|
  (fitL setting half 18 108).cut tri_0_2349 <|
  openL setting tri_0_at_346_second
theorem tri_0_at_366_second : SecondDead (triangleB 108 14 [366]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2365 <|
  (goodL setting half 18 14 _).cutZ tri_0_2366 <|
  (goodL setting half 18 14 _).cutZ tri_0_2367 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2368 <|
  ColdY.none
theorem tri_0_at_366_dead : TriangleDead 108 14 [366] 0 :=
  (fitL setting half 18 108).cut tri_0_2356 <|
  (fitL setting half 18 108).cut tri_0_2357 <|
  (fitL setting half 18 108).cut tri_0_2358 <|
  (fitL setting half 18 108).cut tri_0_2359 <|
  (fitL setting half 18 108).cut tri_0_2360 <|
  (fitL setting half 18 108).cut tri_0_2361 <|
  (fitL setting half 18 108).cut tri_0_2362 <|
  (fitL setting half 18 108).cut tri_0_2363 <|
  (fitL setting half 18 108).cut tri_0_2364 <|
  openL setting tri_0_at_366_second
theorem tri_0_at_367_second : SecondDead (triangleB 108 14 [367]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2376 <|
  (goodL setting half 18 14 _).cutZ tri_0_2377 <|
  (goodL setting half 18 14 _).cutZ tri_0_2378 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2379 <|
  ColdY.none
theorem tri_0_at_367_dead : TriangleDead 108 14 [367] 0 :=
  (fitL setting half 18 108).cut tri_0_2369 <|
  (fitL setting half 18 108).cut tri_0_2370 <|
  (fitL setting half 18 108).cut tri_0_2371 <|
  (fitL setting half 18 108).cut tri_0_2372 <|
  (fitL setting half 18 108).cut tri_0_2373 <|
  (fitL setting half 18 108).cut tri_0_2374 <|
  (fitL setting half 18 108).cut tri_0_2375 <|
  openL setting tri_0_at_367_second
theorem tri_0_at_368_second : SecondDead (triangleB 108 14 [368]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2388 <|
  (goodL setting half 18 14 _).cutZ tri_0_2389 <|
  (goodL setting half 18 14 _).cutZ tri_0_2390 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2391 <|
  ColdY.none
theorem tri_0_at_368_dead : TriangleDead 108 14 [368] 0 :=
  (fitL setting half 18 108).cut tri_0_2380 <|
  (fitL setting half 18 108).cut tri_0_2381 <|
  (fitL setting half 18 108).cut tri_0_2382 <|
  (fitL setting half 18 108).cut tri_0_2383 <|
  (fitL setting half 18 108).cut tri_0_2384 <|
  (fitL setting half 18 108).cut tri_0_2385 <|
  (fitL setting half 18 108).cut tri_0_2386 <|
  (fitL setting half 18 108).cut tri_0_2387 <|
  openL setting tri_0_at_368_second
theorem tri_0_at_383_second : SecondDead (triangleB 108 14 [383]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2405 <|
  (goodL setting half 18 14 _).cutZ tri_0_2406 <|
  (goodL setting half 18 14 _).cutZ tri_0_2407 <|
  (goodL setting half 18 14 _).cutZ tri_0_2408 <|
  (goodL setting half 18 14 _).cutZ tri_0_2409 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2410 <|
  (goodL setting half 18 14 _).cutY tri_0_2411 <|
  ColdY.none
theorem tri_0_at_383_dead : TriangleDead 108 14 [383] 0 :=
  (fitL setting half 18 108).cut tri_0_2393 <|
  (fitL setting half 18 108).cut tri_0_2394 <|
  (fitL setting half 18 108).cut tri_0_2395 <|
  (fitL setting half 18 108).cut tri_0_2396 <|
  (fitL setting half 18 108).cut tri_0_2397 <|
  (fitL setting half 18 108).cut tri_0_2398 <|
  (fitL setting half 18 108).cut tri_0_2399 <|
  (fitL setting half 18 108).cut tri_0_2400 <|
  (fitL setting half 18 108).cut tri_0_2401 <|
  (fitL setting half 18 108).cut tri_0_2402 <|
  (fitL setting half 18 108).cut tri_0_2403 <|
  (fitL setting half 18 108).cut tri_0_2404 <|
  openL setting tri_0_at_383_second
theorem tri_0_at_387_second : SecondDead (triangleB 108 14 [387]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2421 <|
  (goodL setting half 18 14 _).cutZ tri_0_2422 <|
  (goodL setting half 18 14 _).cutZ tri_0_2423 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2424 <|
  ColdY.none
theorem tri_0_at_387_dead : TriangleDead 108 14 [387] 0 :=
  (fitL setting half 18 108).cut tri_0_2413 <|
  (fitL setting half 18 108).cut tri_0_2414 <|
  (fitL setting half 18 108).cut tri_0_2415 <|
  (fitL setting half 18 108).cut tri_0_2416 <|
  (fitL setting half 18 108).cut tri_0_2417 <|
  (fitL setting half 18 108).cut tri_0_2418 <|
  (fitL setting half 18 108).cut tri_0_2419 <|
  (fitL setting half 18 108).cut tri_0_2420 <|
  openL setting tri_0_at_387_second
theorem tri_0_at_389_second : SecondDead (triangleB 108 14 [389]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2435 <|
  (goodL setting half 18 14 _).cutZ tri_0_2436 <|
  (goodL setting half 18 14 _).cutZ tri_0_2437 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2438 <|
  ColdY.none
theorem tri_0_at_389_dead : TriangleDead 108 14 [389] 0 :=
  (fitL setting half 18 108).cut tri_0_2426 <|
  (fitL setting half 18 108).cut tri_0_2427 <|
  (fitL setting half 18 108).cut tri_0_2428 <|
  (fitL setting half 18 108).cut tri_0_2429 <|
  (fitL setting half 18 108).cut tri_0_2430 <|
  (fitL setting half 18 108).cut tri_0_2431 <|
  (fitL setting half 18 108).cut tri_0_2432 <|
  (fitL setting half 18 108).cut tri_0_2433 <|
  (fitL setting half 18 108).cut tri_0_2434 <|
  openL setting tri_0_at_389_second
theorem tri_0_at_390_second : SecondDead (triangleB 108 14 [390]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2449 <|
  (goodL setting half 18 14 _).cutZ tri_0_2450 <|
  (goodL setting half 18 14 _).cutZ tri_0_2451 <|
  (goodL setting half 18 14 _).cutZ tri_0_2452 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2453 <|
  ColdY.none
theorem tri_0_at_390_dead : TriangleDead 108 14 [390] 0 :=
  (fitL setting half 18 108).cut tri_0_2439 <|
  (fitL setting half 18 108).cut tri_0_2440 <|
  (fitL setting half 18 108).cut tri_0_2441 <|
  (fitL setting half 18 108).cut tri_0_2442 <|
  (fitL setting half 18 108).cut tri_0_2443 <|
  (fitL setting half 18 108).cut tri_0_2444 <|
  (fitL setting half 18 108).cut tri_0_2445 <|
  (fitL setting half 18 108).cut tri_0_2446 <|
  (fitL setting half 18 108).cut tri_0_2447 <|
  (fitL setting half 18 108).cut tri_0_2448 <|
  openL setting tri_0_at_390_second
theorem tri_0_at_392_second : SecondDead (triangleB 108 14 [392]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2466 <|
  (goodL setting half 18 14 _).cutZ tri_0_2467 <|
  (goodL setting half 18 14 _).cutZ tri_0_2468 <|
  (goodL setting half 18 14 _).cutZ tri_0_2469 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2470 <|
  ColdY.none
theorem tri_0_at_392_dead : TriangleDead 108 14 [392] 0 :=
  (fitL setting half 18 108).cut tri_0_2455 <|
  (fitL setting half 18 108).cut tri_0_2456 <|
  (fitL setting half 18 108).cut tri_0_2457 <|
  (fitL setting half 18 108).cut tri_0_2458 <|
  (fitL setting half 18 108).cut tri_0_2459 <|
  (fitL setting half 18 108).cut tri_0_2460 <|
  (fitL setting half 18 108).cut tri_0_2461 <|
  (fitL setting half 18 108).cut tri_0_2462 <|
  (fitL setting half 18 108).cut tri_0_2463 <|
  (fitL setting half 18 108).cut tri_0_2464 <|
  (fitL setting half 18 108).cut tri_0_2465 <|
  openL setting tri_0_at_392_second
theorem tri_0_at_393_second : SecondDead (triangleB 108 14 [393]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2481 <|
  (goodL setting half 18 14 _).cutZ tri_0_2482 <|
  (goodL setting half 18 14 _).cutZ tri_0_2483 <|
  (goodL setting half 18 14 _).cutZ tri_0_2484 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2485 <|
  ColdY.none
theorem tri_0_at_393_dead : TriangleDead 108 14 [393] 0 :=
  (fitL setting half 18 108).cut tri_0_2471 <|
  (fitL setting half 18 108).cut tri_0_2472 <|
  (fitL setting half 18 108).cut tri_0_2473 <|
  (fitL setting half 18 108).cut tri_0_2474 <|
  (fitL setting half 18 108).cut tri_0_2475 <|
  (fitL setting half 18 108).cut tri_0_2476 <|
  (fitL setting half 18 108).cut tri_0_2477 <|
  (fitL setting half 18 108).cut tri_0_2478 <|
  (fitL setting half 18 108).cut tri_0_2479 <|
  (fitL setting half 18 108).cut tri_0_2480 <|
  openL setting tri_0_at_393_second
theorem tri_0_at_395_second : SecondDead (triangleB 108 14 [395]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2494 <|
  (goodL setting half 18 14 _).cutZ tri_0_2495 <|
  (goodL setting half 18 14 _).cutZ tri_0_2496 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2497 <|
  ColdY.none
theorem tri_0_at_395_dead : TriangleDead 108 14 [395] 0 :=
  (fitL setting half 18 108).cut tri_0_2487 <|
  (fitL setting half 18 108).cut tri_0_2488 <|
  (fitL setting half 18 108).cut tri_0_2489 <|
  (fitL setting half 18 108).cut tri_0_2490 <|
  (fitL setting half 18 108).cut tri_0_2491 <|
  (fitL setting half 18 108).cut tri_0_2492 <|
  (fitL setting half 18 108).cut tri_0_2493 <|
  openL setting tri_0_at_395_second
theorem tri_0_at_396_second : SecondDead (triangleB 108 14 [396]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2509 <|
  (goodL setting half 18 14 _).cutZ tri_0_2510 <|
  (goodL setting half 18 14 _).cutZ tri_0_2511 <|
  (goodL setting half 18 14 _).cutZ tri_0_2512 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2513 <|
  ColdY.none
theorem tri_0_at_396_dead : TriangleDead 108 14 [396] 0 :=
  (fitL setting half 18 108).cut tri_0_2498 <|
  (fitL setting half 18 108).cut tri_0_2499 <|
  (fitL setting half 18 108).cut tri_0_2500 <|
  (fitL setting half 18 108).cut tri_0_2501 <|
  (fitL setting half 18 108).cut tri_0_2502 <|
  (fitL setting half 18 108).cut tri_0_2503 <|
  (fitL setting half 18 108).cut tri_0_2504 <|
  (fitL setting half 18 108).cut tri_0_2505 <|
  (fitL setting half 18 108).cut tri_0_2506 <|
  (fitL setting half 18 108).cut tri_0_2507 <|
  (fitL setting half 18 108).cut tri_0_2508 <|
  openL setting tri_0_at_396_second
theorem tri_0_at_398_second : SecondDead (triangleB 108 14 [398]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2522 <|
  (goodL setting half 18 14 _).cutZ tri_0_2523 <|
  (goodL setting half 18 14 _).cutZ tri_0_2524 <|
  (goodL setting half 18 14 _).cutZ tri_0_2525 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2526 <|
  ColdY.none
theorem tri_0_at_398_dead : TriangleDead 108 14 [398] 0 :=
  (fitL setting half 18 108).cut tri_0_2515 <|
  (fitL setting half 18 108).cut tri_0_2516 <|
  (fitL setting half 18 108).cut tri_0_2517 <|
  (fitL setting half 18 108).cut tri_0_2518 <|
  (fitL setting half 18 108).cut tri_0_2519 <|
  (fitL setting half 18 108).cut tri_0_2520 <|
  (fitL setting half 18 108).cut tri_0_2521 <|
  openL setting tri_0_at_398_second
theorem tri_0_at_399_second : SecondDead (triangleB 108 14 [399]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2532 <|
  (goodL setting half 18 14 _).cutZ tri_0_2533 <|
  (goodL setting half 18 14 _).cutZ tri_0_2534 <|
  (goodL setting half 18 14 _).cutZ tri_0_2535 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2536 <|
  ColdY.none
theorem tri_0_at_399_dead : TriangleDead 108 14 [399] 0 :=
  (fitL setting half 18 108).cut tri_0_2527 <|
  (fitL setting half 18 108).cut tri_0_2528 <|
  (fitL setting half 18 108).cut tri_0_2529 <|
  (fitL setting half 18 108).cut tri_0_2530 <|
  (fitL setting half 18 108).cut tri_0_2531 <|
  openL setting tri_0_at_399_second
theorem tri_0_at_401_second : SecondDead (triangleB 108 14 [401]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2542 <|
  (goodL setting half 18 14 _).cutZ tri_0_2543 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2544 <|
  ColdY.none
theorem tri_0_at_401_dead : TriangleDead 108 14 [401] 0 :=
  (fitL setting half 18 108).cut tri_0_2538 <|
  (fitL setting half 18 108).cut tri_0_2539 <|
  (fitL setting half 18 108).cut tri_0_2540 <|
  (fitL setting half 18 108).cut tri_0_2541 <|
  openL setting tri_0_at_401_second
theorem tri_0_at_405_dead : TriangleDead 108 14 [405] 0 :=
  (fitL setting half 18 108).cut tri_0_2546 <|
  (fitL setting half 18 108).cut tri_0_2547 <|
  (fitL setting half 18 108).cut tri_0_2548 <|
  (fitL setting half 18 108).cut tri_0_2549 <|
  (fitL setting half 18 108).stop tri_0_2550
theorem tri_0_at_420_second : SecondDead (triangleB 108 14 [420]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2557 <|
  (goodL setting half 18 14 _).cutZ tri_0_2558 <|
  (goodL setting half 18 14 _).cutZ tri_0_2559 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2560 <|
  ColdY.none
theorem tri_0_at_420_dead : TriangleDead 108 14 [420] 0 :=
  (fitL setting half 18 108).cut tri_0_2552 <|
  (fitL setting half 18 108).cut tri_0_2553 <|
  (fitL setting half 18 108).cut tri_0_2554 <|
  (fitL setting half 18 108).cut tri_0_2555 <|
  (fitL setting half 18 108).cut tri_0_2556 <|
  openL setting tri_0_at_420_second
theorem tri_0_at_421_second : SecondDead (triangleB 108 14 [421]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2566 <|
  (goodL setting half 18 14 _).cutZ tri_0_2567 <|
  (goodL setting half 18 14 _).cutZ tri_0_2568 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2569 <|
  ColdY.none
theorem tri_0_at_421_dead : TriangleDead 108 14 [421] 0 :=
  (fitL setting half 18 108).cut tri_0_2561 <|
  (fitL setting half 18 108).cut tri_0_2562 <|
  (fitL setting half 18 108).cut tri_0_2563 <|
  (fitL setting half 18 108).cut tri_0_2564 <|
  (fitL setting half 18 108).cut tri_0_2565 <|
  openL setting tri_0_at_421_second
theorem tri_0_at_422_second : SecondDead (triangleB 108 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2577 <|
  (goodL setting half 18 14 _).cutZ tri_0_2578 <|
  (goodL setting half 18 14 _).cutZ tri_0_2579 <|
  (goodL setting half 18 14 _).cutZ tri_0_2580 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2581 <|
  ColdY.none
theorem tri_0_at_422_dead : TriangleDead 108 14 [422] 0 :=
  (fitL setting half 18 108).cut tri_0_2570 <|
  (fitL setting half 18 108).cut tri_0_2571 <|
  (fitL setting half 18 108).cut tri_0_2572 <|
  (fitL setting half 18 108).cut tri_0_2573 <|
  (fitL setting half 18 108).cut tri_0_2574 <|
  (fitL setting half 18 108).cut tri_0_2575 <|
  (fitL setting half 18 108).cut tri_0_2576 <|
  openL setting tri_0_at_422_second
theorem tri_0_at_442_second : SecondDead (triangleB 108 14 [442]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2587 <|
  (goodL setting half 18 14 _).cutZ tri_0_2588 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2589 <|
  ColdY.none
theorem tri_0_at_442_dead : TriangleDead 108 14 [442] 0 :=
  (fitL setting half 18 108).cut tri_0_2583 <|
  (fitL setting half 18 108).cut tri_0_2584 <|
  (fitL setting half 18 108).cut tri_0_2585 <|
  (fitL setting half 18 108).cut tri_0_2586 <|
  openL setting tri_0_at_442_second
theorem tri_0_at_443_second : SecondDead (triangleB 108 14 [443]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2596 <|
  (goodL setting half 18 14 _).cutZ tri_0_2597 <|
  (goodL setting half 18 14 _).cutZ tri_0_2598 <|
  (goodL setting half 18 14 _).cutZ tri_0_2599 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2600 <|
  ColdY.none
theorem tri_0_at_443_dead : TriangleDead 108 14 [443] 0 :=
  (fitL setting half 18 108).cut tri_0_2590 <|
  (fitL setting half 18 108).cut tri_0_2591 <|
  (fitL setting half 18 108).cut tri_0_2592 <|
  (fitL setting half 18 108).cut tri_0_2593 <|
  (fitL setting half 18 108).cut tri_0_2594 <|
  (fitL setting half 18 108).cut tri_0_2595 <|
  openL setting tri_0_at_443_second
theorem tri_0_at_446_second : SecondDead (triangleB 108 14 [446]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2606 <|
  (goodL setting half 18 14 _).cutZ tri_0_2607 <|
  (goodL setting half 18 14 _).cutZ tri_0_2608 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2609 <|
  ColdY.none
theorem tri_0_at_446_dead : TriangleDead 108 14 [446] 0 :=
  (fitL setting half 18 108).cut tri_0_2602 <|
  (fitL setting half 18 108).cut tri_0_2603 <|
  (fitL setting half 18 108).cut tri_0_2604 <|
  (fitL setting half 18 108).cut tri_0_2605 <|
  openL setting tri_0_at_446_second
theorem tri_0_at_447_second : SecondDead (triangleB 108 14 [447]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2615 <|
  (goodL setting half 18 14 _).cutZ tri_0_2616 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2617 <|
  ColdY.none
theorem tri_0_at_447_dead : TriangleDead 108 14 [447] 0 :=
  (fitL setting half 18 108).cut tri_0_2610 <|
  (fitL setting half 18 108).cut tri_0_2611 <|
  (fitL setting half 18 108).cut tri_0_2612 <|
  (fitL setting half 18 108).cut tri_0_2613 <|
  (fitL setting half 18 108).cut tri_0_2614 <|
  openL setting tri_0_at_447_second
theorem tri_0_at_448_second : SecondDead (triangleB 108 14 [448]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2625 <|
  (goodL setting half 18 14 _).cutZ tri_0_2626 <|
  (goodL setting half 18 14 _).cutZ tri_0_2627 <|
  (goodL setting half 18 14 _).cutZ tri_0_2628 <|
  (goodL setting half 18 14 _).cutZ tri_0_2629 <|
  (goodL setting half 18 14 _).cutZ tri_0_2630 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2631 <|
  (goodL setting half 18 14 _).cutY tri_0_2632 <|
  ColdY.none
theorem tri_0_at_448_dead : TriangleDead 108 14 [448] 0 :=
  (fitL setting half 18 108).cut tri_0_2618 <|
  (fitL setting half 18 108).cut tri_0_2619 <|
  (fitL setting half 18 108).cut tri_0_2620 <|
  (fitL setting half 18 108).cut tri_0_2621 <|
  (fitL setting half 18 108).cut tri_0_2622 <|
  (fitL setting half 18 108).cut tri_0_2623 <|
  (fitL setting half 18 108).cut tri_0_2624 <|
  openL setting tri_0_at_448_second
theorem tri_0_at_449_second : SecondDead (triangleB 108 14 [449]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2638 <|
  (goodL setting half 18 14 _).cutZ tri_0_2639 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2640 <|
  ColdY.none
theorem tri_0_at_449_dead : TriangleDead 108 14 [449] 0 :=
  (fitL setting half 18 108).cut tri_0_2633 <|
  (fitL setting half 18 108).cut tri_0_2634 <|
  (fitL setting half 18 108).cut tri_0_2635 <|
  (fitL setting half 18 108).cut tri_0_2636 <|
  (fitL setting half 18 108).cut tri_0_2637 <|
  openL setting tri_0_at_449_second
theorem tri_0_at_450_dead : TriangleDead 108 14 [450] 0 :=
  (fitL setting half 18 108).cut tri_0_2641 <|
  (fitL setting half 18 108).cut tri_0_2642 <|
  (fitL setting half 18 108).cut tri_0_2643 <|
  (fitL setting half 18 108).stop tri_0_2644
theorem tri_0_at_453_second : SecondDead (triangleB 108 14 [453]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2650 <|
  (goodL setting half 18 14 _).cutZ tri_0_2651 <|
  (goodL setting half 18 14 _).cutZ tri_0_2652 <|
  (goodL setting half 18 14 _).cutZ tri_0_2653 <|
  (goodL setting half 18 14 _).cutZ tri_0_2654 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2655 <|
  (goodL setting half 18 14 _).cutY tri_0_2656 <|
  ColdY.none
theorem tri_0_at_453_dead : TriangleDead 108 14 [453] 0 :=
  (fitL setting half 18 108).cut tri_0_2646 <|
  (fitL setting half 18 108).cut tri_0_2647 <|
  (fitL setting half 18 108).cut tri_0_2648 <|
  (fitL setting half 18 108).cut tri_0_2649 <|
  openL setting tri_0_at_453_second
theorem tri_0_at_454_dead : TriangleDead 108 14 [454] 0 :=
  (fitL setting half 18 108).cut tri_0_2657 <|
  (fitL setting half 18 108).cut tri_0_2658 <|
  (fitL setting half 18 108).cut tri_0_2659 <|
  (fitL setting half 18 108).stop tri_0_2660
theorem tri_0_at_463_second : SecondDead (triangleB 108 14 [463]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2666 <|
  (goodL setting half 18 14 _).cutZ tri_0_2667 <|
  (goodL setting half 18 14 _).cutZ tri_0_2668 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2669 <|
  ColdY.none
theorem tri_0_at_463_dead : TriangleDead 108 14 [463] 0 :=
  (fitL setting half 18 108).cut tri_0_2662 <|
  (fitL setting half 18 108).cut tri_0_2663 <|
  (fitL setting half 18 108).cut tri_0_2664 <|
  (fitL setting half 18 108).cut tri_0_2665 <|
  openL setting tri_0_at_463_second
theorem tri_0_at_476_second : SecondDead (triangleB 108 14 [476]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2675 <|
  (goodL setting half 18 14 _).cutZ tri_0_2676 <|
  (goodL setting half 18 14 _).cutZ tri_0_2677 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2678 <|
  ColdY.none
theorem tri_0_at_476_dead : TriangleDead 108 14 [476] 0 :=
  (fitL setting half 18 108).cut tri_0_2671 <|
  (fitL setting half 18 108).cut tri_0_2672 <|
  (fitL setting half 18 108).cut tri_0_2673 <|
  (fitL setting half 18 108).cut tri_0_2674 <|
  openL setting tri_0_at_476_second
theorem tri_0_at_484_second : SecondDead (triangleB 108 14 [484]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2685 <|
  (goodL setting half 18 14 _).cutZ tri_0_2686 <|
  (goodL setting half 18 14 _).cutZ tri_0_2687 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2688 <|
  ColdY.none
theorem tri_0_at_484_dead : TriangleDead 108 14 [484] 0 :=
  (fitL setting half 18 108).cut tri_0_2680 <|
  (fitL setting half 18 108).cut tri_0_2681 <|
  (fitL setting half 18 108).cut tri_0_2682 <|
  (fitL setting half 18 108).cut tri_0_2683 <|
  (fitL setting half 18 108).cut tri_0_2684 <|
  openL setting tri_0_at_484_second
theorem tri_0_at_489_second : SecondDead (triangleB 108 14 [489]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2694 <|
  (goodL setting half 18 14 _).cutZ tri_0_2695 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2696 <|
  ColdY.none
theorem tri_0_at_489_dead : TriangleDead 108 14 [489] 0 :=
  (fitL setting half 18 108).cut tri_0_2690 <|
  (fitL setting half 18 108).cut tri_0_2691 <|
  (fitL setting half 18 108).cut tri_0_2692 <|
  (fitL setting half 18 108).cut tri_0_2693 <|
  openL setting tri_0_at_489_second
theorem tri_0_at_492_second : SecondDead (triangleB 108 14 [492]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2701 <|
  (goodL setting half 18 14 _).cutZ tri_0_2702 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2703 <|
  ColdY.none
theorem tri_0_at_492_dead : TriangleDead 108 14 [492] 0 :=
  (fitL setting half 18 108).cut tri_0_2698 <|
  (fitL setting half 18 108).cut tri_0_2699 <|
  (fitL setting half 18 108).cut tri_0_2700 <|
  openL setting tri_0_at_492_second
theorem tri_0_at_498_second : SecondDead (triangleB 108 14 [498]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2709 <|
  (goodL setting half 18 14 _).cutZ tri_0_2710 <|
  (goodL setting half 18 14 _).cutZ tri_0_2711 <|
  (goodL setting half 18 14 _).cutZ tri_0_2712 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2713 <|
  ColdY.none
theorem tri_0_at_498_dead : TriangleDead 108 14 [498] 0 :=
  (fitL setting half 18 108).cut tri_0_2705 <|
  (fitL setting half 18 108).cut tri_0_2706 <|
  (fitL setting half 18 108).cut tri_0_2707 <|
  (fitL setting half 18 108).cut tri_0_2708 <|
  openL setting tri_0_at_498_second
theorem tri_0_at_500_second : SecondDead (triangleB 108 14 [500]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2719 <|
  (goodL setting half 18 14 _).cutZ tri_0_2720 <|
  (goodL setting half 18 14 _).cutZ tri_0_2721 <|
  (goodL setting half 18 14 _).cutZ tri_0_2722 <|
  (goodL setting half 18 14 _).cutZ tri_0_2723 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2724 <|
  ColdY.none
theorem tri_0_at_500_dead : TriangleDead 108 14 [500] 0 :=
  (fitL setting half 18 108).cut tri_0_2715 <|
  (fitL setting half 18 108).cut tri_0_2716 <|
  (fitL setting half 18 108).cut tri_0_2717 <|
  (fitL setting half 18 108).cut tri_0_2718 <|
  openL setting tri_0_at_500_second
theorem tri_0_at_501_second : SecondDead (triangleB 108 14 [501]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2731 <|
  (goodL setting half 18 14 _).cutZ tri_0_2732 <|
  (goodL setting half 18 14 _).cutZ tri_0_2733 <|
  (goodL setting half 18 14 _).cutZ tri_0_2734 <|
  (goodL setting half 18 14 _).cutZ tri_0_2735 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2736 <|
  ColdY.none
theorem tri_0_at_501_dead : TriangleDead 108 14 [501] 0 :=
  (fitL setting half 18 108).cut tri_0_2725 <|
  (fitL setting half 18 108).cut tri_0_2726 <|
  (fitL setting half 18 108).cut tri_0_2727 <|
  (fitL setting half 18 108).cut tri_0_2728 <|
  (fitL setting half 18 108).cut tri_0_2729 <|
  (fitL setting half 18 108).cut tri_0_2730 <|
  openL setting tri_0_at_501_second
theorem tri_0_at_506_second : SecondDead (triangleB 108 14 [506]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2743 <|
  (goodL setting half 18 14 _).cutZ tri_0_2744 <|
  (goodL setting half 18 14 _).cutZ tri_0_2745 <|
  (goodL setting half 18 14 _).cutZ tri_0_2746 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2747 <|
  ColdY.none
theorem tri_0_at_506_dead : TriangleDead 108 14 [506] 0 :=
  (fitL setting half 18 108).cut tri_0_2738 <|
  (fitL setting half 18 108).cut tri_0_2739 <|
  (fitL setting half 18 108).cut tri_0_2740 <|
  (fitL setting half 18 108).cut tri_0_2741 <|
  (fitL setting half 18 108).cut tri_0_2742 <|
  openL setting tri_0_at_506_second
theorem tri_0_at_507_second : SecondDead (triangleB 108 14 [507]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2751 <|
  (goodL setting half 18 14 _).cutZ tri_0_2752 <|
  (goodL setting half 18 14 _).cutZ tri_0_2753 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2754 <|
  ColdY.none
theorem tri_0_at_507_dead : TriangleDead 108 14 [507] 0 :=
  (fitL setting half 18 108).cut tri_0_2748 <|
  (fitL setting half 18 108).cut tri_0_2749 <|
  (fitL setting half 18 108).cut tri_0_2750 <|
  openL setting tri_0_at_507_second
theorem tri_0_at_509_second : SecondDead (triangleB 108 14 [509]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2760 <|
  (goodL setting half 18 14 _).cutZ tri_0_2761 <|
  (goodL setting half 18 14 _).cutZ tri_0_2762 <|
  (goodL setting half 18 14 _).cutZ tri_0_2763 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2764 <|
  ColdY.none
theorem tri_0_at_509_dead : TriangleDead 108 14 [509] 0 :=
  (fitL setting half 18 108).cut tri_0_2756 <|
  (fitL setting half 18 108).cut tri_0_2757 <|
  (fitL setting half 18 108).cut tri_0_2758 <|
  (fitL setting half 18 108).cut tri_0_2759 <|
  openL setting tri_0_at_509_second
theorem tri_0_at_513_second : SecondDead (triangleB 108 14 [513]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2771 <|
  (goodL setting half 18 14 _).cutZ tri_0_2772 <|
  (goodL setting half 18 14 _).cutZ tri_0_2773 <|
  (goodL setting half 18 14 _).cutZ tri_0_2774 <|
  (goodL setting half 18 14 _).cutZ tri_0_2775 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2776 <|
  (goodL setting half 18 14 _).cutY tri_0_2777 <|
  ColdY.none
theorem tri_0_at_513_dead : TriangleDead 108 14 [513] 0 :=
  (fitL setting half 18 108).cut tri_0_2766 <|
  (fitL setting half 18 108).cut tri_0_2767 <|
  (fitL setting half 18 108).cut tri_0_2768 <|
  (fitL setting half 18 108).cut tri_0_2769 <|
  (fitL setting half 18 108).cut tri_0_2770 <|
  openL setting tri_0_at_513_second
theorem tri_0_at_518_second : SecondDead (triangleB 108 14 [518]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2782 <|
  (goodL setting half 18 14 _).cutZ tri_0_2783 <|
  (goodL setting half 18 14 _).cutZ tri_0_2784 <|
  (goodL setting half 18 14 _).cutZ tri_0_2785 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2786 <|
  ColdY.none
theorem tri_0_at_518_dead : TriangleDead 108 14 [518] 0 :=
  (fitL setting half 18 108).cut tri_0_2779 <|
  (fitL setting half 18 108).cut tri_0_2780 <|
  (fitL setting half 18 108).cut tri_0_2781 <|
  openL setting tri_0_at_518_second
theorem tri_0_at_525_second : SecondDead (triangleB 108 14 [525]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2792 <|
  (goodL setting half 18 14 _).cutZ tri_0_2793 <|
  (goodL setting half 18 14 _).cutZ tri_0_2794 <|
  (goodL setting half 18 14 _).cutZ tri_0_2795 <|
  (goodL setting half 18 14 _).cutZ tri_0_2796 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2797 <|
  ColdY.none
theorem tri_0_at_525_dead : TriangleDead 108 14 [525] 0 :=
  (fitL setting half 18 108).cut tri_0_2788 <|
  (fitL setting half 18 108).cut tri_0_2789 <|
  (fitL setting half 18 108).cut tri_0_2790 <|
  (fitL setting half 18 108).cut tri_0_2791 <|
  openL setting tri_0_at_525_second
theorem tri_0_at_528_second : SecondDead (triangleB 108 14 [528]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2804 <|
  (goodL setting half 18 14 _).cutZ tri_0_2805 <|
  (goodL setting half 18 14 _).cutZ tri_0_2806 <|
  (goodL setting half 18 14 _).cutZ tri_0_2807 <|
  (goodL setting half 18 14 _).cutZ tri_0_2808 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2809 <|
  (goodL setting half 18 14 _).cutY tri_0_2810 <|
  ColdY.none
theorem tri_0_at_528_dead : TriangleDead 108 14 [528] 0 :=
  (fitL setting half 18 108).cut tri_0_2799 <|
  (fitL setting half 18 108).cut tri_0_2800 <|
  (fitL setting half 18 108).cut tri_0_2801 <|
  (fitL setting half 18 108).cut tri_0_2802 <|
  (fitL setting half 18 108).cut tri_0_2803 <|
  openL setting tri_0_at_528_second
theorem tri_0_at_529_second : SecondDead (triangleB 108 14 [529]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2814 <|
  (goodL setting half 18 14 _).cutZ tri_0_2815 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2816 <|
  ColdY.none
theorem tri_0_at_529_dead : TriangleDead 108 14 [529] 0 :=
  (fitL setting half 18 108).cut tri_0_2811 <|
  (fitL setting half 18 108).cut tri_0_2812 <|
  (fitL setting half 18 108).cut tri_0_2813 <|
  openL setting tri_0_at_529_second
theorem tri_0_at_533_second : SecondDead (triangleB 108 14 [533]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2821 <|
  (goodL setting half 18 14 _).cutZ tri_0_2822 <|
  (goodL setting half 18 14 _).cutZ tri_0_2823 <|
  (goodL setting half 18 14 _).cutZ tri_0_2824 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2825 <|
  ColdY.none
theorem tri_0_at_533_dead : TriangleDead 108 14 [533] 0 :=
  (fitL setting half 18 108).cut tri_0_2818 <|
  (fitL setting half 18 108).cut tri_0_2819 <|
  (fitL setting half 18 108).cut tri_0_2820 <|
  openL setting tri_0_at_533_second
theorem tri_0_at_540_second : SecondDead (triangleB 108 14 [540]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2830 <|
  (goodL setting half 18 14 _).cutZ tri_0_2831 <|
  (goodL setting half 18 14 _).cutZ tri_0_2832 <|
  (goodL setting half 18 14 _).cutZ tri_0_2833 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2834 <|
  ColdY.none
theorem tri_0_at_540_dead : TriangleDead 108 14 [540] 0 :=
  (fitL setting half 18 108).cut tri_0_2827 <|
  (fitL setting half 18 108).cut tri_0_2828 <|
  (fitL setting half 18 108).cut tri_0_2829 <|
  openL setting tri_0_at_540_second
theorem tri_0_at_555_second : SecondDead (triangleB 108 14 [555]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2840 <|
  (goodL setting half 18 14 _).cutZ tri_0_2841 <|
  (goodL setting half 18 14 _).cutZ tri_0_2842 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2843 <|
  ColdY.none
theorem tri_0_at_555_dead : TriangleDead 108 14 [555] 0 :=
  (fitL setting half 18 108).cut tri_0_2836 <|
  (fitL setting half 18 108).cut tri_0_2837 <|
  (fitL setting half 18 108).cut tri_0_2838 <|
  (fitL setting half 18 108).cut tri_0_2839 <|
  openL setting tri_0_at_555_second
theorem tri_0_at_556_second : SecondDead (triangleB 108 14 [556]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2846 <|
  (goodL setting half 18 14 _).cutZ tri_0_2847 <|
  (goodL setting half 18 14 _).cutZ tri_0_2848 <|
  (goodL setting half 18 14 _).cutZ tri_0_2849 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2850 <|
  ColdY.none
theorem tri_0_at_556_dead : TriangleDead 108 14 [556] 0 :=
  (fitL setting half 18 108).cut tri_0_2844 <|
  (fitL setting half 18 108).cut tri_0_2845 <|
  openL setting tri_0_at_556_second
theorem tri_0_at_558_second : SecondDead (triangleB 108 14 [558]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2855 <|
  (goodL setting half 18 14 _).cutZ tri_0_2856 <|
  (goodL setting half 18 14 _).cutZ tri_0_2857 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2858 <|
  ColdY.none
theorem tri_0_at_558_dead : TriangleDead 108 14 [558] 0 :=
  (fitL setting half 18 108).cut tri_0_2852 <|
  (fitL setting half 18 108).cut tri_0_2853 <|
  (fitL setting half 18 108).cut tri_0_2854 <|
  openL setting tri_0_at_558_second
theorem tri_0_at_560_second : SecondDead (triangleB 108 14 [560]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2862 <|
  (goodL setting half 18 14 _).cutZ tri_0_2863 <|
  (goodL setting half 18 14 _).cutZ tri_0_2864 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2865 <|
  ColdY.none
theorem tri_0_at_560_dead : TriangleDead 108 14 [560] 0 :=
  (fitL setting half 18 108).cut tri_0_2860 <|
  (fitL setting half 18 108).cut tri_0_2861 <|
  openL setting tri_0_at_560_second
theorem tri_0_at_569_second : SecondDead (triangleB 108 14 [569]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2869 <|
  (goodL setting half 18 14 _).cutZ tri_0_2870 <|
  (goodL setting half 18 14 _).cutZ tri_0_2871 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2872 <|
  ColdY.none
theorem tri_0_at_569_dead : TriangleDead 108 14 [569] 0 :=
  (fitL setting half 18 108).cut tri_0_2867 <|
  (fitL setting half 18 108).cut tri_0_2868 <|
  openL setting tri_0_at_569_second
theorem tri_0_at_572_second : SecondDead (triangleB 108 14 [572]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2876 <|
  (goodL setting half 18 14 _).cutZ tri_0_2877 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2878 <|
  ColdY.none
theorem tri_0_at_572_dead : TriangleDead 108 14 [572] 0 :=
  (fitL setting half 18 108).cut tri_0_2874 <|
  (fitL setting half 18 108).cut tri_0_2875 <|
  openL setting tri_0_at_572_second
theorem tri_0_at_573_second : SecondDead (triangleB 108 14 [573]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2882 <|
  (goodL setting half 18 14 _).cutZ tri_0_2883 <|
  (goodL setting half 18 14 _).cutZ tri_0_2884 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2885 <|
  ColdY.none
theorem tri_0_at_573_dead : TriangleDead 108 14 [573] 0 :=
  (fitL setting half 18 108).cut tri_0_2879 <|
  (fitL setting half 18 108).cut tri_0_2880 <|
  (fitL setting half 18 108).cut tri_0_2881 <|
  openL setting tri_0_at_573_second
theorem tri_0_at_574_second : SecondDead (triangleB 108 14 [574]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2889 <|
  (goodL setting half 18 14 _).cutZ tri_0_2890 <|
  (goodL setting half 18 14 _).cutZ tri_0_2891 <|
  (goodL setting half 18 14 _).cutZ tri_0_2892 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2893 <|
  ColdY.none
theorem tri_0_at_574_dead : TriangleDead 108 14 [574] 0 :=
  (fitL setting half 18 108).cut tri_0_2886 <|
  (fitL setting half 18 108).cut tri_0_2887 <|
  (fitL setting half 18 108).cut tri_0_2888 <|
  openL setting tri_0_at_574_second
theorem tri_0_at_576_second : SecondDead (triangleB 108 14 [576]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2897 <|
  (goodL setting half 18 14 _).cutZ tri_0_2898 <|
  (goodL setting half 18 14 _).cutZ tri_0_2899 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2900 <|
  ColdY.none
theorem tri_0_at_576_dead : TriangleDead 108 14 [576] 0 :=
  (fitL setting half 18 108).cut tri_0_2895 <|
  (fitL setting half 18 108).cut tri_0_2896 <|
  openL setting tri_0_at_576_second
theorem tri_0_at_580_second : SecondDead (triangleB 108 14 [580]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2904 <|
  (goodL setting half 18 14 _).cutZ tri_0_2905 <|
  (goodL setting half 18 14 _).cutZ tri_0_2906 <|
  (goodL setting half 18 14 _).cutZ tri_0_2907 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2908 <|
  ColdY.none
theorem tri_0_at_580_dead : TriangleDead 108 14 [580] 0 :=
  (fitL setting half 18 108).cut tri_0_2902 <|
  (fitL setting half 18 108).cut tri_0_2903 <|
  openL setting tri_0_at_580_second
theorem tri_0_at_584_second : SecondDead (triangleB 108 14 [584]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2912 <|
  (goodL setting half 18 14 _).cutZ tri_0_2913 <|
  (goodL setting half 18 14 _).cutZ tri_0_2914 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2915 <|
  ColdY.none
theorem tri_0_at_584_dead : TriangleDead 108 14 [584] 0 :=
  (fitL setting half 18 108).cut tri_0_2910 <|
  (fitL setting half 18 108).cut tri_0_2911 <|
  openL setting tri_0_at_584_second
theorem tri_0_at_592_second : SecondDead (triangleB 108 14 [592]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2919 <|
  (goodL setting half 18 14 _).cutZ tri_0_2920 <|
  (goodL setting half 18 14 _).cutZ tri_0_2921 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2922 <|
  ColdY.none
theorem tri_0_at_592_dead : TriangleDead 108 14 [592] 0 :=
  (fitL setting half 18 108).cut tri_0_2917 <|
  (fitL setting half 18 108).cut tri_0_2918 <|
  openL setting tri_0_at_592_second
theorem tri_0_at_594_second : SecondDead (triangleB 108 14 [594]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2926 <|
  (goodL setting half 18 14 _).cutZ tri_0_2927 <|
  (goodL setting half 18 14 _).cutZ tri_0_2928 <|
  (goodL setting half 18 14 _).cutZ tri_0_2929 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2930 <|
  ColdY.none
theorem tri_0_at_594_dead : TriangleDead 108 14 [594] 0 :=
  (fitL setting half 18 108).cut tri_0_2924 <|
  (fitL setting half 18 108).cut tri_0_2925 <|
  openL setting tri_0_at_594_second
theorem tri_0_at_597_second : SecondDead (triangleB 108 14 [597]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2933 <|
  (goodL setting half 18 14 _).cutZ tri_0_2934 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2935 <|
  ColdY.none
theorem tri_0_at_597_dead : TriangleDead 108 14 [597] 0 :=
  (fitL setting half 18 108).cut tri_0_2932 <|
  openL setting tri_0_at_597_second
theorem tri_0_at_602_second : SecondDead (triangleB 108 14 [602]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2939 <|
  (goodL setting half 18 14 _).cutZ tri_0_2940 <|
  (goodL setting half 18 14 _).cutZ tri_0_2941 <|
  (goodL setting half 18 14 _).cutZ tri_0_2942 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2943 <|
  ColdY.none
theorem tri_0_at_602_dead : TriangleDead 108 14 [602] 0 :=
  (fitL setting half 18 108).cut tri_0_2937 <|
  (fitL setting half 18 108).cut tri_0_2938 <|
  openL setting tri_0_at_602_second
theorem tri_0_at_606_second : SecondDead (triangleB 108 14 [606]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2946 <|
  (goodL setting half 18 14 _).cutZ tri_0_2947 <|
  (goodL setting half 18 14 _).cutZ tri_0_2948 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2949 <|
  ColdY.none
theorem tri_0_at_606_dead : TriangleDead 108 14 [606] 0 :=
  (fitL setting half 18 108).cut tri_0_2945 <|
  openL setting tri_0_at_606_second
theorem tri_0_at_609_second : SecondDead (triangleB 108 14 [609]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2952 <|
  (goodL setting half 18 14 _).cutZ tri_0_2953 <|
  (goodL setting half 18 14 _).cutZ tri_0_2954 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2955 <|
  ColdY.none
theorem tri_0_at_609_dead : TriangleDead 108 14 [609] 0 :=
  (fitL setting half 18 108).cut tri_0_2951 <|
  openL setting tri_0_at_609_second
theorem tri_0_at_616_second : SecondDead (triangleB 108 14 [616]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2958 <|
  (goodL setting half 18 14 _).cutZ tri_0_2959 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2960 <|
  ColdY.none
theorem tri_0_at_616_dead : TriangleDead 108 14 [616] 0 :=
  (fitL setting half 18 108).cut tri_0_2957 <|
  openL setting tri_0_at_616_second
theorem tri_0_at_617_second : SecondDead (triangleB 108 14 [617]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2962 <|
  (goodL setting half 18 14 _).cutZ tri_0_2963 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2964 <|
  ColdY.none
theorem tri_0_at_617_dead : TriangleDead 108 14 [617] 0 :=
  (fitL setting half 18 108).cut tri_0_2961 <|
  openL setting tri_0_at_617_second
theorem tri_0_at_619_second : SecondDead (triangleB 108 14 [619]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2967 <|
  (goodL setting half 18 14 _).cutZ tri_0_2968 <|
  (goodL setting half 18 14 _).cutZ tri_0_2969 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2970 <|
  ColdY.none
theorem tri_0_at_619_dead : TriangleDead 108 14 [619] 0 :=
  (fitL setting half 18 108).cut tri_0_2966 <|
  openL setting tri_0_at_619_second
theorem tri_0_at_629_second : SecondDead (triangleB 108 14 [629]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2973 <|
  (goodL setting half 18 14 _).cutZ tri_0_2974 <|
  (goodL setting half 18 14 _).cutZ tri_0_2975 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2976 <|
  ColdY.none
theorem tri_0_at_629_dead : TriangleDead 108 14 [629] 0 :=
  (fitL setting half 18 108).cut tri_0_2972 <|
  openL setting tri_0_at_629_second
theorem tri_0_at_636_second : SecondDead (triangleB 108 14 [636]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2979 <|
  (goodL setting half 18 14 _).cutZ tri_0_2980 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2981 <|
  ColdY.none
theorem tri_0_at_636_dead : TriangleDead 108 14 [636] 0 :=
  (fitL setting half 18 108).cut tri_0_2978 <|
  openL setting tri_0_at_636_second
theorem tri_0_at_637_second : SecondDead (triangleB 108 14 [637]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2984 <|
  (goodL setting half 18 14 _).cutZ tri_0_2985 <|
  (goodL setting half 18 14 _).cutZ tri_0_2986 <|
  (goodL setting half 18 14 _).cutZ tri_0_2987 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2988 <|
  (goodL setting half 18 14 _).cutY tri_0_2989 <|
  ColdY.none
theorem tri_0_at_637_dead : TriangleDead 108 14 [637] 0 :=
  (fitL setting half 18 108).cut tri_0_2982 <|
  (fitL setting half 18 108).cut tri_0_2983 <|
  openL setting tri_0_at_637_second
theorem tri_0_at_641_second : SecondDead (triangleB 108 14 [641]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2992 <|
  (goodL setting half 18 14 _).cutZ tri_0_2993 <|
  (goodL setting half 18 14 _).cutZ tri_0_2994 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_2995 <|
  ColdY.none
theorem tri_0_at_641_dead : TriangleDead 108 14 [641] 0 :=
  (fitL setting half 18 108).cut tri_0_2991 <|
  openL setting tri_0_at_641_second
theorem tri_0_at_645_second : SecondDead (triangleB 108 14 [645]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_2998 <|
  (goodL setting half 18 14 _).cutZ tri_0_2999 <|
  (goodL setting half 18 14 _).cutZ tri_0_3000 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3001 <|
  ColdY.none
theorem tri_0_at_645_dead : TriangleDead 108 14 [645] 0 :=
  (fitL setting half 18 108).cut tri_0_2997 <|
  openL setting tri_0_at_645_second
theorem tri_0_at_649_second : SecondDead (triangleB 108 14 [649]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3004 <|
  (goodL setting half 18 14 _).cutZ tri_0_3005 <|
  (goodL setting half 18 14 _).cutZ tri_0_3006 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3007 <|
  ColdY.none
theorem tri_0_at_649_dead : TriangleDead 108 14 [649] 0 :=
  (fitL setting half 18 108).cut tri_0_3003 <|
  openL setting tri_0_at_649_second
theorem tri_0_at_650_second : SecondDead (triangleB 108 14 [650]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3010 <|
  (goodL setting half 18 14 _).cutZ tri_0_3011 <|
  (goodL setting half 18 14 _).cutZ tri_0_3012 <|
  (goodL setting half 18 14 _).cutZ tri_0_3013 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3014 <|
  ColdY.none
theorem tri_0_at_650_dead : TriangleDead 108 14 [650] 0 :=
  (fitL setting half 18 108).cut tri_0_3008 <|
  (fitL setting half 18 108).cut tri_0_3009 <|
  openL setting tri_0_at_650_second
theorem tri_0_at_654_second : SecondDead (triangleB 108 14 [654]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3017 <|
  (goodL setting half 18 14 _).cutZ tri_0_3018 <|
  (goodL setting half 18 14 _).cutZ tri_0_3019 <|
  (goodL setting half 18 14 _).cutZ tri_0_3020 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3021 <|
  ColdY.none
theorem tri_0_at_654_dead : TriangleDead 108 14 [654] 0 :=
  (fitL setting half 18 108).cut tri_0_3016 <|
  openL setting tri_0_at_654_second
theorem tri_0_at_655_second : SecondDead (triangleB 108 14 [655]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3023 <|
  (goodL setting half 18 14 _).cutZ tri_0_3024 <|
  (goodL setting half 18 14 _).cutZ tri_0_3025 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3026 <|
  ColdY.none
theorem tri_0_at_655_dead : TriangleDead 108 14 [655] 0 :=
  (fitL setting half 18 108).cut tri_0_3022 <|
  openL setting tri_0_at_655_second
theorem tri_0_at_664_second : SecondDead (triangleB 108 14 [664]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3029 <|
  (goodL setting half 18 14 _).cutZ tri_0_3030 <|
  (goodL setting half 18 14 _).cutZ tri_0_3031 <|
  (goodL setting half 18 14 _).cutZ tri_0_3032 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3033 <|
  ColdY.none
theorem tri_0_at_664_dead : TriangleDead 108 14 [664] 0 :=
  (fitL setting half 18 108).cut tri_0_3028 <|
  openL setting tri_0_at_664_second
theorem tri_0_at_666_second : SecondDead (triangleB 108 14 [666]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3036 <|
  (goodL setting half 18 14 _).cutZ tri_0_3037 <|
  (goodL setting half 18 14 _).cutZ tri_0_3038 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3039 <|
  ColdY.none
theorem tri_0_at_666_dead : TriangleDead 108 14 [666] 0 :=
  (fitL setting half 18 108).cut tri_0_3035 <|
  openL setting tri_0_at_666_second
theorem tri_0_at_668_second : SecondDead (triangleB 108 14 [668]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3042 <|
  (goodL setting half 18 14 _).cutZ tri_0_3043 <|
  (goodL setting half 18 14 _).cutZ tri_0_3044 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3045 <|
  ColdY.none
theorem tri_0_at_668_dead : TriangleDead 108 14 [668] 0 :=
  (fitL setting half 18 108).cut tri_0_3041 <|
  openL setting tri_0_at_668_second
theorem tri_0_at_674_second : SecondDead (triangleB 108 14 [674]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3048 <|
  (goodL setting half 18 14 _).cutZ tri_0_3049 <|
  (goodL setting half 18 14 _).cutZ tri_0_3050 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3051 <|
  ColdY.none
theorem tri_0_at_674_dead : TriangleDead 108 14 [674] 0 :=
  (fitL setting half 18 108).cut tri_0_3047 <|
  openL setting tri_0_at_674_second
theorem tri_0_at_675_second : SecondDead (triangleB 108 14 [675]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_0_3053 <|
  (goodL setting half 18 14 _).cutZ tri_0_3054 <|
  (goodL setting half 18 14 _).cutZ tri_0_3055 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_0_3056 <|
  ColdY.none
theorem tri_0_at_675_dead : TriangleDead 108 14 [675] 0 :=
  (fitL setting half 18 108).cut tri_0_3052 <|
  openL setting tri_0_at_675_second
theorem tri_0_second_a12 : SecondDead (triangleB 108 15 []) 14 [(true,12)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_3063 <|
  (goodL setting half 18 15 _).cutZ tri_0_3064 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_3065 <|
  ColdY.none
theorem tri_0_second_a138 : SecondDead (triangleB 108 15 []) 14 [(true,138)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_3099 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_3100 <|
  ColdY.none
theorem tri_0_second_a230 : SecondDead (triangleB 108 15 []) 14 [(true,230)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_3120 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_3121 <|
  ColdY.none
theorem tri_0_second_b20 : SecondDead (triangleB 108 15 []) 14 [(false,20)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_3194 <|
  (goodL setting half 18 15 _).cutZ tri_0_3195 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_3196 <|
  ColdY.none
theorem tri_0_second : SecondDead (triangleB 108 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_0_3058 <|
  (goodL setting half 18 15 _).cutZ tri_0_3059 <|
  (goodL setting half 18 15 _).cutZ tri_0_3060 <|
  (goodL setting half 18 15 _).cutZ tri_0_3061 <|
  (goodL setting half 18 15 _).cutZ tri_0_3062 <|
  (goodL setting half 18 15 _).pointZ (ways := []) (x := 12) tri_0_second_a12 <|
  (goodL setting half 18 15 _).cutZ tri_0_3066 <|
  (goodL setting half 18 15 _).cutZ tri_0_3067 <|
  (goodL setting half 18 15 _).cutZ tri_0_3068 <|
  (goodL setting half 18 15 _).cutZ tri_0_3069 <|
  (goodL setting half 18 15 _).cutZ tri_0_3070 <|
  (goodL setting half 18 15 _).cutZ tri_0_3071 <|
  (goodL setting half 18 15 _).cutZ tri_0_3072 <|
  (goodL setting half 18 15 _).cutZ tri_0_3073 <|
  (goodL setting half 18 15 _).cutZ tri_0_3074 <|
  (goodL setting half 18 15 _).cutZ tri_0_3075 <|
  (goodL setting half 18 15 _).cutZ tri_0_3076 <|
  (goodL setting half 18 15 _).cutZ tri_0_3077 <|
  (goodL setting half 18 15 _).cutZ tri_0_3078 <|
  (goodL setting half 18 15 _).cutZ tri_0_3079 <|
  (goodL setting half 18 15 _).cutZ tri_0_3080 <|
  (goodL setting half 18 15 _).cutZ tri_0_3081 <|
  (goodL setting half 18 15 _).cutZ tri_0_3082 <|
  (goodL setting half 18 15 _).cutZ tri_0_3083 <|
  (goodL setting half 18 15 _).cutZ tri_0_3084 <|
  (goodL setting half 18 15 _).cutZ tri_0_3085 <|
  (goodL setting half 18 15 _).cutZ tri_0_3086 <|
  (goodL setting half 18 15 _).cutZ tri_0_3087 <|
  (goodL setting half 18 15 _).cutZ tri_0_3088 <|
  (goodL setting half 18 15 _).cutZ tri_0_3089 <|
  (goodL setting half 18 15 _).cutZ tri_0_3090 <|
  (goodL setting half 18 15 _).cutZ tri_0_3091 <|
  (goodL setting half 18 15 _).cutZ tri_0_3092 <|
  (goodL setting half 18 15 _).cutZ tri_0_3093 <|
  (goodL setting half 18 15 _).cutZ tri_0_3094 <|
  (goodL setting half 18 15 _).cutZ tri_0_3095 <|
  (goodL setting half 18 15 _).cutZ tri_0_3096 <|
  (goodL setting half 18 15 _).cutZ tri_0_3097 <|
  (goodL setting half 18 15 _).cutZ tri_0_3098 <|
  (goodL setting half 18 15 _).pointZ (ways := []) (x := 138) tri_0_second_a138 <|
  (goodL setting half 18 15 _).cutZ tri_0_3101 <|
  (goodL setting half 18 15 _).cutZ tri_0_3102 <|
  (goodL setting half 18 15 _).cutZ tri_0_3103 <|
  (goodL setting half 18 15 _).cutZ tri_0_3104 <|
  (goodL setting half 18 15 _).cutZ tri_0_3105 <|
  (goodL setting half 18 15 _).cutZ tri_0_3106 <|
  (goodL setting half 18 15 _).cutZ tri_0_3107 <|
  (goodL setting half 18 15 _).cutZ tri_0_3108 <|
  (goodL setting half 18 15 _).cutZ tri_0_3109 <|
  (goodL setting half 18 15 _).cutZ tri_0_3110 <|
  (goodL setting half 18 15 _).cutZ tri_0_3111 <|
  (goodL setting half 18 15 _).cutZ tri_0_3112 <|
  (goodL setting half 18 15 _).cutZ tri_0_3113 <|
  (goodL setting half 18 15 _).cutZ tri_0_3114 <|
  (goodL setting half 18 15 _).cutZ tri_0_3115 <|
  (goodL setting half 18 15 _).cutZ tri_0_3116 <|
  (goodL setting half 18 15 _).cutZ tri_0_3117 <|
  (goodL setting half 18 15 _).cutZ tri_0_3118 <|
  (goodL setting half 18 15 _).cutZ tri_0_3119 <|
  (goodL setting half 18 15 _).pointZ (ways := []) (x := 230) tri_0_second_a230 <|
  (goodL setting half 18 15 _).cutZ tri_0_3122 <|
  (goodL setting half 18 15 _).cutZ tri_0_3123 <|
  (goodL setting half 18 15 _).cutZ tri_0_3124 <|
  (goodL setting half 18 15 _).cutZ tri_0_3125 <|
  (goodL setting half 18 15 _).cutZ tri_0_3126 <|
  (goodL setting half 18 15 _).cutZ tri_0_3127 <|
  (goodL setting half 18 15 _).cutZ tri_0_3128 <|
  (goodL setting half 18 15 _).cutZ tri_0_3129 <|
  (goodL setting half 18 15 _).cutZ tri_0_3130 <|
  (goodL setting half 18 15 _).cutZ tri_0_3131 <|
  (goodL setting half 18 15 _).cutZ tri_0_3132 <|
  (goodL setting half 18 15 _).cutZ tri_0_3133 <|
  (goodL setting half 18 15 _).cutZ tri_0_3134 <|
  (goodL setting half 18 15 _).cutZ tri_0_3135 <|
  (goodL setting half 18 15 _).cutZ tri_0_3136 <|
  (goodL setting half 18 15 _).cutZ tri_0_3137 <|
  (goodL setting half 18 15 _).cutZ tri_0_3138 <|
  (goodL setting half 18 15 _).cutZ tri_0_3139 <|
  (goodL setting half 18 15 _).cutZ tri_0_3140 <|
  (goodL setting half 18 15 _).cutZ tri_0_3141 <|
  (goodL setting half 18 15 _).cutZ tri_0_3142 <|
  (goodL setting half 18 15 _).cutZ tri_0_3143 <|
  (goodL setting half 18 15 _).cutZ tri_0_3144 <|
  (goodL setting half 18 15 _).cutZ tri_0_3145 <|
  (goodL setting half 18 15 _).cutZ tri_0_3146 <|
  (goodL setting half 18 15 _).cutZ tri_0_3147 <|
  (goodL setting half 18 15 _).cutZ tri_0_3148 <|
  (goodL setting half 18 15 _).cutZ tri_0_3149 <|
  (goodL setting half 18 15 _).cutZ tri_0_3150 <|
  (goodL setting half 18 15 _).cutZ tri_0_3151 <|
  (goodL setting half 18 15 _).cutZ tri_0_3152 <|
  (goodL setting half 18 15 _).cutZ tri_0_3153 <|
  (goodL setting half 18 15 _).cutZ tri_0_3154 <|
  (goodL setting half 18 15 _).cutZ tri_0_3155 <|
  (goodL setting half 18 15 _).cutZ tri_0_3156 <|
  (goodL setting half 18 15 _).cutZ tri_0_3157 <|
  (goodL setting half 18 15 _).cutZ tri_0_3158 <|
  (goodL setting half 18 15 _).cutZ tri_0_3159 <|
  (goodL setting half 18 15 _).cutZ tri_0_3160 <|
  (goodL setting half 18 15 _).cutZ tri_0_3161 <|
  (goodL setting half 18 15 _).cutZ tri_0_3162 <|
  (goodL setting half 18 15 _).cutZ tri_0_3163 <|
  (goodL setting half 18 15 _).cutZ tri_0_3164 <|
  (goodL setting half 18 15 _).cutZ tri_0_3165 <|
  (goodL setting half 18 15 _).cutZ tri_0_3166 <|
  (goodL setting half 18 15 _).cutZ tri_0_3167 <|
  (goodL setting half 18 15 _).cutZ tri_0_3168 <|
  (goodL setting half 18 15 _).cutZ tri_0_3169 <|
  (goodL setting half 18 15 _).cutZ tri_0_3170 <|
  (goodL setting half 18 15 _).cutZ tri_0_3171 <|
  (goodL setting half 18 15 _).cutZ tri_0_3172 <|
  (goodL setting half 18 15 _).cutZ tri_0_3173 <|
  (goodL setting half 18 15 _).cutZ tri_0_3174 <|
  (goodL setting half 18 15 _).cutZ tri_0_3175 <|
  (goodL setting half 18 15 _).cutZ tri_0_3176 <|
  (goodL setting half 18 15 _).cutZ tri_0_3177 <|
  (goodL setting half 18 15 _).cutZ tri_0_3178 <|
  (goodL setting half 18 15 _).cutZ tri_0_3179 <|
  (goodL setting half 18 15 _).cutZ tri_0_3180 <|
  (goodL setting half 18 15 _).cutZ tri_0_3181 <|
  (goodL setting half 18 15 _).cutZ tri_0_3182 <|
  (goodL setting half 18 15 _).cutZ tri_0_3183 <|
  (goodL setting half 18 15 _).cutZ tri_0_3184 <|
  (goodL setting half 18 15 _).cutZ tri_0_3185 <|
  (goodL setting half 18 15 _).cutZ tri_0_3186 <|
  (goodL setting half 18 15 _).cutZ tri_0_3187 <|
  (goodL setting half 18 15 _).cutZ tri_0_3188 <|
  (goodL setting half 18 15 _).cutZ tri_0_3189 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_0_3190 <|
  (goodL setting half 18 15 _).cutY tri_0_3191 <|
  (goodL setting half 18 15 _).cutY tri_0_3192 <|
  (goodL setting half 18 15 _).cutY tri_0_3193 <|
  (goodL setting half 18 15 _).pointY (ways := []) (x := 20) tri_0_second_b20 <|
  (goodL setting half 18 15 _).cutY tri_0_3197 <|
  (goodL setting half 18 15 _).cutY tri_0_3198 <|
  (goodL setting half 18 15 _).cutY tri_0_3199 <|
  (goodL setting half 18 15 _).cutY tri_0_3200 <|
  (goodL setting half 18 15 _).cutY tri_0_3201 <|
  (goodL setting half 18 15 _).cutY tri_0_3202 <|
  (goodL setting half 18 15 _).cutY tri_0_3203 <|
  (goodL setting half 18 15 _).cutY tri_0_3204 <|
  (goodL setting half 18 15 _).cutY tri_0_3205 <|
  (goodL setting half 18 15 _).cutY tri_0_3206 <|
  (goodL setting half 18 15 _).cutY tri_0_3207 <|
  (goodL setting half 18 15 _).cutY tri_0_3208 <|
  (goodL setting half 18 15 _).cutY tri_0_3209 <|
  (goodL setting half 18 15 _).cutY tri_0_3210 <|
  (goodL setting half 18 15 _).cutY tri_0_3211 <|
  (goodL setting half 18 15 _).cutY tri_0_3212 <|
  (goodL setting half 18 15 _).cutY tri_0_3213 <|
  (goodL setting half 18 15 _).cutY tri_0_3214 <|
  (goodL setting half 18 15 _).cutY tri_0_3215 <|
  (goodL setting half 18 15 _).cutY tri_0_3216 <|
  (goodL setting half 18 15 _).cutY tri_0_3217 <|
  (goodL setting half 18 15 _).cutY tri_0_3218 <|
  (goodL setting half 18 15 _).cutY tri_0_3219 <|
  (goodL setting half 18 15 _).cutY tri_0_3220 <|
  (goodL setting half 18 15 _).cutY tri_0_3221 <|
  (goodL setting half 18 15 _).cutY tri_0_3222 <|
  ColdY.none
theorem tri_0 : TriangleDead 108 15 [] 0 :=
  (fitL setting half 18 108).cut tri_0_1 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_1_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_2_dead <|
  (fitL setting half 18 108).cut tri_0_86 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_4_dead <|
  (fitL setting half 18 108).cut tri_0_116 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_6_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_7_dead <|
  (fitL setting half 18 108).cut tri_0_197 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_12_dead <|
  (fitL setting half 18 108).cut tri_0_218 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_16_dead <|
  (fitL setting half 18 108).cut tri_0_251 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_18_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_19_dead <|
  (fitL setting half 18 108).cut tri_0_328 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_24_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_25_dead <|
  (fitL setting half 18 108).cut tri_0_405 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_30_dead <|
  (fitL setting half 18 108).cut tri_0_436 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_33_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_34_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_35_dead <|
  (fitL setting half 18 108).cut tri_0_554 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_38_dead <|
  (fitL setting half 18 108).cut tri_0_591 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_40_dead <|
  (fitL setting half 18 108).cut tri_0_630 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_44_dead <|
  (fitL setting half 18 108).cut tri_0_668 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_64_dead <|
  (fitL setting half 18 108).cut tri_0_694 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_68_dead <|
  (fitL setting half 18 108).cut tri_0_726 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_70_dead <|
  (fitL setting half 18 108).cut tri_0_755 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_73_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_74_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_75_dead <|
  (fitL setting half 18 108).cut tri_0_857 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_78_dead <|
  (fitL setting half 18 108).cut tri_0_879 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_83_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_84_dead <|
  (fitL setting half 18 108).cut tri_0_938 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_89_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_90_dead <|
  (fitL setting half 18 108).cut tri_0_995 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_92_dead <|
  (fitL setting half 18 108).cut tri_0_1017 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_96_dead <|
  (fitL setting half 18 108).cut tri_0_1054 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_101_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_102_dead <|
  (fitL setting half 18 108).cut tri_0_1094 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_104_dead <|
  (fitL setting half 18 108).cut tri_0_1125 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_106_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_107_dead <|
  (fitL setting half 18 108).cut tri_0_1181 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_113_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_114_dead <|
  (fitL setting half 18 108).cut tri_0_1215 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_120_dead <|
  (fitL setting half 18 108).cut tri_0_1248 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_122_dead <|
  (fitL setting half 18 108).cut tri_0_1276 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_124_dead <|
  (fitL setting half 18 108).cut tri_0_1290 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_133_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_134_dead <|
  (fitL setting half 18 108).cut tri_0_1341 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_138_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_139_dead <|
  (fitL setting half 18 108).cut tri_0_1379 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_143_dead <|
  (fitL setting half 18 108).cut tri_0_1403 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_147_dead <|
  (fitL setting half 18 108).cut tri_0_1429 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_151_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_152_dead <|
  (fitL setting half 18 108).cut tri_0_1471 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_159_dead <|
  (fitL setting half 18 108).cut tri_0_1493 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_169_dead <|
  (fitL setting half 18 108).cut tri_0_1510 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_171_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_172_dead <|
  (fitL setting half 18 108).cut tri_0_1565 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_179_dead <|
  (fitL setting half 18 108).cut tri_0_1594 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_182_dead <|
  (fitL setting half 18 108).cut tri_0_1617 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_186_dead <|
  (fitL setting half 18 108).cut tri_0_1635 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_191_dead <|
  (fitL setting half 18 108).cut tri_0_1662 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_194_dead <|
  (fitL setting half 18 108).cut tri_0_1682 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_196_dead <|
  (fitL setting half 18 108).cut tri_0_1699 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_204_dead <|
  (fitL setting half 18 108).cut tri_0_1715 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_208_dead <|
  (fitL setting half 18 108).cut tri_0_1730 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_212_dead <|
  (fitL setting half 18 108).cut tri_0_1748 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_214_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_215_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_216_dead <|
  (fitL setting half 18 108).cut tri_0_1815 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_219_dead <|
  (fitL setting half 18 108).cut tri_0_1842 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_228_dead <|
  (fitL setting half 18 108).cut tri_0_1863 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_230_dead <|
  (fitL setting half 18 108).cut tri_0_1875 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_232_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_233_dead <|
  (fitL setting half 18 108).cut tri_0_1926 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_248_dead <|
  (fitL setting half 18 108).cut tri_0_1943 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_255_dead <|
  (fitL setting half 18 108).cut tri_0_1955 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_259_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_260_dead <|
  (fitL setting half 18 108).cut tri_0_1990 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_263_dead <|
  (fitL setting half 18 108).cut tri_0_2003 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_270_dead <|
  (fitL setting half 18 108).cut tri_0_2033 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_275_dead <|
  (fitL setting half 18 108).cut tri_0_2053 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_279_dead <|
  (fitL setting half 18 108).cut tri_0_2066 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_281_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_282_dead <|
  (fitL setting half 18 108).cut tri_0_2107 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_287_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_288_dead <|
  (fitL setting half 18 108).cut tri_0_2139 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_290_dead <|
  (fitL setting half 18 108).cut tri_0_2154 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_296_dead <|
  (fitL setting half 18 108).cut tri_0_2176 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_299_dead <|
  (fitL setting half 18 108).cut tri_0_2190 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_304_dead <|
  (fitL setting half 18 108).cut tri_0_2201 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_312_dead <|
  (fitL setting half 18 108).cut tri_0_2213 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_325_dead <|
  (fitL setting half 18 108).cut tri_0_2224 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_334_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_335_dead <|
  (fitL setting half 18 108).cut tri_0_2257 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_338_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_339_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_340_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_341_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_342_dead <|
  (fitL setting half 18 108).cut tri_0_2326 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_345_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_346_dead <|
  (fitL setting half 18 108).cut tri_0_2355 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_366_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_367_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_368_dead <|
  (fitL setting half 18 108).cut tri_0_2392 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_383_dead <|
  (fitL setting half 18 108).cut tri_0_2412 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_387_dead <|
  (fitL setting half 18 108).cut tri_0_2425 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_389_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_390_dead <|
  (fitL setting half 18 108).cut tri_0_2454 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_392_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_393_dead <|
  (fitL setting half 18 108).cut tri_0_2486 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_395_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_396_dead <|
  (fitL setting half 18 108).cut tri_0_2514 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_398_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_399_dead <|
  (fitL setting half 18 108).cut tri_0_2537 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_401_dead <|
  (fitL setting half 18 108).cut tri_0_2545 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_405_dead <|
  (fitL setting half 18 108).cut tri_0_2551 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_420_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_421_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_422_dead <|
  (fitL setting half 18 108).cut tri_0_2582 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_442_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_443_dead <|
  (fitL setting half 18 108).cut tri_0_2601 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_446_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_447_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_448_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_449_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_450_dead <|
  (fitL setting half 18 108).cut tri_0_2645 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_453_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_454_dead <|
  (fitL setting half 18 108).cut tri_0_2661 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_463_dead <|
  (fitL setting half 18 108).cut tri_0_2670 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_476_dead <|
  (fitL setting half 18 108).cut tri_0_2679 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_484_dead <|
  (fitL setting half 18 108).cut tri_0_2689 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_489_dead <|
  (fitL setting half 18 108).cut tri_0_2697 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_492_dead <|
  (fitL setting half 18 108).cut tri_0_2704 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_498_dead <|
  (fitL setting half 18 108).cut tri_0_2714 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_500_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_501_dead <|
  (fitL setting half 18 108).cut tri_0_2737 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_506_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_507_dead <|
  (fitL setting half 18 108).cut tri_0_2755 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_509_dead <|
  (fitL setting half 18 108).cut tri_0_2765 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_513_dead <|
  (fitL setting half 18 108).cut tri_0_2778 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_518_dead <|
  (fitL setting half 18 108).cut tri_0_2787 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_525_dead <|
  (fitL setting half 18 108).cut tri_0_2798 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_528_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_529_dead <|
  (fitL setting half 18 108).cut tri_0_2817 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_533_dead <|
  (fitL setting half 18 108).cut tri_0_2826 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_540_dead <|
  (fitL setting half 18 108).cut tri_0_2835 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_555_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_556_dead <|
  (fitL setting half 18 108).cut tri_0_2851 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_558_dead <|
  (fitL setting half 18 108).cut tri_0_2859 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_560_dead <|
  (fitL setting half 18 108).cut tri_0_2866 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_569_dead <|
  (fitL setting half 18 108).cut tri_0_2873 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_572_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_573_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_574_dead <|
  (fitL setting half 18 108).cut tri_0_2894 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_576_dead <|
  (fitL setting half 18 108).cut tri_0_2901 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_580_dead <|
  (fitL setting half 18 108).cut tri_0_2909 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_584_dead <|
  (fitL setting half 18 108).cut tri_0_2916 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_592_dead <|
  (fitL setting half 18 108).cut tri_0_2923 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_594_dead <|
  (fitL setting half 18 108).cut tri_0_2931 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_597_dead <|
  (fitL setting half 18 108).cut tri_0_2936 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_602_dead <|
  (fitL setting half 18 108).cut tri_0_2944 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_606_dead <|
  (fitL setting half 18 108).cut tri_0_2950 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_609_dead <|
  (fitL setting half 18 108).cut tri_0_2956 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_616_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_617_dead <|
  (fitL setting half 18 108).cut tri_0_2965 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_619_dead <|
  (fitL setting half 18 108).cut tri_0_2971 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_629_dead <|
  (fitL setting half 18 108).cut tri_0_2977 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_636_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_637_dead <|
  (fitL setting half 18 108).cut tri_0_2990 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_641_dead <|
  (fitL setting half 18 108).cut tri_0_2996 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_645_dead <|
  (fitL setting half 18 108).cut tri_0_3002 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_649_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_650_dead <|
  (fitL setting half 18 108).cut tri_0_3015 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_654_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_655_dead <|
  (fitL setting half 18 108).cut tri_0_3027 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_664_dead <|
  (fitL setting half 18 108).cut tri_0_3034 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_666_dead <|
  (fitL setting half 18 108).cut tri_0_3040 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_668_dead <|
  (fitL setting half 18 108).cut tri_0_3046 <|
  (fitL setting half 18 108).point (path := []) tri_0_at_674_dead <|
  (fitL setting half 18 108).point (path := []) tri_0_at_675_dead <|
  (fitL setting half 18 108).cut tri_0_3057 <|
  openL setting tri_0_second

end Copies.Q1361
