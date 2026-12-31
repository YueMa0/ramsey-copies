/- q = 1277: the pieces put together, part 1 of 6. -/
import RamseyCopies.Q1277.S001
import RamseyCopies.Q1277.S002
import RamseyCopies.Q1277.S003
import RamseyCopies.Q1277.S004
import RamseyCopies.Q1277.S005
import RamseyCopies.Q1277.S006
import RamseyCopies.Q1277.S007
import RamseyCopies.Q1277.S008

namespace Copies.Q1277
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 281 steps

theorem tri_0_at_2_second : SecondDead (triangleB 79 15 [2]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_17 <|
  (goodL setting half 19 15 _).cutZ tri_0_18 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_19 <|
  ColdY.none
theorem tri_0_at_2_dead : TriangleDead 79 15 [2] 0 :=
  (fitL setting half 19 79).cut tri_0_2 <|
  (fitL setting half 19 79).cut tri_0_3 <|
  (fitL setting half 19 79).cut tri_0_4 <|
  (fitL setting half 19 79).cut tri_0_5 <|
  (fitL setting half 19 79).cut tri_0_6 <|
  (fitL setting half 19 79).cut tri_0_7 <|
  (fitL setting half 19 79).cut tri_0_8 <|
  (fitL setting half 19 79).cut tri_0_9 <|
  (fitL setting half 19 79).cut tri_0_10 <|
  (fitL setting half 19 79).cut tri_0_11 <|
  (fitL setting half 19 79).cut tri_0_12 <|
  (fitL setting half 19 79).cut tri_0_13 <|
  (fitL setting half 19 79).cut tri_0_14 <|
  (fitL setting half 19 79).cut tri_0_15 <|
  (fitL setting half 19 79).cut tri_0_16 <|
  openL setting tri_0_at_2_second
theorem tri_0_at_6_dead : TriangleDead 79 15 [6] 0 :=
  (fitL setting half 19 79).cut tri_0_21 <|
  (fitL setting half 19 79).cut tri_0_22 <|
  (fitL setting half 19 79).cut tri_0_23 <|
  (fitL setting half 19 79).cut tri_0_24 <|
  (fitL setting half 19 79).cut tri_0_25 <|
  (fitL setting half 19 79).cut tri_0_26 <|
  (fitL setting half 19 79).cut tri_0_27 <|
  (fitL setting half 19 79).cut tri_0_28 <|
  (fitL setting half 19 79).cut tri_0_29 <|
  (fitL setting half 19 79).cut tri_0_30 <|
  (fitL setting half 19 79).stop tri_0_31
theorem tri_0_at_9_dead : TriangleDead 79 15 [9] 0 :=
  (fitL setting half 19 79).cut tri_0_33 <|
  (fitL setting half 19 79).cut tri_0_34 <|
  (fitL setting half 19 79).cut tri_0_35 <|
  (fitL setting half 19 79).cut tri_0_36 <|
  (fitL setting half 19 79).cut tri_0_37 <|
  (fitL setting half 19 79).cut tri_0_38 <|
  (fitL setting half 19 79).cut tri_0_39 <|
  (fitL setting half 19 79).cut tri_0_40 <|
  (fitL setting half 19 79).cut tri_0_41 <|
  (fitL setting half 19 79).cut tri_0_42 <|
  (fitL setting half 19 79).cut tri_0_43 <|
  (fitL setting half 19 79).stop tri_0_44
theorem tri_0_at_12_dead : TriangleDead 79 15 [12] 0 :=
  (fitL setting half 19 79).cut tri_0_46 <|
  (fitL setting half 19 79).cut tri_0_47 <|
  (fitL setting half 19 79).cut tri_0_48 <|
  (fitL setting half 19 79).cut tri_0_49 <|
  (fitL setting half 19 79).cut tri_0_50 <|
  (fitL setting half 19 79).cut tri_0_51 <|
  (fitL setting half 19 79).cut tri_0_52 <|
  (fitL setting half 19 79).cut tri_0_53 <|
  (fitL setting half 19 79).cut tri_0_54 <|
  (fitL setting half 19 79).cut tri_0_55 <|
  (fitL setting half 19 79).cut tri_0_56 <|
  (fitL setting half 19 79).stop tri_0_57
theorem tri_0_at_25_dead : TriangleDead 79 15 [25] 0 :=
  (fitL setting half 19 79).cut tri_0_59 <|
  (fitL setting half 19 79).cut tri_0_60 <|
  (fitL setting half 19 79).cut tri_0_61 <|
  (fitL setting half 19 79).cut tri_0_62 <|
  (fitL setting half 19 79).cut tri_0_63 <|
  (fitL setting half 19 79).cut tri_0_64 <|
  (fitL setting half 19 79).cut tri_0_65 <|
  (fitL setting half 19 79).cut tri_0_66 <|
  (fitL setting half 19 79).cut tri_0_67 <|
  (fitL setting half 19 79).cut tri_0_68 <|
  (fitL setting half 19 79).cut tri_0_69 <|
  (fitL setting half 19 79).stop tri_0_70
theorem tri_0_at_26_dead : TriangleDead 79 15 [26] 0 :=
  (fitL setting half 19 79).cut tri_0_71 <|
  (fitL setting half 19 79).cut tri_0_72 <|
  (fitL setting half 19 79).cut tri_0_73 <|
  (fitL setting half 19 79).cut tri_0_74 <|
  (fitL setting half 19 79).cut tri_0_75 <|
  (fitL setting half 19 79).cut tri_0_76 <|
  (fitL setting half 19 79).cut tri_0_77 <|
  (fitL setting half 19 79).cut tri_0_78 <|
  (fitL setting half 19 79).cut tri_0_79 <|
  (fitL setting half 19 79).stop tri_0_80
theorem tri_0_at_27_second : SecondDead (triangleB 79 15 [27]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_95 <|
  (goodL setting half 19 15 _).cutZ tri_0_96 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_97 <|
  ColdY.none
theorem tri_0_at_27_dead : TriangleDead 79 15 [27] 0 :=
  (fitL setting half 19 79).cut tri_0_81 <|
  (fitL setting half 19 79).cut tri_0_82 <|
  (fitL setting half 19 79).cut tri_0_83 <|
  (fitL setting half 19 79).cut tri_0_84 <|
  (fitL setting half 19 79).cut tri_0_85 <|
  (fitL setting half 19 79).cut tri_0_86 <|
  (fitL setting half 19 79).cut tri_0_87 <|
  (fitL setting half 19 79).cut tri_0_88 <|
  (fitL setting half 19 79).cut tri_0_89 <|
  (fitL setting half 19 79).cut tri_0_90 <|
  (fitL setting half 19 79).cut tri_0_91 <|
  (fitL setting half 19 79).cut tri_0_92 <|
  (fitL setting half 19 79).cut tri_0_93 <|
  (fitL setting half 19 79).cut tri_0_94 <|
  openL setting tri_0_at_27_second
theorem tri_0_at_35_second : SecondDead (triangleB 79 15 [35]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_112 <|
  (goodL setting half 19 15 _).cutZ tri_0_113 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_114 <|
  ColdY.none
theorem tri_0_at_35_dead : TriangleDead 79 15 [35] 0 :=
  (fitL setting half 19 79).cut tri_0_99 <|
  (fitL setting half 19 79).cut tri_0_100 <|
  (fitL setting half 19 79).cut tri_0_101 <|
  (fitL setting half 19 79).cut tri_0_102 <|
  (fitL setting half 19 79).cut tri_0_103 <|
  (fitL setting half 19 79).cut tri_0_104 <|
  (fitL setting half 19 79).cut tri_0_105 <|
  (fitL setting half 19 79).cut tri_0_106 <|
  (fitL setting half 19 79).cut tri_0_107 <|
  (fitL setting half 19 79).cut tri_0_108 <|
  (fitL setting half 19 79).cut tri_0_109 <|
  (fitL setting half 19 79).cut tri_0_110 <|
  (fitL setting half 19 79).cut tri_0_111 <|
  openL setting tri_0_at_35_second
theorem tri_0_at_38_dead : TriangleDead 79 15 [38] 0 :=
  (fitL setting half 19 79).cut tri_0_116 <|
  (fitL setting half 19 79).cut tri_0_117 <|
  (fitL setting half 19 79).cut tri_0_118 <|
  (fitL setting half 19 79).cut tri_0_119 <|
  (fitL setting half 19 79).cut tri_0_120 <|
  (fitL setting half 19 79).cut tri_0_121 <|
  (fitL setting half 19 79).cut tri_0_122 <|
  (fitL setting half 19 79).cut tri_0_123 <|
  (fitL setting half 19 79).cut tri_0_124 <|
  (fitL setting half 19 79).cut tri_0_125 <|
  (fitL setting half 19 79).cut tri_0_126 <|
  (fitL setting half 19 79).cut tri_0_127 <|
  (fitL setting half 19 79).cut tri_0_128 <|
  (fitL setting half 19 79).stop tri_0_129
theorem tri_0_at_39_second : SecondDead (triangleB 79 15 [39]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_146 <|
  (goodL setting half 19 15 _).cutZ tri_0_147 <|
  (goodL setting half 19 15 _).cutZ tri_0_148 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_149 <|
  ColdY.none
theorem tri_0_at_39_dead : TriangleDead 79 15 [39] 0 :=
  (fitL setting half 19 79).cut tri_0_130 <|
  (fitL setting half 19 79).cut tri_0_131 <|
  (fitL setting half 19 79).cut tri_0_132 <|
  (fitL setting half 19 79).cut tri_0_133 <|
  (fitL setting half 19 79).cut tri_0_134 <|
  (fitL setting half 19 79).cut tri_0_135 <|
  (fitL setting half 19 79).cut tri_0_136 <|
  (fitL setting half 19 79).cut tri_0_137 <|
  (fitL setting half 19 79).cut tri_0_138 <|
  (fitL setting half 19 79).cut tri_0_139 <|
  (fitL setting half 19 79).cut tri_0_140 <|
  (fitL setting half 19 79).cut tri_0_141 <|
  (fitL setting half 19 79).cut tri_0_142 <|
  (fitL setting half 19 79).cut tri_0_143 <|
  (fitL setting half 19 79).cut tri_0_144 <|
  (fitL setting half 19 79).cut tri_0_145 <|
  openL setting tri_0_at_39_second
theorem tri_0_at_40_dead : TriangleDead 79 15 [40] 0 :=
  (fitL setting half 19 79).cut tri_0_150 <|
  (fitL setting half 19 79).cut tri_0_151 <|
  (fitL setting half 19 79).cut tri_0_152 <|
  (fitL setting half 19 79).cut tri_0_153 <|
  (fitL setting half 19 79).cut tri_0_154 <|
  (fitL setting half 19 79).cut tri_0_155 <|
  (fitL setting half 19 79).cut tri_0_156 <|
  (fitL setting half 19 79).cut tri_0_157 <|
  (fitL setting half 19 79).stop tri_0_158
theorem tri_0_at_41_dead : TriangleDead 79 15 [41] 0 :=
  (fitL setting half 19 79).cut tri_0_159 <|
  (fitL setting half 19 79).cut tri_0_160 <|
  (fitL setting half 19 79).cut tri_0_161 <|
  (fitL setting half 19 79).cut tri_0_162 <|
  (fitL setting half 19 79).cut tri_0_163 <|
  (fitL setting half 19 79).cut tri_0_164 <|
  (fitL setting half 19 79).cut tri_0_165 <|
  (fitL setting half 19 79).cut tri_0_166 <|
  (fitL setting half 19 79).cut tri_0_167 <|
  (fitL setting half 19 79).cut tri_0_168 <|
  (fitL setting half 19 79).cut tri_0_169 <|
  (fitL setting half 19 79).stop tri_0_170
theorem tri_0_at_44_second : SecondDead (triangleB 79 15 [44]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_183 <|
  (goodL setting half 19 15 _).cutZ tri_0_184 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_185 <|
  ColdY.none
theorem tri_0_at_44_dead : TriangleDead 79 15 [44] 0 :=
  (fitL setting half 19 79).cut tri_0_172 <|
  (fitL setting half 19 79).cut tri_0_173 <|
  (fitL setting half 19 79).cut tri_0_174 <|
  (fitL setting half 19 79).cut tri_0_175 <|
  (fitL setting half 19 79).cut tri_0_176 <|
  (fitL setting half 19 79).cut tri_0_177 <|
  (fitL setting half 19 79).cut tri_0_178 <|
  (fitL setting half 19 79).cut tri_0_179 <|
  (fitL setting half 19 79).cut tri_0_180 <|
  (fitL setting half 19 79).cut tri_0_181 <|
  (fitL setting half 19 79).cut tri_0_182 <|
  openL setting tri_0_at_44_second
theorem tri_0_at_52_dead : TriangleDead 79 15 [52] 0 :=
  (fitL setting half 19 79).cut tri_0_187 <|
  (fitL setting half 19 79).cut tri_0_188 <|
  (fitL setting half 19 79).cut tri_0_189 <|
  (fitL setting half 19 79).cut tri_0_190 <|
  (fitL setting half 19 79).cut tri_0_191 <|
  (fitL setting half 19 79).cut tri_0_192 <|
  (fitL setting half 19 79).cut tri_0_193 <|
  (fitL setting half 19 79).cut tri_0_194 <|
  (fitL setting half 19 79).cut tri_0_195 <|
  (fitL setting half 19 79).stop tri_0_196
theorem tri_0_at_53_second : SecondDead (triangleB 79 15 [53]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_209 <|
  (goodL setting half 19 15 _).cutZ tri_0_210 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_211 <|
  ColdY.none
theorem tri_0_at_53_dead : TriangleDead 79 15 [53] 0 :=
  (fitL setting half 19 79).cut tri_0_197 <|
  (fitL setting half 19 79).cut tri_0_198 <|
  (fitL setting half 19 79).cut tri_0_199 <|
  (fitL setting half 19 79).cut tri_0_200 <|
  (fitL setting half 19 79).cut tri_0_201 <|
  (fitL setting half 19 79).cut tri_0_202 <|
  (fitL setting half 19 79).cut tri_0_203 <|
  (fitL setting half 19 79).cut tri_0_204 <|
  (fitL setting half 19 79).cut tri_0_205 <|
  (fitL setting half 19 79).cut tri_0_206 <|
  (fitL setting half 19 79).cut tri_0_207 <|
  (fitL setting half 19 79).cut tri_0_208 <|
  openL setting tri_0_at_53_second
theorem tri_0_at_54_dead : TriangleDead 79 15 [54] 0 :=
  (fitL setting half 19 79).cut tri_0_212 <|
  (fitL setting half 19 79).cut tri_0_213 <|
  (fitL setting half 19 79).cut tri_0_214 <|
  (fitL setting half 19 79).cut tri_0_215 <|
  (fitL setting half 19 79).cut tri_0_216 <|
  (fitL setting half 19 79).cut tri_0_217 <|
  (fitL setting half 19 79).cut tri_0_218 <|
  (fitL setting half 19 79).cut tri_0_219 <|
  (fitL setting half 19 79).cut tri_0_220 <|
  (fitL setting half 19 79).stop tri_0_221
theorem tri_0_at_67_second : SecondDead (triangleB 79 15 [67]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_236 <|
  (goodL setting half 19 15 _).cutZ tri_0_237 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_238 <|
  ColdY.none
theorem tri_0_at_67_dead : TriangleDead 79 15 [67] 0 :=
  (fitL setting half 19 79).cut tri_0_223 <|
  (fitL setting half 19 79).cut tri_0_224 <|
  (fitL setting half 19 79).cut tri_0_225 <|
  (fitL setting half 19 79).cut tri_0_226 <|
  (fitL setting half 19 79).cut tri_0_227 <|
  (fitL setting half 19 79).cut tri_0_228 <|
  (fitL setting half 19 79).cut tri_0_229 <|
  (fitL setting half 19 79).cut tri_0_230 <|
  (fitL setting half 19 79).cut tri_0_231 <|
  (fitL setting half 19 79).cut tri_0_232 <|
  (fitL setting half 19 79).cut tri_0_233 <|
  (fitL setting half 19 79).cut tri_0_234 <|
  (fitL setting half 19 79).cut tri_0_235 <|
  openL setting tri_0_at_67_second
theorem tri_0_at_70_second : SecondDead (triangleB 79 15 [70]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_258 <|
  (goodL setting half 19 15 _).cutZ tri_0_259 <|
  (goodL setting half 19 15 _).cutZ tri_0_260 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_261 <|
  ColdY.none
theorem tri_0_at_70_dead : TriangleDead 79 15 [70] 0 :=
  (fitL setting half 19 79).cut tri_0_240 <|
  (fitL setting half 19 79).cut tri_0_241 <|
  (fitL setting half 19 79).cut tri_0_242 <|
  (fitL setting half 19 79).cut tri_0_243 <|
  (fitL setting half 19 79).cut tri_0_244 <|
  (fitL setting half 19 79).cut tri_0_245 <|
  (fitL setting half 19 79).cut tri_0_246 <|
  (fitL setting half 19 79).cut tri_0_247 <|
  (fitL setting half 19 79).cut tri_0_248 <|
  (fitL setting half 19 79).cut tri_0_249 <|
  (fitL setting half 19 79).cut tri_0_250 <|
  (fitL setting half 19 79).cut tri_0_251 <|
  (fitL setting half 19 79).cut tri_0_252 <|
  (fitL setting half 19 79).cut tri_0_253 <|
  (fitL setting half 19 79).cut tri_0_254 <|
  (fitL setting half 19 79).cut tri_0_255 <|
  (fitL setting half 19 79).cut tri_0_256 <|
  (fitL setting half 19 79).cut tri_0_257 <|
  openL setting tri_0_at_70_second
theorem tri_0_at_73_dead : TriangleDead 79 15 [73] 0 :=
  (fitL setting half 19 79).cut tri_0_263 <|
  (fitL setting half 19 79).cut tri_0_264 <|
  (fitL setting half 19 79).cut tri_0_265 <|
  (fitL setting half 19 79).cut tri_0_266 <|
  (fitL setting half 19 79).cut tri_0_267 <|
  (fitL setting half 19 79).cut tri_0_268 <|
  (fitL setting half 19 79).cut tri_0_269 <|
  (fitL setting half 19 79).cut tri_0_270 <|
  (fitL setting half 19 79).cut tri_0_271 <|
  (fitL setting half 19 79).stop tri_0_272
theorem tri_0_at_77_dead : TriangleDead 79 15 [77] 0 :=
  (fitL setting half 19 79).cut tri_0_274 <|
  (fitL setting half 19 79).cut tri_0_275 <|
  (fitL setting half 19 79).cut tri_0_276 <|
  (fitL setting half 19 79).cut tri_0_277 <|
  (fitL setting half 19 79).cut tri_0_278 <|
  (fitL setting half 19 79).cut tri_0_279 <|
  (fitL setting half 19 79).cut tri_0_280 <|
  (fitL setting half 19 79).cut tri_0_281 <|
  (fitL setting half 19 79).cut tri_0_282 <|
  (fitL setting half 19 79).stop tri_0_283
theorem tri_0_at_81_dead : TriangleDead 79 15 [81] 0 :=
  (fitL setting half 19 79).cut tri_0_285 <|
  (fitL setting half 19 79).cut tri_0_286 <|
  (fitL setting half 19 79).cut tri_0_287 <|
  (fitL setting half 19 79).cut tri_0_288 <|
  (fitL setting half 19 79).cut tri_0_289 <|
  (fitL setting half 19 79).cut tri_0_290 <|
  (fitL setting half 19 79).cut tri_0_291 <|
  (fitL setting half 19 79).cut tri_0_292 <|
  (fitL setting half 19 79).stop tri_0_293
theorem tri_0_at_87_dead : TriangleDead 79 15 [87] 0 :=
  (fitL setting half 19 79).cut tri_0_295 <|
  (fitL setting half 19 79).cut tri_0_296 <|
  (fitL setting half 19 79).cut tri_0_297 <|
  (fitL setting half 19 79).cut tri_0_298 <|
  (fitL setting half 19 79).cut tri_0_299 <|
  (fitL setting half 19 79).cut tri_0_300 <|
  (fitL setting half 19 79).cut tri_0_301 <|
  (fitL setting half 19 79).cut tri_0_302 <|
  (fitL setting half 19 79).cut tri_0_303 <|
  (fitL setting half 19 79).stop tri_0_304
theorem tri_0_at_88_second : SecondDead (triangleB 79 15 [88]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_316 <|
  (goodL setting half 19 15 _).cutZ tri_0_317 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_318 <|
  ColdY.none
theorem tri_0_at_88_dead : TriangleDead 79 15 [88] 0 :=
  (fitL setting half 19 79).cut tri_0_305 <|
  (fitL setting half 19 79).cut tri_0_306 <|
  (fitL setting half 19 79).cut tri_0_307 <|
  (fitL setting half 19 79).cut tri_0_308 <|
  (fitL setting half 19 79).cut tri_0_309 <|
  (fitL setting half 19 79).cut tri_0_310 <|
  (fitL setting half 19 79).cut tri_0_311 <|
  (fitL setting half 19 79).cut tri_0_312 <|
  (fitL setting half 19 79).cut tri_0_313 <|
  (fitL setting half 19 79).cut tri_0_314 <|
  (fitL setting half 19 79).cut tri_0_315 <|
  openL setting tri_0_at_88_second
theorem tri_0_at_90_dead : TriangleDead 79 15 [90] 0 :=
  (fitL setting half 19 79).cut tri_0_320 <|
  (fitL setting half 19 79).cut tri_0_321 <|
  (fitL setting half 19 79).cut tri_0_322 <|
  (fitL setting half 19 79).cut tri_0_323 <|
  (fitL setting half 19 79).cut tri_0_324 <|
  (fitL setting half 19 79).cut tri_0_325 <|
  (fitL setting half 19 79).cut tri_0_326 <|
  (fitL setting half 19 79).cut tri_0_327 <|
  (fitL setting half 19 79).stop tri_0_328
theorem tri_0_at_94_second : SecondDead (triangleB 79 15 [94]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_341 <|
  (goodL setting half 19 15 _).cutZ tri_0_342 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_343 <|
  ColdY.none
theorem tri_0_at_94_dead : TriangleDead 79 15 [94] 0 :=
  (fitL setting half 19 79).cut tri_0_330 <|
  (fitL setting half 19 79).cut tri_0_331 <|
  (fitL setting half 19 79).cut tri_0_332 <|
  (fitL setting half 19 79).cut tri_0_333 <|
  (fitL setting half 19 79).cut tri_0_334 <|
  (fitL setting half 19 79).cut tri_0_335 <|
  (fitL setting half 19 79).cut tri_0_336 <|
  (fitL setting half 19 79).cut tri_0_337 <|
  (fitL setting half 19 79).cut tri_0_338 <|
  (fitL setting half 19 79).cut tri_0_339 <|
  (fitL setting half 19 79).cut tri_0_340 <|
  openL setting tri_0_at_94_second
theorem tri_0_at_96_second : SecondDead (triangleB 79 15 [96]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_353 <|
  (goodL setting half 19 15 _).cutZ tri_0_354 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_355 <|
  ColdY.none
theorem tri_0_at_96_dead : TriangleDead 79 15 [96] 0 :=
  (fitL setting half 19 79).cut tri_0_345 <|
  (fitL setting half 19 79).cut tri_0_346 <|
  (fitL setting half 19 79).cut tri_0_347 <|
  (fitL setting half 19 79).cut tri_0_348 <|
  (fitL setting half 19 79).cut tri_0_349 <|
  (fitL setting half 19 79).cut tri_0_350 <|
  (fitL setting half 19 79).cut tri_0_351 <|
  (fitL setting half 19 79).cut tri_0_352 <|
  openL setting tri_0_at_96_second
theorem tri_0_at_100_dead : TriangleDead 79 15 [100] 0 :=
  (fitL setting half 19 79).cut tri_0_357 <|
  (fitL setting half 19 79).cut tri_0_358 <|
  (fitL setting half 19 79).cut tri_0_359 <|
  (fitL setting half 19 79).cut tri_0_360 <|
  (fitL setting half 19 79).cut tri_0_361 <|
  (fitL setting half 19 79).cut tri_0_362 <|
  (fitL setting half 19 79).cut tri_0_363 <|
  (fitL setting half 19 79).stop tri_0_364
theorem tri_0_at_101_second : SecondDead (triangleB 79 15 [101]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_374 <|
  (goodL setting half 19 15 _).cutZ tri_0_375 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_376 <|
  ColdY.none
theorem tri_0_at_101_dead : TriangleDead 79 15 [101] 0 :=
  (fitL setting half 19 79).cut tri_0_365 <|
  (fitL setting half 19 79).cut tri_0_366 <|
  (fitL setting half 19 79).cut tri_0_367 <|
  (fitL setting half 19 79).cut tri_0_368 <|
  (fitL setting half 19 79).cut tri_0_369 <|
  (fitL setting half 19 79).cut tri_0_370 <|
  (fitL setting half 19 79).cut tri_0_371 <|
  (fitL setting half 19 79).cut tri_0_372 <|
  (fitL setting half 19 79).cut tri_0_373 <|
  openL setting tri_0_at_101_second
theorem tri_0_at_104_dead : TriangleDead 79 15 [104] 0 :=
  (fitL setting half 19 79).cut tri_0_378 <|
  (fitL setting half 19 79).cut tri_0_379 <|
  (fitL setting half 19 79).cut tri_0_380 <|
  (fitL setting half 19 79).cut tri_0_381 <|
  (fitL setting half 19 79).cut tri_0_382 <|
  (fitL setting half 19 79).cut tri_0_383 <|
  (fitL setting half 19 79).cut tri_0_384 <|
  (fitL setting half 19 79).stop tri_0_385
theorem tri_0_at_105_dead : TriangleDead 79 15 [105] 0 :=
  (fitL setting half 19 79).cut tri_0_386 <|
  (fitL setting half 19 79).cut tri_0_387 <|
  (fitL setting half 19 79).cut tri_0_388 <|
  (fitL setting half 19 79).cut tri_0_389 <|
  (fitL setting half 19 79).cut tri_0_390 <|
  (fitL setting half 19 79).cut tri_0_391 <|
  (fitL setting half 19 79).cut tri_0_392 <|
  (fitL setting half 19 79).cut tri_0_393 <|
  (fitL setting half 19 79).stop tri_0_394
theorem tri_0_at_106_dead : TriangleDead 79 15 [106] 0 :=
  (fitL setting half 19 79).cut tri_0_395 <|
  (fitL setting half 19 79).cut tri_0_396 <|
  (fitL setting half 19 79).cut tri_0_397 <|
  (fitL setting half 19 79).cut tri_0_398 <|
  (fitL setting half 19 79).cut tri_0_399 <|
  (fitL setting half 19 79).cut tri_0_400 <|
  (fitL setting half 19 79).cut tri_0_401 <|
  (fitL setting half 19 79).stop tri_0_402
theorem tri_0_at_111_dead : TriangleDead 79 15 [111] 0 :=
  (fitL setting half 19 79).cut tri_0_404 <|
  (fitL setting half 19 79).cut tri_0_405 <|
  (fitL setting half 19 79).cut tri_0_406 <|
  (fitL setting half 19 79).cut tri_0_407 <|
  (fitL setting half 19 79).cut tri_0_408 <|
  (fitL setting half 19 79).cut tri_0_409 <|
  (fitL setting half 19 79).cut tri_0_410 <|
  (fitL setting half 19 79).stop tri_0_411
theorem tri_0_at_114_dead : TriangleDead 79 15 [114] 0 :=
  (fitL setting half 19 79).cut tri_0_413 <|
  (fitL setting half 19 79).cut tri_0_414 <|
  (fitL setting half 19 79).cut tri_0_415 <|
  (fitL setting half 19 79).cut tri_0_416 <|
  (fitL setting half 19 79).cut tri_0_417 <|
  (fitL setting half 19 79).cut tri_0_418 <|
  (fitL setting half 19 79).cut tri_0_419 <|
  (fitL setting half 19 79).cut tri_0_420 <|
  (fitL setting half 19 79).stop tri_0_421
theorem tri_0_at_116_dead : TriangleDead 79 15 [116] 0 :=
  (fitL setting half 19 79).cut tri_0_423 <|
  (fitL setting half 19 79).cut tri_0_424 <|
  (fitL setting half 19 79).cut tri_0_425 <|
  (fitL setting half 19 79).cut tri_0_426 <|
  (fitL setting half 19 79).cut tri_0_427 <|
  (fitL setting half 19 79).cut tri_0_428 <|
  (fitL setting half 19 79).cut tri_0_429 <|
  (fitL setting half 19 79).cut tri_0_430 <|
  (fitL setting half 19 79).stop tri_0_431
theorem tri_0_at_117_dead : TriangleDead 79 15 [117] 0 :=
  (fitL setting half 19 79).cut tri_0_432 <|
  (fitL setting half 19 79).cut tri_0_433 <|
  (fitL setting half 19 79).cut tri_0_434 <|
  (fitL setting half 19 79).cut tri_0_435 <|
  (fitL setting half 19 79).cut tri_0_436 <|
  (fitL setting half 19 79).cut tri_0_437 <|
  (fitL setting half 19 79).cut tri_0_438 <|
  (fitL setting half 19 79).cut tri_0_439 <|
  (fitL setting half 19 79).stop tri_0_440
theorem tri_0_at_127_second : SecondDead (triangleB 79 15 [127]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_453 <|
  (goodL setting half 19 15 _).cutZ tri_0_454 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_455 <|
  ColdY.none
theorem tri_0_at_127_dead : TriangleDead 79 15 [127] 0 :=
  (fitL setting half 19 79).cut tri_0_442 <|
  (fitL setting half 19 79).cut tri_0_443 <|
  (fitL setting half 19 79).cut tri_0_444 <|
  (fitL setting half 19 79).cut tri_0_445 <|
  (fitL setting half 19 79).cut tri_0_446 <|
  (fitL setting half 19 79).cut tri_0_447 <|
  (fitL setting half 19 79).cut tri_0_448 <|
  (fitL setting half 19 79).cut tri_0_449 <|
  (fitL setting half 19 79).cut tri_0_450 <|
  (fitL setting half 19 79).cut tri_0_451 <|
  (fitL setting half 19 79).cut tri_0_452 <|
  openL setting tri_0_at_127_second
theorem tri_0_at_128_dead : TriangleDead 79 15 [128] 0 :=
  (fitL setting half 19 79).cut tri_0_456 <|
  (fitL setting half 19 79).cut tri_0_457 <|
  (fitL setting half 19 79).cut tri_0_458 <|
  (fitL setting half 19 79).cut tri_0_459 <|
  (fitL setting half 19 79).cut tri_0_460 <|
  (fitL setting half 19 79).cut tri_0_461 <|
  (fitL setting half 19 79).cut tri_0_462 <|
  (fitL setting half 19 79).stop tri_0_463
theorem tri_0_at_131_second : SecondDead (triangleB 79 15 [131]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_475 <|
  (goodL setting half 19 15 _).cutZ tri_0_476 <|
  (goodL setting half 19 15 _).cutZ tri_0_477 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_478 <|
  ColdY.none
theorem tri_0_at_131_dead : TriangleDead 79 15 [131] 0 :=
  (fitL setting half 19 79).cut tri_0_465 <|
  (fitL setting half 19 79).cut tri_0_466 <|
  (fitL setting half 19 79).cut tri_0_467 <|
  (fitL setting half 19 79).cut tri_0_468 <|
  (fitL setting half 19 79).cut tri_0_469 <|
  (fitL setting half 19 79).cut tri_0_470 <|
  (fitL setting half 19 79).cut tri_0_471 <|
  (fitL setting half 19 79).cut tri_0_472 <|
  (fitL setting half 19 79).cut tri_0_473 <|
  (fitL setting half 19 79).cut tri_0_474 <|
  openL setting tri_0_at_131_second
theorem tri_0_at_132_dead : TriangleDead 79 15 [132] 0 :=
  (fitL setting half 19 79).cut tri_0_479 <|
  (fitL setting half 19 79).cut tri_0_480 <|
  (fitL setting half 19 79).cut tri_0_481 <|
  (fitL setting half 19 79).cut tri_0_482 <|
  (fitL setting half 19 79).stop tri_0_483
theorem tri_0_at_133_dead : TriangleDead 79 15 [133] 0 :=
  (fitL setting half 19 79).cut tri_0_484 <|
  (fitL setting half 19 79).cut tri_0_485 <|
  (fitL setting half 19 79).cut tri_0_486 <|
  (fitL setting half 19 79).cut tri_0_487 <|
  (fitL setting half 19 79).cut tri_0_488 <|
  (fitL setting half 19 79).cut tri_0_489 <|
  (fitL setting half 19 79).cut tri_0_490 <|
  (fitL setting half 19 79).stop tri_0_491
theorem tri_0_at_138_second : SecondDead (triangleB 79 15 [138]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_499 <|
  (goodL setting half 19 15 _).cutZ tri_0_500 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_501 <|
  ColdY.none
theorem tri_0_at_138_dead : TriangleDead 79 15 [138] 0 :=
  (fitL setting half 19 79).cut tri_0_493 <|
  (fitL setting half 19 79).cut tri_0_494 <|
  (fitL setting half 19 79).cut tri_0_495 <|
  (fitL setting half 19 79).cut tri_0_496 <|
  (fitL setting half 19 79).cut tri_0_497 <|
  (fitL setting half 19 79).cut tri_0_498 <|
  openL setting tri_0_at_138_second
theorem tri_0_at_142_second : SecondDead (triangleB 79 15 [142]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_511 <|
  (goodL setting half 19 15 _).cutZ tri_0_512 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_513 <|
  ColdY.none
theorem tri_0_at_142_dead : TriangleDead 79 15 [142] 0 :=
  (fitL setting half 19 79).cut tri_0_503 <|
  (fitL setting half 19 79).cut tri_0_504 <|
  (fitL setting half 19 79).cut tri_0_505 <|
  (fitL setting half 19 79).cut tri_0_506 <|
  (fitL setting half 19 79).cut tri_0_507 <|
  (fitL setting half 19 79).cut tri_0_508 <|
  (fitL setting half 19 79).cut tri_0_509 <|
  (fitL setting half 19 79).cut tri_0_510 <|
  openL setting tri_0_at_142_second
theorem tri_0_at_146_dead : TriangleDead 79 15 [146] 0 :=
  (fitL setting half 19 79).cut tri_0_515 <|
  (fitL setting half 19 79).cut tri_0_516 <|
  (fitL setting half 19 79).cut tri_0_517 <|
  (fitL setting half 19 79).cut tri_0_518 <|
  (fitL setting half 19 79).cut tri_0_519 <|
  (fitL setting half 19 79).stop tri_0_520
theorem tri_0_at_158_second : SecondDead (triangleB 79 15 [158]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_532 <|
  (goodL setting half 19 15 _).cutZ tri_0_533 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_534 <|
  ColdY.none
theorem tri_0_at_158_dead : TriangleDead 79 15 [158] 0 :=
  (fitL setting half 19 79).cut tri_0_522 <|
  (fitL setting half 19 79).cut tri_0_523 <|
  (fitL setting half 19 79).cut tri_0_524 <|
  (fitL setting half 19 79).cut tri_0_525 <|
  (fitL setting half 19 79).cut tri_0_526 <|
  (fitL setting half 19 79).cut tri_0_527 <|
  (fitL setting half 19 79).cut tri_0_528 <|
  (fitL setting half 19 79).cut tri_0_529 <|
  (fitL setting half 19 79).cut tri_0_530 <|
  (fitL setting half 19 79).cut tri_0_531 <|
  openL setting tri_0_at_158_second
theorem tri_0_at_160_dead : TriangleDead 79 15 [160] 0 :=
  (fitL setting half 19 79).cut tri_0_536 <|
  (fitL setting half 19 79).cut tri_0_537 <|
  (fitL setting half 19 79).cut tri_0_538 <|
  (fitL setting half 19 79).cut tri_0_539 <|
  (fitL setting half 19 79).cut tri_0_540 <|
  (fitL setting half 19 79).cut tri_0_541 <|
  (fitL setting half 19 79).cut tri_0_542 <|
  (fitL setting half 19 79).stop tri_0_543
theorem tri_0_at_166_dead : TriangleDead 79 15 [166] 0 :=
  (fitL setting half 19 79).cut tri_0_545 <|
  (fitL setting half 19 79).cut tri_0_546 <|
  (fitL setting half 19 79).cut tri_0_547 <|
  (fitL setting half 19 79).cut tri_0_548 <|
  (fitL setting half 19 79).cut tri_0_549 <|
  (fitL setting half 19 79).cut tri_0_550 <|
  (fitL setting half 19 79).stop tri_0_551
theorem tri_0_at_167_second : SecondDead (triangleB 79 15 [167]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_558 <|
  (goodL setting half 19 15 _).cutZ tri_0_559 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_560 <|
  ColdY.none
theorem tri_0_at_167_dead : TriangleDead 79 15 [167] 0 :=
  (fitL setting half 19 79).cut tri_0_552 <|
  (fitL setting half 19 79).cut tri_0_553 <|
  (fitL setting half 19 79).cut tri_0_554 <|
  (fitL setting half 19 79).cut tri_0_555 <|
  (fitL setting half 19 79).cut tri_0_556 <|
  (fitL setting half 19 79).cut tri_0_557 <|
  openL setting tri_0_at_167_second
theorem tri_0_at_169_dead : TriangleDead 79 15 [169] 0 :=
  (fitL setting half 19 79).cut tri_0_562 <|
  (fitL setting half 19 79).cut tri_0_563 <|
  (fitL setting half 19 79).cut tri_0_564 <|
  (fitL setting half 19 79).cut tri_0_565 <|
  (fitL setting half 19 79).cut tri_0_566 <|
  (fitL setting half 19 79).cut tri_0_567 <|
  (fitL setting half 19 79).cut tri_0_568 <|
  (fitL setting half 19 79).stop tri_0_569
theorem tri_0_at_171_dead : TriangleDead 79 15 [171] 0 :=
  (fitL setting half 19 79).cut tri_0_571 <|
  (fitL setting half 19 79).cut tri_0_572 <|
  (fitL setting half 19 79).cut tri_0_573 <|
  (fitL setting half 19 79).cut tri_0_574 <|
  (fitL setting half 19 79).cut tri_0_575 <|
  (fitL setting half 19 79).stop tri_0_576
theorem tri_0_at_173_dead : TriangleDead 79 15 [173] 0 :=
  (fitL setting half 19 79).cut tri_0_578 <|
  (fitL setting half 19 79).cut tri_0_579 <|
  (fitL setting half 19 79).cut tri_0_580 <|
  (fitL setting half 19 79).cut tri_0_581 <|
  (fitL setting half 19 79).cut tri_0_582 <|
  (fitL setting half 19 79).stop tri_0_583
theorem tri_0_at_180_second : SecondDead (triangleB 79 15 [180]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_592 <|
  (goodL setting half 19 15 _).cutZ tri_0_593 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_594 <|
  ColdY.none
theorem tri_0_at_180_dead : TriangleDead 79 15 [180] 0 :=
  (fitL setting half 19 79).cut tri_0_585 <|
  (fitL setting half 19 79).cut tri_0_586 <|
  (fitL setting half 19 79).cut tri_0_587 <|
  (fitL setting half 19 79).cut tri_0_588 <|
  (fitL setting half 19 79).cut tri_0_589 <|
  (fitL setting half 19 79).cut tri_0_590 <|
  (fitL setting half 19 79).cut tri_0_591 <|
  openL setting tri_0_at_180_second
theorem tri_0_at_185_second : SecondDead (triangleB 79 15 [185]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_603 <|
  (goodL setting half 19 15 _).cutZ tri_0_604 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_605 <|
  ColdY.none
theorem tri_0_at_185_dead : TriangleDead 79 15 [185] 0 :=
  (fitL setting half 19 79).cut tri_0_596 <|
  (fitL setting half 19 79).cut tri_0_597 <|
  (fitL setting half 19 79).cut tri_0_598 <|
  (fitL setting half 19 79).cut tri_0_599 <|
  (fitL setting half 19 79).cut tri_0_600 <|
  (fitL setting half 19 79).cut tri_0_601 <|
  (fitL setting half 19 79).cut tri_0_602 <|
  openL setting tri_0_at_185_second
theorem tri_0_at_193_second : SecondDead (triangleB 79 15 [193]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_615 <|
  (goodL setting half 19 15 _).cutZ tri_0_616 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_617 <|
  ColdY.none
theorem tri_0_at_193_dead : TriangleDead 79 15 [193] 0 :=
  (fitL setting half 19 79).cut tri_0_607 <|
  (fitL setting half 19 79).cut tri_0_608 <|
  (fitL setting half 19 79).cut tri_0_609 <|
  (fitL setting half 19 79).cut tri_0_610 <|
  (fitL setting half 19 79).cut tri_0_611 <|
  (fitL setting half 19 79).cut tri_0_612 <|
  (fitL setting half 19 79).cut tri_0_613 <|
  (fitL setting half 19 79).cut tri_0_614 <|
  openL setting tri_0_at_193_second
theorem tri_0_at_195_second : SecondDead (triangleB 79 15 [195]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_627 <|
  (goodL setting half 19 15 _).cutZ tri_0_628 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_629 <|
  ColdY.none
theorem tri_0_at_195_dead : TriangleDead 79 15 [195] 0 :=
  (fitL setting half 19 79).cut tri_0_619 <|
  (fitL setting half 19 79).cut tri_0_620 <|
  (fitL setting half 19 79).cut tri_0_621 <|
  (fitL setting half 19 79).cut tri_0_622 <|
  (fitL setting half 19 79).cut tri_0_623 <|
  (fitL setting half 19 79).cut tri_0_624 <|
  (fitL setting half 19 79).cut tri_0_625 <|
  (fitL setting half 19 79).cut tri_0_626 <|
  openL setting tri_0_at_195_second
theorem tri_0_at_201_second : SecondDead (triangleB 79 15 [201]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_638 <|
  (goodL setting half 19 15 _).cutZ tri_0_639 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_640 <|
  ColdY.none
theorem tri_0_at_201_dead : TriangleDead 79 15 [201] 0 :=
  (fitL setting half 19 79).cut tri_0_631 <|
  (fitL setting half 19 79).cut tri_0_632 <|
  (fitL setting half 19 79).cut tri_0_633 <|
  (fitL setting half 19 79).cut tri_0_634 <|
  (fitL setting half 19 79).cut tri_0_635 <|
  (fitL setting half 19 79).cut tri_0_636 <|
  (fitL setting half 19 79).cut tri_0_637 <|
  openL setting tri_0_at_201_second
theorem tri_0_at_207_second : SecondDead (triangleB 79 15 [207]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_648 <|
  (goodL setting half 19 15 _).cutZ tri_0_649 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_650 <|
  ColdY.none
theorem tri_0_at_207_dead : TriangleDead 79 15 [207] 0 :=
  (fitL setting half 19 79).cut tri_0_642 <|
  (fitL setting half 19 79).cut tri_0_643 <|
  (fitL setting half 19 79).cut tri_0_644 <|
  (fitL setting half 19 79).cut tri_0_645 <|
  (fitL setting half 19 79).cut tri_0_646 <|
  (fitL setting half 19 79).cut tri_0_647 <|
  openL setting tri_0_at_207_second
theorem tri_0_at_209_second : SecondDead (triangleB 79 15 [209]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_662 <|
  (goodL setting half 19 15 _).cutZ tri_0_663 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_664 <|
  ColdY.none
theorem tri_0_at_209_dead : TriangleDead 79 15 [209] 0 :=
  (fitL setting half 19 79).cut tri_0_652 <|
  (fitL setting half 19 79).cut tri_0_653 <|
  (fitL setting half 19 79).cut tri_0_654 <|
  (fitL setting half 19 79).cut tri_0_655 <|
  (fitL setting half 19 79).cut tri_0_656 <|
  (fitL setting half 19 79).cut tri_0_657 <|
  (fitL setting half 19 79).cut tri_0_658 <|
  (fitL setting half 19 79).cut tri_0_659 <|
  (fitL setting half 19 79).cut tri_0_660 <|
  (fitL setting half 19 79).cut tri_0_661 <|
  openL setting tri_0_at_209_second
theorem tri_0_at_210_dead : TriangleDead 79 15 [210] 0 :=
  (fitL setting half 19 79).cut tri_0_665 <|
  (fitL setting half 19 79).cut tri_0_666 <|
  (fitL setting half 19 79).cut tri_0_667 <|
  (fitL setting half 19 79).cut tri_0_668 <|
  (fitL setting half 19 79).stop tri_0_669
theorem tri_0_at_211_second : SecondDead (triangleB 79 15 [211]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_678 <|
  (goodL setting half 19 15 _).cutZ tri_0_679 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_680 <|
  ColdY.none
theorem tri_0_at_211_dead : TriangleDead 79 15 [211] 0 :=
  (fitL setting half 19 79).cut tri_0_670 <|
  (fitL setting half 19 79).cut tri_0_671 <|
  (fitL setting half 19 79).cut tri_0_672 <|
  (fitL setting half 19 79).cut tri_0_673 <|
  (fitL setting half 19 79).cut tri_0_674 <|
  (fitL setting half 19 79).cut tri_0_675 <|
  (fitL setting half 19 79).cut tri_0_676 <|
  (fitL setting half 19 79).cut tri_0_677 <|
  openL setting tri_0_at_211_second
theorem tri_0_at_214_second : SecondDead (triangleB 79 15 [214]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_693 <|
  (goodL setting half 19 15 _).cutZ tri_0_694 <|
  (goodL setting half 19 15 _).cutZ tri_0_695 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_696 <|
  ColdY.none
theorem tri_0_at_214_dead : TriangleDead 79 15 [214] 0 :=
  (fitL setting half 19 79).cut tri_0_682 <|
  (fitL setting half 19 79).cut tri_0_683 <|
  (fitL setting half 19 79).cut tri_0_684 <|
  (fitL setting half 19 79).cut tri_0_685 <|
  (fitL setting half 19 79).cut tri_0_686 <|
  (fitL setting half 19 79).cut tri_0_687 <|
  (fitL setting half 19 79).cut tri_0_688 <|
  (fitL setting half 19 79).cut tri_0_689 <|
  (fitL setting half 19 79).cut tri_0_690 <|
  (fitL setting half 19 79).cut tri_0_691 <|
  (fitL setting half 19 79).cut tri_0_692 <|
  openL setting tri_0_at_214_second
theorem tri_0_at_217_dead : TriangleDead 79 15 [217] 0 :=
  (fitL setting half 19 79).cut tri_0_698 <|
  (fitL setting half 19 79).cut tri_0_699 <|
  (fitL setting half 19 79).cut tri_0_700 <|
  (fitL setting half 19 79).cut tri_0_701 <|
  (fitL setting half 19 79).stop tri_0_702
theorem tri_0_at_220_dead : TriangleDead 79 15 [220] 0 :=
  (fitL setting half 19 79).cut tri_0_704 <|
  (fitL setting half 19 79).cut tri_0_705 <|
  (fitL setting half 19 79).cut tri_0_706 <|
  (fitL setting half 19 79).cut tri_0_707 <|
  (fitL setting half 19 79).stop tri_0_708
theorem tri_0_at_221_dead : TriangleDead 79 15 [221] 0 :=
  (fitL setting half 19 79).cut tri_0_709 <|
  (fitL setting half 19 79).cut tri_0_710 <|
  (fitL setting half 19 79).cut tri_0_711 <|
  (fitL setting half 19 79).stop tri_0_712
theorem tri_0_at_226_second : SecondDead (triangleB 79 15 [226]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_718 <|
  (goodL setting half 19 15 _).cutZ tri_0_719 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_720 <|
  ColdY.none
theorem tri_0_at_226_dead : TriangleDead 79 15 [226] 0 :=
  (fitL setting half 19 79).cut tri_0_714 <|
  (fitL setting half 19 79).cut tri_0_715 <|
  (fitL setting half 19 79).cut tri_0_716 <|
  (fitL setting half 19 79).cut tri_0_717 <|
  openL setting tri_0_at_226_second
theorem tri_0_at_229_dead : TriangleDead 79 15 [229] 0 :=
  (fitL setting half 19 79).cut tri_0_722 <|
  (fitL setting half 19 79).cut tri_0_723 <|
  (fitL setting half 19 79).cut tri_0_724 <|
  (fitL setting half 19 79).cut tri_0_725 <|
  (fitL setting half 19 79).stop tri_0_726
theorem tri_0_at_245_second : SecondDead (triangleB 79 15 [245]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_734 <|
  (goodL setting half 19 15 _).cutZ tri_0_735 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_736 <|
  ColdY.none
theorem tri_0_at_245_dead : TriangleDead 79 15 [245] 0 :=
  (fitL setting half 19 79).cut tri_0_728 <|
  (fitL setting half 19 79).cut tri_0_729 <|
  (fitL setting half 19 79).cut tri_0_730 <|
  (fitL setting half 19 79).cut tri_0_731 <|
  (fitL setting half 19 79).cut tri_0_732 <|
  (fitL setting half 19 79).cut tri_0_733 <|
  openL setting tri_0_at_245_second
theorem tri_0_at_246_dead : TriangleDead 79 15 [246] 0 :=
  (fitL setting half 19 79).cut tri_0_737 <|
  (fitL setting half 19 79).cut tri_0_738 <|
  (fitL setting half 19 79).cut tri_0_739 <|
  (fitL setting half 19 79).cut tri_0_740 <|
  (fitL setting half 19 79).cut tri_0_741 <|
  (fitL setting half 19 79).stop tri_0_742
theorem tri_0_at_252_second : SecondDead (triangleB 79 15 [252]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_748 <|
  (goodL setting half 19 15 _).cutZ tri_0_749 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_750 <|
  ColdY.none
theorem tri_0_at_252_dead : TriangleDead 79 15 [252] 0 :=
  (fitL setting half 19 79).cut tri_0_744 <|
  (fitL setting half 19 79).cut tri_0_745 <|
  (fitL setting half 19 79).cut tri_0_746 <|
  (fitL setting half 19 79).cut tri_0_747 <|
  openL setting tri_0_at_252_second
theorem tri_0_at_256_second : SecondDead (triangleB 79 15 [256]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_759 <|
  (goodL setting half 19 15 _).cutZ tri_0_760 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_761 <|
  ColdY.none
theorem tri_0_at_256_dead : TriangleDead 79 15 [256] 0 :=
  (fitL setting half 19 79).cut tri_0_752 <|
  (fitL setting half 19 79).cut tri_0_753 <|
  (fitL setting half 19 79).cut tri_0_754 <|
  (fitL setting half 19 79).cut tri_0_755 <|
  (fitL setting half 19 79).cut tri_0_756 <|
  (fitL setting half 19 79).cut tri_0_757 <|
  (fitL setting half 19 79).cut tri_0_758 <|
  openL setting tri_0_at_256_second
theorem tri_0_at_259_dead : TriangleDead 79 15 [259] 0 :=
  (fitL setting half 19 79).cut tri_0_763 <|
  (fitL setting half 19 79).cut tri_0_764 <|
  (fitL setting half 19 79).cut tri_0_765 <|
  (fitL setting half 19 79).cut tri_0_766 <|
  (fitL setting half 19 79).stop tri_0_767
theorem tri_0_at_265_second : SecondDead (triangleB 79 15 [265]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_775 <|
  (goodL setting half 19 15 _).cutZ tri_0_776 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_777 <|
  ColdY.none
theorem tri_0_at_265_dead : TriangleDead 79 15 [265] 0 :=
  (fitL setting half 19 79).cut tri_0_769 <|
  (fitL setting half 19 79).cut tri_0_770 <|
  (fitL setting half 19 79).cut tri_0_771 <|
  (fitL setting half 19 79).cut tri_0_772 <|
  (fitL setting half 19 79).cut tri_0_773 <|
  (fitL setting half 19 79).cut tri_0_774 <|
  openL setting tri_0_at_265_second
theorem tri_0_at_277_dead : TriangleDead 79 15 [277] 0 :=
  (fitL setting half 19 79).cut tri_0_779 <|
  (fitL setting half 19 79).cut tri_0_780 <|
  (fitL setting half 19 79).cut tri_0_781 <|
  (fitL setting half 19 79).cut tri_0_782 <|
  (fitL setting half 19 79).stop tri_0_783
theorem tri_0_at_280_dead : TriangleDead 79 15 [280] 0 :=
  (fitL setting half 19 79).cut tri_0_785 <|
  (fitL setting half 19 79).cut tri_0_786 <|
  (fitL setting half 19 79).cut tri_0_787 <|
  (fitL setting half 19 79).cut tri_0_788 <|
  (fitL setting half 19 79).stop tri_0_789
theorem tri_0_at_288_second : SecondDead (triangleB 79 15 [288]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_798 <|
  (goodL setting half 19 15 _).cutZ tri_0_799 <|
  (goodL setting half 19 15 _).cutZ tri_0_800 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_801 <|
  ColdY.none
theorem tri_0_at_288_dead : TriangleDead 79 15 [288] 0 :=
  (fitL setting half 19 79).cut tri_0_791 <|
  (fitL setting half 19 79).cut tri_0_792 <|
  (fitL setting half 19 79).cut tri_0_793 <|
  (fitL setting half 19 79).cut tri_0_794 <|
  (fitL setting half 19 79).cut tri_0_795 <|
  (fitL setting half 19 79).cut tri_0_796 <|
  (fitL setting half 19 79).cut tri_0_797 <|
  openL setting tri_0_at_288_second
theorem tri_0_at_289_dead : TriangleDead 79 15 [289] 0 :=
  (fitL setting half 19 79).cut tri_0_802 <|
  (fitL setting half 19 79).cut tri_0_803 <|
  (fitL setting half 19 79).cut tri_0_804 <|
  (fitL setting half 19 79).stop tri_0_805
theorem tri_0_at_290_second : SecondDead (triangleB 79 15 [290]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_812 <|
  (goodL setting half 19 15 _).cutZ tri_0_813 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_814 <|
  ColdY.none
theorem tri_0_at_290_dead : TriangleDead 79 15 [290] 0 :=
  (fitL setting half 19 79).cut tri_0_806 <|
  (fitL setting half 19 79).cut tri_0_807 <|
  (fitL setting half 19 79).cut tri_0_808 <|
  (fitL setting half 19 79).cut tri_0_809 <|
  (fitL setting half 19 79).cut tri_0_810 <|
  (fitL setting half 19 79).cut tri_0_811 <|
  openL setting tri_0_at_290_second
theorem tri_0_at_293_dead : TriangleDead 79 15 [293] 0 :=
  (fitL setting half 19 79).cut tri_0_816 <|
  (fitL setting half 19 79).cut tri_0_817 <|
  (fitL setting half 19 79).cut tri_0_818 <|
  (fitL setting half 19 79).cut tri_0_819 <|
  (fitL setting half 19 79).stop tri_0_820
theorem tri_0_at_295_dead : TriangleDead 79 15 [295] 0 :=
  (fitL setting half 19 79).cut tri_0_822 <|
  (fitL setting half 19 79).cut tri_0_823 <|
  (fitL setting half 19 79).cut tri_0_824 <|
  (fitL setting half 19 79).stop tri_0_825
theorem tri_0_at_300_second : SecondDead (triangleB 79 15 [300]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_833 <|
  (goodL setting half 19 15 _).cutZ tri_0_834 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_835 <|
  ColdY.none
theorem tri_0_at_300_dead : TriangleDead 79 15 [300] 0 :=
  (fitL setting half 19 79).cut tri_0_827 <|
  (fitL setting half 19 79).cut tri_0_828 <|
  (fitL setting half 19 79).cut tri_0_829 <|
  (fitL setting half 19 79).cut tri_0_830 <|
  (fitL setting half 19 79).cut tri_0_831 <|
  (fitL setting half 19 79).cut tri_0_832 <|
  openL setting tri_0_at_300_second
theorem tri_0_at_305_dead : TriangleDead 79 15 [305] 0 :=
  (fitL setting half 19 79).cut tri_0_837 <|
  (fitL setting half 19 79).cut tri_0_838 <|
  (fitL setting half 19 79).cut tri_0_839 <|
  (fitL setting half 19 79).cut tri_0_840 <|
  (fitL setting half 19 79).stop tri_0_841
theorem tri_0_at_308_second : SecondDead (triangleB 79 15 [308]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_849 <|
  (goodL setting half 19 15 _).cutZ tri_0_850 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_851 <|
  ColdY.none
theorem tri_0_at_308_dead : TriangleDead 79 15 [308] 0 :=
  (fitL setting half 19 79).cut tri_0_843 <|
  (fitL setting half 19 79).cut tri_0_844 <|
  (fitL setting half 19 79).cut tri_0_845 <|
  (fitL setting half 19 79).cut tri_0_846 <|
  (fitL setting half 19 79).cut tri_0_847 <|
  (fitL setting half 19 79).cut tri_0_848 <|
  openL setting tri_0_at_308_second
theorem tri_0_at_309_dead : TriangleDead 79 15 [309] 0 :=
  (fitL setting half 19 79).cut tri_0_852 <|
  (fitL setting half 19 79).cut tri_0_853 <|
  (fitL setting half 19 79).cut tri_0_854 <|
  (fitL setting half 19 79).stop tri_0_855
theorem tri_0_at_317_second : SecondDead (triangleB 79 15 [317]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_860 <|
  (goodL setting half 19 15 _).cutZ tri_0_861 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_862 <|
  ColdY.none
theorem tri_0_at_317_dead : TriangleDead 79 15 [317] 0 :=
  (fitL setting half 19 79).cut tri_0_857 <|
  (fitL setting half 19 79).cut tri_0_858 <|
  (fitL setting half 19 79).cut tri_0_859 <|
  openL setting tri_0_at_317_second
theorem tri_0_at_325_second : SecondDead (triangleB 79 15 [325]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_867 <|
  (goodL setting half 19 15 _).cutZ tri_0_868 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_869 <|
  ColdY.none
theorem tri_0_at_325_dead : TriangleDead 79 15 [325] 0 :=
  (fitL setting half 19 79).cut tri_0_864 <|
  (fitL setting half 19 79).cut tri_0_865 <|
  (fitL setting half 19 79).cut tri_0_866 <|
  openL setting tri_0_at_325_second
theorem tri_0_at_326_dead : TriangleDead 79 15 [326] 0 :=
  (fitL setting half 19 79).cut tri_0_870 <|
  (fitL setting half 19 79).cut tri_0_871 <|
  (fitL setting half 19 79).stop tri_0_872
theorem tri_0_at_331_dead : TriangleDead 79 15 [331] 0 :=
  (fitL setting half 19 79).cut tri_0_874 <|
  (fitL setting half 19 79).cut tri_0_875 <|
  (fitL setting half 19 79).cut tri_0_876 <|
  (fitL setting half 19 79).stop tri_0_877
theorem tri_0_at_336_dead : TriangleDead 79 15 [336] 0 :=
  (fitL setting half 19 79).cut tri_0_879 <|
  (fitL setting half 19 79).cut tri_0_880 <|
  (fitL setting half 19 79).cut tri_0_881 <|
  (fitL setting half 19 79).stop tri_0_882
theorem tri_0_at_338_dead : TriangleDead 79 15 [338] 0 :=
  (fitL setting half 19 79).cut tri_0_884 <|
  (fitL setting half 19 79).cut tri_0_885 <|
  (fitL setting half 19 79).cut tri_0_886 <|
  (fitL setting half 19 79).cut tri_0_887 <|
  (fitL setting half 19 79).stop tri_0_888
theorem tri_0_at_345_dead : TriangleDead 79 15 [345] 0 :=
  (fitL setting half 19 79).cut tri_0_890 <|
  (fitL setting half 19 79).cut tri_0_891 <|
  (fitL setting half 19 79).cut tri_0_892 <|
  (fitL setting half 19 79).stop tri_0_893
theorem tri_0_at_346_second : SecondDead (triangleB 79 15 [346]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_898 <|
  (goodL setting half 19 15 _).cutZ tri_0_899 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_900 <|
  ColdY.none
theorem tri_0_at_346_dead : TriangleDead 79 15 [346] 0 :=
  (fitL setting half 19 79).cut tri_0_894 <|
  (fitL setting half 19 79).cut tri_0_895 <|
  (fitL setting half 19 79).cut tri_0_896 <|
  (fitL setting half 19 79).cut tri_0_897 <|
  openL setting tri_0_at_346_second
theorem tri_0_at_347_second : SecondDead (triangleB 79 15 [347]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_905 <|
  (goodL setting half 19 15 _).cutZ tri_0_906 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_907 <|
  ColdY.none
theorem tri_0_at_347_dead : TriangleDead 79 15 [347] 0 :=
  (fitL setting half 19 79).cut tri_0_901 <|
  (fitL setting half 19 79).cut tri_0_902 <|
  (fitL setting half 19 79).cut tri_0_903 <|
  (fitL setting half 19 79).cut tri_0_904 <|
  openL setting tri_0_at_347_second
theorem tri_0_at_350_second : SecondDead (triangleB 79 15 [350]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_915 <|
  (goodL setting half 19 15 _).cutZ tri_0_916 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_917 <|
  ColdY.none
theorem tri_0_at_350_dead : TriangleDead 79 15 [350] 0 :=
  (fitL setting half 19 79).cut tri_0_909 <|
  (fitL setting half 19 79).cut tri_0_910 <|
  (fitL setting half 19 79).cut tri_0_911 <|
  (fitL setting half 19 79).cut tri_0_912 <|
  (fitL setting half 19 79).cut tri_0_913 <|
  (fitL setting half 19 79).cut tri_0_914 <|
  openL setting tri_0_at_350_second
theorem tri_0_at_354_second : SecondDead (triangleB 79 15 [354]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_922 <|
  (goodL setting half 19 15 _).cutZ tri_0_923 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_924 <|
  ColdY.none
theorem tri_0_at_354_dead : TriangleDead 79 15 [354] 0 :=
  (fitL setting half 19 79).cut tri_0_919 <|
  (fitL setting half 19 79).cut tri_0_920 <|
  (fitL setting half 19 79).cut tri_0_921 <|
  openL setting tri_0_at_354_second
theorem tri_0_at_363_second : SecondDead (triangleB 79 15 [363]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_928 <|
  (goodL setting half 19 15 _).cutZ tri_0_929 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_930 <|
  ColdY.none
theorem tri_0_at_363_dead : TriangleDead 79 15 [363] 0 :=
  (fitL setting half 19 79).cut tri_0_926 <|
  (fitL setting half 19 79).cut tri_0_927 <|
  openL setting tri_0_at_363_second
theorem tri_0_at_367_dead : TriangleDead 79 15 [367] 0 :=
  (fitL setting half 19 79).cut tri_0_932 <|
  (fitL setting half 19 79).cut tri_0_933 <|
  (fitL setting half 19 79).stop tri_0_934
theorem tri_0_at_370_dead : TriangleDead 79 15 [370] 0 :=
  (fitL setting half 19 79).cut tri_0_936 <|
  (fitL setting half 19 79).cut tri_0_937 <|
  (fitL setting half 19 79).cut tri_0_938 <|
  (fitL setting half 19 79).stop tri_0_939
theorem tri_0_at_371_dead : TriangleDead 79 15 [371] 0 :=
  (fitL setting half 19 79).cut tri_0_940 <|
  (fitL setting half 19 79).cut tri_0_941 <|
  (fitL setting half 19 79).stop tri_0_942
theorem tri_0_at_372_second : SecondDead (triangleB 79 15 [372]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_946 <|
  (goodL setting half 19 15 _).cutZ tri_0_947 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_948 <|
  ColdY.none
theorem tri_0_at_372_dead : TriangleDead 79 15 [372] 0 :=
  (fitL setting half 19 79).cut tri_0_943 <|
  (fitL setting half 19 79).cut tri_0_944 <|
  (fitL setting half 19 79).cut tri_0_945 <|
  openL setting tri_0_at_372_second
theorem tri_0_at_379_dead : TriangleDead 79 15 [379] 0 :=
  (fitL setting half 19 79).cut tri_0_950 <|
  (fitL setting half 19 79).cut tri_0_951 <|
  (fitL setting half 19 79).stop tri_0_952
theorem tri_0_at_381_second : SecondDead (triangleB 79 15 [381]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_957 <|
  (goodL setting half 19 15 _).cutZ tri_0_958 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_959 <|
  ColdY.none
theorem tri_0_at_381_dead : TriangleDead 79 15 [381] 0 :=
  (fitL setting half 19 79).cut tri_0_954 <|
  (fitL setting half 19 79).cut tri_0_955 <|
  (fitL setting half 19 79).cut tri_0_956 <|
  openL setting tri_0_at_381_second
theorem tri_0_at_386_dead : TriangleDead 79 15 [386] 0 :=
  (fitL setting half 19 79).cut tri_0_961 <|
  (fitL setting half 19 79).cut tri_0_962 <|
  (fitL setting half 19 79).cut tri_0_963 <|
  (fitL setting half 19 79).stop tri_0_964
theorem tri_0_at_391_second : SecondDead (triangleB 79 15 [391]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_970 <|
  (goodL setting half 19 15 _).cutZ tri_0_971 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_972 <|
  ColdY.none
theorem tri_0_at_391_dead : TriangleDead 79 15 [391] 0 :=
  (fitL setting half 19 79).cut tri_0_966 <|
  (fitL setting half 19 79).cut tri_0_967 <|
  (fitL setting half 19 79).cut tri_0_968 <|
  (fitL setting half 19 79).cut tri_0_969 <|
  openL setting tri_0_at_391_second
theorem tri_0_at_392_second : SecondDead (triangleB 79 15 [392]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_977 <|
  (goodL setting half 19 15 _).cutZ tri_0_978 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_979 <|
  ColdY.none
theorem tri_0_at_392_dead : TriangleDead 79 15 [392] 0 :=
  (fitL setting half 19 79).cut tri_0_973 <|
  (fitL setting half 19 79).cut tri_0_974 <|
  (fitL setting half 19 79).cut tri_0_975 <|
  (fitL setting half 19 79).cut tri_0_976 <|
  openL setting tri_0_at_392_second
theorem tri_0_at_400_second : SecondDead (triangleB 79 15 [400]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_985 <|
  (goodL setting half 19 15 _).cutZ tri_0_986 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_987 <|
  ColdY.none
theorem tri_0_at_400_dead : TriangleDead 79 15 [400] 0 :=
  (fitL setting half 19 79).cut tri_0_981 <|
  (fitL setting half 19 79).cut tri_0_982 <|
  (fitL setting half 19 79).cut tri_0_983 <|
  (fitL setting half 19 79).cut tri_0_984 <|
  openL setting tri_0_at_400_second
theorem tri_0_at_408_second : SecondDead (triangleB 79 15 [408]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_992 <|
  (goodL setting half 19 15 _).cutZ tri_0_993 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_994 <|
  ColdY.none
theorem tri_0_at_408_dead : TriangleDead 79 15 [408] 0 :=
  (fitL setting half 19 79).cut tri_0_989 <|
  (fitL setting half 19 79).cut tri_0_990 <|
  (fitL setting half 19 79).cut tri_0_991 <|
  openL setting tri_0_at_408_second
theorem tri_0_at_409_second : SecondDead (triangleB 79 15 [409]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1000 <|
  (goodL setting half 19 15 _).cutZ tri_0_1001 <|
  (goodL setting half 19 15 _).cutZ tri_0_1002 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1003 <|
  ColdY.none
theorem tri_0_at_409_dead : TriangleDead 79 15 [409] 0 :=
  (fitL setting half 19 79).cut tri_0_995 <|
  (fitL setting half 19 79).cut tri_0_996 <|
  (fitL setting half 19 79).cut tri_0_997 <|
  (fitL setting half 19 79).cut tri_0_998 <|
  (fitL setting half 19 79).cut tri_0_999 <|
  openL setting tri_0_at_409_second
theorem tri_0_at_412_second : SecondDead (triangleB 79 15 [412]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1008 <|
  (goodL setting half 19 15 _).cutZ tri_0_1009 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1010 <|
  ColdY.none
theorem tri_0_at_412_dead : TriangleDead 79 15 [412] 0 :=
  (fitL setting half 19 79).cut tri_0_1005 <|
  (fitL setting half 19 79).cut tri_0_1006 <|
  (fitL setting half 19 79).cut tri_0_1007 <|
  openL setting tri_0_at_412_second
theorem tri_0_at_417_dead : TriangleDead 79 15 [417] 0 :=
  (fitL setting half 19 79).cut tri_0_1012 <|
  (fitL setting half 19 79).cut tri_0_1013 <|
  (fitL setting half 19 79).stop tri_0_1014
theorem tri_0_at_422_dead : TriangleDead 79 15 [422] 0 :=
  (fitL setting half 19 79).cut tri_0_1016 <|
  (fitL setting half 19 79).cut tri_0_1017 <|
  (fitL setting half 19 79).stop tri_0_1018
theorem tri_0_at_424_dead : TriangleDead 79 15 [424] 0 :=
  (fitL setting half 19 79).cut tri_0_1020 <|
  (fitL setting half 19 79).cut tri_0_1021 <|
  (fitL setting half 19 79).cut tri_0_1022 <|
  (fitL setting half 19 79).stop tri_0_1023
theorem tri_0_at_427_dead : TriangleDead 79 15 [427] 0 :=
  (fitL setting half 19 79).cut tri_0_1025 <|
  (fitL setting half 19 79).cut tri_0_1026 <|
  (fitL setting half 19 79).stop tri_0_1027
theorem tri_0_at_428_second : SecondDead (triangleB 79 15 [428]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1031 <|
  (goodL setting half 19 15 _).cutZ tri_0_1032 <|
  (goodL setting half 19 15 _).cutZ tri_0_1033 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1034 <|
  ColdY.none
theorem tri_0_at_428_dead : TriangleDead 79 15 [428] 0 :=
  (fitL setting half 19 79).cut tri_0_1028 <|
  (fitL setting half 19 79).cut tri_0_1029 <|
  (fitL setting half 19 79).cut tri_0_1030 <|
  openL setting tri_0_at_428_second
theorem tri_0_at_429_second : SecondDead (triangleB 79 15 [429]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1038 <|
  (goodL setting half 19 15 _).cutZ tri_0_1039 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1040 <|
  ColdY.none
theorem tri_0_at_429_dead : TriangleDead 79 15 [429] 0 :=
  (fitL setting half 19 79).cut tri_0_1035 <|
  (fitL setting half 19 79).cut tri_0_1036 <|
  (fitL setting half 19 79).cut tri_0_1037 <|
  openL setting tri_0_at_429_second
theorem tri_0_at_437_dead : TriangleDead 79 15 [437] 0 :=
  (fitL setting half 19 79).cut tri_0_1042 <|
  (fitL setting half 19 79).cut tri_0_1043 <|
  (fitL setting half 19 79).stop tri_0_1044
theorem tri_0_at_440_dead : TriangleDead 79 15 [440] 0 :=
  (fitL setting half 19 79).cut tri_0_1046 <|
  (fitL setting half 19 79).cut tri_0_1047 <|
  (fitL setting half 19 79).stop tri_0_1048
theorem tri_0_at_452_second : SecondDead (triangleB 79 15 [452]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1052 <|
  (goodL setting half 19 15 _).cutZ tri_0_1053 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1054 <|
  ColdY.none
theorem tri_0_at_452_dead : TriangleDead 79 15 [452] 0 :=
  (fitL setting half 19 79).cut tri_0_1050 <|
  (fitL setting half 19 79).cut tri_0_1051 <|
  openL setting tri_0_at_452_second
theorem tri_0_at_458_second : SecondDead (triangleB 79 15 [458]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1059 <|
  (goodL setting half 19 15 _).cutZ tri_0_1060 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1061 <|
  ColdY.none
theorem tri_0_at_458_dead : TriangleDead 79 15 [458] 0 :=
  (fitL setting half 19 79).cut tri_0_1056 <|
  (fitL setting half 19 79).cut tri_0_1057 <|
  (fitL setting half 19 79).cut tri_0_1058 <|
  openL setting tri_0_at_458_second
theorem tri_0_at_461_dead : TriangleDead 79 15 [461] 0 :=
  (fitL setting half 19 79).cut tri_0_1063 <|
  (fitL setting half 19 79).stop tri_0_1064
theorem tri_0_at_465_second : SecondDead (triangleB 79 15 [465]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1068 <|
  (goodL setting half 19 15 _).cutZ tri_0_1069 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1070 <|
  ColdY.none
theorem tri_0_at_465_dead : TriangleDead 79 15 [465] 0 :=
  (fitL setting half 19 79).cut tri_0_1066 <|
  (fitL setting half 19 79).cut tri_0_1067 <|
  openL setting tri_0_at_465_second
theorem tri_0_at_471_dead : TriangleDead 79 15 [471] 0 :=
  (fitL setting half 19 79).cut tri_0_1072 <|
  (fitL setting half 19 79).stop tri_0_1073
theorem tri_0_at_472_dead : TriangleDead 79 15 [472] 0 :=
  (fitL setting half 19 79).cut tri_0_1074 <|
  (fitL setting half 19 79).stop tri_0_1075
theorem tri_0_at_488_second : SecondDead (triangleB 79 15 [488]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1079 <|
  (goodL setting half 19 15 _).cutZ tri_0_1080 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1081 <|
  ColdY.none
theorem tri_0_at_488_dead : TriangleDead 79 15 [488] 0 :=
  (fitL setting half 19 79).cut tri_0_1077 <|
  (fitL setting half 19 79).cut tri_0_1078 <|
  openL setting tri_0_at_488_second
theorem tri_0_at_491_dead : TriangleDead 79 15 [491] 0 :=
  (fitL setting half 19 79).cut tri_0_1083 <|
  (fitL setting half 19 79).cut tri_0_1084 <|
  (fitL setting half 19 79).stop tri_0_1085
theorem tri_0_at_496_second : SecondDead (triangleB 79 15 [496]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1090 <|
  (goodL setting half 19 15 _).cutZ tri_0_1091 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1092 <|
  ColdY.none
theorem tri_0_at_496_dead : TriangleDead 79 15 [496] 0 :=
  (fitL setting half 19 79).cut tri_0_1087 <|
  (fitL setting half 19 79).cut tri_0_1088 <|
  (fitL setting half 19 79).cut tri_0_1089 <|
  openL setting tri_0_at_496_second
theorem tri_0_at_497_dead : TriangleDead 79 15 [497] 0 :=
  (fitL setting half 19 79).cut tri_0_1093 <|
  (fitL setting half 19 79).cut tri_0_1094 <|
  (fitL setting half 19 79).cut tri_0_1095 <|
  (fitL setting half 19 79).stop tri_0_1096
theorem tri_0_at_500_second : SecondDead (triangleB 79 15 [500]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1100 <|
  (goodL setting half 19 15 _).cutZ tri_0_1101 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1102 <|
  ColdY.none
theorem tri_0_at_500_dead : TriangleDead 79 15 [500] 0 :=
  (fitL setting half 19 79).cut tri_0_1098 <|
  (fitL setting half 19 79).cut tri_0_1099 <|
  openL setting tri_0_at_500_second
theorem tri_0_at_503_second : SecondDead (triangleB 79 15 [503]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1106 <|
  (goodL setting half 19 15 _).cutZ tri_0_1107 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1108 <|
  ColdY.none
theorem tri_0_at_503_dead : TriangleDead 79 15 [503] 0 :=
  (fitL setting half 19 79).cut tri_0_1104 <|
  (fitL setting half 19 79).cut tri_0_1105 <|
  openL setting tri_0_at_503_second
theorem tri_0_at_506_dead : TriangleDead 79 15 [506] 0 :=
  (fitL setting half 19 79).cut tri_0_1110 <|
  (fitL setting half 19 79).cut tri_0_1111 <|
  (fitL setting half 19 79).stop tri_0_1112
theorem tri_0_at_507_dead : TriangleDead 79 15 [507] 0 :=
  (fitL setting half 19 79).cut tri_0_1113 <|
  (fitL setting half 19 79).cut tri_0_1114 <|
  (fitL setting half 19 79).stop tri_0_1115
theorem tri_0_at_508_second : SecondDead (triangleB 79 15 [508]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1118 <|
  (goodL setting half 19 15 _).cutZ tri_0_1119 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1120 <|
  ColdY.none
theorem tri_0_at_508_dead : TriangleDead 79 15 [508] 0 :=
  (fitL setting half 19 79).cut tri_0_1116 <|
  (fitL setting half 19 79).cut tri_0_1117 <|
  openL setting tri_0_at_508_second
theorem tri_0_at_510_dead : TriangleDead 79 15 [510] 0 :=
  (fitL setting half 19 79).cut tri_0_1122 <|
  (fitL setting half 19 79).stop tri_0_1123
theorem tri_0_at_516_dead : TriangleDead 79 15 [516] 0 :=
  (fitL setting half 19 79).cut tri_0_1125 <|
  (fitL setting half 19 79).stop tri_0_1126
theorem tri_0_at_522_dead : TriangleDead 79 15 [522] 0 :=
  (fitL setting half 19 79).cut tri_0_1128 <|
  (fitL setting half 19 79).stop tri_0_1129
theorem tri_0_at_532_dead : TriangleDead 79 15 [532] 0 :=
  (fitL setting half 19 79).cut tri_0_1131 <|
  (fitL setting half 19 79).stop tri_0_1132
theorem tri_0_at_537_second : SecondDead (triangleB 79 15 [537]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1136 <|
  (goodL setting half 19 15 _).cutZ tri_0_1137 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1138 <|
  ColdY.none
theorem tri_0_at_537_dead : TriangleDead 79 15 [537] 0 :=
  (fitL setting half 19 79).cut tri_0_1134 <|
  (fitL setting half 19 79).cut tri_0_1135 <|
  openL setting tri_0_at_537_second
theorem tri_0_at_544_second : SecondDead (triangleB 79 15 [544]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1141 <|
  (goodL setting half 19 15 _).cutZ tri_0_1142 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1143 <|
  ColdY.none
theorem tri_0_at_544_dead : TriangleDead 79 15 [544] 0 :=
  (fitL setting half 19 79).cut tri_0_1140 <|
  openL setting tri_0_at_544_second
theorem tri_0_at_546_dead : TriangleDead 79 15 [546] 0 :=
  (fitL setting half 19 79).cut tri_0_1145 <|
  (fitL setting half 19 79).stop tri_0_1146
theorem tri_0_at_548_dead : TriangleDead 79 15 [548] 0 :=
  (fitL setting half 19 79).cut tri_0_1148 <|
  (fitL setting half 19 79).cut tri_0_1149 <|
  (fitL setting half 19 79).stop tri_0_1150
theorem tri_0_at_550_second : SecondDead (triangleB 79 15 [550]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1154 <|
  (goodL setting half 19 15 _).cutZ tri_0_1155 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1156 <|
  ColdY.none
theorem tri_0_at_550_dead : TriangleDead 79 15 [550] 0 :=
  (fitL setting half 19 79).cut tri_0_1152 <|
  (fitL setting half 19 79).cut tri_0_1153 <|
  openL setting tri_0_at_550_second
theorem tri_0_at_551_second : SecondDead (triangleB 79 15 [551]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1158 <|
  (goodL setting half 19 15 _).cutZ tri_0_1159 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1160 <|
  ColdY.none
theorem tri_0_at_551_dead : TriangleDead 79 15 [551] 0 :=
  (fitL setting half 19 79).cut tri_0_1157 <|
  openL setting tri_0_at_551_second
theorem tri_0_at_557_dead : TriangleDead 79 15 [557] 0 :=
  (fitL setting half 19 79).cut tri_0_1162 <|
  (fitL setting half 19 79).stop tri_0_1163
theorem tri_0_at_559_dead : TriangleDead 79 15 [559] 0 :=
  (fitL setting half 19 79).cut tri_0_1165 <|
  (fitL setting half 19 79).stop tri_0_1166
theorem tri_0_at_571_dead : TriangleDead 79 15 [571] 0 :=
  (fitL setting half 19 79).cut tri_0_1168 <|
  (fitL setting half 19 79).stop tri_0_1169
theorem tri_0_at_575_dead : TriangleDead 79 15 [575] 0 :=
  (fitL setting half 19 79).cut tri_0_1171 <|
  (fitL setting half 19 79).stop tri_0_1172
theorem tri_0_at_579_second : SecondDead (triangleB 79 15 [579]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1175 <|
  (goodL setting half 19 15 _).cutZ tri_0_1176 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1177 <|
  ColdY.none
theorem tri_0_at_579_dead : TriangleDead 79 15 [579] 0 :=
  (fitL setting half 19 79).cut tri_0_1174 <|
  openL setting tri_0_at_579_second
theorem tri_0_at_584_dead : TriangleDead 79 15 [584] 0 :=
  (fitL setting half 19 79).cut tri_0_1179 <|
  (fitL setting half 19 79).stop tri_0_1180
theorem tri_0_at_585_second : SecondDead (triangleB 79 15 [585]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1182 <|
  (goodL setting half 19 15 _).cutZ tri_0_1183 <|
  (goodL setting half 19 15 _).cutZ tri_0_1184 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1185 <|
  ColdY.none
theorem tri_0_at_585_dead : TriangleDead 79 15 [585] 0 :=
  (fitL setting half 19 79).cut tri_0_1181 <|
  openL setting tri_0_at_585_second
theorem tri_0_at_586_dead : TriangleDead 79 15 [586] 0 :=
  (fitL setting half 19 79).cut tri_0_1186 <|
  (fitL setting half 19 79).stop tri_0_1187
theorem tri_0_at_589_second : SecondDead (triangleB 79 15 [589]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1190 <|
  (goodL setting half 19 15 _).cutZ tri_0_1191 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1192 <|
  ColdY.none
theorem tri_0_at_589_dead : TriangleDead 79 15 [589] 0 :=
  (fitL setting half 19 79).cut tri_0_1189 <|
  openL setting tri_0_at_589_second
theorem tri_0_at_600_dead : TriangleDead 79 15 [600] 0 :=
  (fitL setting half 19 79).cut tri_0_1194 <|
  (fitL setting half 19 79).stop tri_0_1195
theorem tri_0_at_601_second : SecondDead (triangleB 79 15 [601]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1197 <|
  (goodL setting half 19 15 _).cutZ tri_0_1198 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1199 <|
  ColdY.none
theorem tri_0_at_601_dead : TriangleDead 79 15 [601] 0 :=
  (fitL setting half 19 79).cut tri_0_1196 <|
  openL setting tri_0_at_601_second
theorem tri_0_at_603_dead : TriangleDead 79 15 [603] 0 :=
  (fitL setting half 19 79).cut tri_0_1201 <|
  (fitL setting half 19 79).stop tri_0_1202
theorem tri_0_at_606_second : SecondDead (triangleB 79 15 [606]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1205 <|
  (goodL setting half 19 15 _).cutZ tri_0_1206 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1207 <|
  ColdY.none
theorem tri_0_at_606_dead : TriangleDead 79 15 [606] 0 :=
  (fitL setting half 19 79).cut tri_0_1204 <|
  openL setting tri_0_at_606_second
theorem tri_0_at_612_dead : TriangleDead 79 15 [612] 0 :=
  (fitL setting half 19 79).cut tri_0_1209 <|
  (fitL setting half 19 79).stop tri_0_1210
theorem tri_0_at_613_second : SecondDead (triangleB 79 15 [613]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1212 <|
  (goodL setting half 19 15 _).cutZ tri_0_1213 <|
  (goodL setting half 19 15 _).cutZ tri_0_1214 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1215 <|
  ColdY.none
theorem tri_0_at_613_dead : TriangleDead 79 15 [613] 0 :=
  (fitL setting half 19 79).cut tri_0_1211 <|
  openL setting tri_0_at_613_second
theorem tri_0_at_617_dead : TriangleDead 79 15 [617] 0 :=
  (fitL setting half 19 79).cut tri_0_1217 <|
  (fitL setting half 19 79).stop tri_0_1218
theorem tri_0_at_621_dead : TriangleDead 79 15 [621] 0 :=
  (fitL setting half 19 79).cut tri_0_1220 <|
  (fitL setting half 19 79).stop tri_0_1221
theorem tri_0_at_627_second : SecondDead (triangleB 79 15 [627]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1224 <|
  (goodL setting half 19 15 _).cutZ tri_0_1225 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1226 <|
  ColdY.none
theorem tri_0_at_627_dead : TriangleDead 79 15 [627] 0 :=
  (fitL setting half 19 79).cut tri_0_1223 <|
  openL setting tri_0_at_627_second
theorem tri_0_at_630_second : SecondDead (triangleB 79 15 [630]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1229 <|
  (goodL setting half 19 15 _).cutZ tri_0_1230 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1231 <|
  ColdY.none
theorem tri_0_at_630_dead : TriangleDead 79 15 [630] 0 :=
  (fitL setting half 19 79).cut tri_0_1228 <|
  openL setting tri_0_at_630_second
theorem tri_0_at_636_second : SecondDead (triangleB 79 15 [636]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_0_1234 <|
  (goodL setting half 19 15 _).cutZ tri_0_1235 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_0_1236 <|
  ColdY.none
theorem tri_0_at_636_dead : TriangleDead 79 15 [636] 0 :=
  (fitL setting half 19 79).cut tri_0_1233 <|
  openL setting tri_0_at_636_second
theorem tri_0_second : SecondDead (triangleB 79 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_0_1238 <|
  (goodL setting half 19 16 _).cutZ tri_0_1239 <|
  (goodL setting half 19 16 _).cutZ tri_0_1240 <|
  (goodL setting half 19 16 _).cutZ tri_0_1241 <|
  (goodL setting half 19 16 _).cutZ tri_0_1242 <|
  (goodL setting half 19 16 _).cutZ tri_0_1243 <|
  (goodL setting half 19 16 _).cutZ tri_0_1244 <|
  (goodL setting half 19 16 _).cutZ tri_0_1245 <|
  (goodL setting half 19 16 _).cutZ tri_0_1246 <|
  (goodL setting half 19 16 _).cutZ tri_0_1247 <|
  (goodL setting half 19 16 _).cutZ tri_0_1248 <|
  (goodL setting half 19 16 _).cutZ tri_0_1249 <|
  (goodL setting half 19 16 _).cutZ tri_0_1250 <|
  (goodL setting half 19 16 _).cutZ tri_0_1251 <|
  (goodL setting half 19 16 _).cutZ tri_0_1252 <|
  (goodL setting half 19 16 _).cutZ tri_0_1253 <|
  (goodL setting half 19 16 _).cutZ tri_0_1254 <|
  (goodL setting half 19 16 _).cutZ tri_0_1255 <|
  (goodL setting half 19 16 _).cutZ tri_0_1256 <|
  (goodL setting half 19 16 _).cutZ tri_0_1257 <|
  (goodL setting half 19 16 _).cutZ tri_0_1258 <|
  (goodL setting half 19 16 _).cutZ tri_0_1259 <|
  (goodL setting half 19 16 _).cutZ tri_0_1260 <|
  (goodL setting half 19 16 _).cutZ tri_0_1261 <|
  (goodL setting half 19 16 _).cutZ tri_0_1262 <|
  (goodL setting half 19 16 _).cutZ tri_0_1263 <|
  (goodL setting half 19 16 _).cutZ tri_0_1264 <|
  (goodL setting half 19 16 _).cutZ tri_0_1265 <|
  (goodL setting half 19 16 _).cutZ tri_0_1266 <|
  (goodL setting half 19 16 _).cutZ tri_0_1267 <|
  (goodL setting half 19 16 _).cutZ tri_0_1268 <|
  (goodL setting half 19 16 _).cutZ tri_0_1269 <|
  (goodL setting half 19 16 _).cutZ tri_0_1270 <|
  (goodL setting half 19 16 _).cutZ tri_0_1271 <|
  (goodL setting half 19 16 _).cutZ tri_0_1272 <|
  (goodL setting half 19 16 _).cutZ tri_0_1273 <|
  (goodL setting half 19 16 _).cutZ tri_0_1274 <|
  (goodL setting half 19 16 _).cutZ tri_0_1275 <|
  (goodL setting half 19 16 _).cutZ tri_0_1276 <|
  (goodL setting half 19 16 _).cutZ tri_0_1277 <|
  (goodL setting half 19 16 _).cutZ tri_0_1278 <|
  (goodL setting half 19 16 _).cutZ tri_0_1279 <|
  (goodL setting half 19 16 _).cutZ tri_0_1280 <|
  (goodL setting half 19 16 _).cutZ tri_0_1281 <|
  (goodL setting half 19 16 _).cutZ tri_0_1282 <|
  (goodL setting half 19 16 _).cutZ tri_0_1283 <|
  (goodL setting half 19 16 _).cutZ tri_0_1284 <|
  (goodL setting half 19 16 _).cutZ tri_0_1285 <|
  (goodL setting half 19 16 _).cutZ tri_0_1286 <|
  (goodL setting half 19 16 _).cutZ tri_0_1287 <|
  (goodL setting half 19 16 _).cutZ tri_0_1288 <|
  (goodL setting half 19 16 _).cutZ tri_0_1289 <|
  (goodL setting half 19 16 _).cutZ tri_0_1290 <|
  (goodL setting half 19 16 _).cutZ tri_0_1291 <|
  (goodL setting half 19 16 _).cutZ tri_0_1292 <|
  (goodL setting half 19 16 _).cutZ tri_0_1293 <|
  (goodL setting half 19 16 _).cutZ tri_0_1294 <|
  (goodL setting half 19 16 _).cutZ tri_0_1295 <|
  (goodL setting half 19 16 _).cutZ tri_0_1296 <|
  (goodL setting half 19 16 _).cutZ tri_0_1297 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_0_1298 <|
  (goodL setting half 19 16 _).cutY tri_0_1299 <|
  (goodL setting half 19 16 _).cutY tri_0_1300 <|
  (goodL setting half 19 16 _).cutY tri_0_1301 <|
  (goodL setting half 19 16 _).cutY tri_0_1302 <|
  (goodL setting half 19 16 _).cutY tri_0_1303 <|
  (goodL setting half 19 16 _).cutY tri_0_1304 <|
  (goodL setting half 19 16 _).cutY tri_0_1305 <|
  (goodL setting half 19 16 _).cutY tri_0_1306 <|
  (goodL setting half 19 16 _).cutY tri_0_1307 <|
  (goodL setting half 19 16 _).cutY tri_0_1308 <|
  (goodL setting half 19 16 _).cutY tri_0_1309 <|
  (goodL setting half 19 16 _).cutY tri_0_1310 <|
  (goodL setting half 19 16 _).cutY tri_0_1311 <|
  (goodL setting half 19 16 _).cutY tri_0_1312 <|
  ColdY.none
theorem tri_0 : TriangleDead 79 16 [] 0 :=
  (fitL setting half 19 79).cut tri_0_1 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_2_dead <|
  (fitL setting half 19 79).cut tri_0_20 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_6_dead <|
  (fitL setting half 19 79).cut tri_0_32 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_9_dead <|
  (fitL setting half 19 79).cut tri_0_45 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_12_dead <|
  (fitL setting half 19 79).cut tri_0_58 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_25_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_26_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_27_dead <|
  (fitL setting half 19 79).cut tri_0_98 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_35_dead <|
  (fitL setting half 19 79).cut tri_0_115 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_38_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_39_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_40_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_41_dead <|
  (fitL setting half 19 79).cut tri_0_171 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_44_dead <|
  (fitL setting half 19 79).cut tri_0_186 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_52_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_53_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_54_dead <|
  (fitL setting half 19 79).cut tri_0_222 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_67_dead <|
  (fitL setting half 19 79).cut tri_0_239 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_70_dead <|
  (fitL setting half 19 79).cut tri_0_262 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_73_dead <|
  (fitL setting half 19 79).cut tri_0_273 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_77_dead <|
  (fitL setting half 19 79).cut tri_0_284 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_81_dead <|
  (fitL setting half 19 79).cut tri_0_294 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_87_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_88_dead <|
  (fitL setting half 19 79).cut tri_0_319 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_90_dead <|
  (fitL setting half 19 79).cut tri_0_329 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_94_dead <|
  (fitL setting half 19 79).cut tri_0_344 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_96_dead <|
  (fitL setting half 19 79).cut tri_0_356 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_100_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_101_dead <|
  (fitL setting half 19 79).cut tri_0_377 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_104_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_105_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_106_dead <|
  (fitL setting half 19 79).cut tri_0_403 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_111_dead <|
  (fitL setting half 19 79).cut tri_0_412 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_114_dead <|
  (fitL setting half 19 79).cut tri_0_422 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_116_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_117_dead <|
  (fitL setting half 19 79).cut tri_0_441 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_127_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_128_dead <|
  (fitL setting half 19 79).cut tri_0_464 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_131_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_132_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_133_dead <|
  (fitL setting half 19 79).cut tri_0_492 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_138_dead <|
  (fitL setting half 19 79).cut tri_0_502 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_142_dead <|
  (fitL setting half 19 79).cut tri_0_514 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_146_dead <|
  (fitL setting half 19 79).cut tri_0_521 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_158_dead <|
  (fitL setting half 19 79).cut tri_0_535 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_160_dead <|
  (fitL setting half 19 79).cut tri_0_544 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_166_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_167_dead <|
  (fitL setting half 19 79).cut tri_0_561 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_169_dead <|
  (fitL setting half 19 79).cut tri_0_570 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_171_dead <|
  (fitL setting half 19 79).cut tri_0_577 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_173_dead <|
  (fitL setting half 19 79).cut tri_0_584 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_180_dead <|
  (fitL setting half 19 79).cut tri_0_595 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_185_dead <|
  (fitL setting half 19 79).cut tri_0_606 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_193_dead <|
  (fitL setting half 19 79).cut tri_0_618 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_195_dead <|
  (fitL setting half 19 79).cut tri_0_630 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_201_dead <|
  (fitL setting half 19 79).cut tri_0_641 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_207_dead <|
  (fitL setting half 19 79).cut tri_0_651 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_209_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_210_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_211_dead <|
  (fitL setting half 19 79).cut tri_0_681 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_214_dead <|
  (fitL setting half 19 79).cut tri_0_697 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_217_dead <|
  (fitL setting half 19 79).cut tri_0_703 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_220_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_221_dead <|
  (fitL setting half 19 79).cut tri_0_713 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_226_dead <|
  (fitL setting half 19 79).cut tri_0_721 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_229_dead <|
  (fitL setting half 19 79).cut tri_0_727 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_245_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_246_dead <|
  (fitL setting half 19 79).cut tri_0_743 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_252_dead <|
  (fitL setting half 19 79).cut tri_0_751 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_256_dead <|
  (fitL setting half 19 79).cut tri_0_762 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_259_dead <|
  (fitL setting half 19 79).cut tri_0_768 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_265_dead <|
  (fitL setting half 19 79).cut tri_0_778 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_277_dead <|
  (fitL setting half 19 79).cut tri_0_784 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_280_dead <|
  (fitL setting half 19 79).cut tri_0_790 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_288_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_289_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_290_dead <|
  (fitL setting half 19 79).cut tri_0_815 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_293_dead <|
  (fitL setting half 19 79).cut tri_0_821 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_295_dead <|
  (fitL setting half 19 79).cut tri_0_826 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_300_dead <|
  (fitL setting half 19 79).cut tri_0_836 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_305_dead <|
  (fitL setting half 19 79).cut tri_0_842 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_308_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_309_dead <|
  (fitL setting half 19 79).cut tri_0_856 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_317_dead <|
  (fitL setting half 19 79).cut tri_0_863 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_325_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_326_dead <|
  (fitL setting half 19 79).cut tri_0_873 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_331_dead <|
  (fitL setting half 19 79).cut tri_0_878 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_336_dead <|
  (fitL setting half 19 79).cut tri_0_883 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_338_dead <|
  (fitL setting half 19 79).cut tri_0_889 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_345_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_346_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_347_dead <|
  (fitL setting half 19 79).cut tri_0_908 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_350_dead <|
  (fitL setting half 19 79).cut tri_0_918 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_354_dead <|
  (fitL setting half 19 79).cut tri_0_925 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_363_dead <|
  (fitL setting half 19 79).cut tri_0_931 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_367_dead <|
  (fitL setting half 19 79).cut tri_0_935 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_370_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_371_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_372_dead <|
  (fitL setting half 19 79).cut tri_0_949 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_379_dead <|
  (fitL setting half 19 79).cut tri_0_953 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_381_dead <|
  (fitL setting half 19 79).cut tri_0_960 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_386_dead <|
  (fitL setting half 19 79).cut tri_0_965 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_391_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_392_dead <|
  (fitL setting half 19 79).cut tri_0_980 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_400_dead <|
  (fitL setting half 19 79).cut tri_0_988 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_408_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_409_dead <|
  (fitL setting half 19 79).cut tri_0_1004 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_412_dead <|
  (fitL setting half 19 79).cut tri_0_1011 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_417_dead <|
  (fitL setting half 19 79).cut tri_0_1015 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_422_dead <|
  (fitL setting half 19 79).cut tri_0_1019 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_424_dead <|
  (fitL setting half 19 79).cut tri_0_1024 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_427_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_428_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_429_dead <|
  (fitL setting half 19 79).cut tri_0_1041 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_437_dead <|
  (fitL setting half 19 79).cut tri_0_1045 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_440_dead <|
  (fitL setting half 19 79).cut tri_0_1049 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_452_dead <|
  (fitL setting half 19 79).cut tri_0_1055 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_458_dead <|
  (fitL setting half 19 79).cut tri_0_1062 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_461_dead <|
  (fitL setting half 19 79).cut tri_0_1065 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_465_dead <|
  (fitL setting half 19 79).cut tri_0_1071 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_471_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_472_dead <|
  (fitL setting half 19 79).cut tri_0_1076 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_488_dead <|
  (fitL setting half 19 79).cut tri_0_1082 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_491_dead <|
  (fitL setting half 19 79).cut tri_0_1086 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_496_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_497_dead <|
  (fitL setting half 19 79).cut tri_0_1097 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_500_dead <|
  (fitL setting half 19 79).cut tri_0_1103 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_503_dead <|
  (fitL setting half 19 79).cut tri_0_1109 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_506_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_507_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_508_dead <|
  (fitL setting half 19 79).cut tri_0_1121 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_510_dead <|
  (fitL setting half 19 79).cut tri_0_1124 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_516_dead <|
  (fitL setting half 19 79).cut tri_0_1127 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_522_dead <|
  (fitL setting half 19 79).cut tri_0_1130 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_532_dead <|
  (fitL setting half 19 79).cut tri_0_1133 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_537_dead <|
  (fitL setting half 19 79).cut tri_0_1139 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_544_dead <|
  (fitL setting half 19 79).cut tri_0_1144 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_546_dead <|
  (fitL setting half 19 79).cut tri_0_1147 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_548_dead <|
  (fitL setting half 19 79).cut tri_0_1151 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_550_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_551_dead <|
  (fitL setting half 19 79).cut tri_0_1161 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_557_dead <|
  (fitL setting half 19 79).cut tri_0_1164 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_559_dead <|
  (fitL setting half 19 79).cut tri_0_1167 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_571_dead <|
  (fitL setting half 19 79).cut tri_0_1170 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_575_dead <|
  (fitL setting half 19 79).cut tri_0_1173 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_579_dead <|
  (fitL setting half 19 79).cut tri_0_1178 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_584_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_585_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_586_dead <|
  (fitL setting half 19 79).cut tri_0_1188 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_589_dead <|
  (fitL setting half 19 79).cut tri_0_1193 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_600_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_601_dead <|
  (fitL setting half 19 79).cut tri_0_1200 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_603_dead <|
  (fitL setting half 19 79).cut tri_0_1203 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_606_dead <|
  (fitL setting half 19 79).cut tri_0_1208 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_612_dead <|
  (fitL setting half 19 79).point (path := []) tri_0_at_613_dead <|
  (fitL setting half 19 79).cut tri_0_1216 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_617_dead <|
  (fitL setting half 19 79).cut tri_0_1219 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_621_dead <|
  (fitL setting half 19 79).cut tri_0_1222 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_627_dead <|
  (fitL setting half 19 79).cut tri_0_1227 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_630_dead <|
  (fitL setting half 19 79).cut tri_0_1232 <|
  (fitL setting half 19 79).point (path := []) tri_0_at_636_dead <|
  (fitL setting half 19 79).cut tri_0_1237 <|
  openL setting tri_0_second
theorem tri_1_at_4_dead : TriangleDead 52 15 [4] 0 :=
  (fitL setting half 19 52).cut tri_1_2 <|
  (fitL setting half 19 52).cut tri_1_3 <|
  (fitL setting half 19 52).cut tri_1_4 <|
  (fitL setting half 19 52).cut tri_1_5 <|
  (fitL setting half 19 52).cut tri_1_6 <|
  (fitL setting half 19 52).cut tri_1_7 <|
  (fitL setting half 19 52).cut tri_1_8 <|
  (fitL setting half 19 52).cut tri_1_9 <|
  (fitL setting half 19 52).cut tri_1_10 <|
  (fitL setting half 19 52).stop tri_1_11
theorem tri_1_at_8_dead : TriangleDead 52 15 [8] 0 :=
  (fitL setting half 19 52).cut tri_1_13 <|
  (fitL setting half 19 52).cut tri_1_14 <|
  (fitL setting half 19 52).cut tri_1_15 <|
  (fitL setting half 19 52).cut tri_1_16 <|
  (fitL setting half 19 52).cut tri_1_17 <|
  (fitL setting half 19 52).cut tri_1_18 <|
  (fitL setting half 19 52).cut tri_1_19 <|
  (fitL setting half 19 52).cut tri_1_20 <|
  (fitL setting half 19 52).cut tri_1_21 <|
  (fitL setting half 19 52).cut tri_1_22 <|
  (fitL setting half 19 52).stop tri_1_23
theorem tri_1_at_11_second : SecondDead (triangleB 52 15 [11]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_37 <|
  (goodL setting half 19 15 _).cutZ tri_1_38 <|
  (goodL setting half 19 15 _).cutZ tri_1_39 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_40 <|
  ColdY.none
theorem tri_1_at_11_dead : TriangleDead 52 15 [11] 0 :=
  (fitL setting half 19 52).cut tri_1_25 <|
  (fitL setting half 19 52).cut tri_1_26 <|
  (fitL setting half 19 52).cut tri_1_27 <|
  (fitL setting half 19 52).cut tri_1_28 <|
  (fitL setting half 19 52).cut tri_1_29 <|
  (fitL setting half 19 52).cut tri_1_30 <|
  (fitL setting half 19 52).cut tri_1_31 <|
  (fitL setting half 19 52).cut tri_1_32 <|
  (fitL setting half 19 52).cut tri_1_33 <|
  (fitL setting half 19 52).cut tri_1_34 <|
  (fitL setting half 19 52).cut tri_1_35 <|
  (fitL setting half 19 52).cut tri_1_36 <|
  openL setting tri_1_at_11_second
theorem tri_1_at_12_dead : TriangleDead 52 15 [12] 0 :=
  (fitL setting half 19 52).cut tri_1_41 <|
  (fitL setting half 19 52).cut tri_1_42 <|
  (fitL setting half 19 52).cut tri_1_43 <|
  (fitL setting half 19 52).cut tri_1_44 <|
  (fitL setting half 19 52).cut tri_1_45 <|
  (fitL setting half 19 52).cut tri_1_46 <|
  (fitL setting half 19 52).cut tri_1_47 <|
  (fitL setting half 19 52).cut tri_1_48 <|
  (fitL setting half 19 52).cut tri_1_49 <|
  (fitL setting half 19 52).stop tri_1_50
theorem tri_1_at_15_dead : TriangleDead 52 15 [15] 0 :=
  (fitL setting half 19 52).cut tri_1_52 <|
  (fitL setting half 19 52).cut tri_1_53 <|
  (fitL setting half 19 52).cut tri_1_54 <|
  (fitL setting half 19 52).cut tri_1_55 <|
  (fitL setting half 19 52).cut tri_1_56 <|
  (fitL setting half 19 52).cut tri_1_57 <|
  (fitL setting half 19 52).cut tri_1_58 <|
  (fitL setting half 19 52).cut tri_1_59 <|
  (fitL setting half 19 52).stop tri_1_60
theorem tri_1_at_17_second : SecondDead (triangleB 52 15 [17]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_70 <|
  (goodL setting half 19 15 _).cutZ tri_1_71 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_72 <|
  ColdY.none
theorem tri_1_at_17_dead : TriangleDead 52 15 [17] 0 :=
  (fitL setting half 19 52).cut tri_1_62 <|
  (fitL setting half 19 52).cut tri_1_63 <|
  (fitL setting half 19 52).cut tri_1_64 <|
  (fitL setting half 19 52).cut tri_1_65 <|
  (fitL setting half 19 52).cut tri_1_66 <|
  (fitL setting half 19 52).cut tri_1_67 <|
  (fitL setting half 19 52).cut tri_1_68 <|
  (fitL setting half 19 52).cut tri_1_69 <|
  openL setting tri_1_at_17_second
theorem tri_1_at_18_dead : TriangleDead 52 15 [18] 0 :=
  (fitL setting half 19 52).cut tri_1_73 <|
  (fitL setting half 19 52).cut tri_1_74 <|
  (fitL setting half 19 52).cut tri_1_75 <|
  (fitL setting half 19 52).cut tri_1_76 <|
  (fitL setting half 19 52).cut tri_1_77 <|
  (fitL setting half 19 52).cut tri_1_78 <|
  (fitL setting half 19 52).cut tri_1_79 <|
  (fitL setting half 19 52).stop tri_1_80
theorem tri_1_at_19_dead : TriangleDead 52 15 [19] 0 :=
  (fitL setting half 19 52).cut tri_1_81 <|
  (fitL setting half 19 52).cut tri_1_82 <|
  (fitL setting half 19 52).cut tri_1_83 <|
  (fitL setting half 19 52).cut tri_1_84 <|
  (fitL setting half 19 52).cut tri_1_85 <|
  (fitL setting half 19 52).cut tri_1_86 <|
  (fitL setting half 19 52).stop tri_1_87
theorem tri_1_at_25_second : SecondDead (triangleB 52 15 [25]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_97 <|
  (goodL setting half 19 15 _).cutZ tri_1_98 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_99 <|
  ColdY.none
theorem tri_1_at_25_dead : TriangleDead 52 15 [25] 0 :=
  (fitL setting half 19 52).cut tri_1_89 <|
  (fitL setting half 19 52).cut tri_1_90 <|
  (fitL setting half 19 52).cut tri_1_91 <|
  (fitL setting half 19 52).cut tri_1_92 <|
  (fitL setting half 19 52).cut tri_1_93 <|
  (fitL setting half 19 52).cut tri_1_94 <|
  (fitL setting half 19 52).cut tri_1_95 <|
  (fitL setting half 19 52).cut tri_1_96 <|
  openL setting tri_1_at_25_second
theorem tri_1_at_26_dead : TriangleDead 52 15 [26] 0 :=
  (fitL setting half 19 52).cut tri_1_100 <|
  (fitL setting half 19 52).cut tri_1_101 <|
  (fitL setting half 19 52).cut tri_1_102 <|
  (fitL setting half 19 52).cut tri_1_103 <|
  (fitL setting half 19 52).cut tri_1_104 <|
  (fitL setting half 19 52).cut tri_1_105 <|
  (fitL setting half 19 52).cut tri_1_106 <|
  (fitL setting half 19 52).stop tri_1_107
theorem tri_1_at_27_dead : TriangleDead 52 15 [27] 0 :=
  (fitL setting half 19 52).cut tri_1_108 <|
  (fitL setting half 19 52).cut tri_1_109 <|
  (fitL setting half 19 52).cut tri_1_110 <|
  (fitL setting half 19 52).cut tri_1_111 <|
  (fitL setting half 19 52).cut tri_1_112 <|
  (fitL setting half 19 52).stop tri_1_113
theorem tri_1_at_33_dead : TriangleDead 52 15 [33] 0 :=
  (fitL setting half 19 52).cut tri_1_115 <|
  (fitL setting half 19 52).cut tri_1_116 <|
  (fitL setting half 19 52).cut tri_1_117 <|
  (fitL setting half 19 52).cut tri_1_118 <|
  (fitL setting half 19 52).cut tri_1_119 <|
  (fitL setting half 19 52).cut tri_1_120 <|
  (fitL setting half 19 52).cut tri_1_121 <|
  (fitL setting half 19 52).stop tri_1_122
theorem tri_1_at_34_dead : TriangleDead 52 15 [34] 0 :=
  (fitL setting half 19 52).cut tri_1_123 <|
  (fitL setting half 19 52).cut tri_1_124 <|
  (fitL setting half 19 52).cut tri_1_125 <|
  (fitL setting half 19 52).cut tri_1_126 <|
  (fitL setting half 19 52).cut tri_1_127 <|
  (fitL setting half 19 52).cut tri_1_128 <|
  (fitL setting half 19 52).cut tri_1_129 <|
  (fitL setting half 19 52).stop tri_1_130
theorem tri_1_at_35_dead : TriangleDead 52 15 [35] 0 :=
  (fitL setting half 19 52).cut tri_1_131 <|
  (fitL setting half 19 52).cut tri_1_132 <|
  (fitL setting half 19 52).cut tri_1_133 <|
  (fitL setting half 19 52).cut tri_1_134 <|
  (fitL setting half 19 52).cut tri_1_135 <|
  (fitL setting half 19 52).cut tri_1_136 <|
  (fitL setting half 19 52).cut tri_1_137 <|
  (fitL setting half 19 52).stop tri_1_138
theorem tri_1_at_37_second : SecondDead (triangleB 52 15 [37]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_149 <|
  (goodL setting half 19 15 _).cutZ tri_1_150 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_151 <|
  ColdY.none
theorem tri_1_at_37_dead : TriangleDead 52 15 [37] 0 :=
  (fitL setting half 19 52).cut tri_1_140 <|
  (fitL setting half 19 52).cut tri_1_141 <|
  (fitL setting half 19 52).cut tri_1_142 <|
  (fitL setting half 19 52).cut tri_1_143 <|
  (fitL setting half 19 52).cut tri_1_144 <|
  (fitL setting half 19 52).cut tri_1_145 <|
  (fitL setting half 19 52).cut tri_1_146 <|
  (fitL setting half 19 52).cut tri_1_147 <|
  (fitL setting half 19 52).cut tri_1_148 <|
  openL setting tri_1_at_37_second
theorem tri_1_at_40_dead : TriangleDead 52 15 [40] 0 :=
  (fitL setting half 19 52).cut tri_1_153 <|
  (fitL setting half 19 52).cut tri_1_154 <|
  (fitL setting half 19 52).cut tri_1_155 <|
  (fitL setting half 19 52).cut tri_1_156 <|
  (fitL setting half 19 52).cut tri_1_157 <|
  (fitL setting half 19 52).cut tri_1_158 <|
  (fitL setting half 19 52).cut tri_1_159 <|
  (fitL setting half 19 52).stop tri_1_160
theorem tri_1_at_41_dead : TriangleDead 52 15 [41] 0 :=
  (fitL setting half 19 52).cut tri_1_161 <|
  (fitL setting half 19 52).cut tri_1_162 <|
  (fitL setting half 19 52).cut tri_1_163 <|
  (fitL setting half 19 52).cut tri_1_164 <|
  (fitL setting half 19 52).cut tri_1_165 <|
  (fitL setting half 19 52).cut tri_1_166 <|
  (fitL setting half 19 52).cut tri_1_167 <|
  (fitL setting half 19 52).stop tri_1_168
theorem tri_1_at_44_dead : TriangleDead 52 15 [44] 0 :=
  (fitL setting half 19 52).cut tri_1_170 <|
  (fitL setting half 19 52).cut tri_1_171 <|
  (fitL setting half 19 52).cut tri_1_172 <|
  (fitL setting half 19 52).cut tri_1_173 <|
  (fitL setting half 19 52).cut tri_1_174 <|
  (fitL setting half 19 52).stop tri_1_175
theorem tri_1_at_48_second : SecondDead (triangleB 52 15 [48]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_185 <|
  (goodL setting half 19 15 _).cutZ tri_1_186 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_187 <|
  ColdY.none
theorem tri_1_at_48_dead : TriangleDead 52 15 [48] 0 :=
  (fitL setting half 19 52).cut tri_1_177 <|
  (fitL setting half 19 52).cut tri_1_178 <|
  (fitL setting half 19 52).cut tri_1_179 <|
  (fitL setting half 19 52).cut tri_1_180 <|
  (fitL setting half 19 52).cut tri_1_181 <|
  (fitL setting half 19 52).cut tri_1_182 <|
  (fitL setting half 19 52).cut tri_1_183 <|
  (fitL setting half 19 52).cut tri_1_184 <|
  openL setting tri_1_at_48_second
theorem tri_1_at_54_dead : TriangleDead 52 15 [54] 0 :=
  (fitL setting half 19 52).cut tri_1_189 <|
  (fitL setting half 19 52).cut tri_1_190 <|
  (fitL setting half 19 52).cut tri_1_191 <|
  (fitL setting half 19 52).cut tri_1_192 <|
  (fitL setting half 19 52).stop tri_1_193
theorem tri_1_at_63_dead : TriangleDead 52 15 [63] 0 :=
  (fitL setting half 19 52).cut tri_1_195 <|
  (fitL setting half 19 52).cut tri_1_196 <|
  (fitL setting half 19 52).cut tri_1_197 <|
  (fitL setting half 19 52).cut tri_1_198 <|
  (fitL setting half 19 52).cut tri_1_199 <|
  (fitL setting half 19 52).stop tri_1_200
theorem tri_1_at_67_second : SecondDead (triangleB 52 15 [67]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_210 <|
  (goodL setting half 19 15 _).cutZ tri_1_211 <|
  (goodL setting half 19 15 _).cutZ tri_1_212 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_213 <|
  ColdY.none
theorem tri_1_at_67_dead : TriangleDead 52 15 [67] 0 :=
  (fitL setting half 19 52).cut tri_1_202 <|
  (fitL setting half 19 52).cut tri_1_203 <|
  (fitL setting half 19 52).cut tri_1_204 <|
  (fitL setting half 19 52).cut tri_1_205 <|
  (fitL setting half 19 52).cut tri_1_206 <|
  (fitL setting half 19 52).cut tri_1_207 <|
  (fitL setting half 19 52).cut tri_1_208 <|
  (fitL setting half 19 52).cut tri_1_209 <|
  openL setting tri_1_at_67_second
theorem tri_1_at_70_dead : TriangleDead 52 15 [70] 0 :=
  (fitL setting half 19 52).cut tri_1_215 <|
  (fitL setting half 19 52).cut tri_1_216 <|
  (fitL setting half 19 52).cut tri_1_217 <|
  (fitL setting half 19 52).cut tri_1_218 <|
  (fitL setting half 19 52).cut tri_1_219 <|
  (fitL setting half 19 52).cut tri_1_220 <|
  (fitL setting half 19 52).stop tri_1_221
theorem tri_1_at_73_second : SecondDead (triangleB 52 15 [73]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_229 <|
  (goodL setting half 19 15 _).cutZ tri_1_230 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_231 <|
  ColdY.none
theorem tri_1_at_73_dead : TriangleDead 52 15 [73] 0 :=
  (fitL setting half 19 52).cut tri_1_223 <|
  (fitL setting half 19 52).cut tri_1_224 <|
  (fitL setting half 19 52).cut tri_1_225 <|
  (fitL setting half 19 52).cut tri_1_226 <|
  (fitL setting half 19 52).cut tri_1_227 <|
  (fitL setting half 19 52).cut tri_1_228 <|
  openL setting tri_1_at_73_second
theorem tri_1_at_77_dead : TriangleDead 52 15 [77] 0 :=
  (fitL setting half 19 52).cut tri_1_233 <|
  (fitL setting half 19 52).cut tri_1_234 <|
  (fitL setting half 19 52).cut tri_1_235 <|
  (fitL setting half 19 52).cut tri_1_236 <|
  (fitL setting half 19 52).stop tri_1_237
theorem tri_1_at_78_dead : TriangleDead 52 15 [78] 0 :=
  (fitL setting half 19 52).cut tri_1_238 <|
  (fitL setting half 19 52).cut tri_1_239 <|
  (fitL setting half 19 52).cut tri_1_240 <|
  (fitL setting half 19 52).cut tri_1_241 <|
  (fitL setting half 19 52).cut tri_1_242 <|
  (fitL setting half 19 52).stop tri_1_243
theorem tri_1_at_86_dead : TriangleDead 52 15 [86] 0 :=
  (fitL setting half 19 52).cut tri_1_245 <|
  (fitL setting half 19 52).cut tri_1_246 <|
  (fitL setting half 19 52).cut tri_1_247 <|
  (fitL setting half 19 52).cut tri_1_248 <|
  (fitL setting half 19 52).cut tri_1_249 <|
  (fitL setting half 19 52).cut tri_1_250 <|
  (fitL setting half 19 52).stop tri_1_251
theorem tri_1_at_87_second : SecondDead (triangleB 52 15 [87]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_260 <|
  (goodL setting half 19 15 _).cutZ tri_1_261 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_262 <|
  ColdY.none
theorem tri_1_at_87_dead : TriangleDead 52 15 [87] 0 :=
  (fitL setting half 19 52).cut tri_1_252 <|
  (fitL setting half 19 52).cut tri_1_253 <|
  (fitL setting half 19 52).cut tri_1_254 <|
  (fitL setting half 19 52).cut tri_1_255 <|
  (fitL setting half 19 52).cut tri_1_256 <|
  (fitL setting half 19 52).cut tri_1_257 <|
  (fitL setting half 19 52).cut tri_1_258 <|
  (fitL setting half 19 52).cut tri_1_259 <|
  openL setting tri_1_at_87_second
theorem tri_1_at_90_dead : TriangleDead 52 15 [90] 0 :=
  (fitL setting half 19 52).cut tri_1_264 <|
  (fitL setting half 19 52).cut tri_1_265 <|
  (fitL setting half 19 52).cut tri_1_266 <|
  (fitL setting half 19 52).cut tri_1_267 <|
  (fitL setting half 19 52).cut tri_1_268 <|
  (fitL setting half 19 52).cut tri_1_269 <|
  (fitL setting half 19 52).stop tri_1_270
theorem tri_1_at_92_second : SecondDead (triangleB 52 15 [92]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_280 <|
  (goodL setting half 19 15 _).cutZ tri_1_281 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_282 <|
  ColdY.none
theorem tri_1_at_92_dead : TriangleDead 52 15 [92] 0 :=
  (fitL setting half 19 52).cut tri_1_272 <|
  (fitL setting half 19 52).cut tri_1_273 <|
  (fitL setting half 19 52).cut tri_1_274 <|
  (fitL setting half 19 52).cut tri_1_275 <|
  (fitL setting half 19 52).cut tri_1_276 <|
  (fitL setting half 19 52).cut tri_1_277 <|
  (fitL setting half 19 52).cut tri_1_278 <|
  (fitL setting half 19 52).cut tri_1_279 <|
  openL setting tri_1_at_92_second
theorem tri_1_at_93_second : SecondDead (triangleB 52 15 [93]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_289 <|
  (goodL setting half 19 15 _).cutZ tri_1_290 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_291 <|
  ColdY.none
theorem tri_1_at_93_dead : TriangleDead 52 15 [93] 0 :=
  (fitL setting half 19 52).cut tri_1_283 <|
  (fitL setting half 19 52).cut tri_1_284 <|
  (fitL setting half 19 52).cut tri_1_285 <|
  (fitL setting half 19 52).cut tri_1_286 <|
  (fitL setting half 19 52).cut tri_1_287 <|
  (fitL setting half 19 52).cut tri_1_288 <|
  openL setting tri_1_at_93_second
theorem tri_1_at_96_second : SecondDead (triangleB 52 15 [96]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_299 <|
  (goodL setting half 19 15 _).cutZ tri_1_300 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_301 <|
  ColdY.none
theorem tri_1_at_96_dead : TriangleDead 52 15 [96] 0 :=
  (fitL setting half 19 52).cut tri_1_293 <|
  (fitL setting half 19 52).cut tri_1_294 <|
  (fitL setting half 19 52).cut tri_1_295 <|
  (fitL setting half 19 52).cut tri_1_296 <|
  (fitL setting half 19 52).cut tri_1_297 <|
  (fitL setting half 19 52).cut tri_1_298 <|
  openL setting tri_1_at_96_second
theorem tri_1_at_100_second : SecondDead (triangleB 52 15 [100]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_309 <|
  (goodL setting half 19 15 _).cutZ tri_1_310 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_311 <|
  ColdY.none
theorem tri_1_at_100_dead : TriangleDead 52 15 [100] 0 :=
  (fitL setting half 19 52).cut tri_1_303 <|
  (fitL setting half 19 52).cut tri_1_304 <|
  (fitL setting half 19 52).cut tri_1_305 <|
  (fitL setting half 19 52).cut tri_1_306 <|
  (fitL setting half 19 52).cut tri_1_307 <|
  (fitL setting half 19 52).cut tri_1_308 <|
  openL setting tri_1_at_100_second
theorem tri_1_at_101_dead : TriangleDead 52 15 [101] 0 :=
  (fitL setting half 19 52).cut tri_1_312 <|
  (fitL setting half 19 52).cut tri_1_313 <|
  (fitL setting half 19 52).cut tri_1_314 <|
  (fitL setting half 19 52).cut tri_1_315 <|
  (fitL setting half 19 52).cut tri_1_316 <|
  (fitL setting half 19 52).stop tri_1_317
theorem tri_1_at_104_dead : TriangleDead 52 15 [104] 0 :=
  (fitL setting half 19 52).cut tri_1_319 <|
  (fitL setting half 19 52).cut tri_1_320 <|
  (fitL setting half 19 52).cut tri_1_321 <|
  (fitL setting half 19 52).cut tri_1_322 <|
  (fitL setting half 19 52).cut tri_1_323 <|
  (fitL setting half 19 52).stop tri_1_324
theorem tri_1_at_105_dead : TriangleDead 52 15 [105] 0 :=
  (fitL setting half 19 52).cut tri_1_325 <|
  (fitL setting half 19 52).cut tri_1_326 <|
  (fitL setting half 19 52).cut tri_1_327 <|
  (fitL setting half 19 52).stop tri_1_328
theorem tri_1_at_106_dead : TriangleDead 52 15 [106] 0 :=
  (fitL setting half 19 52).cut tri_1_329 <|
  (fitL setting half 19 52).cut tri_1_330 <|
  (fitL setting half 19 52).cut tri_1_331 <|
  (fitL setting half 19 52).cut tri_1_332 <|
  (fitL setting half 19 52).cut tri_1_333 <|
  (fitL setting half 19 52).stop tri_1_334
theorem tri_1_at_111_dead : TriangleDead 52 15 [111] 0 :=
  (fitL setting half 19 52).cut tri_1_336 <|
  (fitL setting half 19 52).cut tri_1_337 <|
  (fitL setting half 19 52).cut tri_1_338 <|
  (fitL setting half 19 52).stop tri_1_339
theorem tri_1_at_122_dead : TriangleDead 52 15 [122] 0 :=
  (fitL setting half 19 52).cut tri_1_341 <|
  (fitL setting half 19 52).cut tri_1_342 <|
  (fitL setting half 19 52).cut tri_1_343 <|
  (fitL setting half 19 52).stop tri_1_344
theorem tri_1_at_129_dead : TriangleDead 52 15 [129] 0 :=
  (fitL setting half 19 52).cut tri_1_346 <|
  (fitL setting half 19 52).cut tri_1_347 <|
  (fitL setting half 19 52).cut tri_1_348 <|
  (fitL setting half 19 52).cut tri_1_349 <|
  (fitL setting half 19 52).cut tri_1_350 <|
  (fitL setting half 19 52).stop tri_1_351
theorem tri_1_at_131_second : SecondDead (triangleB 52 15 [131]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_359 <|
  (goodL setting half 19 15 _).cutZ tri_1_360 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_361 <|
  ColdY.none
theorem tri_1_at_131_dead : TriangleDead 52 15 [131] 0 :=
  (fitL setting half 19 52).cut tri_1_353 <|
  (fitL setting half 19 52).cut tri_1_354 <|
  (fitL setting half 19 52).cut tri_1_355 <|
  (fitL setting half 19 52).cut tri_1_356 <|
  (fitL setting half 19 52).cut tri_1_357 <|
  (fitL setting half 19 52).cut tri_1_358 <|
  openL setting tri_1_at_131_second
theorem tri_1_at_133_dead : TriangleDead 52 15 [133] 0 :=
  (fitL setting half 19 52).cut tri_1_363 <|
  (fitL setting half 19 52).cut tri_1_364 <|
  (fitL setting half 19 52).cut tri_1_365 <|
  (fitL setting half 19 52).cut tri_1_366 <|
  (fitL setting half 19 52).cut tri_1_367 <|
  (fitL setting half 19 52).stop tri_1_368
theorem tri_1_at_134_dead : TriangleDead 52 15 [134] 0 :=
  (fitL setting half 19 52).cut tri_1_369 <|
  (fitL setting half 19 52).cut tri_1_370 <|
  (fitL setting half 19 52).cut tri_1_371 <|
  (fitL setting half 19 52).cut tri_1_372 <|
  (fitL setting half 19 52).stop tri_1_373
theorem tri_1_at_138_dead : TriangleDead 52 15 [138] 0 :=
  (fitL setting half 19 52).cut tri_1_375 <|
  (fitL setting half 19 52).cut tri_1_376 <|
  (fitL setting half 19 52).cut tri_1_377 <|
  (fitL setting half 19 52).stop tri_1_378
theorem tri_1_at_139_dead : TriangleDead 52 15 [139] 0 :=
  (fitL setting half 19 52).cut tri_1_379 <|
  (fitL setting half 19 52).cut tri_1_380 <|
  (fitL setting half 19 52).cut tri_1_381 <|
  (fitL setting half 19 52).stop tri_1_382
theorem tri_1_at_142_second : SecondDead (triangleB 52 15 [142]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_390 <|
  (goodL setting half 19 15 _).cutZ tri_1_391 <|
  (goodL setting half 19 15 _).cutZ tri_1_392 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_393 <|
  ColdY.none
theorem tri_1_at_142_dead : TriangleDead 52 15 [142] 0 :=
  (fitL setting half 19 52).cut tri_1_384 <|
  (fitL setting half 19 52).cut tri_1_385 <|
  (fitL setting half 19 52).cut tri_1_386 <|
  (fitL setting half 19 52).cut tri_1_387 <|
  (fitL setting half 19 52).cut tri_1_388 <|
  (fitL setting half 19 52).cut tri_1_389 <|
  openL setting tri_1_at_142_second
theorem tri_1_at_146_dead : TriangleDead 52 15 [146] 0 :=
  (fitL setting half 19 52).cut tri_1_395 <|
  (fitL setting half 19 52).cut tri_1_396 <|
  (fitL setting half 19 52).cut tri_1_397 <|
  (fitL setting half 19 52).stop tri_1_398
theorem tri_1_at_147_dead : TriangleDead 52 15 [147] 0 :=
  (fitL setting half 19 52).cut tri_1_399 <|
  (fitL setting half 19 52).cut tri_1_400 <|
  (fitL setting half 19 52).cut tri_1_401 <|
  (fitL setting half 19 52).cut tri_1_402 <|
  (fitL setting half 19 52).stop tri_1_403
theorem tri_1_at_158_dead : TriangleDead 52 15 [158] 0 :=
  (fitL setting half 19 52).cut tri_1_405 <|
  (fitL setting half 19 52).cut tri_1_406 <|
  (fitL setting half 19 52).cut tri_1_407 <|
  (fitL setting half 19 52).stop tri_1_408
theorem tri_1_at_162_dead : TriangleDead 52 15 [162] 0 :=
  (fitL setting half 19 52).cut tri_1_410 <|
  (fitL setting half 19 52).cut tri_1_411 <|
  (fitL setting half 19 52).cut tri_1_412 <|
  (fitL setting half 19 52).stop tri_1_413
theorem tri_1_at_166_second : SecondDead (triangleB 52 15 [166]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_420 <|
  (goodL setting half 19 15 _).cutZ tri_1_421 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_422 <|
  ColdY.none
theorem tri_1_at_166_dead : TriangleDead 52 15 [166] 0 :=
  (fitL setting half 19 52).cut tri_1_415 <|
  (fitL setting half 19 52).cut tri_1_416 <|
  (fitL setting half 19 52).cut tri_1_417 <|
  (fitL setting half 19 52).cut tri_1_418 <|
  (fitL setting half 19 52).cut tri_1_419 <|
  openL setting tri_1_at_166_second
theorem tri_1_at_169_second : SecondDead (triangleB 52 15 [169]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_428 <|
  (goodL setting half 19 15 _).cutZ tri_1_429 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_430 <|
  ColdY.none
theorem tri_1_at_169_dead : TriangleDead 52 15 [169] 0 :=
  (fitL setting half 19 52).cut tri_1_424 <|
  (fitL setting half 19 52).cut tri_1_425 <|
  (fitL setting half 19 52).cut tri_1_426 <|
  (fitL setting half 19 52).cut tri_1_427 <|
  openL setting tri_1_at_169_second
theorem tri_1_at_182_second : SecondDead (triangleB 52 15 [182]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_438 <|
  (goodL setting half 19 15 _).cutZ tri_1_439 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_440 <|
  ColdY.none
theorem tri_1_at_182_dead : TriangleDead 52 15 [182] 0 :=
  (fitL setting half 19 52).cut tri_1_432 <|
  (fitL setting half 19 52).cut tri_1_433 <|
  (fitL setting half 19 52).cut tri_1_434 <|
  (fitL setting half 19 52).cut tri_1_435 <|
  (fitL setting half 19 52).cut tri_1_436 <|
  (fitL setting half 19 52).cut tri_1_437 <|
  openL setting tri_1_at_182_second
theorem tri_1_at_185_second : SecondDead (triangleB 52 15 [185]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_446 <|
  (goodL setting half 19 15 _).cutZ tri_1_447 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_448 <|
  ColdY.none
theorem tri_1_at_185_dead : TriangleDead 52 15 [185] 0 :=
  (fitL setting half 19 52).cut tri_1_442 <|
  (fitL setting half 19 52).cut tri_1_443 <|
  (fitL setting half 19 52).cut tri_1_444 <|
  (fitL setting half 19 52).cut tri_1_445 <|
  openL setting tri_1_at_185_second
theorem tri_1_at_186_second : SecondDead (triangleB 52 15 [186]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_453 <|
  (goodL setting half 19 15 _).cutZ tri_1_454 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_455 <|
  ColdY.none
theorem tri_1_at_186_dead : TriangleDead 52 15 [186] 0 :=
  (fitL setting half 19 52).cut tri_1_449 <|
  (fitL setting half 19 52).cut tri_1_450 <|
  (fitL setting half 19 52).cut tri_1_451 <|
  (fitL setting half 19 52).cut tri_1_452 <|
  openL setting tri_1_at_186_second
theorem tri_1_at_191_dead : TriangleDead 52 15 [191] 0 :=
  (fitL setting half 19 52).cut tri_1_457 <|
  (fitL setting half 19 52).cut tri_1_458 <|
  (fitL setting half 19 52).cut tri_1_459 <|
  (fitL setting half 19 52).cut tri_1_460 <|
  (fitL setting half 19 52).stop tri_1_461
theorem tri_1_at_193_second : SecondDead (triangleB 52 15 [193]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_467 <|
  (goodL setting half 19 15 _).cutZ tri_1_468 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_469 <|
  ColdY.none
theorem tri_1_at_193_dead : TriangleDead 52 15 [193] 0 :=
  (fitL setting half 19 52).cut tri_1_463 <|
  (fitL setting half 19 52).cut tri_1_464 <|
  (fitL setting half 19 52).cut tri_1_465 <|
  (fitL setting half 19 52).cut tri_1_466 <|
  openL setting tri_1_at_193_second
theorem tri_1_at_194_dead : TriangleDead 52 15 [194] 0 :=
  (fitL setting half 19 52).cut tri_1_470 <|
  (fitL setting half 19 52).cut tri_1_471 <|
  (fitL setting half 19 52).cut tri_1_472 <|
  (fitL setting half 19 52).stop tri_1_473
theorem tri_1_at_195_dead : TriangleDead 52 15 [195] 0 :=
  (fitL setting half 19 52).cut tri_1_474 <|
  (fitL setting half 19 52).cut tri_1_475 <|
  (fitL setting half 19 52).cut tri_1_476 <|
  (fitL setting half 19 52).stop tri_1_477
theorem tri_1_at_198_dead : TriangleDead 52 15 [198] 0 :=
  (fitL setting half 19 52).cut tri_1_479 <|
  (fitL setting half 19 52).cut tri_1_480 <|
  (fitL setting half 19 52).stop tri_1_481
theorem tri_1_at_214_dead : TriangleDead 52 15 [214] 0 :=
  (fitL setting half 19 52).cut tri_1_483 <|
  (fitL setting half 19 52).cut tri_1_484 <|
  (fitL setting half 19 52).cut tri_1_485 <|
  (fitL setting half 19 52).cut tri_1_486 <|
  (fitL setting half 19 52).stop tri_1_487
theorem tri_1_at_229_dead : TriangleDead 52 15 [229] 0 :=
  (fitL setting half 19 52).cut tri_1_489 <|
  (fitL setting half 19 52).cut tri_1_490 <|
  (fitL setting half 19 52).cut tri_1_491 <|
  (fitL setting half 19 52).stop tri_1_492
theorem tri_1_at_238_dead : TriangleDead 52 15 [238] 0 :=
  (fitL setting half 19 52).cut tri_1_494 <|
  (fitL setting half 19 52).cut tri_1_495 <|
  (fitL setting half 19 52).cut tri_1_496 <|
  (fitL setting half 19 52).stop tri_1_497
theorem tri_1_at_243_dead : TriangleDead 52 15 [243] 0 :=
  (fitL setting half 19 52).cut tri_1_499 <|
  (fitL setting half 19 52).cut tri_1_500 <|
  (fitL setting half 19 52).cut tri_1_501 <|
  (fitL setting half 19 52).stop tri_1_502
theorem tri_1_at_245_dead : TriangleDead 52 15 [245] 0 :=
  (fitL setting half 19 52).cut tri_1_504 <|
  (fitL setting half 19 52).cut tri_1_505 <|
  (fitL setting half 19 52).cut tri_1_506 <|
  (fitL setting half 19 52).stop tri_1_507
theorem tri_1_at_246_dead : TriangleDead 52 15 [246] 0 :=
  (fitL setting half 19 52).cut tri_1_508 <|
  (fitL setting half 19 52).cut tri_1_509 <|
  (fitL setting half 19 52).cut tri_1_510 <|
  (fitL setting half 19 52).stop tri_1_511
theorem tri_1_at_247_dead : TriangleDead 52 15 [247] 0 :=
  (fitL setting half 19 52).cut tri_1_512 <|
  (fitL setting half 19 52).cut tri_1_513 <|
  (fitL setting half 19 52).stop tri_1_514
theorem tri_1_at_259_dead : TriangleDead 52 15 [259] 0 :=
  (fitL setting half 19 52).cut tri_1_516 <|
  (fitL setting half 19 52).cut tri_1_517 <|
  (fitL setting half 19 52).cut tri_1_518 <|
  (fitL setting half 19 52).stop tri_1_519
theorem tri_1_at_263_dead : TriangleDead 52 15 [263] 0 :=
  (fitL setting half 19 52).cut tri_1_521 <|
  (fitL setting half 19 52).cut tri_1_522 <|
  (fitL setting half 19 52).cut tri_1_523 <|
  (fitL setting half 19 52).stop tri_1_524
theorem tri_1_at_266_dead : TriangleDead 52 15 [266] 0 :=
  (fitL setting half 19 52).cut tri_1_526 <|
  (fitL setting half 19 52).cut tri_1_527 <|
  (fitL setting half 19 52).cut tri_1_528 <|
  (fitL setting half 19 52).cut tri_1_529 <|
  (fitL setting half 19 52).stop tri_1_530
theorem tri_1_at_278_dead : TriangleDead 52 15 [278] 0 :=
  (fitL setting half 19 52).cut tri_1_532 <|
  (fitL setting half 19 52).cut tri_1_533 <|
  (fitL setting half 19 52).cut tri_1_534 <|
  (fitL setting half 19 52).stop tri_1_535
theorem tri_1_at_290_dead : TriangleDead 52 15 [290] 0 :=
  (fitL setting half 19 52).cut tri_1_537 <|
  (fitL setting half 19 52).cut tri_1_538 <|
  (fitL setting half 19 52).cut tri_1_539 <|
  (fitL setting half 19 52).cut tri_1_540 <|
  (fitL setting half 19 52).stop tri_1_541
theorem tri_1_at_295_second : SecondDead (triangleB 52 15 [295]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_547 <|
  (goodL setting half 19 15 _).cutZ tri_1_548 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_549 <|
  ColdY.none
theorem tri_1_at_295_dead : TriangleDead 52 15 [295] 0 :=
  (fitL setting half 19 52).cut tri_1_543 <|
  (fitL setting half 19 52).cut tri_1_544 <|
  (fitL setting half 19 52).cut tri_1_545 <|
  (fitL setting half 19 52).cut tri_1_546 <|
  openL setting tri_1_at_295_second
theorem tri_1_at_297_dead : TriangleDead 52 15 [297] 0 :=
  (fitL setting half 19 52).cut tri_1_551 <|
  (fitL setting half 19 52).cut tri_1_552 <|
  (fitL setting half 19 52).stop tri_1_553
theorem tri_1_at_308_dead : TriangleDead 52 15 [308] 0 :=
  (fitL setting half 19 52).cut tri_1_555 <|
  (fitL setting half 19 52).cut tri_1_556 <|
  (fitL setting half 19 52).stop tri_1_557
theorem tri_1_at_309_dead : TriangleDead 52 15 [309] 0 :=
  (fitL setting half 19 52).cut tri_1_558 <|
  (fitL setting half 19 52).cut tri_1_559 <|
  (fitL setting half 19 52).stop tri_1_560
theorem tri_1_at_315_dead : TriangleDead 52 15 [315] 0 :=
  (fitL setting half 19 52).cut tri_1_562 <|
  (fitL setting half 19 52).cut tri_1_563 <|
  (fitL setting half 19 52).stop tri_1_564
theorem tri_1_at_317_second : SecondDead (triangleB 52 15 [317]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_569 <|
  (goodL setting half 19 15 _).cutZ tri_1_570 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_571 <|
  ColdY.none
theorem tri_1_at_317_dead : TriangleDead 52 15 [317] 0 :=
  (fitL setting half 19 52).cut tri_1_566 <|
  (fitL setting half 19 52).cut tri_1_567 <|
  (fitL setting half 19 52).cut tri_1_568 <|
  openL setting tri_1_at_317_second
theorem tri_1_at_323_dead : TriangleDead 52 15 [323] 0 :=
  (fitL setting half 19 52).cut tri_1_573 <|
  (fitL setting half 19 52).cut tri_1_574 <|
  (fitL setting half 19 52).cut tri_1_575 <|
  (fitL setting half 19 52).cut tri_1_576 <|
  (fitL setting half 19 52).stop tri_1_577
theorem tri_1_at_329_second : SecondDead (triangleB 52 15 [329]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_582 <|
  (goodL setting half 19 15 _).cutZ tri_1_583 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_584 <|
  ColdY.none
theorem tri_1_at_329_dead : TriangleDead 52 15 [329] 0 :=
  (fitL setting half 19 52).cut tri_1_579 <|
  (fitL setting half 19 52).cut tri_1_580 <|
  (fitL setting half 19 52).cut tri_1_581 <|
  openL setting tri_1_at_329_second
theorem tri_1_at_330_dead : TriangleDead 52 15 [330] 0 :=
  (fitL setting half 19 52).cut tri_1_585 <|
  (fitL setting half 19 52).cut tri_1_586 <|
  (fitL setting half 19 52).stop tri_1_587
theorem tri_1_at_336_dead : TriangleDead 52 15 [336] 0 :=
  (fitL setting half 19 52).cut tri_1_589 <|
  (fitL setting half 19 52).cut tri_1_590 <|
  (fitL setting half 19 52).stop tri_1_591
theorem tri_1_at_341_dead : TriangleDead 52 15 [341] 0 :=
  (fitL setting half 19 52).cut tri_1_593 <|
  (fitL setting half 19 52).cut tri_1_594 <|
  (fitL setting half 19 52).stop tri_1_595
theorem tri_1_at_343_dead : TriangleDead 52 15 [343] 0 :=
  (fitL setting half 19 52).cut tri_1_597 <|
  (fitL setting half 19 52).cut tri_1_598 <|
  (fitL setting half 19 52).cut tri_1_599 <|
  (fitL setting half 19 52).stop tri_1_600
theorem tri_1_at_345_dead : TriangleDead 52 15 [345] 0 :=
  (fitL setting half 19 52).cut tri_1_602 <|
  (fitL setting half 19 52).cut tri_1_603 <|
  (fitL setting half 19 52).stop tri_1_604
theorem tri_1_at_347_dead : TriangleDead 52 15 [347] 0 :=
  (fitL setting half 19 52).cut tri_1_606 <|
  (fitL setting half 19 52).cut tri_1_607 <|
  (fitL setting half 19 52).stop tri_1_608
theorem tri_1_at_349_dead : TriangleDead 52 15 [349] 0 :=
  (fitL setting half 19 52).cut tri_1_610 <|
  (fitL setting half 19 52).cut tri_1_611 <|
  (fitL setting half 19 52).stop tri_1_612
theorem tri_1_at_354_second : SecondDead (triangleB 52 15 [354]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_617 <|
  (goodL setting half 19 15 _).cutZ tri_1_618 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_619 <|
  ColdY.none
theorem tri_1_at_354_dead : TriangleDead 52 15 [354] 0 :=
  (fitL setting half 19 52).cut tri_1_614 <|
  (fitL setting half 19 52).cut tri_1_615 <|
  (fitL setting half 19 52).cut tri_1_616 <|
  openL setting tri_1_at_354_second
theorem tri_1_at_360_second : SecondDead (triangleB 52 15 [360]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_623 <|
  (goodL setting half 19 15 _).cutZ tri_1_624 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_625 <|
  ColdY.none
theorem tri_1_at_360_dead : TriangleDead 52 15 [360] 0 :=
  (fitL setting half 19 52).cut tri_1_621 <|
  (fitL setting half 19 52).cut tri_1_622 <|
  openL setting tri_1_at_360_second
theorem tri_1_at_361_second : SecondDead (triangleB 52 15 [361]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_629 <|
  (goodL setting half 19 15 _).cutZ tri_1_630 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_631 <|
  ColdY.none
theorem tri_1_at_361_dead : TriangleDead 52 15 [361] 0 :=
  (fitL setting half 19 52).cut tri_1_626 <|
  (fitL setting half 19 52).cut tri_1_627 <|
  (fitL setting half 19 52).cut tri_1_628 <|
  openL setting tri_1_at_361_second
theorem tri_1_at_367_second : SecondDead (triangleB 52 15 [367]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_635 <|
  (goodL setting half 19 15 _).cutZ tri_1_636 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_637 <|
  ColdY.none
theorem tri_1_at_367_dead : TriangleDead 52 15 [367] 0 :=
  (fitL setting half 19 52).cut tri_1_633 <|
  (fitL setting half 19 52).cut tri_1_634 <|
  openL setting tri_1_at_367_second
theorem tri_1_at_373_second : SecondDead (triangleB 52 15 [373]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_641 <|
  (goodL setting half 19 15 _).cutZ tri_1_642 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_643 <|
  ColdY.none
theorem tri_1_at_373_dead : TriangleDead 52 15 [373] 0 :=
  (fitL setting half 19 52).cut tri_1_639 <|
  (fitL setting half 19 52).cut tri_1_640 <|
  openL setting tri_1_at_373_second
theorem tri_1_at_375_dead : TriangleDead 52 15 [375] 0 :=
  (fitL setting half 19 52).cut tri_1_645 <|
  (fitL setting half 19 52).cut tri_1_646 <|
  (fitL setting half 19 52).stop tri_1_647
theorem tri_1_at_381_second : SecondDead (triangleB 52 15 [381]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_652 <|
  (goodL setting half 19 15 _).cutZ tri_1_653 <|
  (goodL setting half 19 15 _).cutZ tri_1_654 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_655 <|
  ColdY.none
theorem tri_1_at_381_dead : TriangleDead 52 15 [381] 0 :=
  (fitL setting half 19 52).cut tri_1_649 <|
  (fitL setting half 19 52).cut tri_1_650 <|
  (fitL setting half 19 52).cut tri_1_651 <|
  openL setting tri_1_at_381_second
theorem tri_1_at_382_second : SecondDead (triangleB 52 15 [382]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_659 <|
  (goodL setting half 19 15 _).cutZ tri_1_660 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_661 <|
  ColdY.none
theorem tri_1_at_382_dead : TriangleDead 52 15 [382] 0 :=
  (fitL setting half 19 52).cut tri_1_656 <|
  (fitL setting half 19 52).cut tri_1_657 <|
  (fitL setting half 19 52).cut tri_1_658 <|
  openL setting tri_1_at_382_second
theorem tri_1_at_393_dead : TriangleDead 52 15 [393] 0 :=
  (fitL setting half 19 52).cut tri_1_663 <|
  (fitL setting half 19 52).cut tri_1_664 <|
  (fitL setting half 19 52).stop tri_1_665
theorem tri_1_at_395_dead : TriangleDead 52 15 [395] 0 :=
  (fitL setting half 19 52).cut tri_1_667 <|
  (fitL setting half 19 52).stop tri_1_668
theorem tri_1_at_400_dead : TriangleDead 52 15 [400] 0 :=
  (fitL setting half 19 52).cut tri_1_670 <|
  (fitL setting half 19 52).cut tri_1_671 <|
  (fitL setting half 19 52).stop tri_1_672
theorem tri_1_at_412_dead : TriangleDead 52 15 [412] 0 :=
  (fitL setting half 19 52).cut tri_1_674 <|
  (fitL setting half 19 52).cut tri_1_675 <|
  (fitL setting half 19 52).stop tri_1_676
theorem tri_1_at_422_second : SecondDead (triangleB 52 15 [422]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_681 <|
  (goodL setting half 19 15 _).cutZ tri_1_682 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_683 <|
  ColdY.none
theorem tri_1_at_422_dead : TriangleDead 52 15 [422] 0 :=
  (fitL setting half 19 52).cut tri_1_678 <|
  (fitL setting half 19 52).cut tri_1_679 <|
  (fitL setting half 19 52).cut tri_1_680 <|
  openL setting tri_1_at_422_second
theorem tri_1_at_424_dead : TriangleDead 52 15 [424] 0 :=
  (fitL setting half 19 52).cut tri_1_685 <|
  (fitL setting half 19 52).stop tri_1_686
theorem tri_1_at_427_dead : TriangleDead 52 15 [427] 0 :=
  (fitL setting half 19 52).cut tri_1_688 <|
  (fitL setting half 19 52).cut tri_1_689 <|
  (fitL setting half 19 52).stop tri_1_690
theorem tri_1_at_431_dead : TriangleDead 52 15 [431] 0 :=
  (fitL setting half 19 52).cut tri_1_692 <|
  (fitL setting half 19 52).cut tri_1_693 <|
  (fitL setting half 19 52).stop tri_1_694
theorem tri_1_at_443_dead : TriangleDead 52 15 [443] 0 :=
  (fitL setting half 19 52).cut tri_1_696 <|
  (fitL setting half 19 52).stop tri_1_697
theorem tri_1_at_444_dead : TriangleDead 52 15 [444] 0 :=
  (fitL setting half 19 52).cut tri_1_698 <|
  (fitL setting half 19 52).stop tri_1_699
theorem tri_1_at_445_dead : TriangleDead 52 15 [445] 0 :=
  (fitL setting half 19 52).cut tri_1_700 <|
  (fitL setting half 19 52).stop tri_1_701
theorem tri_1_at_447_dead : TriangleDead 52 15 [447] 0 :=
  (fitL setting half 19 52).cut tri_1_703 <|
  (fitL setting half 19 52).cut tri_1_704 <|
  (fitL setting half 19 52).stop tri_1_705
theorem tri_1_at_452_dead : TriangleDead 52 15 [452] 0 :=
  (fitL setting half 19 52).cut tri_1_707 <|
  (fitL setting half 19 52).cut tri_1_708 <|
  (fitL setting half 19 52).stop tri_1_709
theorem tri_1_at_461_dead : TriangleDead 52 15 [461] 0 :=
  (fitL setting half 19 52).cut tri_1_711 <|
  (fitL setting half 19 52).stop tri_1_712
theorem tri_1_at_476_dead : TriangleDead 52 15 [476] 0 :=
  (fitL setting half 19 52).cut tri_1_714 <|
  (fitL setting half 19 52).stop tri_1_715
theorem tri_1_at_492_dead : TriangleDead 52 15 [492] 0 :=
  (fitL setting half 19 52).cut tri_1_717 <|
  (fitL setting half 19 52).stop tri_1_718
theorem tri_1_at_495_dead : TriangleDead 52 15 [495] 0 :=
  (fitL setting half 19 52).cut tri_1_720 <|
  (fitL setting half 19 52).stop tri_1_721
theorem tri_1_at_496_second : SecondDead (triangleB 52 15 [496]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_724 <|
  (goodL setting half 19 15 _).cutZ tri_1_725 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_726 <|
  ColdY.none
theorem tri_1_at_496_dead : TriangleDead 52 15 [496] 0 :=
  (fitL setting half 19 52).cut tri_1_722 <|
  (fitL setting half 19 52).cut tri_1_723 <|
  openL setting tri_1_at_496_second
theorem tri_1_at_497_dead : TriangleDead 52 15 [497] 0 :=
  (fitL setting half 19 52).cut tri_1_727 <|
  (fitL setting half 19 52).cut tri_1_728 <|
  (fitL setting half 19 52).stop tri_1_729
theorem tri_1_at_499_dead : TriangleDead 52 15 [499] 0 :=
  (fitL setting half 19 52).cut tri_1_731 <|
  (fitL setting half 19 52).stop tri_1_732
theorem tri_1_at_504_dead : TriangleDead 52 15 [504] 0 :=
  (fitL setting half 19 52).cut tri_1_734 <|
  (fitL setting half 19 52).cut tri_1_735 <|
  (fitL setting half 19 52).stop tri_1_736
theorem tri_1_at_505_dead : TriangleDead 52 15 [505] 0 :=
  (fitL setting half 19 52).cut tri_1_737 <|
  (fitL setting half 19 52).stop tri_1_738
theorem tri_1_at_521_dead : TriangleDead 52 15 [521] 0 :=
  (fitL setting half 19 52).cut tri_1_740 <|
  (fitL setting half 19 52).cut tri_1_741 <|
  (fitL setting half 19 52).stop tri_1_742
theorem tri_1_at_524_dead : TriangleDead 52 15 [524] 0 :=
  (fitL setting half 19 52).cut tri_1_744 <|
  (fitL setting half 19 52).stop tri_1_745
theorem tri_1_at_528_second : SecondDead (triangleB 52 15 [528]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_749 <|
  (goodL setting half 19 15 _).cutZ tri_1_750 <|
  (goodL setting half 19 15 _).cutZ tri_1_751 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_752 <|
  ColdY.none
theorem tri_1_at_528_dead : TriangleDead 52 15 [528] 0 :=
  (fitL setting half 19 52).cut tri_1_747 <|
  (fitL setting half 19 52).cut tri_1_748 <|
  openL setting tri_1_at_528_second
theorem tri_1_at_532_dead : TriangleDead 52 15 [532] 0 :=
  (fitL setting half 19 52).cut tri_1_754 <|
  (fitL setting half 19 52).stop tri_1_755
theorem tri_1_at_543_dead : TriangleDead 52 15 [543] 0 :=
  (fitL setting half 19 52).cut tri_1_757 <|
  (fitL setting half 19 52).stop tri_1_758
theorem tri_1_at_544_dead : TriangleDead 52 15 [544] 0 :=
  (fitL setting half 19 52).cut tri_1_759 <|
  (fitL setting half 19 52).stop tri_1_760
theorem tri_1_at_551_dead : TriangleDead 52 15 [551] 0 :=
  (fitL setting half 19 52).cut tri_1_762 <|
  (fitL setting half 19 52).stop tri_1_763
theorem tri_1_at_552_dead : TriangleDead 52 15 [552] 0 :=
  (fitL setting half 19 52).cut tri_1_764 <|
  (fitL setting half 19 52).stop tri_1_765
theorem tri_1_at_556_second : SecondDead (triangleB 52 15 [556]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_769 <|
  (goodL setting half 19 15 _).cutZ tri_1_770 <|
  (goodL setting half 19 15 _).cutZ tri_1_771 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_772 <|
  ColdY.none
theorem tri_1_at_556_dead : TriangleDead 52 15 [556] 0 :=
  (fitL setting half 19 52).cut tri_1_767 <|
  (fitL setting half 19 52).cut tri_1_768 <|
  openL setting tri_1_at_556_second
theorem tri_1_at_557_dead : TriangleDead 52 15 [557] 0 :=
  (fitL setting half 19 52).cut tri_1_773 <|
  (fitL setting half 19 52).stop tri_1_774
theorem tri_1_at_560_second : SecondDead (triangleB 52 15 [560]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_778 <|
  (goodL setting half 19 15 _).cutZ tri_1_779 <|
  (goodL setting half 19 15 _).cutZ tri_1_780 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_781 <|
  ColdY.none
theorem tri_1_at_560_dead : TriangleDead 52 15 [560] 0 :=
  (fitL setting half 19 52).cut tri_1_776 <|
  (fitL setting half 19 52).cut tri_1_777 <|
  openL setting tri_1_at_560_second
theorem tri_1_at_561_dead : TriangleDead 52 15 [561] 0 :=
  (fitL setting half 19 52).cut tri_1_782 <|
  (fitL setting half 19 52).stop tri_1_783
theorem tri_1_at_579_second : SecondDead (triangleB 52 15 [579]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_786 <|
  (goodL setting half 19 15 _).cutZ tri_1_787 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_788 <|
  ColdY.none
theorem tri_1_at_579_dead : TriangleDead 52 15 [579] 0 :=
  (fitL setting half 19 52).cut tri_1_785 <|
  openL setting tri_1_at_579_second
theorem tri_1_at_584_second : SecondDead (triangleB 52 15 [584]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_791 <|
  (goodL setting half 19 15 _).cutZ tri_1_792 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_793 <|
  ColdY.none
theorem tri_1_at_584_dead : TriangleDead 52 15 [584] 0 :=
  (fitL setting half 19 52).cut tri_1_790 <|
  openL setting tri_1_at_584_second
theorem tri_1_at_586_dead : TriangleDead 52 15 [586] 0 :=
  (fitL setting half 19 52).cut tri_1_795 <|
  (fitL setting half 19 52).stop tri_1_796
theorem tri_1_at_590_dead : TriangleDead 52 15 [590] 0 :=
  (fitL setting half 19 52).cut tri_1_798 <|
  (fitL setting half 19 52).stop tri_1_799
theorem tri_1_at_597_second : SecondDead (triangleB 52 15 [597]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_802 <|
  (goodL setting half 19 15 _).cutZ tri_1_803 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_804 <|
  ColdY.none
theorem tri_1_at_597_dead : TriangleDead 52 15 [597] 0 :=
  (fitL setting half 19 52).cut tri_1_801 <|
  openL setting tri_1_at_597_second
theorem tri_1_at_600_second : SecondDead (triangleB 52 15 [600]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_807 <|
  (goodL setting half 19 15 _).cutZ tri_1_808 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_809 <|
  ColdY.none
theorem tri_1_at_600_dead : TriangleDead 52 15 [600] 0 :=
  (fitL setting half 19 52).cut tri_1_806 <|
  openL setting tri_1_at_600_second
theorem tri_1_at_611_second : SecondDead (triangleB 52 15 [611]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_813 <|
  (goodL setting half 19 15 _).cutZ tri_1_814 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_815 <|
  ColdY.none
theorem tri_1_at_611_dead : TriangleDead 52 15 [611] 0 :=
  (fitL setting half 19 52).cut tri_1_812 <|
  openL setting tri_1_at_611_second
theorem tri_1_at_617_dead : TriangleDead 52 15 [617] 0 :=
  (fitL setting half 19 52).cut tri_1_818 <|
  (fitL setting half 19 52).stop tri_1_819
theorem tri_1_at_620_second : SecondDead (triangleB 52 15 [620]) 15 [] 0 :=
  (goodL setting half 19 15 _).cutZ tri_1_822 <|
  (goodL setting half 19 15 _).cutZ tri_1_823 <|
  Cold.open <|
  (goodL setting half 19 15 _).cutY tri_1_824 <|
  ColdY.none
theorem tri_1_at_620_dead : TriangleDead 52 15 [620] 0 :=
  (fitL setting half 19 52).cut tri_1_821 <|
  openL setting tri_1_at_620_second
theorem tri_1_second : SecondDead (triangleB 52 16 []) 16 [] 0 :=
  (goodL setting half 19 16 _).cutZ tri_1_828 <|
  (goodL setting half 19 16 _).cutZ tri_1_829 <|
  (goodL setting half 19 16 _).cutZ tri_1_830 <|
  (goodL setting half 19 16 _).cutZ tri_1_831 <|
  (goodL setting half 19 16 _).cutZ tri_1_832 <|
  (goodL setting half 19 16 _).cutZ tri_1_833 <|
  (goodL setting half 19 16 _).cutZ tri_1_834 <|
  (goodL setting half 19 16 _).cutZ tri_1_835 <|
  (goodL setting half 19 16 _).cutZ tri_1_836 <|
  (goodL setting half 19 16 _).cutZ tri_1_837 <|
  (goodL setting half 19 16 _).cutZ tri_1_838 <|
  (goodL setting half 19 16 _).cutZ tri_1_839 <|
  (goodL setting half 19 16 _).cutZ tri_1_840 <|
  (goodL setting half 19 16 _).cutZ tri_1_841 <|
  (goodL setting half 19 16 _).cutZ tri_1_842 <|
  (goodL setting half 19 16 _).cutZ tri_1_843 <|
  (goodL setting half 19 16 _).cutZ tri_1_844 <|
  (goodL setting half 19 16 _).cutZ tri_1_845 <|
  (goodL setting half 19 16 _).cutZ tri_1_846 <|
  (goodL setting half 19 16 _).cutZ tri_1_847 <|
  (goodL setting half 19 16 _).cutZ tri_1_848 <|
  (goodL setting half 19 16 _).cutZ tri_1_849 <|
  (goodL setting half 19 16 _).cutZ tri_1_850 <|
  (goodL setting half 19 16 _).cutZ tri_1_851 <|
  (goodL setting half 19 16 _).cutZ tri_1_852 <|
  (goodL setting half 19 16 _).cutZ tri_1_853 <|
  (goodL setting half 19 16 _).cutZ tri_1_854 <|
  (goodL setting half 19 16 _).cutZ tri_1_855 <|
  (goodL setting half 19 16 _).cutZ tri_1_856 <|
  (goodL setting half 19 16 _).cutZ tri_1_857 <|
  (goodL setting half 19 16 _).cutZ tri_1_858 <|
  (goodL setting half 19 16 _).cutZ tri_1_859 <|
  (goodL setting half 19 16 _).cutZ tri_1_860 <|
  (goodL setting half 19 16 _).cutZ tri_1_861 <|
  (goodL setting half 19 16 _).cutZ tri_1_862 <|
  (goodL setting half 19 16 _).cutZ tri_1_863 <|
  (goodL setting half 19 16 _).cutZ tri_1_864 <|
  (goodL setting half 19 16 _).cutZ tri_1_865 <|
  (goodL setting half 19 16 _).cutZ tri_1_866 <|
  (goodL setting half 19 16 _).cutZ tri_1_867 <|
  (goodL setting half 19 16 _).cutZ tri_1_868 <|
  (goodL setting half 19 16 _).cutZ tri_1_869 <|
  (goodL setting half 19 16 _).cutZ tri_1_870 <|
  (goodL setting half 19 16 _).cutZ tri_1_871 <|
  (goodL setting half 19 16 _).cutZ tri_1_872 <|
  (goodL setting half 19 16 _).cutZ tri_1_873 <|
  (goodL setting half 19 16 _).cutZ tri_1_874 <|
  (goodL setting half 19 16 _).cutZ tri_1_875 <|
  (goodL setting half 19 16 _).cutZ tri_1_876 <|
  (goodL setting half 19 16 _).cutZ tri_1_877 <|
  (goodL setting half 19 16 _).cutZ tri_1_878 <|
  (goodL setting half 19 16 _).cutZ tri_1_879 <|
  (goodL setting half 19 16 _).cutZ tri_1_880 <|
  (goodL setting half 19 16 _).cutZ tri_1_881 <|
  (goodL setting half 19 16 _).cutZ tri_1_882 <|
  (goodL setting half 19 16 _).cutZ tri_1_883 <|
  (goodL setting half 19 16 _).cutZ tri_1_884 <|
  Cold.open <|
  (goodL setting half 19 16 _).cutY tri_1_885 <|
  (goodL setting half 19 16 _).cutY tri_1_886 <|
  (goodL setting half 19 16 _).cutY tri_1_887 <|
  (goodL setting half 19 16 _).cutY tri_1_888 <|
  (goodL setting half 19 16 _).cutY tri_1_889 <|
  (goodL setting half 19 16 _).cutY tri_1_890 <|
  (goodL setting half 19 16 _).cutY tri_1_891 <|
  (goodL setting half 19 16 _).cutY tri_1_892 <|
  (goodL setting half 19 16 _).cutY tri_1_893 <|
  (goodL setting half 19 16 _).cutY tri_1_894 <|
  (goodL setting half 19 16 _).cutY tri_1_895 <|
  (goodL setting half 19 16 _).cutY tri_1_896 <|
  (goodL setting half 19 16 _).cutY tri_1_897 <|
  (goodL setting half 19 16 _).cutY tri_1_898 <|
  ColdY.none
theorem tri_1 : TriangleDead 52 16 [] 0 :=
  (fitL setting half 19 52).cut tri_1_1 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_4_dead <|
  (fitL setting half 19 52).cut tri_1_12 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_8_dead <|
  (fitL setting half 19 52).cut tri_1_24 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_11_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_12_dead <|
  (fitL setting half 19 52).cut tri_1_51 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_15_dead <|
  (fitL setting half 19 52).cut tri_1_61 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_17_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_18_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_19_dead <|
  (fitL setting half 19 52).cut tri_1_88 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_25_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_26_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_27_dead <|
  (fitL setting half 19 52).cut tri_1_114 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_33_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_34_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_35_dead <|
  (fitL setting half 19 52).cut tri_1_139 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_37_dead <|
  (fitL setting half 19 52).cut tri_1_152 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_40_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_41_dead <|
  (fitL setting half 19 52).cut tri_1_169 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_44_dead <|
  (fitL setting half 19 52).cut tri_1_176 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_48_dead <|
  (fitL setting half 19 52).cut tri_1_188 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_54_dead <|
  (fitL setting half 19 52).cut tri_1_194 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_63_dead <|
  (fitL setting half 19 52).cut tri_1_201 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_67_dead <|
  (fitL setting half 19 52).cut tri_1_214 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_70_dead <|
  (fitL setting half 19 52).cut tri_1_222 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_73_dead <|
  (fitL setting half 19 52).cut tri_1_232 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_77_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_78_dead <|
  (fitL setting half 19 52).cut tri_1_244 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_86_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_87_dead <|
  (fitL setting half 19 52).cut tri_1_263 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_90_dead <|
  (fitL setting half 19 52).cut tri_1_271 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_92_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_93_dead <|
  (fitL setting half 19 52).cut tri_1_292 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_96_dead <|
  (fitL setting half 19 52).cut tri_1_302 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_100_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_101_dead <|
  (fitL setting half 19 52).cut tri_1_318 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_104_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_105_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_106_dead <|
  (fitL setting half 19 52).cut tri_1_335 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_111_dead <|
  (fitL setting half 19 52).cut tri_1_340 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_122_dead <|
  (fitL setting half 19 52).cut tri_1_345 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_129_dead <|
  (fitL setting half 19 52).cut tri_1_352 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_131_dead <|
  (fitL setting half 19 52).cut tri_1_362 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_133_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_134_dead <|
  (fitL setting half 19 52).cut tri_1_374 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_138_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_139_dead <|
  (fitL setting half 19 52).cut tri_1_383 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_142_dead <|
  (fitL setting half 19 52).cut tri_1_394 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_146_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_147_dead <|
  (fitL setting half 19 52).cut tri_1_404 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_158_dead <|
  (fitL setting half 19 52).cut tri_1_409 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_162_dead <|
  (fitL setting half 19 52).cut tri_1_414 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_166_dead <|
  (fitL setting half 19 52).cut tri_1_423 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_169_dead <|
  (fitL setting half 19 52).cut tri_1_431 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_182_dead <|
  (fitL setting half 19 52).cut tri_1_441 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_185_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_186_dead <|
  (fitL setting half 19 52).cut tri_1_456 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_191_dead <|
  (fitL setting half 19 52).cut tri_1_462 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_193_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_194_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_195_dead <|
  (fitL setting half 19 52).cut tri_1_478 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_198_dead <|
  (fitL setting half 19 52).cut tri_1_482 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_214_dead <|
  (fitL setting half 19 52).cut tri_1_488 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_229_dead <|
  (fitL setting half 19 52).cut tri_1_493 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_238_dead <|
  (fitL setting half 19 52).cut tri_1_498 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_243_dead <|
  (fitL setting half 19 52).cut tri_1_503 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_245_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_246_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_247_dead <|
  (fitL setting half 19 52).cut tri_1_515 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_259_dead <|
  (fitL setting half 19 52).cut tri_1_520 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_263_dead <|
  (fitL setting half 19 52).cut tri_1_525 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_266_dead <|
  (fitL setting half 19 52).cut tri_1_531 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_278_dead <|
  (fitL setting half 19 52).cut tri_1_536 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_290_dead <|
  (fitL setting half 19 52).cut tri_1_542 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_295_dead <|
  (fitL setting half 19 52).cut tri_1_550 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_297_dead <|
  (fitL setting half 19 52).cut tri_1_554 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_308_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_309_dead <|
  (fitL setting half 19 52).cut tri_1_561 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_315_dead <|
  (fitL setting half 19 52).cut tri_1_565 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_317_dead <|
  (fitL setting half 19 52).cut tri_1_572 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_323_dead <|
  (fitL setting half 19 52).cut tri_1_578 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_329_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_330_dead <|
  (fitL setting half 19 52).cut tri_1_588 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_336_dead <|
  (fitL setting half 19 52).cut tri_1_592 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_341_dead <|
  (fitL setting half 19 52).cut tri_1_596 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_343_dead <|
  (fitL setting half 19 52).cut tri_1_601 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_345_dead <|
  (fitL setting half 19 52).cut tri_1_605 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_347_dead <|
  (fitL setting half 19 52).cut tri_1_609 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_349_dead <|
  (fitL setting half 19 52).cut tri_1_613 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_354_dead <|
  (fitL setting half 19 52).cut tri_1_620 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_360_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_361_dead <|
  (fitL setting half 19 52).cut tri_1_632 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_367_dead <|
  (fitL setting half 19 52).cut tri_1_638 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_373_dead <|
  (fitL setting half 19 52).cut tri_1_644 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_375_dead <|
  (fitL setting half 19 52).cut tri_1_648 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_381_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_382_dead <|
  (fitL setting half 19 52).cut tri_1_662 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_393_dead <|
  (fitL setting half 19 52).cut tri_1_666 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_395_dead <|
  (fitL setting half 19 52).cut tri_1_669 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_400_dead <|
  (fitL setting half 19 52).cut tri_1_673 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_412_dead <|
  (fitL setting half 19 52).cut tri_1_677 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_422_dead <|
  (fitL setting half 19 52).cut tri_1_684 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_424_dead <|
  (fitL setting half 19 52).cut tri_1_687 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_427_dead <|
  (fitL setting half 19 52).cut tri_1_691 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_431_dead <|
  (fitL setting half 19 52).cut tri_1_695 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_443_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_444_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_445_dead <|
  (fitL setting half 19 52).cut tri_1_702 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_447_dead <|
  (fitL setting half 19 52).cut tri_1_706 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_452_dead <|
  (fitL setting half 19 52).cut tri_1_710 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_461_dead <|
  (fitL setting half 19 52).cut tri_1_713 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_476_dead <|
  (fitL setting half 19 52).cut tri_1_716 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_492_dead <|
  (fitL setting half 19 52).cut tri_1_719 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_495_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_496_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_497_dead <|
  (fitL setting half 19 52).cut tri_1_730 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_499_dead <|
  (fitL setting half 19 52).cut tri_1_733 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_504_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_505_dead <|
  (fitL setting half 19 52).cut tri_1_739 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_521_dead <|
  (fitL setting half 19 52).cut tri_1_743 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_524_dead <|
  (fitL setting half 19 52).cut tri_1_746 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_528_dead <|
  (fitL setting half 19 52).cut tri_1_753 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_532_dead <|
  (fitL setting half 19 52).cut tri_1_756 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_543_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_544_dead <|
  (fitL setting half 19 52).cut tri_1_761 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_551_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_552_dead <|
  (fitL setting half 19 52).cut tri_1_766 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_556_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_557_dead <|
  (fitL setting half 19 52).cut tri_1_775 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_560_dead <|
  (fitL setting half 19 52).point (path := []) tri_1_at_561_dead <|
  (fitL setting half 19 52).cut tri_1_784 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_579_dead <|
  (fitL setting half 19 52).cut tri_1_789 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_584_dead <|
  (fitL setting half 19 52).cut tri_1_794 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_586_dead <|
  (fitL setting half 19 52).cut tri_1_797 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_590_dead <|
  (fitL setting half 19 52).cut tri_1_800 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_597_dead <|
  (fitL setting half 19 52).cut tri_1_805 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_600_dead <|
  (fitL setting half 19 52).cut tri_1_810 <|
  (fitL setting half 19 52).cut tri_1_811 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_611_dead <|
  (fitL setting half 19 52).cut tri_1_816 <|
  (fitL setting half 19 52).cut tri_1_817 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_617_dead <|
  (fitL setting half 19 52).cut tri_1_820 <|
  (fitL setting half 19 52).point (path := []) tri_1_at_620_dead <|
  (fitL setting half 19 52).cut tri_1_825 <|
  (fitL setting half 19 52).cut tri_1_826 <|
  (fitL setting half 19 52).cut tri_1_827 <|
  openL setting tri_1_second

end Copies.Q1277
