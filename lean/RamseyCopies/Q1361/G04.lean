/- q = 1361: the pieces put together, part 4 of 15. -/
import RamseyCopies.Q1361.S025
import RamseyCopies.Q1361.S026
import RamseyCopies.Q1361.S027
import RamseyCopies.Q1361.S028
import RamseyCopies.Q1361.S029
import RamseyCopies.Q1361.S030

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 269 steps

theorem tri_3_at_4_second : SecondDead (triangleB 194 14 [4]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_17 <|
  (goodL setting half 18 14 _).cutZ tri_3_18 <|
  (goodL setting half 18 14 _).cutZ tri_3_19 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_20 <|
  ColdY.none
theorem tri_3_at_4_dead : TriangleDead 194 14 [4] 0 :=
  (fitL setting half 18 194).cut tri_3_2 <|
  (fitL setting half 18 194).cut tri_3_3 <|
  (fitL setting half 18 194).cut tri_3_4 <|
  (fitL setting half 18 194).cut tri_3_5 <|
  (fitL setting half 18 194).cut tri_3_6 <|
  (fitL setting half 18 194).cut tri_3_7 <|
  (fitL setting half 18 194).cut tri_3_8 <|
  (fitL setting half 18 194).cut tri_3_9 <|
  (fitL setting half 18 194).cut tri_3_10 <|
  (fitL setting half 18 194).cut tri_3_11 <|
  (fitL setting half 18 194).cut tri_3_12 <|
  (fitL setting half 18 194).cut tri_3_13 <|
  (fitL setting half 18 194).cut tri_3_14 <|
  (fitL setting half 18 194).cut tri_3_15 <|
  (fitL setting half 18 194).cut tri_3_16 <|
  openL setting tri_3_at_4_second
theorem tri_3_at_6_second : SecondDead (triangleB 194 14 [6]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_36 <|
  (goodL setting half 18 14 _).cutZ tri_3_37 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_38 <|
  ColdY.none
theorem tri_3_at_6_dead : TriangleDead 194 14 [6] 0 :=
  (fitL setting half 18 194).cut tri_3_22 <|
  (fitL setting half 18 194).cut tri_3_23 <|
  (fitL setting half 18 194).cut tri_3_24 <|
  (fitL setting half 18 194).cut tri_3_25 <|
  (fitL setting half 18 194).cut tri_3_26 <|
  (fitL setting half 18 194).cut tri_3_27 <|
  (fitL setting half 18 194).cut tri_3_28 <|
  (fitL setting half 18 194).cut tri_3_29 <|
  (fitL setting half 18 194).cut tri_3_30 <|
  (fitL setting half 18 194).cut tri_3_31 <|
  (fitL setting half 18 194).cut tri_3_32 <|
  (fitL setting half 18 194).cut tri_3_33 <|
  (fitL setting half 18 194).cut tri_3_34 <|
  (fitL setting half 18 194).cut tri_3_35 <|
  openL setting tri_3_at_6_second
theorem tri_3_at_10_second : SecondDead (triangleB 194 14 [10]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_52 <|
  (goodL setting half 18 14 _).cutZ tri_3_53 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_54 <|
  ColdY.none
theorem tri_3_at_10_dead : TriangleDead 194 14 [10] 0 :=
  (fitL setting half 18 194).cut tri_3_40 <|
  (fitL setting half 18 194).cut tri_3_41 <|
  (fitL setting half 18 194).cut tri_3_42 <|
  (fitL setting half 18 194).cut tri_3_43 <|
  (fitL setting half 18 194).cut tri_3_44 <|
  (fitL setting half 18 194).cut tri_3_45 <|
  (fitL setting half 18 194).cut tri_3_46 <|
  (fitL setting half 18 194).cut tri_3_47 <|
  (fitL setting half 18 194).cut tri_3_48 <|
  (fitL setting half 18 194).cut tri_3_49 <|
  (fitL setting half 18 194).cut tri_3_50 <|
  (fitL setting half 18 194).cut tri_3_51 <|
  openL setting tri_3_at_10_second
theorem tri_3_at_12_second : SecondDead (triangleB 194 14 [12]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_65 <|
  (goodL setting half 18 14 _).cutZ tri_3_66 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_67 <|
  ColdY.none
theorem tri_3_at_12_dead : TriangleDead 194 14 [12] 0 :=
  (fitL setting half 18 194).cut tri_3_56 <|
  (fitL setting half 18 194).cut tri_3_57 <|
  (fitL setting half 18 194).cut tri_3_58 <|
  (fitL setting half 18 194).cut tri_3_59 <|
  (fitL setting half 18 194).cut tri_3_60 <|
  (fitL setting half 18 194).cut tri_3_61 <|
  (fitL setting half 18 194).cut tri_3_62 <|
  (fitL setting half 18 194).cut tri_3_63 <|
  (fitL setting half 18 194).cut tri_3_64 <|
  openL setting tri_3_at_12_second
theorem tri_3_at_14_second : SecondDead (triangleB 194 14 [14]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_80 <|
  (goodL setting half 18 14 _).cutZ tri_3_81 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_82 <|
  ColdY.none
theorem tri_3_at_14_dead : TriangleDead 194 14 [14] 0 :=
  (fitL setting half 18 194).cut tri_3_69 <|
  (fitL setting half 18 194).cut tri_3_70 <|
  (fitL setting half 18 194).cut tri_3_71 <|
  (fitL setting half 18 194).cut tri_3_72 <|
  (fitL setting half 18 194).cut tri_3_73 <|
  (fitL setting half 18 194).cut tri_3_74 <|
  (fitL setting half 18 194).cut tri_3_75 <|
  (fitL setting half 18 194).cut tri_3_76 <|
  (fitL setting half 18 194).cut tri_3_77 <|
  (fitL setting half 18 194).cut tri_3_78 <|
  (fitL setting half 18 194).cut tri_3_79 <|
  openL setting tri_3_at_14_second
theorem tri_3_at_15_second : SecondDead (triangleB 194 14 [15]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_92 <|
  (goodL setting half 18 14 _).cutZ tri_3_93 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_94 <|
  ColdY.none
theorem tri_3_at_15_dead : TriangleDead 194 14 [15] 0 :=
  (fitL setting half 18 194).cut tri_3_83 <|
  (fitL setting half 18 194).cut tri_3_84 <|
  (fitL setting half 18 194).cut tri_3_85 <|
  (fitL setting half 18 194).cut tri_3_86 <|
  (fitL setting half 18 194).cut tri_3_87 <|
  (fitL setting half 18 194).cut tri_3_88 <|
  (fitL setting half 18 194).cut tri_3_89 <|
  (fitL setting half 18 194).cut tri_3_90 <|
  (fitL setting half 18 194).cut tri_3_91 <|
  openL setting tri_3_at_15_second
theorem tri_3_at_25_dead : TriangleDead 194 14 [25] 0 :=
  (fitL setting half 18 194).cut tri_3_96 <|
  (fitL setting half 18 194).cut tri_3_97 <|
  (fitL setting half 18 194).cut tri_3_98 <|
  (fitL setting half 18 194).cut tri_3_99 <|
  (fitL setting half 18 194).cut tri_3_100 <|
  (fitL setting half 18 194).cut tri_3_101 <|
  (fitL setting half 18 194).stop tri_3_102
theorem tri_3_at_29_second : SecondDead (triangleB 194 14 [29]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_116 <|
  (goodL setting half 18 14 _).cutZ tri_3_117 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_118 <|
  ColdY.none
theorem tri_3_at_29_dead : TriangleDead 194 14 [29] 0 :=
  (fitL setting half 18 194).cut tri_3_104 <|
  (fitL setting half 18 194).cut tri_3_105 <|
  (fitL setting half 18 194).cut tri_3_106 <|
  (fitL setting half 18 194).cut tri_3_107 <|
  (fitL setting half 18 194).cut tri_3_108 <|
  (fitL setting half 18 194).cut tri_3_109 <|
  (fitL setting half 18 194).cut tri_3_110 <|
  (fitL setting half 18 194).cut tri_3_111 <|
  (fitL setting half 18 194).cut tri_3_112 <|
  (fitL setting half 18 194).cut tri_3_113 <|
  (fitL setting half 18 194).cut tri_3_114 <|
  (fitL setting half 18 194).cut tri_3_115 <|
  openL setting tri_3_at_29_second
theorem tri_3_at_31_second : SecondDead (triangleB 194 14 [31]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_135 <|
  (goodL setting half 18 14 _).cutZ tri_3_136 <|
  (goodL setting half 18 14 _).cutZ tri_3_137 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_138 <|
  ColdY.none
theorem tri_3_at_31_dead : TriangleDead 194 14 [31] 0 :=
  (fitL setting half 18 194).cut tri_3_120 <|
  (fitL setting half 18 194).cut tri_3_121 <|
  (fitL setting half 18 194).cut tri_3_122 <|
  (fitL setting half 18 194).cut tri_3_123 <|
  (fitL setting half 18 194).cut tri_3_124 <|
  (fitL setting half 18 194).cut tri_3_125 <|
  (fitL setting half 18 194).cut tri_3_126 <|
  (fitL setting half 18 194).cut tri_3_127 <|
  (fitL setting half 18 194).cut tri_3_128 <|
  (fitL setting half 18 194).cut tri_3_129 <|
  (fitL setting half 18 194).cut tri_3_130 <|
  (fitL setting half 18 194).cut tri_3_131 <|
  (fitL setting half 18 194).cut tri_3_132 <|
  (fitL setting half 18 194).cut tri_3_133 <|
  (fitL setting half 18 194).cut tri_3_134 <|
  openL setting tri_3_at_31_second
theorem tri_3_at_35_second : SecondDead (triangleB 194 14 [35]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_153 <|
  (goodL setting half 18 14 _).cutZ tri_3_154 <|
  (goodL setting half 18 14 _).cutZ tri_3_155 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_156 <|
  ColdY.none
theorem tri_3_at_35_dead : TriangleDead 194 14 [35] 0 :=
  (fitL setting half 18 194).cut tri_3_140 <|
  (fitL setting half 18 194).cut tri_3_141 <|
  (fitL setting half 18 194).cut tri_3_142 <|
  (fitL setting half 18 194).cut tri_3_143 <|
  (fitL setting half 18 194).cut tri_3_144 <|
  (fitL setting half 18 194).cut tri_3_145 <|
  (fitL setting half 18 194).cut tri_3_146 <|
  (fitL setting half 18 194).cut tri_3_147 <|
  (fitL setting half 18 194).cut tri_3_148 <|
  (fitL setting half 18 194).cut tri_3_149 <|
  (fitL setting half 18 194).cut tri_3_150 <|
  (fitL setting half 18 194).cut tri_3_151 <|
  (fitL setting half 18 194).cut tri_3_152 <|
  openL setting tri_3_at_35_second
theorem tri_3_at_38_second : SecondDead (triangleB 194 14 [38]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_169 <|
  (goodL setting half 18 14 _).cutZ tri_3_170 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_171 <|
  ColdY.none
theorem tri_3_at_38_dead : TriangleDead 194 14 [38] 0 :=
  (fitL setting half 18 194).cut tri_3_158 <|
  (fitL setting half 18 194).cut tri_3_159 <|
  (fitL setting half 18 194).cut tri_3_160 <|
  (fitL setting half 18 194).cut tri_3_161 <|
  (fitL setting half 18 194).cut tri_3_162 <|
  (fitL setting half 18 194).cut tri_3_163 <|
  (fitL setting half 18 194).cut tri_3_164 <|
  (fitL setting half 18 194).cut tri_3_165 <|
  (fitL setting half 18 194).cut tri_3_166 <|
  (fitL setting half 18 194).cut tri_3_167 <|
  (fitL setting half 18 194).cut tri_3_168 <|
  openL setting tri_3_at_38_second
theorem tri_3_at_39_dead : TriangleDead 194 14 [39] 0 :=
  (fitL setting half 18 194).cut tri_3_172 <|
  (fitL setting half 18 194).cut tri_3_173 <|
  (fitL setting half 18 194).cut tri_3_174 <|
  (fitL setting half 18 194).cut tri_3_175 <|
  (fitL setting half 18 194).cut tri_3_176 <|
  (fitL setting half 18 194).cut tri_3_177 <|
  (fitL setting half 18 194).cut tri_3_178 <|
  (fitL setting half 18 194).cut tri_3_179 <|
  (fitL setting half 18 194).cut tri_3_180 <|
  (fitL setting half 18 194).stop tri_3_181
theorem tri_3_at_50_second : SecondDead (triangleB 194 14 [50]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_194 <|
  (goodL setting half 18 14 _).cutZ tri_3_195 <|
  (goodL setting half 18 14 _).cutZ tri_3_196 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_197 <|
  ColdY.none
theorem tri_3_at_50_dead : TriangleDead 194 14 [50] 0 :=
  (fitL setting half 18 194).cut tri_3_183 <|
  (fitL setting half 18 194).cut tri_3_184 <|
  (fitL setting half 18 194).cut tri_3_185 <|
  (fitL setting half 18 194).cut tri_3_186 <|
  (fitL setting half 18 194).cut tri_3_187 <|
  (fitL setting half 18 194).cut tri_3_188 <|
  (fitL setting half 18 194).cut tri_3_189 <|
  (fitL setting half 18 194).cut tri_3_190 <|
  (fitL setting half 18 194).cut tri_3_191 <|
  (fitL setting half 18 194).cut tri_3_192 <|
  (fitL setting half 18 194).cut tri_3_193 <|
  openL setting tri_3_at_50_second
theorem tri_3_at_51_second : SecondDead (triangleB 194 14 [51]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_205 <|
  (goodL setting half 18 14 _).cutZ tri_3_206 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_207 <|
  ColdY.none
theorem tri_3_at_51_dead : TriangleDead 194 14 [51] 0 :=
  (fitL setting half 18 194).cut tri_3_198 <|
  (fitL setting half 18 194).cut tri_3_199 <|
  (fitL setting half 18 194).cut tri_3_200 <|
  (fitL setting half 18 194).cut tri_3_201 <|
  (fitL setting half 18 194).cut tri_3_202 <|
  (fitL setting half 18 194).cut tri_3_203 <|
  (fitL setting half 18 194).cut tri_3_204 <|
  openL setting tri_3_at_51_second
theorem tri_3_at_70_second : SecondDead (triangleB 194 14 [70]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_220 <|
  (goodL setting half 18 14 _).cutZ tri_3_221 <|
  (goodL setting half 18 14 _).cutZ tri_3_222 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_223 <|
  ColdY.none
theorem tri_3_at_70_dead : TriangleDead 194 14 [70] 0 :=
  (fitL setting half 18 194).cut tri_3_209 <|
  (fitL setting half 18 194).cut tri_3_210 <|
  (fitL setting half 18 194).cut tri_3_211 <|
  (fitL setting half 18 194).cut tri_3_212 <|
  (fitL setting half 18 194).cut tri_3_213 <|
  (fitL setting half 18 194).cut tri_3_214 <|
  (fitL setting half 18 194).cut tri_3_215 <|
  (fitL setting half 18 194).cut tri_3_216 <|
  (fitL setting half 18 194).cut tri_3_217 <|
  (fitL setting half 18 194).cut tri_3_218 <|
  (fitL setting half 18 194).cut tri_3_219 <|
  openL setting tri_3_at_70_second
theorem tri_3_at_74_second : SecondDead (triangleB 194 14 [74]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_233 <|
  (goodL setting half 18 14 _).cutZ tri_3_234 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_235 <|
  ColdY.none
theorem tri_3_at_74_dead : TriangleDead 194 14 [74] 0 :=
  (fitL setting half 18 194).cut tri_3_225 <|
  (fitL setting half 18 194).cut tri_3_226 <|
  (fitL setting half 18 194).cut tri_3_227 <|
  (fitL setting half 18 194).cut tri_3_228 <|
  (fitL setting half 18 194).cut tri_3_229 <|
  (fitL setting half 18 194).cut tri_3_230 <|
  (fitL setting half 18 194).cut tri_3_231 <|
  (fitL setting half 18 194).cut tri_3_232 <|
  openL setting tri_3_at_74_second
theorem tri_3_at_81_second : SecondDead (triangleB 194 14 [81]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_247 <|
  (goodL setting half 18 14 _).cutZ tri_3_248 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_249 <|
  ColdY.none
theorem tri_3_at_81_dead : TriangleDead 194 14 [81] 0 :=
  (fitL setting half 18 194).cut tri_3_237 <|
  (fitL setting half 18 194).cut tri_3_238 <|
  (fitL setting half 18 194).cut tri_3_239 <|
  (fitL setting half 18 194).cut tri_3_240 <|
  (fitL setting half 18 194).cut tri_3_241 <|
  (fitL setting half 18 194).cut tri_3_242 <|
  (fitL setting half 18 194).cut tri_3_243 <|
  (fitL setting half 18 194).cut tri_3_244 <|
  (fitL setting half 18 194).cut tri_3_245 <|
  (fitL setting half 18 194).cut tri_3_246 <|
  openL setting tri_3_at_81_second
theorem tri_3_at_83_second : SecondDead (triangleB 194 14 [83]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_261 <|
  (goodL setting half 18 14 _).cutZ tri_3_262 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_263 <|
  ColdY.none
theorem tri_3_at_83_dead : TriangleDead 194 14 [83] 0 :=
  (fitL setting half 18 194).cut tri_3_251 <|
  (fitL setting half 18 194).cut tri_3_252 <|
  (fitL setting half 18 194).cut tri_3_253 <|
  (fitL setting half 18 194).cut tri_3_254 <|
  (fitL setting half 18 194).cut tri_3_255 <|
  (fitL setting half 18 194).cut tri_3_256 <|
  (fitL setting half 18 194).cut tri_3_257 <|
  (fitL setting half 18 194).cut tri_3_258 <|
  (fitL setting half 18 194).cut tri_3_259 <|
  (fitL setting half 18 194).cut tri_3_260 <|
  openL setting tri_3_at_83_second
theorem tri_3_at_86_second : SecondDead (triangleB 194 14 [86]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_275 <|
  (goodL setting half 18 14 _).cutZ tri_3_276 <|
  (goodL setting half 18 14 _).cutZ tri_3_277 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_278 <|
  ColdY.none
theorem tri_3_at_86_dead : TriangleDead 194 14 [86] 0 :=
  (fitL setting half 18 194).cut tri_3_265 <|
  (fitL setting half 18 194).cut tri_3_266 <|
  (fitL setting half 18 194).cut tri_3_267 <|
  (fitL setting half 18 194).cut tri_3_268 <|
  (fitL setting half 18 194).cut tri_3_269 <|
  (fitL setting half 18 194).cut tri_3_270 <|
  (fitL setting half 18 194).cut tri_3_271 <|
  (fitL setting half 18 194).cut tri_3_272 <|
  (fitL setting half 18 194).cut tri_3_273 <|
  (fitL setting half 18 194).cut tri_3_274 <|
  openL setting tri_3_at_86_second
theorem tri_3_at_88_dead : TriangleDead 194 14 [88] 0 :=
  (fitL setting half 18 194).cut tri_3_280 <|
  (fitL setting half 18 194).cut tri_3_281 <|
  (fitL setting half 18 194).cut tri_3_282 <|
  (fitL setting half 18 194).cut tri_3_283 <|
  (fitL setting half 18 194).cut tri_3_284 <|
  (fitL setting half 18 194).cut tri_3_285 <|
  (fitL setting half 18 194).stop tri_3_286
theorem tri_3_at_89_second : SecondDead (triangleB 194 14 [89]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_300 <|
  (goodL setting half 18 14 _).cutZ tri_3_301 <|
  (goodL setting half 18 14 _).cutZ tri_3_302 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_303 <|
  ColdY.none
theorem tri_3_at_89_dead : TriangleDead 194 14 [89] 0 :=
  (fitL setting half 18 194).cut tri_3_287 <|
  (fitL setting half 18 194).cut tri_3_288 <|
  (fitL setting half 18 194).cut tri_3_289 <|
  (fitL setting half 18 194).cut tri_3_290 <|
  (fitL setting half 18 194).cut tri_3_291 <|
  (fitL setting half 18 194).cut tri_3_292 <|
  (fitL setting half 18 194).cut tri_3_293 <|
  (fitL setting half 18 194).cut tri_3_294 <|
  (fitL setting half 18 194).cut tri_3_295 <|
  (fitL setting half 18 194).cut tri_3_296 <|
  (fitL setting half 18 194).cut tri_3_297 <|
  (fitL setting half 18 194).cut tri_3_298 <|
  (fitL setting half 18 194).cut tri_3_299 <|
  openL setting tri_3_at_89_second
theorem tri_3_at_90_dead : TriangleDead 194 14 [90] 0 :=
  (fitL setting half 18 194).cut tri_3_304 <|
  (fitL setting half 18 194).cut tri_3_305 <|
  (fitL setting half 18 194).cut tri_3_306 <|
  (fitL setting half 18 194).cut tri_3_307 <|
  (fitL setting half 18 194).cut tri_3_308 <|
  (fitL setting half 18 194).cut tri_3_309 <|
  (fitL setting half 18 194).stop tri_3_310
theorem tri_3_at_92_second : SecondDead (triangleB 194 14 [92]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_323 <|
  (goodL setting half 18 14 _).cutZ tri_3_324 <|
  (goodL setting half 18 14 _).cutZ tri_3_325 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_326 <|
  ColdY.none
theorem tri_3_at_92_dead : TriangleDead 194 14 [92] 0 :=
  (fitL setting half 18 194).cut tri_3_312 <|
  (fitL setting half 18 194).cut tri_3_313 <|
  (fitL setting half 18 194).cut tri_3_314 <|
  (fitL setting half 18 194).cut tri_3_315 <|
  (fitL setting half 18 194).cut tri_3_316 <|
  (fitL setting half 18 194).cut tri_3_317 <|
  (fitL setting half 18 194).cut tri_3_318 <|
  (fitL setting half 18 194).cut tri_3_319 <|
  (fitL setting half 18 194).cut tri_3_320 <|
  (fitL setting half 18 194).cut tri_3_321 <|
  (fitL setting half 18 194).cut tri_3_322 <|
  openL setting tri_3_at_92_second
theorem tri_3_at_102_dead : TriangleDead 194 14 [102] 0 :=
  (fitL setting half 18 194).cut tri_3_328 <|
  (fitL setting half 18 194).cut tri_3_329 <|
  (fitL setting half 18 194).cut tri_3_330 <|
  (fitL setting half 18 194).cut tri_3_331 <|
  (fitL setting half 18 194).cut tri_3_332 <|
  (fitL setting half 18 194).cut tri_3_333 <|
  (fitL setting half 18 194).stop tri_3_334
theorem tri_3_at_104_second : SecondDead (triangleB 194 14 [104]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_345 <|
  (goodL setting half 18 14 _).cutZ tri_3_346 <|
  (goodL setting half 18 14 _).cutZ tri_3_347 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_348 <|
  ColdY.none
theorem tri_3_at_104_dead : TriangleDead 194 14 [104] 0 :=
  (fitL setting half 18 194).cut tri_3_336 <|
  (fitL setting half 18 194).cut tri_3_337 <|
  (fitL setting half 18 194).cut tri_3_338 <|
  (fitL setting half 18 194).cut tri_3_339 <|
  (fitL setting half 18 194).cut tri_3_340 <|
  (fitL setting half 18 194).cut tri_3_341 <|
  (fitL setting half 18 194).cut tri_3_342 <|
  (fitL setting half 18 194).cut tri_3_343 <|
  (fitL setting half 18 194).cut tri_3_344 <|
  openL setting tri_3_at_104_second
theorem tri_3_at_105_dead : TriangleDead 194 14 [105] 0 :=
  (fitL setting half 18 194).cut tri_3_349 <|
  (fitL setting half 18 194).cut tri_3_350 <|
  (fitL setting half 18 194).cut tri_3_351 <|
  (fitL setting half 18 194).cut tri_3_352 <|
  (fitL setting half 18 194).cut tri_3_353 <|
  (fitL setting half 18 194).cut tri_3_354 <|
  (fitL setting half 18 194).cut tri_3_355 <|
  (fitL setting half 18 194).stop tri_3_356
theorem tri_3_at_106_second : SecondDead (triangleB 194 14 [106]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_364 <|
  (goodL setting half 18 14 _).cutZ tri_3_365 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_366 <|
  ColdY.none
theorem tri_3_at_106_dead : TriangleDead 194 14 [106] 0 :=
  (fitL setting half 18 194).cut tri_3_357 <|
  (fitL setting half 18 194).cut tri_3_358 <|
  (fitL setting half 18 194).cut tri_3_359 <|
  (fitL setting half 18 194).cut tri_3_360 <|
  (fitL setting half 18 194).cut tri_3_361 <|
  (fitL setting half 18 194).cut tri_3_362 <|
  (fitL setting half 18 194).cut tri_3_363 <|
  openL setting tri_3_at_106_second
theorem tri_3_at_111_second : SecondDead (triangleB 194 14 [111]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_379 <|
  (goodL setting half 18 14 _).cutZ tri_3_380 <|
  (goodL setting half 18 14 _).cutZ tri_3_381 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_382 <|
  ColdY.none
theorem tri_3_at_111_dead : TriangleDead 194 14 [111] 0 :=
  (fitL setting half 18 194).cut tri_3_368 <|
  (fitL setting half 18 194).cut tri_3_369 <|
  (fitL setting half 18 194).cut tri_3_370 <|
  (fitL setting half 18 194).cut tri_3_371 <|
  (fitL setting half 18 194).cut tri_3_372 <|
  (fitL setting half 18 194).cut tri_3_373 <|
  (fitL setting half 18 194).cut tri_3_374 <|
  (fitL setting half 18 194).cut tri_3_375 <|
  (fitL setting half 18 194).cut tri_3_376 <|
  (fitL setting half 18 194).cut tri_3_377 <|
  (fitL setting half 18 194).cut tri_3_378 <|
  openL setting tri_3_at_111_second
theorem tri_3_at_113_dead : TriangleDead 194 14 [113] 0 :=
  (fitL setting half 18 194).cut tri_3_384 <|
  (fitL setting half 18 194).cut tri_3_385 <|
  (fitL setting half 18 194).cut tri_3_386 <|
  (fitL setting half 18 194).cut tri_3_387 <|
  (fitL setting half 18 194).cut tri_3_388 <|
  (fitL setting half 18 194).cut tri_3_389 <|
  (fitL setting half 18 194).cut tri_3_390 <|
  (fitL setting half 18 194).stop tri_3_391
theorem tri_3_at_120_second : SecondDead (triangleB 194 14 [120]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_401 <|
  (goodL setting half 18 14 _).cutZ tri_3_402 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_403 <|
  ColdY.none
theorem tri_3_at_120_dead : TriangleDead 194 14 [120] 0 :=
  (fitL setting half 18 194).cut tri_3_393 <|
  (fitL setting half 18 194).cut tri_3_394 <|
  (fitL setting half 18 194).cut tri_3_395 <|
  (fitL setting half 18 194).cut tri_3_396 <|
  (fitL setting half 18 194).cut tri_3_397 <|
  (fitL setting half 18 194).cut tri_3_398 <|
  (fitL setting half 18 194).cut tri_3_399 <|
  (fitL setting half 18 194).cut tri_3_400 <|
  openL setting tri_3_at_120_second
theorem tri_3_at_124_second : SecondDead (triangleB 194 14 [124]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_413 <|
  (goodL setting half 18 14 _).cutZ tri_3_414 <|
  (goodL setting half 18 14 _).cutZ tri_3_415 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_416 <|
  ColdY.none
theorem tri_3_at_124_dead : TriangleDead 194 14 [124] 0 :=
  (fitL setting half 18 194).cut tri_3_405 <|
  (fitL setting half 18 194).cut tri_3_406 <|
  (fitL setting half 18 194).cut tri_3_407 <|
  (fitL setting half 18 194).cut tri_3_408 <|
  (fitL setting half 18 194).cut tri_3_409 <|
  (fitL setting half 18 194).cut tri_3_410 <|
  (fitL setting half 18 194).cut tri_3_411 <|
  (fitL setting half 18 194).cut tri_3_412 <|
  openL setting tri_3_at_124_second
theorem tri_3_at_143_second : SecondDead (triangleB 194 14 [143]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_425 <|
  (goodL setting half 18 14 _).cutZ tri_3_426 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_427 <|
  ColdY.none
theorem tri_3_at_143_dead : TriangleDead 194 14 [143] 0 :=
  (fitL setting half 18 194).cut tri_3_418 <|
  (fitL setting half 18 194).cut tri_3_419 <|
  (fitL setting half 18 194).cut tri_3_420 <|
  (fitL setting half 18 194).cut tri_3_421 <|
  (fitL setting half 18 194).cut tri_3_422 <|
  (fitL setting half 18 194).cut tri_3_423 <|
  (fitL setting half 18 194).cut tri_3_424 <|
  openL setting tri_3_at_143_second
theorem tri_3_at_144_second : SecondDead (triangleB 194 14 [144]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_435 <|
  (goodL setting half 18 14 _).cutZ tri_3_436 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_437 <|
  ColdY.none
theorem tri_3_at_144_dead : TriangleDead 194 14 [144] 0 :=
  (fitL setting half 18 194).cut tri_3_428 <|
  (fitL setting half 18 194).cut tri_3_429 <|
  (fitL setting half 18 194).cut tri_3_430 <|
  (fitL setting half 18 194).cut tri_3_431 <|
  (fitL setting half 18 194).cut tri_3_432 <|
  (fitL setting half 18 194).cut tri_3_433 <|
  (fitL setting half 18 194).cut tri_3_434 <|
  openL setting tri_3_at_144_second
theorem tri_3_at_155_dead : TriangleDead 194 14 [155] 0 :=
  (fitL setting half 18 194).cut tri_3_439 <|
  (fitL setting half 18 194).cut tri_3_440 <|
  (fitL setting half 18 194).cut tri_3_441 <|
  (fitL setting half 18 194).cut tri_3_442 <|
  (fitL setting half 18 194).cut tri_3_443 <|
  (fitL setting half 18 194).stop tri_3_444
theorem tri_3_at_156_second : SecondDead (triangleB 194 14 [156]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_451 <|
  (goodL setting half 18 14 _).cutZ tri_3_452 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_453 <|
  ColdY.none
theorem tri_3_at_156_dead : TriangleDead 194 14 [156] 0 :=
  (fitL setting half 18 194).cut tri_3_445 <|
  (fitL setting half 18 194).cut tri_3_446 <|
  (fitL setting half 18 194).cut tri_3_447 <|
  (fitL setting half 18 194).cut tri_3_448 <|
  (fitL setting half 18 194).cut tri_3_449 <|
  (fitL setting half 18 194).cut tri_3_450 <|
  openL setting tri_3_at_156_second
theorem tri_3_at_159_second : SecondDead (triangleB 194 14 [159]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_462 <|
  (goodL setting half 18 14 _).cutZ tri_3_463 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_464 <|
  ColdY.none
theorem tri_3_at_159_dead : TriangleDead 194 14 [159] 0 :=
  (fitL setting half 18 194).cut tri_3_455 <|
  (fitL setting half 18 194).cut tri_3_456 <|
  (fitL setting half 18 194).cut tri_3_457 <|
  (fitL setting half 18 194).cut tri_3_458 <|
  (fitL setting half 18 194).cut tri_3_459 <|
  (fitL setting half 18 194).cut tri_3_460 <|
  (fitL setting half 18 194).cut tri_3_461 <|
  openL setting tri_3_at_159_second
theorem tri_3_at_163_second : SecondDead (triangleB 194 14 [163]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_472 <|
  (goodL setting half 18 14 _).cutZ tri_3_473 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_474 <|
  ColdY.none
theorem tri_3_at_163_dead : TriangleDead 194 14 [163] 0 :=
  (fitL setting half 18 194).cut tri_3_466 <|
  (fitL setting half 18 194).cut tri_3_467 <|
  (fitL setting half 18 194).cut tri_3_468 <|
  (fitL setting half 18 194).cut tri_3_469 <|
  (fitL setting half 18 194).cut tri_3_470 <|
  (fitL setting half 18 194).cut tri_3_471 <|
  openL setting tri_3_at_163_second
theorem tri_3_at_165_second : SecondDead (triangleB 194 14 [165]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_484 <|
  (goodL setting half 18 14 _).cutZ tri_3_485 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_486 <|
  ColdY.none
theorem tri_3_at_165_dead : TriangleDead 194 14 [165] 0 :=
  (fitL setting half 18 194).cut tri_3_476 <|
  (fitL setting half 18 194).cut tri_3_477 <|
  (fitL setting half 18 194).cut tri_3_478 <|
  (fitL setting half 18 194).cut tri_3_479 <|
  (fitL setting half 18 194).cut tri_3_480 <|
  (fitL setting half 18 194).cut tri_3_481 <|
  (fitL setting half 18 194).cut tri_3_482 <|
  (fitL setting half 18 194).cut tri_3_483 <|
  openL setting tri_3_at_165_second
theorem tri_3_at_169_second : SecondDead (triangleB 194 14 [169]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_495 <|
  (goodL setting half 18 14 _).cutZ tri_3_496 <|
  (goodL setting half 18 14 _).cutZ tri_3_497 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_498 <|
  ColdY.none
theorem tri_3_at_169_dead : TriangleDead 194 14 [169] 0 :=
  (fitL setting half 18 194).cut tri_3_488 <|
  (fitL setting half 18 194).cut tri_3_489 <|
  (fitL setting half 18 194).cut tri_3_490 <|
  (fitL setting half 18 194).cut tri_3_491 <|
  (fitL setting half 18 194).cut tri_3_492 <|
  (fitL setting half 18 194).cut tri_3_493 <|
  (fitL setting half 18 194).cut tri_3_494 <|
  openL setting tri_3_at_169_second
theorem tri_3_at_179_second : SecondDead (triangleB 194 14 [179]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_506 <|
  (goodL setting half 18 14 _).cutZ tri_3_507 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_508 <|
  ColdY.none
theorem tri_3_at_179_dead : TriangleDead 194 14 [179] 0 :=
  (fitL setting half 18 194).cut tri_3_500 <|
  (fitL setting half 18 194).cut tri_3_501 <|
  (fitL setting half 18 194).cut tri_3_502 <|
  (fitL setting half 18 194).cut tri_3_503 <|
  (fitL setting half 18 194).cut tri_3_504 <|
  (fitL setting half 18 194).cut tri_3_505 <|
  openL setting tri_3_at_179_second
theorem tri_3_at_180_second : SecondDead (triangleB 194 14 [180]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_516 <|
  (goodL setting half 18 14 _).cutZ tri_3_517 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_518 <|
  ColdY.none
theorem tri_3_at_180_dead : TriangleDead 194 14 [180] 0 :=
  (fitL setting half 18 194).cut tri_3_509 <|
  (fitL setting half 18 194).cut tri_3_510 <|
  (fitL setting half 18 194).cut tri_3_511 <|
  (fitL setting half 18 194).cut tri_3_512 <|
  (fitL setting half 18 194).cut tri_3_513 <|
  (fitL setting half 18 194).cut tri_3_514 <|
  (fitL setting half 18 194).cut tri_3_515 <|
  openL setting tri_3_at_180_second
theorem tri_3_at_182_second : SecondDead (triangleB 194 14 [182]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_527 <|
  (goodL setting half 18 14 _).cutZ tri_3_528 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_529 <|
  ColdY.none
theorem tri_3_at_182_dead : TriangleDead 194 14 [182] 0 :=
  (fitL setting half 18 194).cut tri_3_520 <|
  (fitL setting half 18 194).cut tri_3_521 <|
  (fitL setting half 18 194).cut tri_3_522 <|
  (fitL setting half 18 194).cut tri_3_523 <|
  (fitL setting half 18 194).cut tri_3_524 <|
  (fitL setting half 18 194).cut tri_3_525 <|
  (fitL setting half 18 194).cut tri_3_526 <|
  openL setting tri_3_at_182_second
theorem tri_3_at_184_second : SecondDead (triangleB 194 14 [184]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_536 <|
  (goodL setting half 18 14 _).cutZ tri_3_537 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_538 <|
  ColdY.none
theorem tri_3_at_184_dead : TriangleDead 194 14 [184] 0 :=
  (fitL setting half 18 194).cut tri_3_531 <|
  (fitL setting half 18 194).cut tri_3_532 <|
  (fitL setting half 18 194).cut tri_3_533 <|
  (fitL setting half 18 194).cut tri_3_534 <|
  (fitL setting half 18 194).cut tri_3_535 <|
  openL setting tri_3_at_184_second
theorem tri_3_at_188_dead : TriangleDead 194 14 [188] 0 :=
  (fitL setting half 18 194).cut tri_3_540 <|
  (fitL setting half 18 194).cut tri_3_541 <|
  (fitL setting half 18 194).cut tri_3_542 <|
  (fitL setting half 18 194).cut tri_3_543 <|
  (fitL setting half 18 194).cut tri_3_544 <|
  (fitL setting half 18 194).stop tri_3_545
theorem tri_3_at_190_second : SecondDead (triangleB 194 14 [190]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_554 <|
  (goodL setting half 18 14 _).cutZ tri_3_555 <|
  (goodL setting half 18 14 _).cutZ tri_3_556 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_557 <|
  ColdY.none
theorem tri_3_at_190_dead : TriangleDead 194 14 [190] 0 :=
  (fitL setting half 18 194).cut tri_3_547 <|
  (fitL setting half 18 194).cut tri_3_548 <|
  (fitL setting half 18 194).cut tri_3_549 <|
  (fitL setting half 18 194).cut tri_3_550 <|
  (fitL setting half 18 194).cut tri_3_551 <|
  (fitL setting half 18 194).cut tri_3_552 <|
  (fitL setting half 18 194).cut tri_3_553 <|
  openL setting tri_3_at_190_second
theorem tri_3_at_196_second : SecondDead (triangleB 194 14 [196]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_565 <|
  (goodL setting half 18 14 _).cutZ tri_3_566 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_567 <|
  ColdY.none
theorem tri_3_at_196_dead : TriangleDead 194 14 [196] 0 :=
  (fitL setting half 18 194).cut tri_3_559 <|
  (fitL setting half 18 194).cut tri_3_560 <|
  (fitL setting half 18 194).cut tri_3_561 <|
  (fitL setting half 18 194).cut tri_3_562 <|
  (fitL setting half 18 194).cut tri_3_563 <|
  (fitL setting half 18 194).cut tri_3_564 <|
  openL setting tri_3_at_196_second
theorem tri_3_at_204_second : SecondDead (triangleB 194 14 [204]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_575 <|
  (goodL setting half 18 14 _).cutZ tri_3_576 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_577 <|
  ColdY.none
theorem tri_3_at_204_dead : TriangleDead 194 14 [204] 0 :=
  (fitL setting half 18 194).cut tri_3_569 <|
  (fitL setting half 18 194).cut tri_3_570 <|
  (fitL setting half 18 194).cut tri_3_571 <|
  (fitL setting half 18 194).cut tri_3_572 <|
  (fitL setting half 18 194).cut tri_3_573 <|
  (fitL setting half 18 194).cut tri_3_574 <|
  openL setting tri_3_at_204_second
theorem tri_3_at_208_dead : TriangleDead 194 14 [208] 0 :=
  (fitL setting half 18 194).cut tri_3_579 <|
  (fitL setting half 18 194).cut tri_3_580 <|
  (fitL setting half 18 194).cut tri_3_581 <|
  (fitL setting half 18 194).cut tri_3_582 <|
  (fitL setting half 18 194).cut tri_3_583 <|
  (fitL setting half 18 194).stop tri_3_584
theorem tri_3_at_212_second : SecondDead (triangleB 194 14 [212]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_592 <|
  (goodL setting half 18 14 _).cutZ tri_3_593 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_594 <|
  ColdY.none
theorem tri_3_at_212_dead : TriangleDead 194 14 [212] 0 :=
  (fitL setting half 18 194).cut tri_3_586 <|
  (fitL setting half 18 194).cut tri_3_587 <|
  (fitL setting half 18 194).cut tri_3_588 <|
  (fitL setting half 18 194).cut tri_3_589 <|
  (fitL setting half 18 194).cut tri_3_590 <|
  (fitL setting half 18 194).cut tri_3_591 <|
  openL setting tri_3_at_212_second
theorem tri_3_at_217_second : SecondDead (triangleB 194 14 [217]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_601 <|
  (goodL setting half 18 14 _).cutZ tri_3_602 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_603 <|
  ColdY.none
theorem tri_3_at_217_dead : TriangleDead 194 14 [217] 0 :=
  (fitL setting half 18 194).cut tri_3_596 <|
  (fitL setting half 18 194).cut tri_3_597 <|
  (fitL setting half 18 194).cut tri_3_598 <|
  (fitL setting half 18 194).cut tri_3_599 <|
  (fitL setting half 18 194).cut tri_3_600 <|
  openL setting tri_3_at_217_second
theorem tri_3_at_219_second : SecondDead (triangleB 194 14 [219]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_610 <|
  (goodL setting half 18 14 _).cutZ tri_3_611 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_612 <|
  ColdY.none
theorem tri_3_at_219_dead : TriangleDead 194 14 [219] 0 :=
  (fitL setting half 18 194).cut tri_3_605 <|
  (fitL setting half 18 194).cut tri_3_606 <|
  (fitL setting half 18 194).cut tri_3_607 <|
  (fitL setting half 18 194).cut tri_3_608 <|
  (fitL setting half 18 194).cut tri_3_609 <|
  openL setting tri_3_at_219_second
theorem tri_3_at_223_second : SecondDead (triangleB 194 14 [223]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_623 <|
  (goodL setting half 18 14 _).cutZ tri_3_624 <|
  (goodL setting half 18 14 _).cutZ tri_3_625 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_626 <|
  ColdY.none
theorem tri_3_at_223_dead : TriangleDead 194 14 [223] 0 :=
  (fitL setting half 18 194).cut tri_3_614 <|
  (fitL setting half 18 194).cut tri_3_615 <|
  (fitL setting half 18 194).cut tri_3_616 <|
  (fitL setting half 18 194).cut tri_3_617 <|
  (fitL setting half 18 194).cut tri_3_618 <|
  (fitL setting half 18 194).cut tri_3_619 <|
  (fitL setting half 18 194).cut tri_3_620 <|
  (fitL setting half 18 194).cut tri_3_621 <|
  (fitL setting half 18 194).cut tri_3_622 <|
  openL setting tri_3_at_223_second
theorem tri_3_at_227_second : SecondDead (triangleB 194 14 [227]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_634 <|
  (goodL setting half 18 14 _).cutZ tri_3_635 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_636 <|
  ColdY.none
theorem tri_3_at_227_dead : TriangleDead 194 14 [227] 0 :=
  (fitL setting half 18 194).cut tri_3_628 <|
  (fitL setting half 18 194).cut tri_3_629 <|
  (fitL setting half 18 194).cut tri_3_630 <|
  (fitL setting half 18 194).cut tri_3_631 <|
  (fitL setting half 18 194).cut tri_3_632 <|
  (fitL setting half 18 194).cut tri_3_633 <|
  openL setting tri_3_at_227_second
theorem tri_3_at_228_second : SecondDead (triangleB 194 14 [228]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_644 <|
  (goodL setting half 18 14 _).cutZ tri_3_645 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_646 <|
  ColdY.none
theorem tri_3_at_228_dead : TriangleDead 194 14 [228] 0 :=
  (fitL setting half 18 194).cut tri_3_637 <|
  (fitL setting half 18 194).cut tri_3_638 <|
  (fitL setting half 18 194).cut tri_3_639 <|
  (fitL setting half 18 194).cut tri_3_640 <|
  (fitL setting half 18 194).cut tri_3_641 <|
  (fitL setting half 18 194).cut tri_3_642 <|
  (fitL setting half 18 194).cut tri_3_643 <|
  openL setting tri_3_at_228_second
theorem tri_3_at_232_dead : TriangleDead 194 14 [232] 0 :=
  (fitL setting half 18 194).cut tri_3_648 <|
  (fitL setting half 18 194).cut tri_3_649 <|
  (fitL setting half 18 194).cut tri_3_650 <|
  (fitL setting half 18 194).cut tri_3_651 <|
  (fitL setting half 18 194).stop tri_3_652
theorem tri_3_at_233_second : SecondDead (triangleB 194 14 [233]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_657 <|
  (goodL setting half 18 14 _).cutZ tri_3_658 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_659 <|
  ColdY.none
theorem tri_3_at_233_dead : TriangleDead 194 14 [233] 0 :=
  (fitL setting half 18 194).cut tri_3_653 <|
  (fitL setting half 18 194).cut tri_3_654 <|
  (fitL setting half 18 194).cut tri_3_655 <|
  (fitL setting half 18 194).cut tri_3_656 <|
  openL setting tri_3_at_233_second
theorem tri_3_at_234_second : SecondDead (triangleB 194 14 [234]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_668 <|
  (goodL setting half 18 14 _).cutZ tri_3_669 <|
  (goodL setting half 18 14 _).cutZ tri_3_670 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_671 <|
  ColdY.none
theorem tri_3_at_234_dead : TriangleDead 194 14 [234] 0 :=
  (fitL setting half 18 194).cut tri_3_660 <|
  (fitL setting half 18 194).cut tri_3_661 <|
  (fitL setting half 18 194).cut tri_3_662 <|
  (fitL setting half 18 194).cut tri_3_663 <|
  (fitL setting half 18 194).cut tri_3_664 <|
  (fitL setting half 18 194).cut tri_3_665 <|
  (fitL setting half 18 194).cut tri_3_666 <|
  (fitL setting half 18 194).cut tri_3_667 <|
  openL setting tri_3_at_234_second
theorem tri_3_at_238_second : SecondDead (triangleB 194 14 [238]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_677 <|
  (goodL setting half 18 14 _).cutZ tri_3_678 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_679 <|
  ColdY.none
theorem tri_3_at_238_dead : TriangleDead 194 14 [238] 0 :=
  (fitL setting half 18 194).cut tri_3_673 <|
  (fitL setting half 18 194).cut tri_3_674 <|
  (fitL setting half 18 194).cut tri_3_675 <|
  (fitL setting half 18 194).cut tri_3_676 <|
  openL setting tri_3_at_238_second
theorem tri_3_at_255_dead : TriangleDead 194 14 [255] 0 :=
  (fitL setting half 18 194).cut tri_3_681 <|
  (fitL setting half 18 194).cut tri_3_682 <|
  (fitL setting half 18 194).cut tri_3_683 <|
  (fitL setting half 18 194).stop tri_3_684
theorem tri_3_at_258_second : SecondDead (triangleB 194 14 [258]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_692 <|
  (goodL setting half 18 14 _).cutZ tri_3_693 <|
  (goodL setting half 18 14 _).cutZ tri_3_694 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_695 <|
  ColdY.none
theorem tri_3_at_258_dead : TriangleDead 194 14 [258] 0 :=
  (fitL setting half 18 194).cut tri_3_686 <|
  (fitL setting half 18 194).cut tri_3_687 <|
  (fitL setting half 18 194).cut tri_3_688 <|
  (fitL setting half 18 194).cut tri_3_689 <|
  (fitL setting half 18 194).cut tri_3_690 <|
  (fitL setting half 18 194).cut tri_3_691 <|
  openL setting tri_3_at_258_second
theorem tri_3_at_262_second : SecondDead (triangleB 194 14 [262]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_702 <|
  (goodL setting half 18 14 _).cutZ tri_3_703 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_704 <|
  ColdY.none
theorem tri_3_at_262_dead : TriangleDead 194 14 [262] 0 :=
  (fitL setting half 18 194).cut tri_3_697 <|
  (fitL setting half 18 194).cut tri_3_698 <|
  (fitL setting half 18 194).cut tri_3_699 <|
  (fitL setting half 18 194).cut tri_3_700 <|
  (fitL setting half 18 194).cut tri_3_701 <|
  openL setting tri_3_at_262_second
theorem tri_3_at_272_second : SecondDead (triangleB 194 14 [272]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_710 <|
  (goodL setting half 18 14 _).cutZ tri_3_711 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_712 <|
  ColdY.none
theorem tri_3_at_272_dead : TriangleDead 194 14 [272] 0 :=
  (fitL setting half 18 194).cut tri_3_706 <|
  (fitL setting half 18 194).cut tri_3_707 <|
  (fitL setting half 18 194).cut tri_3_708 <|
  (fitL setting half 18 194).cut tri_3_709 <|
  openL setting tri_3_at_272_second
theorem tri_3_at_282_second : SecondDead (triangleB 194 14 [282]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_718 <|
  (goodL setting half 18 14 _).cutZ tri_3_719 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_720 <|
  ColdY.none
theorem tri_3_at_282_dead : TriangleDead 194 14 [282] 0 :=
  (fitL setting half 18 194).cut tri_3_714 <|
  (fitL setting half 18 194).cut tri_3_715 <|
  (fitL setting half 18 194).cut tri_3_716 <|
  (fitL setting half 18 194).cut tri_3_717 <|
  openL setting tri_3_at_282_second
theorem tri_3_at_284_second : SecondDead (triangleB 194 14 [284]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_728 <|
  (goodL setting half 18 14 _).cutZ tri_3_729 <|
  (goodL setting half 18 14 _).cutZ tri_3_730 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_731 <|
  ColdY.none
theorem tri_3_at_284_dead : TriangleDead 194 14 [284] 0 :=
  (fitL setting half 18 194).cut tri_3_722 <|
  (fitL setting half 18 194).cut tri_3_723 <|
  (fitL setting half 18 194).cut tri_3_724 <|
  (fitL setting half 18 194).cut tri_3_725 <|
  (fitL setting half 18 194).cut tri_3_726 <|
  (fitL setting half 18 194).cut tri_3_727 <|
  openL setting tri_3_at_284_second
theorem tri_3_at_285_second : SecondDead (triangleB 194 14 [285]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_738 <|
  (goodL setting half 18 14 _).cutZ tri_3_739 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_740 <|
  ColdY.none
theorem tri_3_at_285_dead : TriangleDead 194 14 [285] 0 :=
  (fitL setting half 18 194).cut tri_3_732 <|
  (fitL setting half 18 194).cut tri_3_733 <|
  (fitL setting half 18 194).cut tri_3_734 <|
  (fitL setting half 18 194).cut tri_3_735 <|
  (fitL setting half 18 194).cut tri_3_736 <|
  (fitL setting half 18 194).cut tri_3_737 <|
  openL setting tri_3_at_285_second
theorem tri_3_at_290_second : SecondDead (triangleB 194 14 [290]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_745 <|
  (goodL setting half 18 14 _).cutZ tri_3_746 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_747 <|
  ColdY.none
theorem tri_3_at_290_dead : TriangleDead 194 14 [290] 0 :=
  (fitL setting half 18 194).cut tri_3_742 <|
  (fitL setting half 18 194).cut tri_3_743 <|
  (fitL setting half 18 194).cut tri_3_744 <|
  openL setting tri_3_at_290_second
theorem tri_3_at_293_second : SecondDead (triangleB 194 14 [293]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_753 <|
  (goodL setting half 18 14 _).cutZ tri_3_754 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_755 <|
  ColdY.none
theorem tri_3_at_293_dead : TriangleDead 194 14 [293] 0 :=
  (fitL setting half 18 194).cut tri_3_749 <|
  (fitL setting half 18 194).cut tri_3_750 <|
  (fitL setting half 18 194).cut tri_3_751 <|
  (fitL setting half 18 194).cut tri_3_752 <|
  openL setting tri_3_at_293_second
theorem tri_3_at_296_second : SecondDead (triangleB 194 14 [296]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_763 <|
  (goodL setting half 18 14 _).cutZ tri_3_764 <|
  (goodL setting half 18 14 _).cutZ tri_3_765 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_766 <|
  ColdY.none
theorem tri_3_at_296_dead : TriangleDead 194 14 [296] 0 :=
  (fitL setting half 18 194).cut tri_3_757 <|
  (fitL setting half 18 194).cut tri_3_758 <|
  (fitL setting half 18 194).cut tri_3_759 <|
  (fitL setting half 18 194).cut tri_3_760 <|
  (fitL setting half 18 194).cut tri_3_761 <|
  (fitL setting half 18 194).cut tri_3_762 <|
  openL setting tri_3_at_296_second
theorem tri_3_at_299_second : SecondDead (triangleB 194 14 [299]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_774 <|
  (goodL setting half 18 14 _).cutZ tri_3_775 <|
  (goodL setting half 18 14 _).cutZ tri_3_776 <|
  (goodL setting half 18 14 _).cutZ tri_3_777 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_778 <|
  ColdY.none
theorem tri_3_at_299_dead : TriangleDead 194 14 [299] 0 :=
  (fitL setting half 18 194).cut tri_3_768 <|
  (fitL setting half 18 194).cut tri_3_769 <|
  (fitL setting half 18 194).cut tri_3_770 <|
  (fitL setting half 18 194).cut tri_3_771 <|
  (fitL setting half 18 194).cut tri_3_772 <|
  (fitL setting half 18 194).cut tri_3_773 <|
  openL setting tri_3_at_299_second
theorem tri_3_at_301_second : SecondDead (triangleB 194 14 [301]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_787 <|
  (goodL setting half 18 14 _).cutZ tri_3_788 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_789 <|
  ColdY.none
theorem tri_3_at_301_dead : TriangleDead 194 14 [301] 0 :=
  (fitL setting half 18 194).cut tri_3_780 <|
  (fitL setting half 18 194).cut tri_3_781 <|
  (fitL setting half 18 194).cut tri_3_782 <|
  (fitL setting half 18 194).cut tri_3_783 <|
  (fitL setting half 18 194).cut tri_3_784 <|
  (fitL setting half 18 194).cut tri_3_785 <|
  (fitL setting half 18 194).cut tri_3_786 <|
  openL setting tri_3_at_301_second
theorem tri_3_at_314_second : SecondDead (triangleB 194 14 [314]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_796 <|
  (goodL setting half 18 14 _).cutZ tri_3_797 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_798 <|
  ColdY.none
theorem tri_3_at_314_dead : TriangleDead 194 14 [314] 0 :=
  (fitL setting half 18 194).cut tri_3_791 <|
  (fitL setting half 18 194).cut tri_3_792 <|
  (fitL setting half 18 194).cut tri_3_793 <|
  (fitL setting half 18 194).cut tri_3_794 <|
  (fitL setting half 18 194).cut tri_3_795 <|
  openL setting tri_3_at_314_second
theorem tri_3_at_319_second : SecondDead (triangleB 194 14 [319]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_805 <|
  (goodL setting half 18 14 _).cutZ tri_3_806 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_807 <|
  ColdY.none
theorem tri_3_at_319_dead : TriangleDead 194 14 [319] 0 :=
  (fitL setting half 18 194).cut tri_3_800 <|
  (fitL setting half 18 194).cut tri_3_801 <|
  (fitL setting half 18 194).cut tri_3_802 <|
  (fitL setting half 18 194).cut tri_3_803 <|
  (fitL setting half 18 194).cut tri_3_804 <|
  openL setting tri_3_at_319_second
theorem tri_3_at_328_second : SecondDead (triangleB 194 14 [328]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_813 <|
  (goodL setting half 18 14 _).cutZ tri_3_814 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_815 <|
  ColdY.none
theorem tri_3_at_328_dead : TriangleDead 194 14 [328] 0 :=
  (fitL setting half 18 194).cut tri_3_809 <|
  (fitL setting half 18 194).cut tri_3_810 <|
  (fitL setting half 18 194).cut tri_3_811 <|
  (fitL setting half 18 194).cut tri_3_812 <|
  openL setting tri_3_at_328_second
theorem tri_3_at_333_dead : TriangleDead 194 14 [333] 0 :=
  (fitL setting half 18 194).cut tri_3_817 <|
  (fitL setting half 18 194).cut tri_3_818 <|
  (fitL setting half 18 194).stop tri_3_819
theorem tri_3_at_338_second : SecondDead (triangleB 194 14 [338]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_826 <|
  (goodL setting half 18 14 _).cutZ tri_3_827 <|
  (goodL setting half 18 14 _).cutZ tri_3_828 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_829 <|
  ColdY.none
theorem tri_3_at_338_dead : TriangleDead 194 14 [338] 0 :=
  (fitL setting half 18 194).cut tri_3_821 <|
  (fitL setting half 18 194).cut tri_3_822 <|
  (fitL setting half 18 194).cut tri_3_823 <|
  (fitL setting half 18 194).cut tri_3_824 <|
  (fitL setting half 18 194).cut tri_3_825 <|
  openL setting tri_3_at_338_second
theorem tri_3_at_341_dead : TriangleDead 194 14 [341] 0 :=
  (fitL setting half 18 194).cut tri_3_831 <|
  (fitL setting half 18 194).cut tri_3_832 <|
  (fitL setting half 18 194).cut tri_3_833 <|
  (fitL setting half 18 194).cut tri_3_834 <|
  (fitL setting half 18 194).stop tri_3_835
theorem tri_3_at_345_second : SecondDead (triangleB 194 14 [345]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_841 <|
  (goodL setting half 18 14 _).cutZ tri_3_842 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_843 <|
  ColdY.none
theorem tri_3_at_345_dead : TriangleDead 194 14 [345] 0 :=
  (fitL setting half 18 194).cut tri_3_837 <|
  (fitL setting half 18 194).cut tri_3_838 <|
  (fitL setting half 18 194).cut tri_3_839 <|
  (fitL setting half 18 194).cut tri_3_840 <|
  openL setting tri_3_at_345_second
theorem tri_3_at_346_second : SecondDead (triangleB 194 14 [346]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_847 <|
  (goodL setting half 18 14 _).cutZ tri_3_848 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_849 <|
  ColdY.none
theorem tri_3_at_346_dead : TriangleDead 194 14 [346] 0 :=
  (fitL setting half 18 194).cut tri_3_844 <|
  (fitL setting half 18 194).cut tri_3_845 <|
  (fitL setting half 18 194).cut tri_3_846 <|
  openL setting tri_3_at_346_second
theorem tri_3_at_359_dead : TriangleDead 194 14 [359] 0 :=
  (fitL setting half 18 194).cut tri_3_851 <|
  (fitL setting half 18 194).cut tri_3_852 <|
  (fitL setting half 18 194).cut tri_3_853 <|
  (fitL setting half 18 194).stop tri_3_854
theorem tri_3_at_361_second : SecondDead (triangleB 194 14 [361]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_861 <|
  (goodL setting half 18 14 _).cutZ tri_3_862 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_863 <|
  ColdY.none
theorem tri_3_at_361_dead : TriangleDead 194 14 [361] 0 :=
  (fitL setting half 18 194).cut tri_3_856 <|
  (fitL setting half 18 194).cut tri_3_857 <|
  (fitL setting half 18 194).cut tri_3_858 <|
  (fitL setting half 18 194).cut tri_3_859 <|
  (fitL setting half 18 194).cut tri_3_860 <|
  openL setting tri_3_at_361_second
theorem tri_3_at_365_dead : TriangleDead 194 14 [365] 0 :=
  (fitL setting half 18 194).cut tri_3_865 <|
  (fitL setting half 18 194).cut tri_3_866 <|
  (fitL setting half 18 194).cut tri_3_867 <|
  (fitL setting half 18 194).stop tri_3_868
theorem tri_3_at_366_second : SecondDead (triangleB 194 14 [366]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_873 <|
  (goodL setting half 18 14 _).cutZ tri_3_874 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_875 <|
  ColdY.none
theorem tri_3_at_366_dead : TriangleDead 194 14 [366] 0 :=
  (fitL setting half 18 194).cut tri_3_869 <|
  (fitL setting half 18 194).cut tri_3_870 <|
  (fitL setting half 18 194).cut tri_3_871 <|
  (fitL setting half 18 194).cut tri_3_872 <|
  openL setting tri_3_at_366_second
theorem tri_3_at_367_second : SecondDead (triangleB 194 14 [367]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_881 <|
  (goodL setting half 18 14 _).cutZ tri_3_882 <|
  (goodL setting half 18 14 _).cutZ tri_3_883 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_884 <|
  ColdY.none
theorem tri_3_at_367_dead : TriangleDead 194 14 [367] 0 :=
  (fitL setting half 18 194).cut tri_3_876 <|
  (fitL setting half 18 194).cut tri_3_877 <|
  (fitL setting half 18 194).cut tri_3_878 <|
  (fitL setting half 18 194).cut tri_3_879 <|
  (fitL setting half 18 194).cut tri_3_880 <|
  openL setting tri_3_at_367_second
theorem tri_3_at_368_second : SecondDead (triangleB 194 14 [368]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_889 <|
  (goodL setting half 18 14 _).cutZ tri_3_890 <|
  (goodL setting half 18 14 _).cutZ tri_3_891 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_892 <|
  ColdY.none
theorem tri_3_at_368_dead : TriangleDead 194 14 [368] 0 :=
  (fitL setting half 18 194).cut tri_3_885 <|
  (fitL setting half 18 194).cut tri_3_886 <|
  (fitL setting half 18 194).cut tri_3_887 <|
  (fitL setting half 18 194).cut tri_3_888 <|
  openL setting tri_3_at_368_second
theorem tri_3_at_374_dead : TriangleDead 194 14 [374] 0 :=
  (fitL setting half 18 194).cut tri_3_894 <|
  (fitL setting half 18 194).cut tri_3_895 <|
  (fitL setting half 18 194).stop tri_3_896
theorem tri_3_at_376_dead : TriangleDead 194 14 [376] 0 :=
  (fitL setting half 18 194).cut tri_3_898 <|
  (fitL setting half 18 194).cut tri_3_899 <|
  (fitL setting half 18 194).stop tri_3_900
theorem tri_3_at_384_second : SecondDead (triangleB 194 14 [384]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_906 <|
  (goodL setting half 18 14 _).cutZ tri_3_907 <|
  (goodL setting half 18 14 _).cutZ tri_3_908 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_909 <|
  ColdY.none
theorem tri_3_at_384_dead : TriangleDead 194 14 [384] 0 :=
  (fitL setting half 18 194).cut tri_3_902 <|
  (fitL setting half 18 194).cut tri_3_903 <|
  (fitL setting half 18 194).cut tri_3_904 <|
  (fitL setting half 18 194).cut tri_3_905 <|
  openL setting tri_3_at_384_second
theorem tri_3_at_390_dead : TriangleDead 194 14 [390] 0 :=
  (fitL setting half 18 194).cut tri_3_911 <|
  (fitL setting half 18 194).cut tri_3_912 <|
  (fitL setting half 18 194).stop tri_3_913
theorem tri_3_at_406_second : SecondDead (triangleB 194 14 [406]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_918 <|
  (goodL setting half 18 14 _).cutZ tri_3_919 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_920 <|
  ColdY.none
theorem tri_3_at_406_dead : TriangleDead 194 14 [406] 0 :=
  (fitL setting half 18 194).cut tri_3_915 <|
  (fitL setting half 18 194).cut tri_3_916 <|
  (fitL setting half 18 194).cut tri_3_917 <|
  openL setting tri_3_at_406_second
theorem tri_3_at_408_second : SecondDead (triangleB 194 14 [408]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_927 <|
  (goodL setting half 18 14 _).cutZ tri_3_928 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_929 <|
  ColdY.none
theorem tri_3_at_408_dead : TriangleDead 194 14 [408] 0 :=
  (fitL setting half 18 194).cut tri_3_922 <|
  (fitL setting half 18 194).cut tri_3_923 <|
  (fitL setting half 18 194).cut tri_3_924 <|
  (fitL setting half 18 194).cut tri_3_925 <|
  (fitL setting half 18 194).cut tri_3_926 <|
  openL setting tri_3_at_408_second
theorem tri_3_at_410_dead : TriangleDead 194 14 [410] 0 :=
  (fitL setting half 18 194).cut tri_3_931 <|
  (fitL setting half 18 194).cut tri_3_932 <|
  (fitL setting half 18 194).stop tri_3_933
theorem tri_3_at_417_dead : TriangleDead 194 14 [417] 0 :=
  (fitL setting half 18 194).cut tri_3_935 <|
  (fitL setting half 18 194).cut tri_3_936 <|
  (fitL setting half 18 194).stop tri_3_937
theorem tri_3_at_420_second : SecondDead (triangleB 194 14 [420]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_942 <|
  (goodL setting half 18 14 _).cutZ tri_3_943 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_944 <|
  ColdY.none
theorem tri_3_at_420_dead : TriangleDead 194 14 [420] 0 :=
  (fitL setting half 18 194).cut tri_3_939 <|
  (fitL setting half 18 194).cut tri_3_940 <|
  (fitL setting half 18 194).cut tri_3_941 <|
  openL setting tri_3_at_420_second
theorem tri_3_at_421_second : SecondDead (triangleB 194 14 [421]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_948 <|
  (goodL setting half 18 14 _).cutZ tri_3_949 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_950 <|
  ColdY.none
theorem tri_3_at_421_dead : TriangleDead 194 14 [421] 0 :=
  (fitL setting half 18 194).cut tri_3_945 <|
  (fitL setting half 18 194).cut tri_3_946 <|
  (fitL setting half 18 194).cut tri_3_947 <|
  openL setting tri_3_at_421_second
theorem tri_3_at_422_second : SecondDead (triangleB 194 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_954 <|
  (goodL setting half 18 14 _).cutZ tri_3_955 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_956 <|
  ColdY.none
theorem tri_3_at_422_dead : TriangleDead 194 14 [422] 0 :=
  (fitL setting half 18 194).cut tri_3_951 <|
  (fitL setting half 18 194).cut tri_3_952 <|
  (fitL setting half 18 194).cut tri_3_953 <|
  openL setting tri_3_at_422_second
theorem tri_3_at_425_dead : TriangleDead 194 14 [425] 0 :=
  (fitL setting half 18 194).cut tri_3_958 <|
  (fitL setting half 18 194).cut tri_3_959 <|
  (fitL setting half 18 194).cut tri_3_960 <|
  (fitL setting half 18 194).stop tri_3_961
theorem tri_3_at_426_second : SecondDead (triangleB 194 14 [426]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_965 <|
  (goodL setting half 18 14 _).cutZ tri_3_966 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_967 <|
  ColdY.none
theorem tri_3_at_426_dead : TriangleDead 194 14 [426] 0 :=
  (fitL setting half 18 194).cut tri_3_962 <|
  (fitL setting half 18 194).cut tri_3_963 <|
  (fitL setting half 18 194).cut tri_3_964 <|
  openL setting tri_3_at_426_second
theorem tri_3_at_430_dead : TriangleDead 194 14 [430] 0 :=
  (fitL setting half 18 194).cut tri_3_969 <|
  (fitL setting half 18 194).cut tri_3_970 <|
  (fitL setting half 18 194).cut tri_3_971 <|
  (fitL setting half 18 194).stop tri_3_972
theorem tri_3_at_431_second : SecondDead (triangleB 194 14 [431]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_975 <|
  (goodL setting half 18 14 _).cutZ tri_3_976 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_977 <|
  ColdY.none
theorem tri_3_at_431_dead : TriangleDead 194 14 [431] 0 :=
  (fitL setting half 18 194).cut tri_3_973 <|
  (fitL setting half 18 194).cut tri_3_974 <|
  openL setting tri_3_at_431_second
theorem tri_3_at_432_second : SecondDead (triangleB 194 14 [432]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_982 <|
  (goodL setting half 18 14 _).cutZ tri_3_983 <|
  (goodL setting half 18 14 _).cutZ tri_3_984 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_985 <|
  ColdY.none
theorem tri_3_at_432_dead : TriangleDead 194 14 [432] 0 :=
  (fitL setting half 18 194).cut tri_3_978 <|
  (fitL setting half 18 194).cut tri_3_979 <|
  (fitL setting half 18 194).cut tri_3_980 <|
  (fitL setting half 18 194).cut tri_3_981 <|
  openL setting tri_3_at_432_second
theorem tri_3_at_442_second : SecondDead (triangleB 194 14 [442]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_989 <|
  (goodL setting half 18 14 _).cutZ tri_3_990 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_991 <|
  ColdY.none
theorem tri_3_at_442_dead : TriangleDead 194 14 [442] 0 :=
  (fitL setting half 18 194).cut tri_3_987 <|
  (fitL setting half 18 194).cut tri_3_988 <|
  openL setting tri_3_at_442_second
theorem tri_3_at_443_second : SecondDead (triangleB 194 14 [443]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_994 <|
  (goodL setting half 18 14 _).cutZ tri_3_995 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_996 <|
  ColdY.none
theorem tri_3_at_443_dead : TriangleDead 194 14 [443] 0 :=
  (fitL setting half 18 194).cut tri_3_992 <|
  (fitL setting half 18 194).cut tri_3_993 <|
  openL setting tri_3_at_443_second
theorem tri_3_at_444_second : SecondDead (triangleB 194 14 [444]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_999 <|
  (goodL setting half 18 14 _).cutZ tri_3_1000 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1001 <|
  ColdY.none
theorem tri_3_at_444_dead : TriangleDead 194 14 [444] 0 :=
  (fitL setting half 18 194).cut tri_3_997 <|
  (fitL setting half 18 194).cut tri_3_998 <|
  openL setting tri_3_at_444_second
theorem tri_3_at_448_second : SecondDead (triangleB 194 14 [448]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1006 <|
  (goodL setting half 18 14 _).cutZ tri_3_1007 <|
  (goodL setting half 18 14 _).cutZ tri_3_1008 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1009 <|
  ColdY.none
theorem tri_3_at_448_dead : TriangleDead 194 14 [448] 0 :=
  (fitL setting half 18 194).cut tri_3_1003 <|
  (fitL setting half 18 194).cut tri_3_1004 <|
  (fitL setting half 18 194).cut tri_3_1005 <|
  openL setting tri_3_at_448_second
theorem tri_3_at_449_second : SecondDead (triangleB 194 14 [449]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1013 <|
  (goodL setting half 18 14 _).cutZ tri_3_1014 <|
  (goodL setting half 18 14 _).cutZ tri_3_1015 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1016 <|
  ColdY.none
theorem tri_3_at_449_dead : TriangleDead 194 14 [449] 0 :=
  (fitL setting half 18 194).cut tri_3_1010 <|
  (fitL setting half 18 194).cut tri_3_1011 <|
  (fitL setting half 18 194).cut tri_3_1012 <|
  openL setting tri_3_at_449_second
theorem tri_3_at_452_second : SecondDead (triangleB 194 14 [452]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1021 <|
  (goodL setting half 18 14 _).cutZ tri_3_1022 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1023 <|
  ColdY.none
theorem tri_3_at_452_dead : TriangleDead 194 14 [452] 0 :=
  (fitL setting half 18 194).cut tri_3_1018 <|
  (fitL setting half 18 194).cut tri_3_1019 <|
  (fitL setting half 18 194).cut tri_3_1020 <|
  openL setting tri_3_at_452_second
theorem tri_3_at_453_second : SecondDead (triangleB 194 14 [453]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1026 <|
  (goodL setting half 18 14 _).cutZ tri_3_1027 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1028 <|
  ColdY.none
theorem tri_3_at_453_dead : TriangleDead 194 14 [453] 0 :=
  (fitL setting half 18 194).cut tri_3_1024 <|
  (fitL setting half 18 194).cut tri_3_1025 <|
  openL setting tri_3_at_453_second
theorem tri_3_at_454_second : SecondDead (triangleB 194 14 [454]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1031 <|
  (goodL setting half 18 14 _).cutZ tri_3_1032 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1033 <|
  ColdY.none
theorem tri_3_at_454_dead : TriangleDead 194 14 [454] 0 :=
  (fitL setting half 18 194).cut tri_3_1029 <|
  (fitL setting half 18 194).cut tri_3_1030 <|
  openL setting tri_3_at_454_second
theorem tri_3_at_457_second : SecondDead (triangleB 194 14 [457]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1038 <|
  (goodL setting half 18 14 _).cutZ tri_3_1039 <|
  (goodL setting half 18 14 _).cutZ tri_3_1040 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1041 <|
  ColdY.none
theorem tri_3_at_457_dead : TriangleDead 194 14 [457] 0 :=
  (fitL setting half 18 194).cut tri_3_1035 <|
  (fitL setting half 18 194).cut tri_3_1036 <|
  (fitL setting half 18 194).cut tri_3_1037 <|
  openL setting tri_3_at_457_second
theorem tri_3_at_464_second : SecondDead (triangleB 194 14 [464]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1045 <|
  (goodL setting half 18 14 _).cutZ tri_3_1046 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1047 <|
  ColdY.none
theorem tri_3_at_464_dead : TriangleDead 194 14 [464] 0 :=
  (fitL setting half 18 194).cut tri_3_1043 <|
  (fitL setting half 18 194).cut tri_3_1044 <|
  openL setting tri_3_at_464_second
theorem tri_3_at_466_second : SecondDead (triangleB 194 14 [466]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1051 <|
  (goodL setting half 18 14 _).cutZ tri_3_1052 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1053 <|
  ColdY.none
theorem tri_3_at_466_dead : TriangleDead 194 14 [466] 0 :=
  (fitL setting half 18 194).cut tri_3_1049 <|
  (fitL setting half 18 194).cut tri_3_1050 <|
  openL setting tri_3_at_466_second
theorem tri_3_at_468_second : SecondDead (triangleB 194 14 [468]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1057 <|
  (goodL setting half 18 14 _).cutZ tri_3_1058 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1059 <|
  ColdY.none
theorem tri_3_at_468_dead : TriangleDead 194 14 [468] 0 :=
  (fitL setting half 18 194).cut tri_3_1055 <|
  (fitL setting half 18 194).cut tri_3_1056 <|
  openL setting tri_3_at_468_second
theorem tri_3_at_484_second : SecondDead (triangleB 194 14 [484]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1063 <|
  (goodL setting half 18 14 _).cutZ tri_3_1064 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1065 <|
  ColdY.none
theorem tri_3_at_484_dead : TriangleDead 194 14 [484] 0 :=
  (fitL setting half 18 194).cut tri_3_1061 <|
  (fitL setting half 18 194).cut tri_3_1062 <|
  openL setting tri_3_at_484_second
theorem tri_3_at_490_dead : TriangleDead 194 14 [490] 0 :=
  (fitL setting half 18 194).cut tri_3_1067 <|
  (fitL setting half 18 194).cut tri_3_1068 <|
  (fitL setting half 18 194).stop tri_3_1069
theorem tri_3_at_498_second : SecondDead (triangleB 194 14 [498]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1073 <|
  (goodL setting half 18 14 _).cutZ tri_3_1074 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1075 <|
  ColdY.none
theorem tri_3_at_498_dead : TriangleDead 194 14 [498] 0 :=
  (fitL setting half 18 194).cut tri_3_1071 <|
  (fitL setting half 18 194).cut tri_3_1072 <|
  openL setting tri_3_at_498_second
theorem tri_3_at_500_second : SecondDead (triangleB 194 14 [500]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1079 <|
  (goodL setting half 18 14 _).cutZ tri_3_1080 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1081 <|
  ColdY.none
theorem tri_3_at_500_dead : TriangleDead 194 14 [500] 0 :=
  (fitL setting half 18 194).cut tri_3_1077 <|
  (fitL setting half 18 194).cut tri_3_1078 <|
  openL setting tri_3_at_500_second
theorem tri_3_at_506_second : SecondDead (triangleB 194 14 [506]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1085 <|
  (goodL setting half 18 14 _).cutZ tri_3_1086 <|
  (goodL setting half 18 14 _).cutZ tri_3_1087 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1088 <|
  ColdY.none
theorem tri_3_at_506_dead : TriangleDead 194 14 [506] 0 :=
  (fitL setting half 18 194).cut tri_3_1083 <|
  (fitL setting half 18 194).cut tri_3_1084 <|
  openL setting tri_3_at_506_second
theorem tri_3_at_508_second : SecondDead (triangleB 194 14 [508]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1092 <|
  (goodL setting half 18 14 _).cutZ tri_3_1093 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1094 <|
  ColdY.none
theorem tri_3_at_508_dead : TriangleDead 194 14 [508] 0 :=
  (fitL setting half 18 194).cut tri_3_1090 <|
  (fitL setting half 18 194).cut tri_3_1091 <|
  openL setting tri_3_at_508_second
theorem tri_3_at_509_second : SecondDead (triangleB 194 14 [509]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1097 <|
  (goodL setting half 18 14 _).cutZ tri_3_1098 <|
  (goodL setting half 18 14 _).cutZ tri_3_1099 <|
  (goodL setting half 18 14 _).cutZ tri_3_1100 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1101 <|
  ColdY.none
theorem tri_3_at_509_dead : TriangleDead 194 14 [509] 0 :=
  (fitL setting half 18 194).cut tri_3_1095 <|
  (fitL setting half 18 194).cut tri_3_1096 <|
  openL setting tri_3_at_509_second
theorem tri_3_at_513_second : SecondDead (triangleB 194 14 [513]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1104 <|
  (goodL setting half 18 14 _).cutZ tri_3_1105 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1106 <|
  ColdY.none
theorem tri_3_at_513_dead : TriangleDead 194 14 [513] 0 :=
  (fitL setting half 18 194).cut tri_3_1103 <|
  openL setting tri_3_at_513_second
theorem tri_3_at_515_second : SecondDead (triangleB 194 14 [515]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1110 <|
  (goodL setting half 18 14 _).cutZ tri_3_1111 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1112 <|
  ColdY.none
theorem tri_3_at_515_dead : TriangleDead 194 14 [515] 0 :=
  (fitL setting half 18 194).cut tri_3_1108 <|
  (fitL setting half 18 194).cut tri_3_1109 <|
  openL setting tri_3_at_515_second
theorem tri_3_at_528_second : SecondDead (triangleB 194 14 [528]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1115 <|
  (goodL setting half 18 14 _).cutZ tri_3_1116 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1117 <|
  ColdY.none
theorem tri_3_at_528_dead : TriangleDead 194 14 [528] 0 :=
  (fitL setting half 18 194).cut tri_3_1114 <|
  openL setting tri_3_at_528_second
theorem tri_3_at_529_dead : TriangleDead 194 14 [529] 0 :=
  (fitL setting half 18 194).cut tri_3_1118 <|
  (fitL setting half 18 194).cut tri_3_1119 <|
  (fitL setting half 18 194).stop tri_3_1120
theorem tri_3_at_533_second : SecondDead (triangleB 194 14 [533]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1123 <|
  (goodL setting half 18 14 _).cutZ tri_3_1124 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1125 <|
  ColdY.none
theorem tri_3_at_533_dead : TriangleDead 194 14 [533] 0 :=
  (fitL setting half 18 194).cut tri_3_1122 <|
  openL setting tri_3_at_533_second
theorem tri_3_at_536_dead : TriangleDead 194 14 [536] 0 :=
  (fitL setting half 18 194).cut tri_3_1127 <|
  (fitL setting half 18 194).stop tri_3_1128
theorem tri_3_at_541_second : SecondDead (triangleB 194 14 [541]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1131 <|
  (goodL setting half 18 14 _).cutZ tri_3_1132 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1133 <|
  ColdY.none
theorem tri_3_at_541_dead : TriangleDead 194 14 [541] 0 :=
  (fitL setting half 18 194).cut tri_3_1130 <|
  openL setting tri_3_at_541_second
theorem tri_3_at_546_dead : TriangleDead 194 14 [546] 0 :=
  (fitL setting half 18 194).cut tri_3_1135 <|
  (fitL setting half 18 194).stop tri_3_1136
theorem tri_3_at_555_dead : TriangleDead 194 14 [555] 0 :=
  (fitL setting half 18 194).cut tri_3_1138 <|
  (fitL setting half 18 194).stop tri_3_1139
theorem tri_3_at_560_second : SecondDead (triangleB 194 14 [560]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1143 <|
  (goodL setting half 18 14 _).cutZ tri_3_1144 <|
  (goodL setting half 18 14 _).cutZ tri_3_1145 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1146 <|
  ColdY.none
theorem tri_3_at_560_dead : TriangleDead 194 14 [560] 0 :=
  (fitL setting half 18 194).cut tri_3_1141 <|
  (fitL setting half 18 194).cut tri_3_1142 <|
  openL setting tri_3_at_560_second
theorem tri_3_at_569_second : SecondDead (triangleB 194 14 [569]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1149 <|
  (goodL setting half 18 14 _).cutZ tri_3_1150 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1151 <|
  ColdY.none
theorem tri_3_at_569_dead : TriangleDead 194 14 [569] 0 :=
  (fitL setting half 18 194).cut tri_3_1148 <|
  openL setting tri_3_at_569_second
theorem tri_3_at_573_second : SecondDead (triangleB 194 14 [573]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1155 <|
  (goodL setting half 18 14 _).cutZ tri_3_1156 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1157 <|
  ColdY.none
theorem tri_3_at_573_dead : TriangleDead 194 14 [573] 0 :=
  (fitL setting half 18 194).cut tri_3_1153 <|
  (fitL setting half 18 194).cut tri_3_1154 <|
  openL setting tri_3_at_573_second
theorem tri_3_at_575_dead : TriangleDead 194 14 [575] 0 :=
  (fitL setting half 18 194).cut tri_3_1159 <|
  (fitL setting half 18 194).stop tri_3_1160
theorem tri_3_at_578_dead : TriangleDead 194 14 [578] 0 :=
  (fitL setting half 18 194).cut tri_3_1162 <|
  (fitL setting half 18 194).stop tri_3_1163
theorem tri_3_at_584_second : SecondDead (triangleB 194 14 [584]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1166 <|
  (goodL setting half 18 14 _).cutZ tri_3_1167 <|
  (goodL setting half 18 14 _).cutZ tri_3_1168 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1169 <|
  ColdY.none
theorem tri_3_at_584_dead : TriangleDead 194 14 [584] 0 :=
  (fitL setting half 18 194).cut tri_3_1165 <|
  openL setting tri_3_at_584_second
theorem tri_3_at_589_second : SecondDead (triangleB 194 14 [589]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1172 <|
  (goodL setting half 18 14 _).cutZ tri_3_1173 <|
  (goodL setting half 18 14 _).cutZ tri_3_1174 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1175 <|
  ColdY.none
theorem tri_3_at_589_dead : TriangleDead 194 14 [589] 0 :=
  (fitL setting half 18 194).cut tri_3_1171 <|
  openL setting tri_3_at_589_second
theorem tri_3_at_590_second : SecondDead (triangleB 194 14 [590]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1177 <|
  (goodL setting half 18 14 _).cutZ tri_3_1178 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1179 <|
  ColdY.none
theorem tri_3_at_590_dead : TriangleDead 194 14 [590] 0 :=
  (fitL setting half 18 194).cut tri_3_1176 <|
  openL setting tri_3_at_590_second
theorem tri_3_at_592_second : SecondDead (triangleB 194 14 [592]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1182 <|
  (goodL setting half 18 14 _).cutZ tri_3_1183 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1184 <|
  ColdY.none
theorem tri_3_at_592_dead : TriangleDead 194 14 [592] 0 :=
  (fitL setting half 18 194).cut tri_3_1181 <|
  openL setting tri_3_at_592_second
theorem tri_3_at_599_second : SecondDead (triangleB 194 14 [599]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1187 <|
  (goodL setting half 18 14 _).cutZ tri_3_1188 <|
  (goodL setting half 18 14 _).cutZ tri_3_1189 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1190 <|
  ColdY.none
theorem tri_3_at_599_dead : TriangleDead 194 14 [599] 0 :=
  (fitL setting half 18 194).cut tri_3_1186 <|
  openL setting tri_3_at_599_second
theorem tri_3_at_602_second : SecondDead (triangleB 194 14 [602]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1193 <|
  (goodL setting half 18 14 _).cutZ tri_3_1194 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1195 <|
  ColdY.none
theorem tri_3_at_602_dead : TriangleDead 194 14 [602] 0 :=
  (fitL setting half 18 194).cut tri_3_1192 <|
  openL setting tri_3_at_602_second
theorem tri_3_at_616_second : SecondDead (triangleB 194 14 [616]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1198 <|
  (goodL setting half 18 14 _).cutZ tri_3_1199 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1200 <|
  ColdY.none
theorem tri_3_at_616_dead : TriangleDead 194 14 [616] 0 :=
  (fitL setting half 18 194).cut tri_3_1197 <|
  openL setting tri_3_at_616_second
theorem tri_3_at_619_second : SecondDead (triangleB 194 14 [619]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1203 <|
  (goodL setting half 18 14 _).cutZ tri_3_1204 <|
  (goodL setting half 18 14 _).cutZ tri_3_1205 <|
  (goodL setting half 18 14 _).cutZ tri_3_1206 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1207 <|
  ColdY.none
theorem tri_3_at_619_dead : TriangleDead 194 14 [619] 0 :=
  (fitL setting half 18 194).cut tri_3_1202 <|
  openL setting tri_3_at_619_second
theorem tri_3_at_636_second : SecondDead (triangleB 194 14 [636]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1210 <|
  (goodL setting half 18 14 _).cutZ tri_3_1211 <|
  (goodL setting half 18 14 _).cutZ tri_3_1212 <|
  (goodL setting half 18 14 _).cutZ tri_3_1213 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1214 <|
  ColdY.none
theorem tri_3_at_636_dead : TriangleDead 194 14 [636] 0 :=
  (fitL setting half 18 194).cut tri_3_1209 <|
  openL setting tri_3_at_636_second
theorem tri_3_at_640_second : SecondDead (triangleB 194 14 [640]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1217 <|
  (goodL setting half 18 14 _).cutZ tri_3_1218 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1219 <|
  ColdY.none
theorem tri_3_at_640_dead : TriangleDead 194 14 [640] 0 :=
  (fitL setting half 18 194).cut tri_3_1216 <|
  openL setting tri_3_at_640_second
theorem tri_3_at_641_second : SecondDead (triangleB 194 14 [641]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1221 <|
  (goodL setting half 18 14 _).cutZ tri_3_1222 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1223 <|
  ColdY.none
theorem tri_3_at_641_dead : TriangleDead 194 14 [641] 0 :=
  (fitL setting half 18 194).cut tri_3_1220 <|
  openL setting tri_3_at_641_second
theorem tri_3_at_642_second : SecondDead (triangleB 194 14 [642]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1225 <|
  (goodL setting half 18 14 _).cutZ tri_3_1226 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1227 <|
  ColdY.none
theorem tri_3_at_642_dead : TriangleDead 194 14 [642] 0 :=
  (fitL setting half 18 194).cut tri_3_1224 <|
  openL setting tri_3_at_642_second
theorem tri_3_at_646_second : SecondDead (triangleB 194 14 [646]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1230 <|
  (goodL setting half 18 14 _).cutZ tri_3_1231 <|
  (goodL setting half 18 14 _).cutZ tri_3_1232 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1233 <|
  ColdY.none
theorem tri_3_at_646_dead : TriangleDead 194 14 [646] 0 :=
  (fitL setting half 18 194).cut tri_3_1229 <|
  openL setting tri_3_at_646_second
theorem tri_3_at_662_second : SecondDead (triangleB 194 14 [662]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1238 <|
  (goodL setting half 18 14 _).cutZ tri_3_1239 <|
  (goodL setting half 18 14 _).cutZ tri_3_1240 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1241 <|
  ColdY.none
theorem tri_3_at_662_dead : TriangleDead 194 14 [662] 0 :=
  (fitL setting half 18 194).cut tri_3_1237 <|
  openL setting tri_3_at_662_second
theorem tri_3_at_666_second : SecondDead (triangleB 194 14 [666]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1244 <|
  (goodL setting half 18 14 _).cutZ tri_3_1245 <|
  (goodL setting half 18 14 _).cutZ tri_3_1246 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1247 <|
  ColdY.none
theorem tri_3_at_666_dead : TriangleDead 194 14 [666] 0 :=
  (fitL setting half 18 194).cut tri_3_1243 <|
  openL setting tri_3_at_666_second
theorem tri_3_at_678_second : SecondDead (triangleB 194 14 [678]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_3_1250 <|
  (goodL setting half 18 14 _).cutZ tri_3_1251 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_3_1252 <|
  ColdY.none
theorem tri_3_at_678_dead : TriangleDead 194 14 [678] 0 :=
  (fitL setting half 18 194).cut tri_3_1249 <|
  openL setting tri_3_at_678_second
theorem tri_3_second_b27 : SecondDead (triangleB 194 15 []) 14 [(false,27)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_3_1375 <|
  (goodL setting half 18 15 _).cutZ tri_3_1376 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_3_1377 <|
  ColdY.none
theorem tri_3_second : SecondDead (triangleB 194 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_3_1254 <|
  (goodL setting half 18 15 _).cutZ tri_3_1255 <|
  (goodL setting half 18 15 _).cutZ tri_3_1256 <|
  (goodL setting half 18 15 _).cutZ tri_3_1257 <|
  (goodL setting half 18 15 _).cutZ tri_3_1258 <|
  (goodL setting half 18 15 _).cutZ tri_3_1259 <|
  (goodL setting half 18 15 _).cutZ tri_3_1260 <|
  (goodL setting half 18 15 _).cutZ tri_3_1261 <|
  (goodL setting half 18 15 _).cutZ tri_3_1262 <|
  (goodL setting half 18 15 _).cutZ tri_3_1263 <|
  (goodL setting half 18 15 _).cutZ tri_3_1264 <|
  (goodL setting half 18 15 _).cutZ tri_3_1265 <|
  (goodL setting half 18 15 _).cutZ tri_3_1266 <|
  (goodL setting half 18 15 _).cutZ tri_3_1267 <|
  (goodL setting half 18 15 _).cutZ tri_3_1268 <|
  (goodL setting half 18 15 _).cutZ tri_3_1269 <|
  (goodL setting half 18 15 _).cutZ tri_3_1270 <|
  (goodL setting half 18 15 _).cutZ tri_3_1271 <|
  (goodL setting half 18 15 _).cutZ tri_3_1272 <|
  (goodL setting half 18 15 _).cutZ tri_3_1273 <|
  (goodL setting half 18 15 _).cutZ tri_3_1274 <|
  (goodL setting half 18 15 _).cutZ tri_3_1275 <|
  (goodL setting half 18 15 _).cutZ tri_3_1276 <|
  (goodL setting half 18 15 _).cutZ tri_3_1277 <|
  (goodL setting half 18 15 _).cutZ tri_3_1278 <|
  (goodL setting half 18 15 _).cutZ tri_3_1279 <|
  (goodL setting half 18 15 _).cutZ tri_3_1280 <|
  (goodL setting half 18 15 _).cutZ tri_3_1281 <|
  (goodL setting half 18 15 _).cutZ tri_3_1282 <|
  (goodL setting half 18 15 _).cutZ tri_3_1283 <|
  (goodL setting half 18 15 _).cutZ tri_3_1284 <|
  (goodL setting half 18 15 _).cutZ tri_3_1285 <|
  (goodL setting half 18 15 _).cutZ tri_3_1286 <|
  (goodL setting half 18 15 _).cutZ tri_3_1287 <|
  (goodL setting half 18 15 _).cutZ tri_3_1288 <|
  (goodL setting half 18 15 _).cutZ tri_3_1289 <|
  (goodL setting half 18 15 _).cutZ tri_3_1290 <|
  (goodL setting half 18 15 _).cutZ tri_3_1291 <|
  (goodL setting half 18 15 _).cutZ tri_3_1292 <|
  (goodL setting half 18 15 _).cutZ tri_3_1293 <|
  (goodL setting half 18 15 _).cutZ tri_3_1294 <|
  (goodL setting half 18 15 _).cutZ tri_3_1295 <|
  (goodL setting half 18 15 _).cutZ tri_3_1296 <|
  (goodL setting half 18 15 _).cutZ tri_3_1297 <|
  (goodL setting half 18 15 _).cutZ tri_3_1298 <|
  (goodL setting half 18 15 _).cutZ tri_3_1299 <|
  (goodL setting half 18 15 _).cutZ tri_3_1300 <|
  (goodL setting half 18 15 _).cutZ tri_3_1301 <|
  (goodL setting half 18 15 _).cutZ tri_3_1302 <|
  (goodL setting half 18 15 _).cutZ tri_3_1303 <|
  (goodL setting half 18 15 _).cutZ tri_3_1304 <|
  (goodL setting half 18 15 _).cutZ tri_3_1305 <|
  (goodL setting half 18 15 _).cutZ tri_3_1306 <|
  (goodL setting half 18 15 _).cutZ tri_3_1307 <|
  (goodL setting half 18 15 _).cutZ tri_3_1308 <|
  (goodL setting half 18 15 _).cutZ tri_3_1309 <|
  (goodL setting half 18 15 _).cutZ tri_3_1310 <|
  (goodL setting half 18 15 _).cutZ tri_3_1311 <|
  (goodL setting half 18 15 _).cutZ tri_3_1312 <|
  (goodL setting half 18 15 _).cutZ tri_3_1313 <|
  (goodL setting half 18 15 _).cutZ tri_3_1314 <|
  (goodL setting half 18 15 _).cutZ tri_3_1315 <|
  (goodL setting half 18 15 _).cutZ tri_3_1316 <|
  (goodL setting half 18 15 _).cutZ tri_3_1317 <|
  (goodL setting half 18 15 _).cutZ tri_3_1318 <|
  (goodL setting half 18 15 _).cutZ tri_3_1319 <|
  (goodL setting half 18 15 _).cutZ tri_3_1320 <|
  (goodL setting half 18 15 _).cutZ tri_3_1321 <|
  (goodL setting half 18 15 _).cutZ tri_3_1322 <|
  (goodL setting half 18 15 _).cutZ tri_3_1323 <|
  (goodL setting half 18 15 _).cutZ tri_3_1324 <|
  (goodL setting half 18 15 _).cutZ tri_3_1325 <|
  (goodL setting half 18 15 _).cutZ tri_3_1326 <|
  (goodL setting half 18 15 _).cutZ tri_3_1327 <|
  (goodL setting half 18 15 _).cutZ tri_3_1328 <|
  (goodL setting half 18 15 _).cutZ tri_3_1329 <|
  (goodL setting half 18 15 _).cutZ tri_3_1330 <|
  (goodL setting half 18 15 _).cutZ tri_3_1331 <|
  (goodL setting half 18 15 _).cutZ tri_3_1332 <|
  (goodL setting half 18 15 _).cutZ tri_3_1333 <|
  (goodL setting half 18 15 _).cutZ tri_3_1334 <|
  (goodL setting half 18 15 _).cutZ tri_3_1335 <|
  (goodL setting half 18 15 _).cutZ tri_3_1336 <|
  (goodL setting half 18 15 _).cutZ tri_3_1337 <|
  (goodL setting half 18 15 _).cutZ tri_3_1338 <|
  (goodL setting half 18 15 _).cutZ tri_3_1339 <|
  (goodL setting half 18 15 _).cutZ tri_3_1340 <|
  (goodL setting half 18 15 _).cutZ tri_3_1341 <|
  (goodL setting half 18 15 _).cutZ tri_3_1342 <|
  (goodL setting half 18 15 _).cutZ tri_3_1343 <|
  (goodL setting half 18 15 _).cutZ tri_3_1344 <|
  (goodL setting half 18 15 _).cutZ tri_3_1345 <|
  (goodL setting half 18 15 _).cutZ tri_3_1346 <|
  (goodL setting half 18 15 _).cutZ tri_3_1347 <|
  (goodL setting half 18 15 _).cutZ tri_3_1348 <|
  (goodL setting half 18 15 _).cutZ tri_3_1349 <|
  (goodL setting half 18 15 _).cutZ tri_3_1350 <|
  (goodL setting half 18 15 _).cutZ tri_3_1351 <|
  (goodL setting half 18 15 _).cutZ tri_3_1352 <|
  (goodL setting half 18 15 _).cutZ tri_3_1353 <|
  (goodL setting half 18 15 _).cutZ tri_3_1354 <|
  (goodL setting half 18 15 _).cutZ tri_3_1355 <|
  (goodL setting half 18 15 _).cutZ tri_3_1356 <|
  (goodL setting half 18 15 _).cutZ tri_3_1357 <|
  (goodL setting half 18 15 _).cutZ tri_3_1358 <|
  (goodL setting half 18 15 _).cutZ tri_3_1359 <|
  (goodL setting half 18 15 _).cutZ tri_3_1360 <|
  (goodL setting half 18 15 _).cutZ tri_3_1361 <|
  (goodL setting half 18 15 _).cutZ tri_3_1362 <|
  (goodL setting half 18 15 _).cutZ tri_3_1363 <|
  (goodL setting half 18 15 _).cutZ tri_3_1364 <|
  (goodL setting half 18 15 _).cutZ tri_3_1365 <|
  (goodL setting half 18 15 _).cutZ tri_3_1366 <|
  (goodL setting half 18 15 _).cutZ tri_3_1367 <|
  (goodL setting half 18 15 _).cutZ tri_3_1368 <|
  (goodL setting half 18 15 _).cutZ tri_3_1369 <|
  (goodL setting half 18 15 _).cutZ tri_3_1370 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_3_1371 <|
  (goodL setting half 18 15 _).cutY tri_3_1372 <|
  (goodL setting half 18 15 _).cutY tri_3_1373 <|
  (goodL setting half 18 15 _).cutY tri_3_1374 <|
  (goodL setting half 18 15 _).pointY (ways := []) (x := 27) tri_3_second_b27 <|
  (goodL setting half 18 15 _).cutY tri_3_1378 <|
  (goodL setting half 18 15 _).cutY tri_3_1379 <|
  (goodL setting half 18 15 _).cutY tri_3_1380 <|
  (goodL setting half 18 15 _).cutY tri_3_1381 <|
  (goodL setting half 18 15 _).cutY tri_3_1382 <|
  (goodL setting half 18 15 _).cutY tri_3_1383 <|
  (goodL setting half 18 15 _).cutY tri_3_1384 <|
  (goodL setting half 18 15 _).cutY tri_3_1385 <|
  (goodL setting half 18 15 _).cutY tri_3_1386 <|
  (goodL setting half 18 15 _).cutY tri_3_1387 <|
  (goodL setting half 18 15 _).cutY tri_3_1388 <|
  (goodL setting half 18 15 _).cutY tri_3_1389 <|
  (goodL setting half 18 15 _).cutY tri_3_1390 <|
  (goodL setting half 18 15 _).cutY tri_3_1391 <|
  (goodL setting half 18 15 _).cutY tri_3_1392 <|
  (goodL setting half 18 15 _).cutY tri_3_1393 <|
  (goodL setting half 18 15 _).cutY tri_3_1394 <|
  (goodL setting half 18 15 _).cutY tri_3_1395 <|
  (goodL setting half 18 15 _).cutY tri_3_1396 <|
  (goodL setting half 18 15 _).cutY tri_3_1397 <|
  ColdY.none
theorem tri_3 : TriangleDead 194 15 [] 0 :=
  (fitL setting half 18 194).cut tri_3_1 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_4_dead <|
  (fitL setting half 18 194).cut tri_3_21 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_6_dead <|
  (fitL setting half 18 194).cut tri_3_39 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_10_dead <|
  (fitL setting half 18 194).cut tri_3_55 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_12_dead <|
  (fitL setting half 18 194).cut tri_3_68 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_14_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_15_dead <|
  (fitL setting half 18 194).cut tri_3_95 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_25_dead <|
  (fitL setting half 18 194).cut tri_3_103 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_29_dead <|
  (fitL setting half 18 194).cut tri_3_119 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_31_dead <|
  (fitL setting half 18 194).cut tri_3_139 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_35_dead <|
  (fitL setting half 18 194).cut tri_3_157 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_38_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_39_dead <|
  (fitL setting half 18 194).cut tri_3_182 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_50_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_51_dead <|
  (fitL setting half 18 194).cut tri_3_208 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_70_dead <|
  (fitL setting half 18 194).cut tri_3_224 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_74_dead <|
  (fitL setting half 18 194).cut tri_3_236 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_81_dead <|
  (fitL setting half 18 194).cut tri_3_250 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_83_dead <|
  (fitL setting half 18 194).cut tri_3_264 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_86_dead <|
  (fitL setting half 18 194).cut tri_3_279 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_88_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_89_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_90_dead <|
  (fitL setting half 18 194).cut tri_3_311 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_92_dead <|
  (fitL setting half 18 194).cut tri_3_327 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_102_dead <|
  (fitL setting half 18 194).cut tri_3_335 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_104_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_105_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_106_dead <|
  (fitL setting half 18 194).cut tri_3_367 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_111_dead <|
  (fitL setting half 18 194).cut tri_3_383 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_113_dead <|
  (fitL setting half 18 194).cut tri_3_392 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_120_dead <|
  (fitL setting half 18 194).cut tri_3_404 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_124_dead <|
  (fitL setting half 18 194).cut tri_3_417 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_143_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_144_dead <|
  (fitL setting half 18 194).cut tri_3_438 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_155_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_156_dead <|
  (fitL setting half 18 194).cut tri_3_454 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_159_dead <|
  (fitL setting half 18 194).cut tri_3_465 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_163_dead <|
  (fitL setting half 18 194).cut tri_3_475 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_165_dead <|
  (fitL setting half 18 194).cut tri_3_487 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_169_dead <|
  (fitL setting half 18 194).cut tri_3_499 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_179_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_180_dead <|
  (fitL setting half 18 194).cut tri_3_519 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_182_dead <|
  (fitL setting half 18 194).cut tri_3_530 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_184_dead <|
  (fitL setting half 18 194).cut tri_3_539 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_188_dead <|
  (fitL setting half 18 194).cut tri_3_546 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_190_dead <|
  (fitL setting half 18 194).cut tri_3_558 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_196_dead <|
  (fitL setting half 18 194).cut tri_3_568 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_204_dead <|
  (fitL setting half 18 194).cut tri_3_578 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_208_dead <|
  (fitL setting half 18 194).cut tri_3_585 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_212_dead <|
  (fitL setting half 18 194).cut tri_3_595 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_217_dead <|
  (fitL setting half 18 194).cut tri_3_604 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_219_dead <|
  (fitL setting half 18 194).cut tri_3_613 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_223_dead <|
  (fitL setting half 18 194).cut tri_3_627 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_227_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_228_dead <|
  (fitL setting half 18 194).cut tri_3_647 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_232_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_233_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_234_dead <|
  (fitL setting half 18 194).cut tri_3_672 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_238_dead <|
  (fitL setting half 18 194).cut tri_3_680 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_255_dead <|
  (fitL setting half 18 194).cut tri_3_685 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_258_dead <|
  (fitL setting half 18 194).cut tri_3_696 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_262_dead <|
  (fitL setting half 18 194).cut tri_3_705 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_272_dead <|
  (fitL setting half 18 194).cut tri_3_713 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_282_dead <|
  (fitL setting half 18 194).cut tri_3_721 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_284_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_285_dead <|
  (fitL setting half 18 194).cut tri_3_741 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_290_dead <|
  (fitL setting half 18 194).cut tri_3_748 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_293_dead <|
  (fitL setting half 18 194).cut tri_3_756 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_296_dead <|
  (fitL setting half 18 194).cut tri_3_767 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_299_dead <|
  (fitL setting half 18 194).cut tri_3_779 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_301_dead <|
  (fitL setting half 18 194).cut tri_3_790 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_314_dead <|
  (fitL setting half 18 194).cut tri_3_799 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_319_dead <|
  (fitL setting half 18 194).cut tri_3_808 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_328_dead <|
  (fitL setting half 18 194).cut tri_3_816 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_333_dead <|
  (fitL setting half 18 194).cut tri_3_820 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_338_dead <|
  (fitL setting half 18 194).cut tri_3_830 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_341_dead <|
  (fitL setting half 18 194).cut tri_3_836 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_345_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_346_dead <|
  (fitL setting half 18 194).cut tri_3_850 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_359_dead <|
  (fitL setting half 18 194).cut tri_3_855 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_361_dead <|
  (fitL setting half 18 194).cut tri_3_864 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_365_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_366_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_367_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_368_dead <|
  (fitL setting half 18 194).cut tri_3_893 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_374_dead <|
  (fitL setting half 18 194).cut tri_3_897 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_376_dead <|
  (fitL setting half 18 194).cut tri_3_901 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_384_dead <|
  (fitL setting half 18 194).cut tri_3_910 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_390_dead <|
  (fitL setting half 18 194).cut tri_3_914 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_406_dead <|
  (fitL setting half 18 194).cut tri_3_921 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_408_dead <|
  (fitL setting half 18 194).cut tri_3_930 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_410_dead <|
  (fitL setting half 18 194).cut tri_3_934 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_417_dead <|
  (fitL setting half 18 194).cut tri_3_938 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_420_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_421_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_422_dead <|
  (fitL setting half 18 194).cut tri_3_957 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_425_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_426_dead <|
  (fitL setting half 18 194).cut tri_3_968 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_430_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_431_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_432_dead <|
  (fitL setting half 18 194).cut tri_3_986 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_442_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_443_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_444_dead <|
  (fitL setting half 18 194).cut tri_3_1002 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_448_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_449_dead <|
  (fitL setting half 18 194).cut tri_3_1017 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_452_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_453_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_454_dead <|
  (fitL setting half 18 194).cut tri_3_1034 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_457_dead <|
  (fitL setting half 18 194).cut tri_3_1042 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_464_dead <|
  (fitL setting half 18 194).cut tri_3_1048 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_466_dead <|
  (fitL setting half 18 194).cut tri_3_1054 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_468_dead <|
  (fitL setting half 18 194).cut tri_3_1060 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_484_dead <|
  (fitL setting half 18 194).cut tri_3_1066 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_490_dead <|
  (fitL setting half 18 194).cut tri_3_1070 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_498_dead <|
  (fitL setting half 18 194).cut tri_3_1076 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_500_dead <|
  (fitL setting half 18 194).cut tri_3_1082 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_506_dead <|
  (fitL setting half 18 194).cut tri_3_1089 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_508_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_509_dead <|
  (fitL setting half 18 194).cut tri_3_1102 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_513_dead <|
  (fitL setting half 18 194).cut tri_3_1107 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_515_dead <|
  (fitL setting half 18 194).cut tri_3_1113 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_528_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_529_dead <|
  (fitL setting half 18 194).cut tri_3_1121 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_533_dead <|
  (fitL setting half 18 194).cut tri_3_1126 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_536_dead <|
  (fitL setting half 18 194).cut tri_3_1129 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_541_dead <|
  (fitL setting half 18 194).cut tri_3_1134 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_546_dead <|
  (fitL setting half 18 194).cut tri_3_1137 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_555_dead <|
  (fitL setting half 18 194).cut tri_3_1140 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_560_dead <|
  (fitL setting half 18 194).cut tri_3_1147 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_569_dead <|
  (fitL setting half 18 194).cut tri_3_1152 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_573_dead <|
  (fitL setting half 18 194).cut tri_3_1158 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_575_dead <|
  (fitL setting half 18 194).cut tri_3_1161 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_578_dead <|
  (fitL setting half 18 194).cut tri_3_1164 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_584_dead <|
  (fitL setting half 18 194).cut tri_3_1170 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_589_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_590_dead <|
  (fitL setting half 18 194).cut tri_3_1180 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_592_dead <|
  (fitL setting half 18 194).cut tri_3_1185 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_599_dead <|
  (fitL setting half 18 194).cut tri_3_1191 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_602_dead <|
  (fitL setting half 18 194).cut tri_3_1196 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_616_dead <|
  (fitL setting half 18 194).cut tri_3_1201 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_619_dead <|
  (fitL setting half 18 194).cut tri_3_1208 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_636_dead <|
  (fitL setting half 18 194).cut tri_3_1215 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_640_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_641_dead <|
  (fitL setting half 18 194).point (path := []) tri_3_at_642_dead <|
  (fitL setting half 18 194).cut tri_3_1228 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_646_dead <|
  (fitL setting half 18 194).cut tri_3_1234 <|
  (fitL setting half 18 194).cut tri_3_1235 <|
  (fitL setting half 18 194).cut tri_3_1236 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_662_dead <|
  (fitL setting half 18 194).cut tri_3_1242 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_666_dead <|
  (fitL setting half 18 194).cut tri_3_1248 <|
  (fitL setting half 18 194).point (path := []) tri_3_at_678_dead <|
  (fitL setting half 18 194).cut tri_3_1253 <|
  openL setting tri_3_second

end Copies.Q1361
