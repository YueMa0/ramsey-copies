/- q = 1361: the pieces put together, part 5 of 15. -/
import RamseyCopies.Q1361.S030
import RamseyCopies.Q1361.S031
import RamseyCopies.Q1361.S032
import RamseyCopies.Q1361.S033
import RamseyCopies.Q1361.S034
import RamseyCopies.Q1361.S035
import RamseyCopies.Q1361.S036
import RamseyCopies.Q1361.S037

namespace Copies.Q1361
open Copies.Wheel

set_option maxRecDepth 20000        -- chains of up to 248 steps

theorem tri_4_at_2_second : SecondDead (triangleB 4 14 [2]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_8 <|
  (goodL setting half 18 14 _).cutZ tri_4_9 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_10 <|
  ColdY.none
theorem tri_4_at_2_dead : TriangleDead 4 14 [2] 0 :=
  (fitL setting half 18 4).cut tri_4_2 <|
  (fitL setting half 18 4).cut tri_4_3 <|
  (fitL setting half 18 4).cut tri_4_4 <|
  (fitL setting half 18 4).cut tri_4_5 <|
  (fitL setting half 18 4).cut tri_4_6 <|
  (fitL setting half 18 4).cut tri_4_7 <|
  openL setting tri_4_at_2_second
theorem tri_4_at_10_dead : TriangleDead 4 14 [10] 0 :=
  (fitL setting half 18 4).cut tri_4_12 <|
  (fitL setting half 18 4).cut tri_4_13 <|
  (fitL setting half 18 4).cut tri_4_14 <|
  (fitL setting half 18 4).cut tri_4_15 <|
  (fitL setting half 18 4).cut tri_4_16 <|
  (fitL setting half 18 4).cut tri_4_17 <|
  (fitL setting half 18 4).stop tri_4_18
theorem tri_4_at_11_dead : TriangleDead 4 14 [11] 0 :=
  (fitL setting half 18 4).cut tri_4_19 <|
  (fitL setting half 18 4).cut tri_4_20 <|
  (fitL setting half 18 4).cut tri_4_21 <|
  (fitL setting half 18 4).cut tri_4_22 <|
  (fitL setting half 18 4).cut tri_4_23 <|
  (fitL setting half 18 4).cut tri_4_24 <|
  (fitL setting half 18 4).stop tri_4_25
theorem tri_4_at_14_second : SecondDead (triangleB 4 14 [14]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_32 <|
  (goodL setting half 18 14 _).cutZ tri_4_33 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_34 <|
  ColdY.none
theorem tri_4_at_14_dead : TriangleDead 4 14 [14] 0 :=
  (fitL setting half 18 4).cut tri_4_27 <|
  (fitL setting half 18 4).cut tri_4_28 <|
  (fitL setting half 18 4).cut tri_4_29 <|
  (fitL setting half 18 4).cut tri_4_30 <|
  (fitL setting half 18 4).cut tri_4_31 <|
  openL setting tri_4_at_14_second
theorem tri_4_at_15_second : SecondDead (triangleB 4 14 [15]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_45 <|
  (goodL setting half 18 14 _).cutZ tri_4_46 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_47 <|
  ColdY.none
theorem tri_4_at_15_dead : TriangleDead 4 14 [15] 0 :=
  (fitL setting half 18 4).cut tri_4_35 <|
  (fitL setting half 18 4).cut tri_4_36 <|
  (fitL setting half 18 4).cut tri_4_37 <|
  (fitL setting half 18 4).cut tri_4_38 <|
  (fitL setting half 18 4).cut tri_4_39 <|
  (fitL setting half 18 4).cut tri_4_40 <|
  (fitL setting half 18 4).cut tri_4_41 <|
  (fitL setting half 18 4).cut tri_4_42 <|
  (fitL setting half 18 4).cut tri_4_43 <|
  (fitL setting half 18 4).cut tri_4_44 <|
  openL setting tri_4_at_15_second
theorem tri_4_at_16_second : SecondDead (triangleB 4 14 [16]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_55 <|
  (goodL setting half 18 14 _).cutZ tri_4_56 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_57 <|
  ColdY.none
theorem tri_4_at_16_dead : TriangleDead 4 14 [16] 0 :=
  (fitL setting half 18 4).cut tri_4_48 <|
  (fitL setting half 18 4).cut tri_4_49 <|
  (fitL setting half 18 4).cut tri_4_50 <|
  (fitL setting half 18 4).cut tri_4_51 <|
  (fitL setting half 18 4).cut tri_4_52 <|
  (fitL setting half 18 4).cut tri_4_53 <|
  (fitL setting half 18 4).cut tri_4_54 <|
  openL setting tri_4_at_16_second
theorem tri_4_at_18_dead : TriangleDead 4 14 [18] 0 :=
  (fitL setting half 18 4).cut tri_4_59 <|
  (fitL setting half 18 4).cut tri_4_60 <|
  (fitL setting half 18 4).cut tri_4_61 <|
  (fitL setting half 18 4).cut tri_4_62 <|
  (fitL setting half 18 4).cut tri_4_63 <|
  (fitL setting half 18 4).cut tri_4_64 <|
  (fitL setting half 18 4).stop tri_4_65
theorem tri_4_at_19_dead : TriangleDead 4 14 [19] 0 :=
  (fitL setting half 18 4).cut tri_4_66 <|
  (fitL setting half 18 4).cut tri_4_67 <|
  (fitL setting half 18 4).cut tri_4_68 <|
  (fitL setting half 18 4).cut tri_4_69 <|
  (fitL setting half 18 4).cut tri_4_70 <|
  (fitL setting half 18 4).stop tri_4_71
theorem tri_4_at_23_second : SecondDead (triangleB 4 14 [23]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_80 <|
  (goodL setting half 18 14 _).cutZ tri_4_81 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_82 <|
  ColdY.none
theorem tri_4_at_23_dead : TriangleDead 4 14 [23] 0 :=
  (fitL setting half 18 4).cut tri_4_73 <|
  (fitL setting half 18 4).cut tri_4_74 <|
  (fitL setting half 18 4).cut tri_4_75 <|
  (fitL setting half 18 4).cut tri_4_76 <|
  (fitL setting half 18 4).cut tri_4_77 <|
  (fitL setting half 18 4).cut tri_4_78 <|
  (fitL setting half 18 4).cut tri_4_79 <|
  openL setting tri_4_at_23_second
theorem tri_4_at_29_dead : TriangleDead 4 14 [29] 0 :=
  (fitL setting half 18 4).cut tri_4_84 <|
  (fitL setting half 18 4).cut tri_4_85 <|
  (fitL setting half 18 4).cut tri_4_86 <|
  (fitL setting half 18 4).cut tri_4_87 <|
  (fitL setting half 18 4).cut tri_4_88 <|
  (fitL setting half 18 4).stop tri_4_89
theorem tri_4_at_30_dead : TriangleDead 4 14 [30] 0 :=
  (fitL setting half 18 4).cut tri_4_90 <|
  (fitL setting half 18 4).cut tri_4_91 <|
  (fitL setting half 18 4).cut tri_4_92 <|
  (fitL setting half 18 4).cut tri_4_93 <|
  (fitL setting half 18 4).cut tri_4_94 <|
  (fitL setting half 18 4).stop tri_4_95
theorem tri_4_at_34_dead : TriangleDead 4 14 [34] 0 :=
  (fitL setting half 18 4).cut tri_4_97 <|
  (fitL setting half 18 4).cut tri_4_98 <|
  (fitL setting half 18 4).cut tri_4_99 <|
  (fitL setting half 18 4).cut tri_4_100 <|
  (fitL setting half 18 4).cut tri_4_101 <|
  (fitL setting half 18 4).stop tri_4_102
theorem tri_4_at_35_dead : TriangleDead 4 14 [35] 0 :=
  (fitL setting half 18 4).cut tri_4_103 <|
  (fitL setting half 18 4).cut tri_4_104 <|
  (fitL setting half 18 4).cut tri_4_105 <|
  (fitL setting half 18 4).cut tri_4_106 <|
  (fitL setting half 18 4).cut tri_4_107 <|
  (fitL setting half 18 4).cut tri_4_108 <|
  (fitL setting half 18 4).stop tri_4_109
theorem tri_4_at_38_second : SecondDead (triangleB 4 14 [38]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_119 <|
  (goodL setting half 18 14 _).cutZ tri_4_120 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_121 <|
  ColdY.none
theorem tri_4_at_38_dead : TriangleDead 4 14 [38] 0 :=
  (fitL setting half 18 4).cut tri_4_111 <|
  (fitL setting half 18 4).cut tri_4_112 <|
  (fitL setting half 18 4).cut tri_4_113 <|
  (fitL setting half 18 4).cut tri_4_114 <|
  (fitL setting half 18 4).cut tri_4_115 <|
  (fitL setting half 18 4).cut tri_4_116 <|
  (fitL setting half 18 4).cut tri_4_117 <|
  (fitL setting half 18 4).cut tri_4_118 <|
  openL setting tri_4_at_38_second
theorem tri_4_at_39_second : SecondDead (triangleB 4 14 [39]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_128 <|
  (goodL setting half 18 14 _).cutZ tri_4_129 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_130 <|
  ColdY.none
theorem tri_4_at_39_dead : TriangleDead 4 14 [39] 0 :=
  (fitL setting half 18 4).cut tri_4_122 <|
  (fitL setting half 18 4).cut tri_4_123 <|
  (fitL setting half 18 4).cut tri_4_124 <|
  (fitL setting half 18 4).cut tri_4_125 <|
  (fitL setting half 18 4).cut tri_4_126 <|
  (fitL setting half 18 4).cut tri_4_127 <|
  openL setting tri_4_at_39_second
theorem tri_4_at_44_second : SecondDead (triangleB 4 14 [44]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_140 <|
  (goodL setting half 18 14 _).cutZ tri_4_141 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_142 <|
  ColdY.none
theorem tri_4_at_44_dead : TriangleDead 4 14 [44] 0 :=
  (fitL setting half 18 4).cut tri_4_132 <|
  (fitL setting half 18 4).cut tri_4_133 <|
  (fitL setting half 18 4).cut tri_4_134 <|
  (fitL setting half 18 4).cut tri_4_135 <|
  (fitL setting half 18 4).cut tri_4_136 <|
  (fitL setting half 18 4).cut tri_4_137 <|
  (fitL setting half 18 4).cut tri_4_138 <|
  (fitL setting half 18 4).cut tri_4_139 <|
  openL setting tri_4_at_44_second
theorem tri_4_at_74_dead : TriangleDead 4 14 [74] 0 :=
  (fitL setting half 18 4).cut tri_4_144 <|
  (fitL setting half 18 4).cut tri_4_145 <|
  (fitL setting half 18 4).cut tri_4_146 <|
  (fitL setting half 18 4).cut tri_4_147 <|
  (fitL setting half 18 4).cut tri_4_148 <|
  (fitL setting half 18 4).cut tri_4_149 <|
  (fitL setting half 18 4).stop tri_4_150
theorem tri_4_at_75_second : SecondDead (triangleB 4 14 [75]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_158 <|
  (goodL setting half 18 14 _).cutZ tri_4_159 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_160 <|
  ColdY.none
theorem tri_4_at_75_dead : TriangleDead 4 14 [75] 0 :=
  (fitL setting half 18 4).cut tri_4_151 <|
  (fitL setting half 18 4).cut tri_4_152 <|
  (fitL setting half 18 4).cut tri_4_153 <|
  (fitL setting half 18 4).cut tri_4_154 <|
  (fitL setting half 18 4).cut tri_4_155 <|
  (fitL setting half 18 4).cut tri_4_156 <|
  (fitL setting half 18 4).cut tri_4_157 <|
  openL setting tri_4_at_75_second
theorem tri_4_at_78_second : SecondDead (triangleB 4 14 [78]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_169 <|
  (goodL setting half 18 14 _).cutZ tri_4_170 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_171 <|
  ColdY.none
theorem tri_4_at_78_dead : TriangleDead 4 14 [78] 0 :=
  (fitL setting half 18 4).cut tri_4_162 <|
  (fitL setting half 18 4).cut tri_4_163 <|
  (fitL setting half 18 4).cut tri_4_164 <|
  (fitL setting half 18 4).cut tri_4_165 <|
  (fitL setting half 18 4).cut tri_4_166 <|
  (fitL setting half 18 4).cut tri_4_167 <|
  (fitL setting half 18 4).cut tri_4_168 <|
  openL setting tri_4_at_78_second
theorem tri_4_at_88_second : SecondDead (triangleB 4 14 [88]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_179 <|
  (goodL setting half 18 14 _).cutZ tri_4_180 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_181 <|
  ColdY.none
theorem tri_4_at_88_dead : TriangleDead 4 14 [88] 0 :=
  (fitL setting half 18 4).cut tri_4_173 <|
  (fitL setting half 18 4).cut tri_4_174 <|
  (fitL setting half 18 4).cut tri_4_175 <|
  (fitL setting half 18 4).cut tri_4_176 <|
  (fitL setting half 18 4).cut tri_4_177 <|
  (fitL setting half 18 4).cut tri_4_178 <|
  openL setting tri_4_at_88_second
theorem tri_4_at_90_dead : TriangleDead 4 14 [90] 0 :=
  (fitL setting half 18 4).cut tri_4_183 <|
  (fitL setting half 18 4).cut tri_4_184 <|
  (fitL setting half 18 4).cut tri_4_185 <|
  (fitL setting half 18 4).cut tri_4_186 <|
  (fitL setting half 18 4).stop tri_4_187
theorem tri_4_at_92_dead : TriangleDead 4 14 [92] 0 :=
  (fitL setting half 18 4).cut tri_4_189 <|
  (fitL setting half 18 4).cut tri_4_190 <|
  (fitL setting half 18 4).cut tri_4_191 <|
  (fitL setting half 18 4).cut tri_4_192 <|
  (fitL setting half 18 4).cut tri_4_193 <|
  (fitL setting half 18 4).stop tri_4_194
theorem tri_4_at_96_dead : TriangleDead 4 14 [96] 0 :=
  (fitL setting half 18 4).cut tri_4_196 <|
  (fitL setting half 18 4).cut tri_4_197 <|
  (fitL setting half 18 4).cut tri_4_198 <|
  (fitL setting half 18 4).cut tri_4_199 <|
  (fitL setting half 18 4).stop tri_4_200
theorem tri_4_at_100_dead : TriangleDead 4 14 [100] 0 :=
  (fitL setting half 18 4).cut tri_4_202 <|
  (fitL setting half 18 4).cut tri_4_203 <|
  (fitL setting half 18 4).cut tri_4_204 <|
  (fitL setting half 18 4).cut tri_4_205 <|
  (fitL setting half 18 4).cut tri_4_206 <|
  (fitL setting half 18 4).stop tri_4_207
theorem tri_4_at_104_second : SecondDead (triangleB 4 14 [104]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_214 <|
  (goodL setting half 18 14 _).cutZ tri_4_215 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_216 <|
  ColdY.none
theorem tri_4_at_104_dead : TriangleDead 4 14 [104] 0 :=
  (fitL setting half 18 4).cut tri_4_209 <|
  (fitL setting half 18 4).cut tri_4_210 <|
  (fitL setting half 18 4).cut tri_4_211 <|
  (fitL setting half 18 4).cut tri_4_212 <|
  (fitL setting half 18 4).cut tri_4_213 <|
  openL setting tri_4_at_104_second
theorem tri_4_at_105_dead : TriangleDead 4 14 [105] 0 :=
  (fitL setting half 18 4).cut tri_4_217 <|
  (fitL setting half 18 4).cut tri_4_218 <|
  (fitL setting half 18 4).cut tri_4_219 <|
  (fitL setting half 18 4).cut tri_4_220 <|
  (fitL setting half 18 4).stop tri_4_221
theorem tri_4_at_106_dead : TriangleDead 4 14 [106] 0 :=
  (fitL setting half 18 4).cut tri_4_222 <|
  (fitL setting half 18 4).cut tri_4_223 <|
  (fitL setting half 18 4).cut tri_4_224 <|
  (fitL setting half 18 4).cut tri_4_225 <|
  (fitL setting half 18 4).cut tri_4_226 <|
  (fitL setting half 18 4).stop tri_4_227
theorem tri_4_at_111_dead : TriangleDead 4 14 [111] 0 :=
  (fitL setting half 18 4).cut tri_4_229 <|
  (fitL setting half 18 4).cut tri_4_230 <|
  (fitL setting half 18 4).cut tri_4_231 <|
  (fitL setting half 18 4).cut tri_4_232 <|
  (fitL setting half 18 4).cut tri_4_233 <|
  (fitL setting half 18 4).cut tri_4_234 <|
  (fitL setting half 18 4).stop tri_4_235
theorem tri_4_at_117_second : SecondDead (triangleB 4 14 [117]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_244 <|
  (goodL setting half 18 14 _).cutZ tri_4_245 <|
  (goodL setting half 18 14 _).cutZ tri_4_246 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_247 <|
  ColdY.none
theorem tri_4_at_117_dead : TriangleDead 4 14 [117] 0 :=
  (fitL setting half 18 4).cut tri_4_237 <|
  (fitL setting half 18 4).cut tri_4_238 <|
  (fitL setting half 18 4).cut tri_4_239 <|
  (fitL setting half 18 4).cut tri_4_240 <|
  (fitL setting half 18 4).cut tri_4_241 <|
  (fitL setting half 18 4).cut tri_4_242 <|
  (fitL setting half 18 4).cut tri_4_243 <|
  openL setting tri_4_at_117_second
theorem tri_4_at_124_dead : TriangleDead 4 14 [124] 0 :=
  (fitL setting half 18 4).cut tri_4_249 <|
  (fitL setting half 18 4).cut tri_4_250 <|
  (fitL setting half 18 4).cut tri_4_251 <|
  (fitL setting half 18 4).cut tri_4_252 <|
  (fitL setting half 18 4).cut tri_4_253 <|
  (fitL setting half 18 4).stop tri_4_254
theorem tri_4_at_140_dead : TriangleDead 4 14 [140] 0 :=
  (fitL setting half 18 4).cut tri_4_256 <|
  (fitL setting half 18 4).cut tri_4_257 <|
  (fitL setting half 18 4).cut tri_4_258 <|
  (fitL setting half 18 4).cut tri_4_259 <|
  (fitL setting half 18 4).stop tri_4_260
theorem tri_4_at_143_dead : TriangleDead 4 14 [143] 0 :=
  (fitL setting half 18 4).cut tri_4_262 <|
  (fitL setting half 18 4).cut tri_4_263 <|
  (fitL setting half 18 4).cut tri_4_264 <|
  (fitL setting half 18 4).stop tri_4_265
theorem tri_4_at_144_second : SecondDead (triangleB 4 14 [144]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_271 <|
  (goodL setting half 18 14 _).cutZ tri_4_272 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_273 <|
  ColdY.none
theorem tri_4_at_144_dead : TriangleDead 4 14 [144] 0 :=
  (fitL setting half 18 4).cut tri_4_266 <|
  (fitL setting half 18 4).cut tri_4_267 <|
  (fitL setting half 18 4).cut tri_4_268 <|
  (fitL setting half 18 4).cut tri_4_269 <|
  (fitL setting half 18 4).cut tri_4_270 <|
  openL setting tri_4_at_144_second
theorem tri_4_at_147_second : SecondDead (triangleB 4 14 [147]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_280 <|
  (goodL setting half 18 14 _).cutZ tri_4_281 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_282 <|
  ColdY.none
theorem tri_4_at_147_dead : TriangleDead 4 14 [147] 0 :=
  (fitL setting half 18 4).cut tri_4_275 <|
  (fitL setting half 18 4).cut tri_4_276 <|
  (fitL setting half 18 4).cut tri_4_277 <|
  (fitL setting half 18 4).cut tri_4_278 <|
  (fitL setting half 18 4).cut tri_4_279 <|
  openL setting tri_4_at_147_second
theorem tri_4_at_151_dead : TriangleDead 4 14 [151] 0 :=
  (fitL setting half 18 4).cut tri_4_284 <|
  (fitL setting half 18 4).cut tri_4_285 <|
  (fitL setting half 18 4).cut tri_4_286 <|
  (fitL setting half 18 4).cut tri_4_287 <|
  (fitL setting half 18 4).stop tri_4_288
theorem tri_4_at_156_dead : TriangleDead 4 14 [156] 0 :=
  (fitL setting half 18 4).cut tri_4_290 <|
  (fitL setting half 18 4).cut tri_4_291 <|
  (fitL setting half 18 4).cut tri_4_292 <|
  (fitL setting half 18 4).stop tri_4_293
theorem tri_4_at_159_dead : TriangleDead 4 14 [159] 0 :=
  (fitL setting half 18 4).cut tri_4_295 <|
  (fitL setting half 18 4).cut tri_4_296 <|
  (fitL setting half 18 4).cut tri_4_297 <|
  (fitL setting half 18 4).cut tri_4_298 <|
  (fitL setting half 18 4).stop tri_4_299
theorem tri_4_at_163_dead : TriangleDead 4 14 [163] 0 :=
  (fitL setting half 18 4).cut tri_4_301 <|
  (fitL setting half 18 4).cut tri_4_302 <|
  (fitL setting half 18 4).cut tri_4_303 <|
  (fitL setting half 18 4).cut tri_4_304 <|
  (fitL setting half 18 4).cut tri_4_305 <|
  (fitL setting half 18 4).stop tri_4_306
theorem tri_4_at_167_second : SecondDead (triangleB 4 14 [167]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_315 <|
  (goodL setting half 18 14 _).cutZ tri_4_316 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_317 <|
  ColdY.none
theorem tri_4_at_167_dead : TriangleDead 4 14 [167] 0 :=
  (fitL setting half 18 4).cut tri_4_308 <|
  (fitL setting half 18 4).cut tri_4_309 <|
  (fitL setting half 18 4).cut tri_4_310 <|
  (fitL setting half 18 4).cut tri_4_311 <|
  (fitL setting half 18 4).cut tri_4_312 <|
  (fitL setting half 18 4).cut tri_4_313 <|
  (fitL setting half 18 4).cut tri_4_314 <|
  openL setting tri_4_at_167_second
theorem tri_4_at_169_second : SecondDead (triangleB 4 14 [169]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_323 <|
  (goodL setting half 18 14 _).cutZ tri_4_324 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_325 <|
  ColdY.none
theorem tri_4_at_169_dead : TriangleDead 4 14 [169] 0 :=
  (fitL setting half 18 4).cut tri_4_319 <|
  (fitL setting half 18 4).cut tri_4_320 <|
  (fitL setting half 18 4).cut tri_4_321 <|
  (fitL setting half 18 4).cut tri_4_322 <|
  openL setting tri_4_at_169_second
theorem tri_4_at_171_second : SecondDead (triangleB 4 14 [171]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_332 <|
  (goodL setting half 18 14 _).cutZ tri_4_333 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_334 <|
  ColdY.none
theorem tri_4_at_171_dead : TriangleDead 4 14 [171] 0 :=
  (fitL setting half 18 4).cut tri_4_327 <|
  (fitL setting half 18 4).cut tri_4_328 <|
  (fitL setting half 18 4).cut tri_4_329 <|
  (fitL setting half 18 4).cut tri_4_330 <|
  (fitL setting half 18 4).cut tri_4_331 <|
  openL setting tri_4_at_171_second
theorem tri_4_at_184_dead : TriangleDead 4 14 [184] 0 :=
  (fitL setting half 18 4).cut tri_4_336 <|
  (fitL setting half 18 4).cut tri_4_337 <|
  (fitL setting half 18 4).cut tri_4_338 <|
  (fitL setting half 18 4).cut tri_4_339 <|
  (fitL setting half 18 4).stop tri_4_340
theorem tri_4_at_188_dead : TriangleDead 4 14 [188] 0 :=
  (fitL setting half 18 4).cut tri_4_342 <|
  (fitL setting half 18 4).cut tri_4_343 <|
  (fitL setting half 18 4).cut tri_4_344 <|
  (fitL setting half 18 4).cut tri_4_345 <|
  (fitL setting half 18 4).stop tri_4_346
theorem tri_4_at_190_second : SecondDead (triangleB 4 14 [190]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_353 <|
  (goodL setting half 18 14 _).cutZ tri_4_354 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_355 <|
  ColdY.none
theorem tri_4_at_190_dead : TriangleDead 4 14 [190] 0 :=
  (fitL setting half 18 4).cut tri_4_348 <|
  (fitL setting half 18 4).cut tri_4_349 <|
  (fitL setting half 18 4).cut tri_4_350 <|
  (fitL setting half 18 4).cut tri_4_351 <|
  (fitL setting half 18 4).cut tri_4_352 <|
  openL setting tri_4_at_190_second
theorem tri_4_at_208_dead : TriangleDead 4 14 [208] 0 :=
  (fitL setting half 18 4).cut tri_4_357 <|
  (fitL setting half 18 4).cut tri_4_358 <|
  (fitL setting half 18 4).cut tri_4_359 <|
  (fitL setting half 18 4).stop tri_4_360
theorem tri_4_at_212_second : SecondDead (triangleB 4 14 [212]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_370 <|
  (goodL setting half 18 14 _).cutZ tri_4_371 <|
  (goodL setting half 18 14 _).cutZ tri_4_372 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_373 <|
  ColdY.none
theorem tri_4_at_212_dead : TriangleDead 4 14 [212] 0 :=
  (fitL setting half 18 4).cut tri_4_362 <|
  (fitL setting half 18 4).cut tri_4_363 <|
  (fitL setting half 18 4).cut tri_4_364 <|
  (fitL setting half 18 4).cut tri_4_365 <|
  (fitL setting half 18 4).cut tri_4_366 <|
  (fitL setting half 18 4).cut tri_4_367 <|
  (fitL setting half 18 4).cut tri_4_368 <|
  (fitL setting half 18 4).cut tri_4_369 <|
  openL setting tri_4_at_212_second
theorem tri_4_at_216_second : SecondDead (triangleB 4 14 [216]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_381 <|
  (goodL setting half 18 14 _).cutZ tri_4_382 <|
  (goodL setting half 18 14 _).cutZ tri_4_383 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_384 <|
  ColdY.none
theorem tri_4_at_216_dead : TriangleDead 4 14 [216] 0 :=
  (fitL setting half 18 4).cut tri_4_375 <|
  (fitL setting half 18 4).cut tri_4_376 <|
  (fitL setting half 18 4).cut tri_4_377 <|
  (fitL setting half 18 4).cut tri_4_378 <|
  (fitL setting half 18 4).cut tri_4_379 <|
  (fitL setting half 18 4).cut tri_4_380 <|
  openL setting tri_4_at_216_second
theorem tri_4_at_223_dead : TriangleDead 4 14 [223] 0 :=
  (fitL setting half 18 4).cut tri_4_386 <|
  (fitL setting half 18 4).cut tri_4_387 <|
  (fitL setting half 18 4).cut tri_4_388 <|
  (fitL setting half 18 4).stop tri_4_389
theorem tri_4_at_227_dead : TriangleDead 4 14 [227] 0 :=
  (fitL setting half 18 4).cut tri_4_391 <|
  (fitL setting half 18 4).cut tri_4_392 <|
  (fitL setting half 18 4).cut tri_4_393 <|
  (fitL setting half 18 4).stop tri_4_394
theorem tri_4_at_230_second : SecondDead (triangleB 4 14 [230]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_400 <|
  (goodL setting half 18 14 _).cutZ tri_4_401 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_402 <|
  ColdY.none
theorem tri_4_at_230_dead : TriangleDead 4 14 [230] 0 :=
  (fitL setting half 18 4).cut tri_4_396 <|
  (fitL setting half 18 4).cut tri_4_397 <|
  (fitL setting half 18 4).cut tri_4_398 <|
  (fitL setting half 18 4).cut tri_4_399 <|
  openL setting tri_4_at_230_second
theorem tri_4_at_231_dead : TriangleDead 4 14 [231] 0 :=
  (fitL setting half 18 4).cut tri_4_403 <|
  (fitL setting half 18 4).cut tri_4_404 <|
  (fitL setting half 18 4).cut tri_4_405 <|
  (fitL setting half 18 4).stop tri_4_406
theorem tri_4_at_232_second : SecondDead (triangleB 4 14 [232]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_412 <|
  (goodL setting half 18 14 _).cutZ tri_4_413 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_414 <|
  ColdY.none
theorem tri_4_at_232_dead : TriangleDead 4 14 [232] 0 :=
  (fitL setting half 18 4).cut tri_4_407 <|
  (fitL setting half 18 4).cut tri_4_408 <|
  (fitL setting half 18 4).cut tri_4_409 <|
  (fitL setting half 18 4).cut tri_4_410 <|
  (fitL setting half 18 4).cut tri_4_411 <|
  openL setting tri_4_at_232_second
theorem tri_4_at_236_second : SecondDead (triangleB 4 14 [236]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_421 <|
  (goodL setting half 18 14 _).cutZ tri_4_422 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_423 <|
  ColdY.none
theorem tri_4_at_236_dead : TriangleDead 4 14 [236] 0 :=
  (fitL setting half 18 4).cut tri_4_416 <|
  (fitL setting half 18 4).cut tri_4_417 <|
  (fitL setting half 18 4).cut tri_4_418 <|
  (fitL setting half 18 4).cut tri_4_419 <|
  (fitL setting half 18 4).cut tri_4_420 <|
  openL setting tri_4_at_236_second
theorem tri_4_at_237_dead : TriangleDead 4 14 [237] 0 :=
  (fitL setting half 18 4).cut tri_4_424 <|
  (fitL setting half 18 4).cut tri_4_425 <|
  (fitL setting half 18 4).cut tri_4_426 <|
  (fitL setting half 18 4).stop tri_4_427
theorem tri_4_at_238_dead : TriangleDead 4 14 [238] 0 :=
  (fitL setting half 18 4).cut tri_4_428 <|
  (fitL setting half 18 4).cut tri_4_429 <|
  (fitL setting half 18 4).cut tri_4_430 <|
  (fitL setting half 18 4).stop tri_4_431
theorem tri_4_at_254_dead : TriangleDead 4 14 [254] 0 :=
  (fitL setting half 18 4).cut tri_4_433 <|
  (fitL setting half 18 4).cut tri_4_434 <|
  (fitL setting half 18 4).cut tri_4_435 <|
  (fitL setting half 18 4).stop tri_4_436
theorem tri_4_at_258_dead : TriangleDead 4 14 [258] 0 :=
  (fitL setting half 18 4).cut tri_4_438 <|
  (fitL setting half 18 4).cut tri_4_439 <|
  (fitL setting half 18 4).cut tri_4_440 <|
  (fitL setting half 18 4).cut tri_4_441 <|
  (fitL setting half 18 4).stop tri_4_442
theorem tri_4_at_259_dead : TriangleDead 4 14 [259] 0 :=
  (fitL setting half 18 4).cut tri_4_443 <|
  (fitL setting half 18 4).cut tri_4_444 <|
  (fitL setting half 18 4).cut tri_4_445 <|
  (fitL setting half 18 4).cut tri_4_446 <|
  (fitL setting half 18 4).stop tri_4_447
theorem tri_4_at_262_dead : TriangleDead 4 14 [262] 0 :=
  (fitL setting half 18 4).cut tri_4_449 <|
  (fitL setting half 18 4).cut tri_4_450 <|
  (fitL setting half 18 4).cut tri_4_451 <|
  (fitL setting half 18 4).stop tri_4_452
theorem tri_4_at_263_dead : TriangleDead 4 14 [263] 0 :=
  (fitL setting half 18 4).cut tri_4_453 <|
  (fitL setting half 18 4).cut tri_4_454 <|
  (fitL setting half 18 4).cut tri_4_455 <|
  (fitL setting half 18 4).stop tri_4_456
theorem tri_4_at_279_second : SecondDead (triangleB 4 14 [279]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_465 <|
  (goodL setting half 18 14 _).cutZ tri_4_466 <|
  (goodL setting half 18 14 _).cutZ tri_4_467 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_468 <|
  ColdY.none
theorem tri_4_at_279_dead : TriangleDead 4 14 [279] 0 :=
  (fitL setting half 18 4).cut tri_4_458 <|
  (fitL setting half 18 4).cut tri_4_459 <|
  (fitL setting half 18 4).cut tri_4_460 <|
  (fitL setting half 18 4).cut tri_4_461 <|
  (fitL setting half 18 4).cut tri_4_462 <|
  (fitL setting half 18 4).cut tri_4_463 <|
  (fitL setting half 18 4).cut tri_4_464 <|
  openL setting tri_4_at_279_second
theorem tri_4_at_285_second : SecondDead (triangleB 4 14 [285]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_474 <|
  (goodL setting half 18 14 _).cutZ tri_4_475 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_476 <|
  ColdY.none
theorem tri_4_at_285_dead : TriangleDead 4 14 [285] 0 :=
  (fitL setting half 18 4).cut tri_4_470 <|
  (fitL setting half 18 4).cut tri_4_471 <|
  (fitL setting half 18 4).cut tri_4_472 <|
  (fitL setting half 18 4).cut tri_4_473 <|
  openL setting tri_4_at_285_second
theorem tri_4_at_288_dead : TriangleDead 4 14 [288] 0 :=
  (fitL setting half 18 4).cut tri_4_478 <|
  (fitL setting half 18 4).cut tri_4_479 <|
  (fitL setting half 18 4).cut tri_4_480 <|
  (fitL setting half 18 4).cut tri_4_481 <|
  (fitL setting half 18 4).stop tri_4_482
theorem tri_4_at_289_second : SecondDead (triangleB 4 14 [289]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_489 <|
  (goodL setting half 18 14 _).cutZ tri_4_490 <|
  (goodL setting half 18 14 _).cutZ tri_4_491 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_492 <|
  ColdY.none
theorem tri_4_at_289_dead : TriangleDead 4 14 [289] 0 :=
  (fitL setting half 18 4).cut tri_4_483 <|
  (fitL setting half 18 4).cut tri_4_484 <|
  (fitL setting half 18 4).cut tri_4_485 <|
  (fitL setting half 18 4).cut tri_4_486 <|
  (fitL setting half 18 4).cut tri_4_487 <|
  (fitL setting half 18 4).cut tri_4_488 <|
  openL setting tri_4_at_289_second
theorem tri_4_at_291_dead : TriangleDead 4 14 [291] 0 :=
  (fitL setting half 18 4).cut tri_4_494 <|
  (fitL setting half 18 4).cut tri_4_495 <|
  (fitL setting half 18 4).cut tri_4_496 <|
  (fitL setting half 18 4).stop tri_4_497
theorem tri_4_at_293_dead : TriangleDead 4 14 [293] 0 :=
  (fitL setting half 18 4).cut tri_4_499 <|
  (fitL setting half 18 4).cut tri_4_500 <|
  (fitL setting half 18 4).stop tri_4_501
theorem tri_4_at_297_dead : TriangleDead 4 14 [297] 0 :=
  (fitL setting half 18 4).cut tri_4_503 <|
  (fitL setting half 18 4).cut tri_4_504 <|
  (fitL setting half 18 4).stop tri_4_505
theorem tri_4_at_301_second : SecondDead (triangleB 4 14 [301]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_510 <|
  (goodL setting half 18 14 _).cutZ tri_4_511 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_512 <|
  ColdY.none
theorem tri_4_at_301_dead : TriangleDead 4 14 [301] 0 :=
  (fitL setting half 18 4).cut tri_4_507 <|
  (fitL setting half 18 4).cut tri_4_508 <|
  (fitL setting half 18 4).cut tri_4_509 <|
  openL setting tri_4_at_301_second
theorem tri_4_at_319_second : SecondDead (triangleB 4 14 [319]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_518 <|
  (goodL setting half 18 14 _).cutZ tri_4_519 <|
  (goodL setting half 18 14 _).cutZ tri_4_520 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_521 <|
  ColdY.none
theorem tri_4_at_319_dead : TriangleDead 4 14 [319] 0 :=
  (fitL setting half 18 4).cut tri_4_514 <|
  (fitL setting half 18 4).cut tri_4_515 <|
  (fitL setting half 18 4).cut tri_4_516 <|
  (fitL setting half 18 4).cut tri_4_517 <|
  openL setting tri_4_at_319_second
theorem tri_4_at_325_dead : TriangleDead 4 14 [325] 0 :=
  (fitL setting half 18 4).cut tri_4_523 <|
  (fitL setting half 18 4).cut tri_4_524 <|
  (fitL setting half 18 4).cut tri_4_525 <|
  (fitL setting half 18 4).cut tri_4_526 <|
  (fitL setting half 18 4).stop tri_4_527
theorem tri_4_at_338_dead : TriangleDead 4 14 [338] 0 :=
  (fitL setting half 18 4).cut tri_4_529 <|
  (fitL setting half 18 4).cut tri_4_530 <|
  (fitL setting half 18 4).stop tri_4_531
theorem tri_4_at_339_dead : TriangleDead 4 14 [339] 0 :=
  (fitL setting half 18 4).cut tri_4_532 <|
  (fitL setting half 18 4).cut tri_4_533 <|
  (fitL setting half 18 4).stop tri_4_534
theorem tri_4_at_342_dead : TriangleDead 4 14 [342] 0 :=
  (fitL setting half 18 4).cut tri_4_536 <|
  (fitL setting half 18 4).cut tri_4_537 <|
  (fitL setting half 18 4).stop tri_4_538
theorem tri_4_at_345_second : SecondDead (triangleB 4 14 [345]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_544 <|
  (goodL setting half 18 14 _).cutZ tri_4_545 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_546 <|
  ColdY.none
theorem tri_4_at_345_dead : TriangleDead 4 14 [345] 0 :=
  (fitL setting half 18 4).cut tri_4_540 <|
  (fitL setting half 18 4).cut tri_4_541 <|
  (fitL setting half 18 4).cut tri_4_542 <|
  (fitL setting half 18 4).cut tri_4_543 <|
  openL setting tri_4_at_345_second
theorem tri_4_at_346_dead : TriangleDead 4 14 [346] 0 :=
  (fitL setting half 18 4).cut tri_4_547 <|
  (fitL setting half 18 4).cut tri_4_548 <|
  (fitL setting half 18 4).cut tri_4_549 <|
  (fitL setting half 18 4).stop tri_4_550
theorem tri_4_at_359_dead : TriangleDead 4 14 [359] 0 :=
  (fitL setting half 18 4).cut tri_4_552 <|
  (fitL setting half 18 4).cut tri_4_553 <|
  (fitL setting half 18 4).stop tri_4_554
theorem tri_4_at_365_second : SecondDead (triangleB 4 14 [365]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_559 <|
  (goodL setting half 18 14 _).cutZ tri_4_560 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_561 <|
  ColdY.none
theorem tri_4_at_365_dead : TriangleDead 4 14 [365] 0 :=
  (fitL setting half 18 4).cut tri_4_556 <|
  (fitL setting half 18 4).cut tri_4_557 <|
  (fitL setting half 18 4).cut tri_4_558 <|
  openL setting tri_4_at_365_second
theorem tri_4_at_379_dead : TriangleDead 4 14 [379] 0 :=
  (fitL setting half 18 4).cut tri_4_563 <|
  (fitL setting half 18 4).cut tri_4_564 <|
  (fitL setting half 18 4).cut tri_4_565 <|
  (fitL setting half 18 4).stop tri_4_566
theorem tri_4_at_383_second : SecondDead (triangleB 4 14 [383]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_571 <|
  (goodL setting half 18 14 _).cutZ tri_4_572 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_573 <|
  ColdY.none
theorem tri_4_at_383_dead : TriangleDead 4 14 [383] 0 :=
  (fitL setting half 18 4).cut tri_4_568 <|
  (fitL setting half 18 4).cut tri_4_569 <|
  (fitL setting half 18 4).cut tri_4_570 <|
  openL setting tri_4_at_383_second
theorem tri_4_at_387_second : SecondDead (triangleB 4 14 [387]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_577 <|
  (goodL setting half 18 14 _).cutZ tri_4_578 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_579 <|
  ColdY.none
theorem tri_4_at_387_dead : TriangleDead 4 14 [387] 0 :=
  (fitL setting half 18 4).cut tri_4_575 <|
  (fitL setting half 18 4).cut tri_4_576 <|
  openL setting tri_4_at_387_second
theorem tri_4_at_391_dead : TriangleDead 4 14 [391] 0 :=
  (fitL setting half 18 4).cut tri_4_581 <|
  (fitL setting half 18 4).cut tri_4_582 <|
  (fitL setting half 18 4).stop tri_4_583
theorem tri_4_at_393_dead : TriangleDead 4 14 [393] 0 :=
  (fitL setting half 18 4).cut tri_4_585 <|
  (fitL setting half 18 4).cut tri_4_586 <|
  (fitL setting half 18 4).stop tri_4_587
theorem tri_4_at_395_dead : TriangleDead 4 14 [395] 0 :=
  (fitL setting half 18 4).cut tri_4_589 <|
  (fitL setting half 18 4).cut tri_4_590 <|
  (fitL setting half 18 4).stop tri_4_591
theorem tri_4_at_396_second : SecondDead (triangleB 4 14 [396]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_596 <|
  (goodL setting half 18 14 _).cutZ tri_4_597 <|
  (goodL setting half 18 14 _).cutZ tri_4_598 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_599 <|
  ColdY.none
theorem tri_4_at_396_dead : TriangleDead 4 14 [396] 0 :=
  (fitL setting half 18 4).cut tri_4_592 <|
  (fitL setting half 18 4).cut tri_4_593 <|
  (fitL setting half 18 4).cut tri_4_594 <|
  (fitL setting half 18 4).cut tri_4_595 <|
  openL setting tri_4_at_396_second
theorem tri_4_at_399_second : SecondDead (triangleB 4 14 [399]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_604 <|
  (goodL setting half 18 14 _).cutZ tri_4_605 <|
  (goodL setting half 18 14 _).cutZ tri_4_606 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_607 <|
  ColdY.none
theorem tri_4_at_399_dead : TriangleDead 4 14 [399] 0 :=
  (fitL setting half 18 4).cut tri_4_601 <|
  (fitL setting half 18 4).cut tri_4_602 <|
  (fitL setting half 18 4).cut tri_4_603 <|
  openL setting tri_4_at_399_second
theorem tri_4_at_410_second : SecondDead (triangleB 4 14 [410]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_611 <|
  (goodL setting half 18 14 _).cutZ tri_4_612 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_613 <|
  ColdY.none
theorem tri_4_at_410_dead : TriangleDead 4 14 [410] 0 :=
  (fitL setting half 18 4).cut tri_4_609 <|
  (fitL setting half 18 4).cut tri_4_610 <|
  openL setting tri_4_at_410_second
theorem tri_4_at_421_second : SecondDead (triangleB 4 14 [421]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_619 <|
  (goodL setting half 18 14 _).cutZ tri_4_620 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_621 <|
  ColdY.none
theorem tri_4_at_421_dead : TriangleDead 4 14 [421] 0 :=
  (fitL setting half 18 4).cut tri_4_615 <|
  (fitL setting half 18 4).cut tri_4_616 <|
  (fitL setting half 18 4).cut tri_4_617 <|
  (fitL setting half 18 4).cut tri_4_618 <|
  openL setting tri_4_at_421_second
theorem tri_4_at_422_second : SecondDead (triangleB 4 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_624 <|
  (goodL setting half 18 14 _).cutZ tri_4_625 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_626 <|
  ColdY.none
theorem tri_4_at_422_dead : TriangleDead 4 14 [422] 0 :=
  (fitL setting half 18 4).cut tri_4_622 <|
  (fitL setting half 18 4).cut tri_4_623 <|
  openL setting tri_4_at_422_second
theorem tri_4_at_425_dead : TriangleDead 4 14 [425] 0 :=
  (fitL setting half 18 4).cut tri_4_628 <|
  (fitL setting half 18 4).stop tri_4_629
theorem tri_4_at_426_dead : TriangleDead 4 14 [426] 0 :=
  (fitL setting half 18 4).cut tri_4_630 <|
  (fitL setting half 18 4).cut tri_4_631 <|
  (fitL setting half 18 4).stop tri_4_632
theorem tri_4_at_430_second : SecondDead (triangleB 4 14 [430]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_637 <|
  (goodL setting half 18 14 _).cutZ tri_4_638 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_639 <|
  ColdY.none
theorem tri_4_at_430_dead : TriangleDead 4 14 [430] 0 :=
  (fitL setting half 18 4).cut tri_4_634 <|
  (fitL setting half 18 4).cut tri_4_635 <|
  (fitL setting half 18 4).cut tri_4_636 <|
  openL setting tri_4_at_430_second
theorem tri_4_at_446_second : SecondDead (triangleB 4 14 [446]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_644 <|
  (goodL setting half 18 14 _).cutZ tri_4_645 <|
  (goodL setting half 18 14 _).cutZ tri_4_646 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_647 <|
  ColdY.none
theorem tri_4_at_446_dead : TriangleDead 4 14 [446] 0 :=
  (fitL setting half 18 4).cut tri_4_641 <|
  (fitL setting half 18 4).cut tri_4_642 <|
  (fitL setting half 18 4).cut tri_4_643 <|
  openL setting tri_4_at_446_second
theorem tri_4_at_447_dead : TriangleDead 4 14 [447] 0 :=
  (fitL setting half 18 4).cut tri_4_648 <|
  (fitL setting half 18 4).stop tri_4_649
theorem tri_4_at_448_dead : TriangleDead 4 14 [448] 0 :=
  (fitL setting half 18 4).cut tri_4_650 <|
  (fitL setting half 18 4).stop tri_4_651
theorem tri_4_at_452_dead : TriangleDead 4 14 [452] 0 :=
  (fitL setting half 18 4).cut tri_4_653 <|
  (fitL setting half 18 4).cut tri_4_654 <|
  (fitL setting half 18 4).stop tri_4_655
theorem tri_4_at_453_dead : TriangleDead 4 14 [453] 0 :=
  (fitL setting half 18 4).cut tri_4_656 <|
  (fitL setting half 18 4).stop tri_4_657
theorem tri_4_at_454_second : SecondDead (triangleB 4 14 [454]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_661 <|
  (goodL setting half 18 14 _).cutZ tri_4_662 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_663 <|
  ColdY.none
theorem tri_4_at_454_dead : TriangleDead 4 14 [454] 0 :=
  (fitL setting half 18 4).cut tri_4_658 <|
  (fitL setting half 18 4).cut tri_4_659 <|
  (fitL setting half 18 4).cut tri_4_660 <|
  openL setting tri_4_at_454_second
theorem tri_4_at_457_dead : TriangleDead 4 14 [457] 0 :=
  (fitL setting half 18 4).cut tri_4_665 <|
  (fitL setting half 18 4).cut tri_4_666 <|
  (fitL setting half 18 4).stop tri_4_667
theorem tri_4_at_461_dead : TriangleDead 4 14 [461] 0 :=
  (fitL setting half 18 4).cut tri_4_669 <|
  (fitL setting half 18 4).cut tri_4_670 <|
  (fitL setting half 18 4).stop tri_4_671
theorem tri_4_at_468_dead : TriangleDead 4 14 [468] 0 :=
  (fitL setting half 18 4).cut tri_4_673 <|
  (fitL setting half 18 4).stop tri_4_674
theorem tri_4_at_472_second : SecondDead (triangleB 4 14 [472]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_678 <|
  (goodL setting half 18 14 _).cutZ tri_4_679 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_680 <|
  ColdY.none
theorem tri_4_at_472_dead : TriangleDead 4 14 [472] 0 :=
  (fitL setting half 18 4).cut tri_4_676 <|
  (fitL setting half 18 4).cut tri_4_677 <|
  openL setting tri_4_at_472_second
theorem tri_4_at_476_second : SecondDead (triangleB 4 14 [476]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_685 <|
  (goodL setting half 18 14 _).cutZ tri_4_686 <|
  (goodL setting half 18 14 _).cutZ tri_4_687 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_688 <|
  ColdY.none
theorem tri_4_at_476_dead : TriangleDead 4 14 [476] 0 :=
  (fitL setting half 18 4).cut tri_4_682 <|
  (fitL setting half 18 4).cut tri_4_683 <|
  (fitL setting half 18 4).cut tri_4_684 <|
  openL setting tri_4_at_476_second
theorem tri_4_at_490_second : SecondDead (triangleB 4 14 [490]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_692 <|
  (goodL setting half 18 14 _).cutZ tri_4_693 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_694 <|
  ColdY.none
theorem tri_4_at_490_dead : TriangleDead 4 14 [490] 0 :=
  (fitL setting half 18 4).cut tri_4_690 <|
  (fitL setting half 18 4).cut tri_4_691 <|
  openL setting tri_4_at_490_second
theorem tri_4_at_494_second : SecondDead (triangleB 4 14 [494]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_698 <|
  (goodL setting half 18 14 _).cutZ tri_4_699 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_700 <|
  ColdY.none
theorem tri_4_at_494_dead : TriangleDead 4 14 [494] 0 :=
  (fitL setting half 18 4).cut tri_4_696 <|
  (fitL setting half 18 4).cut tri_4_697 <|
  openL setting tri_4_at_494_second
theorem tri_4_at_496_second : SecondDead (triangleB 4 14 [496]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_704 <|
  (goodL setting half 18 14 _).cutZ tri_4_705 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_706 <|
  ColdY.none
theorem tri_4_at_496_dead : TriangleDead 4 14 [496] 0 :=
  (fitL setting half 18 4).cut tri_4_702 <|
  (fitL setting half 18 4).cut tri_4_703 <|
  openL setting tri_4_at_496_second
theorem tri_4_at_500_dead : TriangleDead 4 14 [500] 0 :=
  (fitL setting half 18 4).cut tri_4_708 <|
  (fitL setting half 18 4).stop tri_4_709
theorem tri_4_at_511_second : SecondDead (triangleB 4 14 [511]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_714 <|
  (goodL setting half 18 14 _).cutZ tri_4_715 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_716 <|
  ColdY.none
theorem tri_4_at_511_dead : TriangleDead 4 14 [511] 0 :=
  (fitL setting half 18 4).cut tri_4_711 <|
  (fitL setting half 18 4).cut tri_4_712 <|
  (fitL setting half 18 4).cut tri_4_713 <|
  openL setting tri_4_at_511_second
theorem tri_4_at_517_dead : TriangleDead 4 14 [517] 0 :=
  (fitL setting half 18 4).cut tri_4_719 <|
  (fitL setting half 18 4).stop tri_4_720
theorem tri_4_at_521_dead : TriangleDead 4 14 [521] 0 :=
  (fitL setting half 18 4).cut tri_4_722 <|
  (fitL setting half 18 4).cut tri_4_723 <|
  (fitL setting half 18 4).stop tri_4_724
theorem tri_4_at_525_second : SecondDead (triangleB 4 14 [525]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_728 <|
  (goodL setting half 18 14 _).cutZ tri_4_729 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_730 <|
  ColdY.none
theorem tri_4_at_525_dead : TriangleDead 4 14 [525] 0 :=
  (fitL setting half 18 4).cut tri_4_726 <|
  (fitL setting half 18 4).cut tri_4_727 <|
  openL setting tri_4_at_525_second
theorem tri_4_at_528_second : SecondDead (triangleB 4 14 [528]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_733 <|
  (goodL setting half 18 14 _).cutZ tri_4_734 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_735 <|
  ColdY.none
theorem tri_4_at_528_dead : TriangleDead 4 14 [528] 0 :=
  (fitL setting half 18 4).cut tri_4_732 <|
  openL setting tri_4_at_528_second
theorem tri_4_at_533_second : SecondDead (triangleB 4 14 [533]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_739 <|
  (goodL setting half 18 14 _).cutZ tri_4_740 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_741 <|
  ColdY.none
theorem tri_4_at_533_dead : TriangleDead 4 14 [533] 0 :=
  (fitL setting half 18 4).cut tri_4_737 <|
  (fitL setting half 18 4).cut tri_4_738 <|
  openL setting tri_4_at_533_second
theorem tri_4_at_537_dead : TriangleDead 4 14 [537] 0 :=
  (fitL setting half 18 4).cut tri_4_743 <|
  (fitL setting half 18 4).stop tri_4_744
theorem tri_4_at_540_second : SecondDead (triangleB 4 14 [540]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_748 <|
  (goodL setting half 18 14 _).cutZ tri_4_749 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_750 <|
  ColdY.none
theorem tri_4_at_540_dead : TriangleDead 4 14 [540] 0 :=
  (fitL setting half 18 4).cut tri_4_746 <|
  (fitL setting half 18 4).cut tri_4_747 <|
  openL setting tri_4_at_540_second
theorem tri_4_at_541_second : SecondDead (triangleB 4 14 [541]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_753 <|
  (goodL setting half 18 14 _).cutZ tri_4_754 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_755 <|
  ColdY.none
theorem tri_4_at_541_dead : TriangleDead 4 14 [541] 0 :=
  (fitL setting half 18 4).cut tri_4_751 <|
  (fitL setting half 18 4).cut tri_4_752 <|
  openL setting tri_4_at_541_second
theorem tri_4_at_544_dead : TriangleDead 4 14 [544] 0 :=
  (fitL setting half 18 4).cut tri_4_757 <|
  (fitL setting half 18 4).stop tri_4_758
theorem tri_4_at_560_dead : TriangleDead 4 14 [560] 0 :=
  (fitL setting half 18 4).cut tri_4_760 <|
  (fitL setting half 18 4).stop tri_4_761
theorem tri_4_at_567_second : SecondDead (triangleB 4 14 [567]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_764 <|
  (goodL setting half 18 14 _).cutZ tri_4_765 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_766 <|
  ColdY.none
theorem tri_4_at_567_dead : TriangleDead 4 14 [567] 0 :=
  (fitL setting half 18 4).cut tri_4_763 <|
  openL setting tri_4_at_567_second
theorem tri_4_at_573_dead : TriangleDead 4 14 [573] 0 :=
  (fitL setting half 18 4).cut tri_4_768 <|
  (fitL setting half 18 4).stop tri_4_769
theorem tri_4_at_576_second : SecondDead (triangleB 4 14 [576]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_773 <|
  (goodL setting half 18 14 _).cutZ tri_4_774 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_775 <|
  ColdY.none
theorem tri_4_at_576_dead : TriangleDead 4 14 [576] 0 :=
  (fitL setting half 18 4).cut tri_4_771 <|
  (fitL setting half 18 4).cut tri_4_772 <|
  openL setting tri_4_at_576_second
theorem tri_4_at_579_second : SecondDead (triangleB 4 14 [579]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_778 <|
  (goodL setting half 18 14 _).cutZ tri_4_779 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_780 <|
  ColdY.none
theorem tri_4_at_579_dead : TriangleDead 4 14 [579] 0 :=
  (fitL setting half 18 4).cut tri_4_777 <|
  openL setting tri_4_at_579_second
theorem tri_4_at_580_dead : TriangleDead 4 14 [580] 0 :=
  (fitL setting half 18 4).cut tri_4_781 <|
  (fitL setting half 18 4).stop tri_4_782
theorem tri_4_at_584_second : SecondDead (triangleB 4 14 [584]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_785 <|
  (goodL setting half 18 14 _).cutZ tri_4_786 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_787 <|
  ColdY.none
theorem tri_4_at_584_dead : TriangleDead 4 14 [584] 0 :=
  (fitL setting half 18 4).cut tri_4_784 <|
  openL setting tri_4_at_584_second
theorem tri_4_at_588_second : SecondDead (triangleB 4 14 [588]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_790 <|
  (goodL setting half 18 14 _).cutZ tri_4_791 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_792 <|
  ColdY.none
theorem tri_4_at_588_dead : TriangleDead 4 14 [588] 0 :=
  (fitL setting half 18 4).cut tri_4_789 <|
  openL setting tri_4_at_588_second
theorem tri_4_at_594_second : SecondDead (triangleB 4 14 [594]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_795 <|
  (goodL setting half 18 14 _).cutZ tri_4_796 <|
  (goodL setting half 18 14 _).cutZ tri_4_797 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_798 <|
  ColdY.none
theorem tri_4_at_594_dead : TriangleDead 4 14 [594] 0 :=
  (fitL setting half 18 4).cut tri_4_794 <|
  openL setting tri_4_at_594_second
theorem tri_4_at_609_second : SecondDead (triangleB 4 14 [609]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_802 <|
  (goodL setting half 18 14 _).cutZ tri_4_803 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_804 <|
  ColdY.none
theorem tri_4_at_609_dead : TriangleDead 4 14 [609] 0 :=
  (fitL setting half 18 4).cut tri_4_801 <|
  openL setting tri_4_at_609_second
theorem tri_4_at_610_second : SecondDead (triangleB 4 14 [610]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_806 <|
  (goodL setting half 18 14 _).cutZ tri_4_807 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_808 <|
  ColdY.none
theorem tri_4_at_610_dead : TriangleDead 4 14 [610] 0 :=
  (fitL setting half 18 4).cut tri_4_805 <|
  openL setting tri_4_at_610_second
theorem tri_4_at_616_dead : TriangleDead 4 14 [616] 0 :=
  (fitL setting half 18 4).cut tri_4_810 <|
  (fitL setting half 18 4).stop tri_4_811
theorem tri_4_at_646_dead : TriangleDead 4 14 [646] 0 :=
  (fitL setting half 18 4).cut tri_4_814 <|
  (fitL setting half 18 4).stop tri_4_815
theorem tri_4_at_649_second : SecondDead (triangleB 4 14 [649]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_818 <|
  (goodL setting half 18 14 _).cutZ tri_4_819 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_820 <|
  ColdY.none
theorem tri_4_at_649_dead : TriangleDead 4 14 [649] 0 :=
  (fitL setting half 18 4).cut tri_4_817 <|
  openL setting tri_4_at_649_second
theorem tri_4_at_650_second : SecondDead (triangleB 4 14 [650]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_822 <|
  (goodL setting half 18 14 _).cutZ tri_4_823 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_824 <|
  ColdY.none
theorem tri_4_at_650_dead : TriangleDead 4 14 [650] 0 :=
  (fitL setting half 18 4).cut tri_4_821 <|
  openL setting tri_4_at_650_second
theorem tri_4_at_651_second : SecondDead (triangleB 4 14 [651]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_826 <|
  (goodL setting half 18 14 _).cutZ tri_4_827 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_828 <|
  ColdY.none
theorem tri_4_at_651_dead : TriangleDead 4 14 [651] 0 :=
  (fitL setting half 18 4).cut tri_4_825 <|
  openL setting tri_4_at_651_second
theorem tri_4_at_661_dead : TriangleDead 4 14 [661] 0 :=
  (fitL setting half 18 4).cut tri_4_831 <|
  (fitL setting half 18 4).stop tri_4_832
theorem tri_4_at_665_dead : TriangleDead 4 14 [665] 0 :=
  (fitL setting half 18 4).cut tri_4_834 <|
  (fitL setting half 18 4).stop tri_4_835
theorem tri_4_at_666_dead : TriangleDead 4 14 [666] 0 :=
  (fitL setting half 18 4).cut tri_4_836 <|
  (fitL setting half 18 4).stop tri_4_837
theorem tri_4_at_670_second : SecondDead (triangleB 4 14 [670]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_841 <|
  (goodL setting half 18 14 _).cutZ tri_4_842 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_843 <|
  ColdY.none
theorem tri_4_at_670_dead : TriangleDead 4 14 [670] 0 :=
  (fitL setting half 18 4).cut tri_4_840 <|
  openL setting tri_4_at_670_second
theorem tri_4_at_673_second : SecondDead (triangleB 4 14 [673]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_4_846 <|
  (goodL setting half 18 14 _).cutZ tri_4_847 <|
  (goodL setting half 18 14 _).cutZ tri_4_848 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_4_849 <|
  ColdY.none
theorem tri_4_at_673_dead : TriangleDead 4 14 [673] 0 :=
  (fitL setting half 18 4).cut tri_4_845 <|
  openL setting tri_4_at_673_second
theorem tri_4_second_a173 : SecondDead (triangleB 4 15 []) 14 [(true,173)] 0 :=
  (goodL setting half 18 15 _).cutZ tri_4_888 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_4_889 <|
  ColdY.none
theorem tri_4_second : SecondDead (triangleB 4 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_4_851 <|
  (goodL setting half 18 15 _).cutZ tri_4_852 <|
  (goodL setting half 18 15 _).cutZ tri_4_853 <|
  (goodL setting half 18 15 _).cutZ tri_4_854 <|
  (goodL setting half 18 15 _).cutZ tri_4_855 <|
  (goodL setting half 18 15 _).cutZ tri_4_856 <|
  (goodL setting half 18 15 _).cutZ tri_4_857 <|
  (goodL setting half 18 15 _).cutZ tri_4_858 <|
  (goodL setting half 18 15 _).cutZ tri_4_859 <|
  (goodL setting half 18 15 _).cutZ tri_4_860 <|
  (goodL setting half 18 15 _).cutZ tri_4_861 <|
  (goodL setting half 18 15 _).cutZ tri_4_862 <|
  (goodL setting half 18 15 _).cutZ tri_4_863 <|
  (goodL setting half 18 15 _).cutZ tri_4_864 <|
  (goodL setting half 18 15 _).cutZ tri_4_865 <|
  (goodL setting half 18 15 _).cutZ tri_4_866 <|
  (goodL setting half 18 15 _).cutZ tri_4_867 <|
  (goodL setting half 18 15 _).cutZ tri_4_868 <|
  (goodL setting half 18 15 _).cutZ tri_4_869 <|
  (goodL setting half 18 15 _).cutZ tri_4_870 <|
  (goodL setting half 18 15 _).cutZ tri_4_871 <|
  (goodL setting half 18 15 _).cutZ tri_4_872 <|
  (goodL setting half 18 15 _).cutZ tri_4_873 <|
  (goodL setting half 18 15 _).cutZ tri_4_874 <|
  (goodL setting half 18 15 _).cutZ tri_4_875 <|
  (goodL setting half 18 15 _).cutZ tri_4_876 <|
  (goodL setting half 18 15 _).cutZ tri_4_877 <|
  (goodL setting half 18 15 _).cutZ tri_4_878 <|
  (goodL setting half 18 15 _).cutZ tri_4_879 <|
  (goodL setting half 18 15 _).cutZ tri_4_880 <|
  (goodL setting half 18 15 _).cutZ tri_4_881 <|
  (goodL setting half 18 15 _).cutZ tri_4_882 <|
  (goodL setting half 18 15 _).cutZ tri_4_883 <|
  (goodL setting half 18 15 _).cutZ tri_4_884 <|
  (goodL setting half 18 15 _).cutZ tri_4_885 <|
  (goodL setting half 18 15 _).cutZ tri_4_886 <|
  (goodL setting half 18 15 _).cutZ tri_4_887 <|
  (goodL setting half 18 15 _).pointZ (ways := []) (x := 173) tri_4_second_a173 <|
  (goodL setting half 18 15 _).cutZ tri_4_890 <|
  (goodL setting half 18 15 _).cutZ tri_4_891 <|
  (goodL setting half 18 15 _).cutZ tri_4_892 <|
  (goodL setting half 18 15 _).cutZ tri_4_893 <|
  (goodL setting half 18 15 _).cutZ tri_4_894 <|
  (goodL setting half 18 15 _).cutZ tri_4_895 <|
  (goodL setting half 18 15 _).cutZ tri_4_896 <|
  (goodL setting half 18 15 _).cutZ tri_4_897 <|
  (goodL setting half 18 15 _).cutZ tri_4_898 <|
  (goodL setting half 18 15 _).cutZ tri_4_899 <|
  (goodL setting half 18 15 _).cutZ tri_4_900 <|
  (goodL setting half 18 15 _).cutZ tri_4_901 <|
  (goodL setting half 18 15 _).cutZ tri_4_902 <|
  (goodL setting half 18 15 _).cutZ tri_4_903 <|
  (goodL setting half 18 15 _).cutZ tri_4_904 <|
  (goodL setting half 18 15 _).cutZ tri_4_905 <|
  (goodL setting half 18 15 _).cutZ tri_4_906 <|
  (goodL setting half 18 15 _).cutZ tri_4_907 <|
  (goodL setting half 18 15 _).cutZ tri_4_908 <|
  (goodL setting half 18 15 _).cutZ tri_4_909 <|
  (goodL setting half 18 15 _).cutZ tri_4_910 <|
  (goodL setting half 18 15 _).cutZ tri_4_911 <|
  (goodL setting half 18 15 _).cutZ tri_4_912 <|
  (goodL setting half 18 15 _).cutZ tri_4_913 <|
  (goodL setting half 18 15 _).cutZ tri_4_914 <|
  (goodL setting half 18 15 _).cutZ tri_4_915 <|
  (goodL setting half 18 15 _).cutZ tri_4_916 <|
  (goodL setting half 18 15 _).cutZ tri_4_917 <|
  (goodL setting half 18 15 _).cutZ tri_4_918 <|
  (goodL setting half 18 15 _).cutZ tri_4_919 <|
  (goodL setting half 18 15 _).cutZ tri_4_920 <|
  (goodL setting half 18 15 _).cutZ tri_4_921 <|
  (goodL setting half 18 15 _).cutZ tri_4_922 <|
  (goodL setting half 18 15 _).cutZ tri_4_923 <|
  (goodL setting half 18 15 _).cutZ tri_4_924 <|
  (goodL setting half 18 15 _).cutZ tri_4_925 <|
  (goodL setting half 18 15 _).cutZ tri_4_926 <|
  (goodL setting half 18 15 _).cutZ tri_4_927 <|
  (goodL setting half 18 15 _).cutZ tri_4_928 <|
  (goodL setting half 18 15 _).cutZ tri_4_929 <|
  (goodL setting half 18 15 _).cutZ tri_4_930 <|
  (goodL setting half 18 15 _).cutZ tri_4_931 <|
  (goodL setting half 18 15 _).cutZ tri_4_932 <|
  (goodL setting half 18 15 _).cutZ tri_4_933 <|
  (goodL setting half 18 15 _).cutZ tri_4_934 <|
  (goodL setting half 18 15 _).cutZ tri_4_935 <|
  (goodL setting half 18 15 _).cutZ tri_4_936 <|
  (goodL setting half 18 15 _).cutZ tri_4_937 <|
  (goodL setting half 18 15 _).cutZ tri_4_938 <|
  (goodL setting half 18 15 _).cutZ tri_4_939 <|
  (goodL setting half 18 15 _).cutZ tri_4_940 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_4_941 <|
  (goodL setting half 18 15 _).cutY tri_4_942 <|
  (goodL setting half 18 15 _).cutY tri_4_943 <|
  (goodL setting half 18 15 _).cutY tri_4_944 <|
  (goodL setting half 18 15 _).cutY tri_4_945 <|
  (goodL setting half 18 15 _).cutY tri_4_946 <|
  (goodL setting half 18 15 _).cutY tri_4_947 <|
  (goodL setting half 18 15 _).cutY tri_4_948 <|
  (goodL setting half 18 15 _).cutY tri_4_949 <|
  (goodL setting half 18 15 _).cutY tri_4_950 <|
  (goodL setting half 18 15 _).cutY tri_4_951 <|
  (goodL setting half 18 15 _).cutY tri_4_952 <|
  (goodL setting half 18 15 _).cutY tri_4_953 <|
  (goodL setting half 18 15 _).cutY tri_4_954 <|
  (goodL setting half 18 15 _).cutY tri_4_955 <|
  (goodL setting half 18 15 _).cutY tri_4_956 <|
  (goodL setting half 18 15 _).cutY tri_4_957 <|
  (goodL setting half 18 15 _).cutY tri_4_958 <|
  (goodL setting half 18 15 _).cutY tri_4_959 <|
  (goodL setting half 18 15 _).cutY tri_4_960 <|
  (goodL setting half 18 15 _).cutY tri_4_961 <|
  (goodL setting half 18 15 _).cutY tri_4_962 <|
  (goodL setting half 18 15 _).cutY tri_4_963 <|
  ColdY.none
theorem tri_4 : TriangleDead 4 15 [] 0 :=
  (fitL setting half 18 4).cut tri_4_1 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_2_dead <|
  (fitL setting half 18 4).cut tri_4_11 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_10_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_11_dead <|
  (fitL setting half 18 4).cut tri_4_26 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_14_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_15_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_16_dead <|
  (fitL setting half 18 4).cut tri_4_58 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_18_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_19_dead <|
  (fitL setting half 18 4).cut tri_4_72 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_23_dead <|
  (fitL setting half 18 4).cut tri_4_83 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_29_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_30_dead <|
  (fitL setting half 18 4).cut tri_4_96 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_34_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_35_dead <|
  (fitL setting half 18 4).cut tri_4_110 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_38_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_39_dead <|
  (fitL setting half 18 4).cut tri_4_131 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_44_dead <|
  (fitL setting half 18 4).cut tri_4_143 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_74_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_75_dead <|
  (fitL setting half 18 4).cut tri_4_161 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_78_dead <|
  (fitL setting half 18 4).cut tri_4_172 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_88_dead <|
  (fitL setting half 18 4).cut tri_4_182 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_90_dead <|
  (fitL setting half 18 4).cut tri_4_188 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_92_dead <|
  (fitL setting half 18 4).cut tri_4_195 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_96_dead <|
  (fitL setting half 18 4).cut tri_4_201 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_100_dead <|
  (fitL setting half 18 4).cut tri_4_208 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_104_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_105_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_106_dead <|
  (fitL setting half 18 4).cut tri_4_228 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_111_dead <|
  (fitL setting half 18 4).cut tri_4_236 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_117_dead <|
  (fitL setting half 18 4).cut tri_4_248 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_124_dead <|
  (fitL setting half 18 4).cut tri_4_255 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_140_dead <|
  (fitL setting half 18 4).cut tri_4_261 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_143_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_144_dead <|
  (fitL setting half 18 4).cut tri_4_274 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_147_dead <|
  (fitL setting half 18 4).cut tri_4_283 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_151_dead <|
  (fitL setting half 18 4).cut tri_4_289 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_156_dead <|
  (fitL setting half 18 4).cut tri_4_294 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_159_dead <|
  (fitL setting half 18 4).cut tri_4_300 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_163_dead <|
  (fitL setting half 18 4).cut tri_4_307 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_167_dead <|
  (fitL setting half 18 4).cut tri_4_318 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_169_dead <|
  (fitL setting half 18 4).cut tri_4_326 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_171_dead <|
  (fitL setting half 18 4).cut tri_4_335 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_184_dead <|
  (fitL setting half 18 4).cut tri_4_341 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_188_dead <|
  (fitL setting half 18 4).cut tri_4_347 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_190_dead <|
  (fitL setting half 18 4).cut tri_4_356 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_208_dead <|
  (fitL setting half 18 4).cut tri_4_361 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_212_dead <|
  (fitL setting half 18 4).cut tri_4_374 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_216_dead <|
  (fitL setting half 18 4).cut tri_4_385 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_223_dead <|
  (fitL setting half 18 4).cut tri_4_390 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_227_dead <|
  (fitL setting half 18 4).cut tri_4_395 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_230_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_231_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_232_dead <|
  (fitL setting half 18 4).cut tri_4_415 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_236_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_237_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_238_dead <|
  (fitL setting half 18 4).cut tri_4_432 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_254_dead <|
  (fitL setting half 18 4).cut tri_4_437 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_258_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_259_dead <|
  (fitL setting half 18 4).cut tri_4_448 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_262_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_263_dead <|
  (fitL setting half 18 4).cut tri_4_457 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_279_dead <|
  (fitL setting half 18 4).cut tri_4_469 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_285_dead <|
  (fitL setting half 18 4).cut tri_4_477 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_288_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_289_dead <|
  (fitL setting half 18 4).cut tri_4_493 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_291_dead <|
  (fitL setting half 18 4).cut tri_4_498 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_293_dead <|
  (fitL setting half 18 4).cut tri_4_502 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_297_dead <|
  (fitL setting half 18 4).cut tri_4_506 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_301_dead <|
  (fitL setting half 18 4).cut tri_4_513 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_319_dead <|
  (fitL setting half 18 4).cut tri_4_522 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_325_dead <|
  (fitL setting half 18 4).cut tri_4_528 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_338_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_339_dead <|
  (fitL setting half 18 4).cut tri_4_535 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_342_dead <|
  (fitL setting half 18 4).cut tri_4_539 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_345_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_346_dead <|
  (fitL setting half 18 4).cut tri_4_551 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_359_dead <|
  (fitL setting half 18 4).cut tri_4_555 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_365_dead <|
  (fitL setting half 18 4).cut tri_4_562 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_379_dead <|
  (fitL setting half 18 4).cut tri_4_567 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_383_dead <|
  (fitL setting half 18 4).cut tri_4_574 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_387_dead <|
  (fitL setting half 18 4).cut tri_4_580 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_391_dead <|
  (fitL setting half 18 4).cut tri_4_584 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_393_dead <|
  (fitL setting half 18 4).cut tri_4_588 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_395_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_396_dead <|
  (fitL setting half 18 4).cut tri_4_600 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_399_dead <|
  (fitL setting half 18 4).cut tri_4_608 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_410_dead <|
  (fitL setting half 18 4).cut tri_4_614 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_421_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_422_dead <|
  (fitL setting half 18 4).cut tri_4_627 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_425_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_426_dead <|
  (fitL setting half 18 4).cut tri_4_633 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_430_dead <|
  (fitL setting half 18 4).cut tri_4_640 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_446_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_447_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_448_dead <|
  (fitL setting half 18 4).cut tri_4_652 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_452_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_453_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_454_dead <|
  (fitL setting half 18 4).cut tri_4_664 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_457_dead <|
  (fitL setting half 18 4).cut tri_4_668 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_461_dead <|
  (fitL setting half 18 4).cut tri_4_672 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_468_dead <|
  (fitL setting half 18 4).cut tri_4_675 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_472_dead <|
  (fitL setting half 18 4).cut tri_4_681 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_476_dead <|
  (fitL setting half 18 4).cut tri_4_689 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_490_dead <|
  (fitL setting half 18 4).cut tri_4_695 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_494_dead <|
  (fitL setting half 18 4).cut tri_4_701 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_496_dead <|
  (fitL setting half 18 4).cut tri_4_707 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_500_dead <|
  (fitL setting half 18 4).cut tri_4_710 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_511_dead <|
  (fitL setting half 18 4).cut tri_4_717 <|
  (fitL setting half 18 4).cut tri_4_718 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_517_dead <|
  (fitL setting half 18 4).cut tri_4_721 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_521_dead <|
  (fitL setting half 18 4).cut tri_4_725 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_525_dead <|
  (fitL setting half 18 4).cut tri_4_731 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_528_dead <|
  (fitL setting half 18 4).cut tri_4_736 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_533_dead <|
  (fitL setting half 18 4).cut tri_4_742 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_537_dead <|
  (fitL setting half 18 4).cut tri_4_745 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_540_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_541_dead <|
  (fitL setting half 18 4).cut tri_4_756 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_544_dead <|
  (fitL setting half 18 4).cut tri_4_759 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_560_dead <|
  (fitL setting half 18 4).cut tri_4_762 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_567_dead <|
  (fitL setting half 18 4).cut tri_4_767 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_573_dead <|
  (fitL setting half 18 4).cut tri_4_770 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_576_dead <|
  (fitL setting half 18 4).cut tri_4_776 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_579_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_580_dead <|
  (fitL setting half 18 4).cut tri_4_783 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_584_dead <|
  (fitL setting half 18 4).cut tri_4_788 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_588_dead <|
  (fitL setting half 18 4).cut tri_4_793 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_594_dead <|
  (fitL setting half 18 4).cut tri_4_799 <|
  (fitL setting half 18 4).cut tri_4_800 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_609_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_610_dead <|
  (fitL setting half 18 4).cut tri_4_809 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_616_dead <|
  (fitL setting half 18 4).cut tri_4_812 <|
  (fitL setting half 18 4).cut tri_4_813 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_646_dead <|
  (fitL setting half 18 4).cut tri_4_816 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_649_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_650_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_651_dead <|
  (fitL setting half 18 4).cut tri_4_829 <|
  (fitL setting half 18 4).cut tri_4_830 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_661_dead <|
  (fitL setting half 18 4).cut tri_4_833 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_665_dead <|
  (fitL setting half 18 4).point (path := []) tri_4_at_666_dead <|
  (fitL setting half 18 4).cut tri_4_838 <|
  (fitL setting half 18 4).cut tri_4_839 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_670_dead <|
  (fitL setting half 18 4).cut tri_4_844 <|
  (fitL setting half 18 4).point (path := []) tri_4_at_673_dead <|
  (fitL setting half 18 4).cut tri_4_850 <|
  openL setting tri_4_second
theorem tri_5_at_12_dead : TriangleDead 208 14 [12] 0 :=
  (fitL setting half 18 208).cut tri_5_2 <|
  (fitL setting half 18 208).cut tri_5_3 <|
  (fitL setting half 18 208).cut tri_5_4 <|
  (fitL setting half 18 208).stop tri_5_5
theorem tri_5_at_14_second : SecondDead (triangleB 208 14 [14]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_13 <|
  (goodL setting half 18 14 _).cutZ tri_5_14 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_15 <|
  ColdY.none
theorem tri_5_at_14_dead : TriangleDead 208 14 [14] 0 :=
  (fitL setting half 18 208).cut tri_5_7 <|
  (fitL setting half 18 208).cut tri_5_8 <|
  (fitL setting half 18 208).cut tri_5_9 <|
  (fitL setting half 18 208).cut tri_5_10 <|
  (fitL setting half 18 208).cut tri_5_11 <|
  (fitL setting half 18 208).cut tri_5_12 <|
  openL setting tri_5_at_14_second
theorem tri_5_at_18_dead : TriangleDead 208 14 [18] 0 :=
  (fitL setting half 18 208).cut tri_5_17 <|
  (fitL setting half 18 208).cut tri_5_18 <|
  (fitL setting half 18 208).cut tri_5_19 <|
  (fitL setting half 18 208).cut tri_5_20 <|
  (fitL setting half 18 208).cut tri_5_21 <|
  (fitL setting half 18 208).cut tri_5_22 <|
  (fitL setting half 18 208).stop tri_5_23
theorem tri_5_at_26_second : SecondDead (triangleB 208 14 [26]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_29 <|
  (goodL setting half 18 14 _).cutZ tri_5_30 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_31 <|
  ColdY.none
theorem tri_5_at_26_dead : TriangleDead 208 14 [26] 0 :=
  (fitL setting half 18 208).cut tri_5_25 <|
  (fitL setting half 18 208).cut tri_5_26 <|
  (fitL setting half 18 208).cut tri_5_27 <|
  (fitL setting half 18 208).cut tri_5_28 <|
  openL setting tri_5_at_26_second
theorem tri_5_at_29_dead : TriangleDead 208 14 [29] 0 :=
  (fitL setting half 18 208).cut tri_5_33 <|
  (fitL setting half 18 208).cut tri_5_34 <|
  (fitL setting half 18 208).cut tri_5_35 <|
  (fitL setting half 18 208).cut tri_5_36 <|
  (fitL setting half 18 208).stop tri_5_37
theorem tri_5_at_34_dead : TriangleDead 208 14 [34] 0 :=
  (fitL setting half 18 208).cut tri_5_39 <|
  (fitL setting half 18 208).cut tri_5_40 <|
  (fitL setting half 18 208).cut tri_5_41 <|
  (fitL setting half 18 208).cut tri_5_42 <|
  (fitL setting half 18 208).stop tri_5_43
theorem tri_5_at_35_second : SecondDead (triangleB 208 14 [35]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_49 <|
  (goodL setting half 18 14 _).cutZ tri_5_50 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_51 <|
  ColdY.none
theorem tri_5_at_35_dead : TriangleDead 208 14 [35] 0 :=
  (fitL setting half 18 208).cut tri_5_44 <|
  (fitL setting half 18 208).cut tri_5_45 <|
  (fitL setting half 18 208).cut tri_5_46 <|
  (fitL setting half 18 208).cut tri_5_47 <|
  (fitL setting half 18 208).cut tri_5_48 <|
  openL setting tri_5_at_35_second
theorem tri_5_at_39_dead : TriangleDead 208 14 [39] 0 :=
  (fitL setting half 18 208).cut tri_5_53 <|
  (fitL setting half 18 208).cut tri_5_54 <|
  (fitL setting half 18 208).cut tri_5_55 <|
  (fitL setting half 18 208).stop tri_5_56
theorem tri_5_at_52_dead : TriangleDead 208 14 [52] 0 :=
  (fitL setting half 18 208).cut tri_5_58 <|
  (fitL setting half 18 208).cut tri_5_59 <|
  (fitL setting half 18 208).cut tri_5_60 <|
  (fitL setting half 18 208).cut tri_5_61 <|
  (fitL setting half 18 208).stop tri_5_62
theorem tri_5_at_53_dead : TriangleDead 208 14 [53] 0 :=
  (fitL setting half 18 208).cut tri_5_63 <|
  (fitL setting half 18 208).cut tri_5_64 <|
  (fitL setting half 18 208).cut tri_5_65 <|
  (fitL setting half 18 208).stop tri_5_66
theorem tri_5_at_61_dead : TriangleDead 208 14 [61] 0 :=
  (fitL setting half 18 208).cut tri_5_68 <|
  (fitL setting half 18 208).cut tri_5_69 <|
  (fitL setting half 18 208).cut tri_5_70 <|
  (fitL setting half 18 208).stop tri_5_71
theorem tri_5_at_70_dead : TriangleDead 208 14 [70] 0 :=
  (fitL setting half 18 208).cut tri_5_73 <|
  (fitL setting half 18 208).cut tri_5_74 <|
  (fitL setting half 18 208).cut tri_5_75 <|
  (fitL setting half 18 208).cut tri_5_76 <|
  (fitL setting half 18 208).cut tri_5_77 <|
  (fitL setting half 18 208).stop tri_5_78
theorem tri_5_at_74_second : SecondDead (triangleB 208 14 [74]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_84 <|
  (goodL setting half 18 14 _).cutZ tri_5_85 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_86 <|
  ColdY.none
theorem tri_5_at_74_dead : TriangleDead 208 14 [74] 0 :=
  (fitL setting half 18 208).cut tri_5_80 <|
  (fitL setting half 18 208).cut tri_5_81 <|
  (fitL setting half 18 208).cut tri_5_82 <|
  (fitL setting half 18 208).cut tri_5_83 <|
  openL setting tri_5_at_74_second
theorem tri_5_at_75_dead : TriangleDead 208 14 [75] 0 :=
  (fitL setting half 18 208).cut tri_5_87 <|
  (fitL setting half 18 208).cut tri_5_88 <|
  (fitL setting half 18 208).cut tri_5_89 <|
  (fitL setting half 18 208).cut tri_5_90 <|
  (fitL setting half 18 208).stop tri_5_91
theorem tri_5_at_84_dead : TriangleDead 208 14 [84] 0 :=
  (fitL setting half 18 208).cut tri_5_93 <|
  (fitL setting half 18 208).cut tri_5_94 <|
  (fitL setting half 18 208).cut tri_5_95 <|
  (fitL setting half 18 208).cut tri_5_96 <|
  (fitL setting half 18 208).cut tri_5_97 <|
  (fitL setting half 18 208).stop tri_5_98
theorem tri_5_at_86_dead : TriangleDead 208 14 [86] 0 :=
  (fitL setting half 18 208).cut tri_5_100 <|
  (fitL setting half 18 208).cut tri_5_101 <|
  (fitL setting half 18 208).cut tri_5_102 <|
  (fitL setting half 18 208).stop tri_5_103
theorem tri_5_at_88_dead : TriangleDead 208 14 [88] 0 :=
  (fitL setting half 18 208).cut tri_5_105 <|
  (fitL setting half 18 208).cut tri_5_106 <|
  (fitL setting half 18 208).cut tri_5_107 <|
  (fitL setting half 18 208).cut tri_5_108 <|
  (fitL setting half 18 208).stop tri_5_109
theorem tri_5_at_91_dead : TriangleDead 208 14 [91] 0 :=
  (fitL setting half 18 208).cut tri_5_111 <|
  (fitL setting half 18 208).cut tri_5_112 <|
  (fitL setting half 18 208).cut tri_5_113 <|
  (fitL setting half 18 208).cut tri_5_114 <|
  (fitL setting half 18 208).stop tri_5_115
theorem tri_5_at_100_dead : TriangleDead 208 14 [100] 0 :=
  (fitL setting half 18 208).cut tri_5_117 <|
  (fitL setting half 18 208).cut tri_5_118 <|
  (fitL setting half 18 208).cut tri_5_119 <|
  (fitL setting half 18 208).cut tri_5_120 <|
  (fitL setting half 18 208).cut tri_5_121 <|
  (fitL setting half 18 208).stop tri_5_122
theorem tri_5_at_101_dead : TriangleDead 208 14 [101] 0 :=
  (fitL setting half 18 208).cut tri_5_123 <|
  (fitL setting half 18 208).cut tri_5_124 <|
  (fitL setting half 18 208).cut tri_5_125 <|
  (fitL setting half 18 208).cut tri_5_126 <|
  (fitL setting half 18 208).stop tri_5_127
theorem tri_5_at_102_dead : TriangleDead 208 14 [102] 0 :=
  (fitL setting half 18 208).cut tri_5_128 <|
  (fitL setting half 18 208).cut tri_5_129 <|
  (fitL setting half 18 208).stop tri_5_130
theorem tri_5_at_104_dead : TriangleDead 208 14 [104] 0 :=
  (fitL setting half 18 208).cut tri_5_132 <|
  (fitL setting half 18 208).cut tri_5_133 <|
  (fitL setting half 18 208).cut tri_5_134 <|
  (fitL setting half 18 208).stop tri_5_135
theorem tri_5_at_106_second : SecondDead (triangleB 208 14 [106]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_143 <|
  (goodL setting half 18 14 _).cutZ tri_5_144 <|
  (goodL setting half 18 14 _).cutZ tri_5_145 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_146 <|
  ColdY.none
theorem tri_5_at_106_dead : TriangleDead 208 14 [106] 0 :=
  (fitL setting half 18 208).cut tri_5_137 <|
  (fitL setting half 18 208).cut tri_5_138 <|
  (fitL setting half 18 208).cut tri_5_139 <|
  (fitL setting half 18 208).cut tri_5_140 <|
  (fitL setting half 18 208).cut tri_5_141 <|
  (fitL setting half 18 208).cut tri_5_142 <|
  openL setting tri_5_at_106_second
theorem tri_5_at_107_dead : TriangleDead 208 14 [107] 0 :=
  (fitL setting half 18 208).cut tri_5_147 <|
  (fitL setting half 18 208).cut tri_5_148 <|
  (fitL setting half 18 208).cut tri_5_149 <|
  (fitL setting half 18 208).stop tri_5_150
theorem tri_5_at_117_dead : TriangleDead 208 14 [117] 0 :=
  (fitL setting half 18 208).cut tri_5_152 <|
  (fitL setting half 18 208).cut tri_5_153 <|
  (fitL setting half 18 208).cut tri_5_154 <|
  (fitL setting half 18 208).cut tri_5_155 <|
  (fitL setting half 18 208).stop tri_5_156
theorem tri_5_at_120_dead : TriangleDead 208 14 [120] 0 :=
  (fitL setting half 18 208).cut tri_5_158 <|
  (fitL setting half 18 208).cut tri_5_159 <|
  (fitL setting half 18 208).cut tri_5_160 <|
  (fitL setting half 18 208).stop tri_5_161
theorem tri_5_at_122_dead : TriangleDead 208 14 [122] 0 :=
  (fitL setting half 18 208).cut tri_5_163 <|
  (fitL setting half 18 208).cut tri_5_164 <|
  (fitL setting half 18 208).cut tri_5_165 <|
  (fitL setting half 18 208).stop tri_5_166
theorem tri_5_at_124_dead : TriangleDead 208 14 [124] 0 :=
  (fitL setting half 18 208).cut tri_5_168 <|
  (fitL setting half 18 208).cut tri_5_169 <|
  (fitL setting half 18 208).stop tri_5_170
theorem tri_5_at_125_second : SecondDead (triangleB 208 14 [125]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_175 <|
  (goodL setting half 18 14 _).cutZ tri_5_176 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_177 <|
  ColdY.none
theorem tri_5_at_125_dead : TriangleDead 208 14 [125] 0 :=
  (fitL setting half 18 208).cut tri_5_171 <|
  (fitL setting half 18 208).cut tri_5_172 <|
  (fitL setting half 18 208).cut tri_5_173 <|
  (fitL setting half 18 208).cut tri_5_174 <|
  openL setting tri_5_at_125_second
theorem tri_5_at_133_second : SecondDead (triangleB 208 14 [133]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_184 <|
  (goodL setting half 18 14 _).cutZ tri_5_185 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_186 <|
  ColdY.none
theorem tri_5_at_133_dead : TriangleDead 208 14 [133] 0 :=
  (fitL setting half 18 208).cut tri_5_179 <|
  (fitL setting half 18 208).cut tri_5_180 <|
  (fitL setting half 18 208).cut tri_5_181 <|
  (fitL setting half 18 208).cut tri_5_182 <|
  (fitL setting half 18 208).cut tri_5_183 <|
  openL setting tri_5_at_133_second
theorem tri_5_at_134_dead : TriangleDead 208 14 [134] 0 :=
  (fitL setting half 18 208).cut tri_5_187 <|
  (fitL setting half 18 208).cut tri_5_188 <|
  (fitL setting half 18 208).cut tri_5_189 <|
  (fitL setting half 18 208).cut tri_5_190 <|
  (fitL setting half 18 208).stop tri_5_191
theorem tri_5_at_138_dead : TriangleDead 208 14 [138] 0 :=
  (fitL setting half 18 208).cut tri_5_193 <|
  (fitL setting half 18 208).cut tri_5_194 <|
  (fitL setting half 18 208).cut tri_5_195 <|
  (fitL setting half 18 208).cut tri_5_196 <|
  (fitL setting half 18 208).stop tri_5_197
theorem tri_5_at_140_dead : TriangleDead 208 14 [140] 0 :=
  (fitL setting half 18 208).cut tri_5_199 <|
  (fitL setting half 18 208).cut tri_5_200 <|
  (fitL setting half 18 208).cut tri_5_201 <|
  (fitL setting half 18 208).cut tri_5_202 <|
  (fitL setting half 18 208).stop tri_5_203
theorem tri_5_at_147_dead : TriangleDead 208 14 [147] 0 :=
  (fitL setting half 18 208).cut tri_5_205 <|
  (fitL setting half 18 208).cut tri_5_206 <|
  (fitL setting half 18 208).cut tri_5_207 <|
  (fitL setting half 18 208).stop tri_5_208
theorem tri_5_at_155_dead : TriangleDead 208 14 [155] 0 :=
  (fitL setting half 18 208).cut tri_5_210 <|
  (fitL setting half 18 208).cut tri_5_211 <|
  (fitL setting half 18 208).cut tri_5_212 <|
  (fitL setting half 18 208).stop tri_5_213
theorem tri_5_at_156_dead : TriangleDead 208 14 [156] 0 :=
  (fitL setting half 18 208).cut tri_5_214 <|
  (fitL setting half 18 208).cut tri_5_215 <|
  (fitL setting half 18 208).cut tri_5_216 <|
  (fitL setting half 18 208).cut tri_5_217 <|
  (fitL setting half 18 208).stop tri_5_218
theorem tri_5_at_169_dead : TriangleDead 208 14 [169] 0 :=
  (fitL setting half 18 208).cut tri_5_220 <|
  (fitL setting half 18 208).cut tri_5_221 <|
  (fitL setting half 18 208).cut tri_5_222 <|
  (fitL setting half 18 208).stop tri_5_223
theorem tri_5_at_174_dead : TriangleDead 208 14 [174] 0 :=
  (fitL setting half 18 208).cut tri_5_225 <|
  (fitL setting half 18 208).cut tri_5_226 <|
  (fitL setting half 18 208).cut tri_5_227 <|
  (fitL setting half 18 208).stop tri_5_228
theorem tri_5_at_179_dead : TriangleDead 208 14 [179] 0 :=
  (fitL setting half 18 208).cut tri_5_230 <|
  (fitL setting half 18 208).cut tri_5_231 <|
  (fitL setting half 18 208).cut tri_5_232 <|
  (fitL setting half 18 208).cut tri_5_233 <|
  (fitL setting half 18 208).stop tri_5_234
theorem tri_5_at_182_second : SecondDead (triangleB 208 14 [182]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_239 <|
  (goodL setting half 18 14 _).cutZ tri_5_240 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_241 <|
  ColdY.none
theorem tri_5_at_182_dead : TriangleDead 208 14 [182] 0 :=
  (fitL setting half 18 208).cut tri_5_236 <|
  (fitL setting half 18 208).cut tri_5_237 <|
  (fitL setting half 18 208).cut tri_5_238 <|
  openL setting tri_5_at_182_second
theorem tri_5_at_190_dead : TriangleDead 208 14 [190] 0 :=
  (fitL setting half 18 208).cut tri_5_243 <|
  (fitL setting half 18 208).cut tri_5_244 <|
  (fitL setting half 18 208).cut tri_5_245 <|
  (fitL setting half 18 208).stop tri_5_246
theorem tri_5_at_196_second : SecondDead (triangleB 208 14 [196]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_251 <|
  (goodL setting half 18 14 _).cutZ tri_5_252 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_253 <|
  ColdY.none
theorem tri_5_at_196_dead : TriangleDead 208 14 [196] 0 :=
  (fitL setting half 18 208).cut tri_5_248 <|
  (fitL setting half 18 208).cut tri_5_249 <|
  (fitL setting half 18 208).cut tri_5_250 <|
  openL setting tri_5_at_196_second
theorem tri_5_at_204_second : SecondDead (triangleB 208 14 [204]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_260 <|
  (goodL setting half 18 14 _).cutZ tri_5_261 <|
  (goodL setting half 18 14 _).cutZ tri_5_262 <|
  (goodL setting half 18 14 _).cutZ tri_5_263 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_264 <|
  ColdY.none
theorem tri_5_at_204_dead : TriangleDead 208 14 [204] 0 :=
  (fitL setting half 18 208).cut tri_5_255 <|
  (fitL setting half 18 208).cut tri_5_256 <|
  (fitL setting half 18 208).cut tri_5_257 <|
  (fitL setting half 18 208).cut tri_5_258 <|
  (fitL setting half 18 208).cut tri_5_259 <|
  openL setting tri_5_at_204_second
theorem tri_5_at_212_second : SecondDead (triangleB 208 14 [212]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_270 <|
  (goodL setting half 18 14 _).cutZ tri_5_271 <|
  (goodL setting half 18 14 _).cutZ tri_5_272 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_273 <|
  ColdY.none
theorem tri_5_at_212_dead : TriangleDead 208 14 [212] 0 :=
  (fitL setting half 18 208).cut tri_5_266 <|
  (fitL setting half 18 208).cut tri_5_267 <|
  (fitL setting half 18 208).cut tri_5_268 <|
  (fitL setting half 18 208).cut tri_5_269 <|
  openL setting tri_5_at_212_second
theorem tri_5_at_214_dead : TriangleDead 208 14 [214] 0 :=
  (fitL setting half 18 208).cut tri_5_275 <|
  (fitL setting half 18 208).cut tri_5_276 <|
  (fitL setting half 18 208).stop tri_5_277
theorem tri_5_at_215_dead : TriangleDead 208 14 [215] 0 :=
  (fitL setting half 18 208).cut tri_5_278 <|
  (fitL setting half 18 208).cut tri_5_279 <|
  (fitL setting half 18 208).stop tri_5_280
theorem tri_5_at_219_dead : TriangleDead 208 14 [219] 0 :=
  (fitL setting half 18 208).cut tri_5_282 <|
  (fitL setting half 18 208).cut tri_5_283 <|
  (fitL setting half 18 208).cut tri_5_284 <|
  (fitL setting half 18 208).stop tri_5_285
theorem tri_5_at_223_dead : TriangleDead 208 14 [223] 0 :=
  (fitL setting half 18 208).cut tri_5_287 <|
  (fitL setting half 18 208).cut tri_5_288 <|
  (fitL setting half 18 208).stop tri_5_289
theorem tri_5_at_227_dead : TriangleDead 208 14 [227] 0 :=
  (fitL setting half 18 208).cut tri_5_291 <|
  (fitL setting half 18 208).cut tri_5_292 <|
  (fitL setting half 18 208).stop tri_5_293
theorem tri_5_at_231_dead : TriangleDead 208 14 [231] 0 :=
  (fitL setting half 18 208).cut tri_5_295 <|
  (fitL setting half 18 208).cut tri_5_296 <|
  (fitL setting half 18 208).stop tri_5_297
theorem tri_5_at_232_dead : TriangleDead 208 14 [232] 0 :=
  (fitL setting half 18 208).cut tri_5_298 <|
  (fitL setting half 18 208).cut tri_5_299 <|
  (fitL setting half 18 208).cut tri_5_300 <|
  (fitL setting half 18 208).stop tri_5_301
theorem tri_5_at_233_dead : TriangleDead 208 14 [233] 0 :=
  (fitL setting half 18 208).cut tri_5_302 <|
  (fitL setting half 18 208).cut tri_5_303 <|
  (fitL setting half 18 208).stop tri_5_304
theorem tri_5_at_234_dead : TriangleDead 208 14 [234] 0 :=
  (fitL setting half 18 208).cut tri_5_305 <|
  (fitL setting half 18 208).cut tri_5_306 <|
  (fitL setting half 18 208).cut tri_5_307 <|
  (fitL setting half 18 208).stop tri_5_308
theorem tri_5_at_237_second : SecondDead (triangleB 208 14 [237]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_313 <|
  (goodL setting half 18 14 _).cutZ tri_5_314 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_315 <|
  ColdY.none
theorem tri_5_at_237_dead : TriangleDead 208 14 [237] 0 :=
  (fitL setting half 18 208).cut tri_5_310 <|
  (fitL setting half 18 208).cut tri_5_311 <|
  (fitL setting half 18 208).cut tri_5_312 <|
  openL setting tri_5_at_237_second
theorem tri_5_at_248_dead : TriangleDead 208 14 [248] 0 :=
  (fitL setting half 18 208).cut tri_5_317 <|
  (fitL setting half 18 208).cut tri_5_318 <|
  (fitL setting half 18 208).cut tri_5_319 <|
  (fitL setting half 18 208).stop tri_5_320
theorem tri_5_at_258_dead : TriangleDead 208 14 [258] 0 :=
  (fitL setting half 18 208).cut tri_5_322 <|
  (fitL setting half 18 208).cut tri_5_323 <|
  (fitL setting half 18 208).stop tri_5_324
theorem tri_5_at_259_second : SecondDead (triangleB 208 14 [259]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_328 <|
  (goodL setting half 18 14 _).cutZ tri_5_329 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_330 <|
  ColdY.none
theorem tri_5_at_259_dead : TriangleDead 208 14 [259] 0 :=
  (fitL setting half 18 208).cut tri_5_325 <|
  (fitL setting half 18 208).cut tri_5_326 <|
  (fitL setting half 18 208).cut tri_5_327 <|
  openL setting tri_5_at_259_second
theorem tri_5_at_279_dead : TriangleDead 208 14 [279] 0 :=
  (fitL setting half 18 208).cut tri_5_332 <|
  (fitL setting half 18 208).cut tri_5_333 <|
  (fitL setting half 18 208).cut tri_5_334 <|
  (fitL setting half 18 208).stop tri_5_335
theorem tri_5_at_281_dead : TriangleDead 208 14 [281] 0 :=
  (fitL setting half 18 208).cut tri_5_337 <|
  (fitL setting half 18 208).cut tri_5_338 <|
  (fitL setting half 18 208).cut tri_5_339 <|
  (fitL setting half 18 208).stop tri_5_340
theorem tri_5_at_282_dead : TriangleDead 208 14 [282] 0 :=
  (fitL setting half 18 208).cut tri_5_341 <|
  (fitL setting half 18 208).cut tri_5_342 <|
  (fitL setting half 18 208).cut tri_5_343 <|
  (fitL setting half 18 208).stop tri_5_344
theorem tri_5_at_289_dead : TriangleDead 208 14 [289] 0 :=
  (fitL setting half 18 208).cut tri_5_346 <|
  (fitL setting half 18 208).cut tri_5_347 <|
  (fitL setting half 18 208).stop tri_5_348
theorem tri_5_at_291_second : SecondDead (triangleB 208 14 [291]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_353 <|
  (goodL setting half 18 14 _).cutZ tri_5_354 <|
  (goodL setting half 18 14 _).cutZ tri_5_355 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_356 <|
  ColdY.none
theorem tri_5_at_291_dead : TriangleDead 208 14 [291] 0 :=
  (fitL setting half 18 208).cut tri_5_350 <|
  (fitL setting half 18 208).cut tri_5_351 <|
  (fitL setting half 18 208).cut tri_5_352 <|
  openL setting tri_5_at_291_second
theorem tri_5_at_297_dead : TriangleDead 208 14 [297] 0 :=
  (fitL setting half 18 208).cut tri_5_358 <|
  (fitL setting half 18 208).stop tri_5_359
theorem tri_5_at_299_second : SecondDead (triangleB 208 14 [299]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_364 <|
  (goodL setting half 18 14 _).cutZ tri_5_365 <|
  (goodL setting half 18 14 _).cutZ tri_5_366 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_367 <|
  ColdY.none
theorem tri_5_at_299_dead : TriangleDead 208 14 [299] 0 :=
  (fitL setting half 18 208).cut tri_5_361 <|
  (fitL setting half 18 208).cut tri_5_362 <|
  (fitL setting half 18 208).cut tri_5_363 <|
  openL setting tri_5_at_299_second
theorem tri_5_at_304_dead : TriangleDead 208 14 [304] 0 :=
  (fitL setting half 18 208).cut tri_5_369 <|
  (fitL setting half 18 208).cut tri_5_370 <|
  (fitL setting half 18 208).stop tri_5_371
theorem tri_5_at_312_dead : TriangleDead 208 14 [312] 0 :=
  (fitL setting half 18 208).cut tri_5_373 <|
  (fitL setting half 18 208).stop tri_5_374
theorem tri_5_at_313_second : SecondDead (triangleB 208 14 [313]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_377 <|
  (goodL setting half 18 14 _).cutZ tri_5_378 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_379 <|
  ColdY.none
theorem tri_5_at_313_dead : TriangleDead 208 14 [313] 0 :=
  (fitL setting half 18 208).cut tri_5_375 <|
  (fitL setting half 18 208).cut tri_5_376 <|
  openL setting tri_5_at_313_second
theorem tri_5_at_314_dead : TriangleDead 208 14 [314] 0 :=
  (fitL setting half 18 208).cut tri_5_380 <|
  (fitL setting half 18 208).stop tri_5_381
theorem tri_5_at_315_dead : TriangleDead 208 14 [315] 0 :=
  (fitL setting half 18 208).cut tri_5_382 <|
  (fitL setting half 18 208).cut tri_5_383 <|
  (fitL setting half 18 208).stop tri_5_384
theorem tri_5_at_321_dead : TriangleDead 208 14 [321] 0 :=
  (fitL setting half 18 208).cut tri_5_386 <|
  (fitL setting half 18 208).cut tri_5_387 <|
  (fitL setting half 18 208).stop tri_5_388
theorem tri_5_at_325_dead : TriangleDead 208 14 [325] 0 :=
  (fitL setting half 18 208).cut tri_5_390 <|
  (fitL setting half 18 208).cut tri_5_391 <|
  (fitL setting half 18 208).stop tri_5_392
theorem tri_5_at_328_dead : TriangleDead 208 14 [328] 0 :=
  (fitL setting half 18 208).cut tri_5_394 <|
  (fitL setting half 18 208).cut tri_5_395 <|
  (fitL setting half 18 208).stop tri_5_396
theorem tri_5_at_333_second : SecondDead (triangleB 208 14 [333]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_401 <|
  (goodL setting half 18 14 _).cutZ tri_5_402 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_403 <|
  ColdY.none
theorem tri_5_at_333_dead : TriangleDead 208 14 [333] 0 :=
  (fitL setting half 18 208).cut tri_5_398 <|
  (fitL setting half 18 208).cut tri_5_399 <|
  (fitL setting half 18 208).cut tri_5_400 <|
  openL setting tri_5_at_333_second
theorem tri_5_at_341_dead : TriangleDead 208 14 [341] 0 :=
  (fitL setting half 18 208).cut tri_5_405 <|
  (fitL setting half 18 208).cut tri_5_406 <|
  (fitL setting half 18 208).stop tri_5_407
theorem tri_5_at_342_second : SecondDead (triangleB 208 14 [342]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_410 <|
  (goodL setting half 18 14 _).cutZ tri_5_411 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_412 <|
  ColdY.none
theorem tri_5_at_342_dead : TriangleDead 208 14 [342] 0 :=
  (fitL setting half 18 208).cut tri_5_408 <|
  (fitL setting half 18 208).cut tri_5_409 <|
  openL setting tri_5_at_342_second
theorem tri_5_at_346_second : SecondDead (triangleB 208 14 [346]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_417 <|
  (goodL setting half 18 14 _).cutZ tri_5_418 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_419 <|
  ColdY.none
theorem tri_5_at_346_dead : TriangleDead 208 14 [346] 0 :=
  (fitL setting half 18 208).cut tri_5_414 <|
  (fitL setting half 18 208).cut tri_5_415 <|
  (fitL setting half 18 208).cut tri_5_416 <|
  openL setting tri_5_at_346_second
theorem tri_5_at_352_dead : TriangleDead 208 14 [352] 0 :=
  (fitL setting half 18 208).cut tri_5_421 <|
  (fitL setting half 18 208).cut tri_5_422 <|
  (fitL setting half 18 208).stop tri_5_423
theorem tri_5_at_359_dead : TriangleDead 208 14 [359] 0 :=
  (fitL setting half 18 208).cut tri_5_425 <|
  (fitL setting half 18 208).stop tri_5_426
theorem tri_5_at_381_dead : TriangleDead 208 14 [381] 0 :=
  (fitL setting half 18 208).cut tri_5_428 <|
  (fitL setting half 18 208).cut tri_5_429 <|
  (fitL setting half 18 208).stop tri_5_430
theorem tri_5_at_390_dead : TriangleDead 208 14 [390] 0 :=
  (fitL setting half 18 208).cut tri_5_432 <|
  (fitL setting half 18 208).stop tri_5_433
theorem tri_5_at_396_dead : TriangleDead 208 14 [396] 0 :=
  (fitL setting half 18 208).cut tri_5_435 <|
  (fitL setting half 18 208).stop tri_5_436
theorem tri_5_at_398_second : SecondDead (triangleB 208 14 [398]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_440 <|
  (goodL setting half 18 14 _).cutZ tri_5_441 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_442 <|
  ColdY.none
theorem tri_5_at_398_dead : TriangleDead 208 14 [398] 0 :=
  (fitL setting half 18 208).cut tri_5_438 <|
  (fitL setting half 18 208).cut tri_5_439 <|
  openL setting tri_5_at_398_second
theorem tri_5_at_422_second : SecondDead (triangleB 208 14 [422]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_446 <|
  (goodL setting half 18 14 _).cutZ tri_5_447 <|
  (goodL setting half 18 14 _).cutZ tri_5_448 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_449 <|
  ColdY.none
theorem tri_5_at_422_dead : TriangleDead 208 14 [422] 0 :=
  (fitL setting half 18 208).cut tri_5_444 <|
  (fitL setting half 18 208).cut tri_5_445 <|
  openL setting tri_5_at_422_second
theorem tri_5_at_444_dead : TriangleDead 208 14 [444] 0 :=
  (fitL setting half 18 208).cut tri_5_452 <|
  (fitL setting half 18 208).stop tri_5_453
theorem tri_5_at_457_dead : TriangleDead 208 14 [457] 0 :=
  (fitL setting half 18 208).cut tri_5_455 <|
  (fitL setting half 18 208).stop tri_5_456
theorem tri_5_at_463_dead : TriangleDead 208 14 [463] 0 :=
  (fitL setting half 18 208).cut tri_5_458 <|
  (fitL setting half 18 208).stop tri_5_459
theorem tri_5_at_466_dead : TriangleDead 208 14 [466] 0 :=
  (fitL setting half 18 208).cut tri_5_461 <|
  (fitL setting half 18 208).stop tri_5_462
theorem tri_5_at_468_second : SecondDead (triangleB 208 14 [468]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_466 <|
  (goodL setting half 18 14 _).cutZ tri_5_467 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_468 <|
  ColdY.none
theorem tri_5_at_468_dead : TriangleDead 208 14 [468] 0 :=
  (fitL setting half 18 208).cut tri_5_464 <|
  (fitL setting half 18 208).cut tri_5_465 <|
  openL setting tri_5_at_468_second
theorem tri_5_at_490_dead : TriangleDead 208 14 [490] 0 :=
  (fitL setting half 18 208).cut tri_5_470 <|
  (fitL setting half 18 208).stop tri_5_471
theorem tri_5_at_496_second : SecondDead (triangleB 208 14 [496]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_474 <|
  (goodL setting half 18 14 _).cutZ tri_5_475 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_476 <|
  ColdY.none
theorem tri_5_at_496_dead : TriangleDead 208 14 [496] 0 :=
  (fitL setting half 18 208).cut tri_5_473 <|
  openL setting tri_5_at_496_second
theorem tri_5_at_498_second : SecondDead (triangleB 208 14 [498]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_479 <|
  (goodL setting half 18 14 _).cutZ tri_5_480 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_481 <|
  ColdY.none
theorem tri_5_at_498_dead : TriangleDead 208 14 [498] 0 :=
  (fitL setting half 18 208).cut tri_5_478 <|
  openL setting tri_5_at_498_second
theorem tri_5_at_509_second : SecondDead (triangleB 208 14 [509]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_484 <|
  (goodL setting half 18 14 _).cutZ tri_5_485 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_486 <|
  ColdY.none
theorem tri_5_at_509_dead : TriangleDead 208 14 [509] 0 :=
  (fitL setting half 18 208).cut tri_5_483 <|
  openL setting tri_5_at_509_second
theorem tri_5_at_513_second : SecondDead (triangleB 208 14 [513]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_489 <|
  (goodL setting half 18 14 _).cutZ tri_5_490 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_491 <|
  ColdY.none
theorem tri_5_at_513_dead : TriangleDead 208 14 [513] 0 :=
  (fitL setting half 18 208).cut tri_5_488 <|
  openL setting tri_5_at_513_second
theorem tri_5_at_529_dead : TriangleDead 208 14 [529] 0 :=
  (fitL setting half 18 208).cut tri_5_493 <|
  (fitL setting half 18 208).stop tri_5_494
theorem tri_5_at_536_dead : TriangleDead 208 14 [536] 0 :=
  (fitL setting half 18 208).cut tri_5_496 <|
  (fitL setting half 18 208).stop tri_5_497
theorem tri_5_at_547_second : SecondDead (triangleB 208 14 [547]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_501 <|
  (goodL setting half 18 14 _).cutZ tri_5_502 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_503 <|
  ColdY.none
theorem tri_5_at_547_dead : TriangleDead 208 14 [547] 0 :=
  (fitL setting half 18 208).cut tri_5_500 <|
  openL setting tri_5_at_547_second
theorem tri_5_at_560_dead : TriangleDead 208 14 [560] 0 :=
  (fitL setting half 18 208).cut tri_5_505 <|
  (fitL setting half 18 208).stop tri_5_506
theorem tri_5_at_567_dead : TriangleDead 208 14 [567] 0 :=
  (fitL setting half 18 208).cut tri_5_508 <|
  (fitL setting half 18 208).stop tri_5_509
theorem tri_5_at_584_second : SecondDead (triangleB 208 14 [584]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_515 <|
  (goodL setting half 18 14 _).cutZ tri_5_516 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_517 <|
  ColdY.none
theorem tri_5_at_584_dead : TriangleDead 208 14 [584] 0 :=
  (fitL setting half 18 208).cut tri_5_514 <|
  openL setting tri_5_at_584_second
theorem tri_5_at_606_dead : TriangleDead 208 14 [606] 0 :=
  (fitL setting half 18 208).cut tri_5_521 <|
  (fitL setting half 18 208).stop tri_5_522
theorem tri_5_at_627_second : SecondDead (triangleB 208 14 [627]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_526 <|
  (goodL setting half 18 14 _).cutZ tri_5_527 <|
  (goodL setting half 18 14 _).cutZ tri_5_528 <|
  (goodL setting half 18 14 _).cutZ tri_5_529 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_530 <|
  ColdY.none
theorem tri_5_at_627_dead : TriangleDead 208 14 [627] 0 :=
  (fitL setting half 18 208).cut tri_5_525 <|
  openL setting tri_5_at_627_second
theorem tri_5_at_628_dead : TriangleDead 208 14 [628] 0 :=
  (fitL setting half 18 208).cut tri_5_531 <|
  (fitL setting half 18 208).stop tri_5_532
theorem tri_5_at_673_second : SecondDead (triangleB 208 14 [673]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_545 <|
  (goodL setting half 18 14 _).cutZ tri_5_546 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_547 <|
  ColdY.none
theorem tri_5_at_673_dead : TriangleDead 208 14 [673] 0 :=
  (fitL setting half 18 208).cut tri_5_544 <|
  openL setting tri_5_at_673_second
theorem tri_5_at_674_second : SecondDead (triangleB 208 14 [674]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_5_549 <|
  (goodL setting half 18 14 _).cutZ tri_5_550 <|
  (goodL setting half 18 14 _).cutZ tri_5_551 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_5_552 <|
  ColdY.none
theorem tri_5_at_674_dead : TriangleDead 208 14 [674] 0 :=
  (fitL setting half 18 208).cut tri_5_548 <|
  openL setting tri_5_at_674_second
theorem tri_5_second : SecondDead (triangleB 208 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_5_554 <|
  (goodL setting half 18 15 _).cutZ tri_5_555 <|
  (goodL setting half 18 15 _).cutZ tri_5_556 <|
  (goodL setting half 18 15 _).cutZ tri_5_557 <|
  (goodL setting half 18 15 _).cutZ tri_5_558 <|
  (goodL setting half 18 15 _).cutZ tri_5_559 <|
  (goodL setting half 18 15 _).cutZ tri_5_560 <|
  (goodL setting half 18 15 _).cutZ tri_5_561 <|
  (goodL setting half 18 15 _).cutZ tri_5_562 <|
  (goodL setting half 18 15 _).cutZ tri_5_563 <|
  (goodL setting half 18 15 _).cutZ tri_5_564 <|
  (goodL setting half 18 15 _).cutZ tri_5_565 <|
  (goodL setting half 18 15 _).cutZ tri_5_566 <|
  (goodL setting half 18 15 _).cutZ tri_5_567 <|
  (goodL setting half 18 15 _).cutZ tri_5_568 <|
  (goodL setting half 18 15 _).cutZ tri_5_569 <|
  (goodL setting half 18 15 _).cutZ tri_5_570 <|
  (goodL setting half 18 15 _).cutZ tri_5_571 <|
  (goodL setting half 18 15 _).cutZ tri_5_572 <|
  (goodL setting half 18 15 _).cutZ tri_5_573 <|
  (goodL setting half 18 15 _).cutZ tri_5_574 <|
  (goodL setting half 18 15 _).cutZ tri_5_575 <|
  (goodL setting half 18 15 _).cutZ tri_5_576 <|
  (goodL setting half 18 15 _).cutZ tri_5_577 <|
  (goodL setting half 18 15 _).cutZ tri_5_578 <|
  (goodL setting half 18 15 _).cutZ tri_5_579 <|
  (goodL setting half 18 15 _).cutZ tri_5_580 <|
  (goodL setting half 18 15 _).cutZ tri_5_581 <|
  (goodL setting half 18 15 _).cutZ tri_5_582 <|
  (goodL setting half 18 15 _).cutZ tri_5_583 <|
  (goodL setting half 18 15 _).cutZ tri_5_584 <|
  (goodL setting half 18 15 _).cutZ tri_5_585 <|
  (goodL setting half 18 15 _).cutZ tri_5_586 <|
  (goodL setting half 18 15 _).cutZ tri_5_587 <|
  (goodL setting half 18 15 _).cutZ tri_5_588 <|
  (goodL setting half 18 15 _).cutZ tri_5_589 <|
  (goodL setting half 18 15 _).cutZ tri_5_590 <|
  (goodL setting half 18 15 _).cutZ tri_5_591 <|
  (goodL setting half 18 15 _).cutZ tri_5_592 <|
  (goodL setting half 18 15 _).cutZ tri_5_593 <|
  (goodL setting half 18 15 _).cutZ tri_5_594 <|
  (goodL setting half 18 15 _).cutZ tri_5_595 <|
  (goodL setting half 18 15 _).cutZ tri_5_596 <|
  (goodL setting half 18 15 _).cutZ tri_5_597 <|
  (goodL setting half 18 15 _).cutZ tri_5_598 <|
  (goodL setting half 18 15 _).cutZ tri_5_599 <|
  (goodL setting half 18 15 _).cutZ tri_5_600 <|
  (goodL setting half 18 15 _).cutZ tri_5_601 <|
  (goodL setting half 18 15 _).cutZ tri_5_602 <|
  (goodL setting half 18 15 _).cutZ tri_5_603 <|
  (goodL setting half 18 15 _).cutZ tri_5_604 <|
  (goodL setting half 18 15 _).cutZ tri_5_605 <|
  (goodL setting half 18 15 _).cutZ tri_5_606 <|
  (goodL setting half 18 15 _).cutZ tri_5_607 <|
  (goodL setting half 18 15 _).cutZ tri_5_608 <|
  (goodL setting half 18 15 _).cutZ tri_5_609 <|
  (goodL setting half 18 15 _).cutZ tri_5_610 <|
  (goodL setting half 18 15 _).cutZ tri_5_611 <|
  (goodL setting half 18 15 _).cutZ tri_5_612 <|
  (goodL setting half 18 15 _).cutZ tri_5_613 <|
  (goodL setting half 18 15 _).cutZ tri_5_614 <|
  (goodL setting half 18 15 _).cutZ tri_5_615 <|
  (goodL setting half 18 15 _).cutZ tri_5_616 <|
  (goodL setting half 18 15 _).cutZ tri_5_617 <|
  (goodL setting half 18 15 _).cutZ tri_5_618 <|
  (goodL setting half 18 15 _).cutZ tri_5_619 <|
  (goodL setting half 18 15 _).cutZ tri_5_620 <|
  (goodL setting half 18 15 _).cutZ tri_5_621 <|
  (goodL setting half 18 15 _).cutZ tri_5_622 <|
  (goodL setting half 18 15 _).cutZ tri_5_623 <|
  (goodL setting half 18 15 _).cutZ tri_5_624 <|
  (goodL setting half 18 15 _).cutZ tri_5_625 <|
  (goodL setting half 18 15 _).cutZ tri_5_626 <|
  (goodL setting half 18 15 _).cutZ tri_5_627 <|
  (goodL setting half 18 15 _).cutZ tri_5_628 <|
  (goodL setting half 18 15 _).cutZ tri_5_629 <|
  (goodL setting half 18 15 _).cutZ tri_5_630 <|
  (goodL setting half 18 15 _).cutZ tri_5_631 <|
  (goodL setting half 18 15 _).cutZ tri_5_632 <|
  (goodL setting half 18 15 _).cutZ tri_5_633 <|
  (goodL setting half 18 15 _).cutZ tri_5_634 <|
  (goodL setting half 18 15 _).cutZ tri_5_635 <|
  (goodL setting half 18 15 _).cutZ tri_5_636 <|
  (goodL setting half 18 15 _).cutZ tri_5_637 <|
  (goodL setting half 18 15 _).cutZ tri_5_638 <|
  (goodL setting half 18 15 _).cutZ tri_5_639 <|
  (goodL setting half 18 15 _).cutZ tri_5_640 <|
  (goodL setting half 18 15 _).cutZ tri_5_641 <|
  (goodL setting half 18 15 _).cutZ tri_5_642 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_5_643 <|
  (goodL setting half 18 15 _).cutY tri_5_644 <|
  (goodL setting half 18 15 _).cutY tri_5_645 <|
  (goodL setting half 18 15 _).cutY tri_5_646 <|
  (goodL setting half 18 15 _).cutY tri_5_647 <|
  (goodL setting half 18 15 _).cutY tri_5_648 <|
  (goodL setting half 18 15 _).cutY tri_5_649 <|
  (goodL setting half 18 15 _).cutY tri_5_650 <|
  (goodL setting half 18 15 _).cutY tri_5_651 <|
  (goodL setting half 18 15 _).cutY tri_5_652 <|
  (goodL setting half 18 15 _).cutY tri_5_653 <|
  (goodL setting half 18 15 _).cutY tri_5_654 <|
  (goodL setting half 18 15 _).cutY tri_5_655 <|
  (goodL setting half 18 15 _).cutY tri_5_656 <|
  (goodL setting half 18 15 _).cutY tri_5_657 <|
  (goodL setting half 18 15 _).cutY tri_5_658 <|
  (goodL setting half 18 15 _).cutY tri_5_659 <|
  (goodL setting half 18 15 _).cutY tri_5_660 <|
  (goodL setting half 18 15 _).cutY tri_5_661 <|
  (goodL setting half 18 15 _).cutY tri_5_662 <|
  (goodL setting half 18 15 _).cutY tri_5_663 <|
  (goodL setting half 18 15 _).cutY tri_5_664 <|
  ColdY.none
theorem tri_5 : TriangleDead 208 15 [] 0 :=
  (fitL setting half 18 208).cut tri_5_1 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_12_dead <|
  (fitL setting half 18 208).cut tri_5_6 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_14_dead <|
  (fitL setting half 18 208).cut tri_5_16 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_18_dead <|
  (fitL setting half 18 208).cut tri_5_24 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_26_dead <|
  (fitL setting half 18 208).cut tri_5_32 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_29_dead <|
  (fitL setting half 18 208).cut tri_5_38 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_34_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_35_dead <|
  (fitL setting half 18 208).cut tri_5_52 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_39_dead <|
  (fitL setting half 18 208).cut tri_5_57 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_52_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_53_dead <|
  (fitL setting half 18 208).cut tri_5_67 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_61_dead <|
  (fitL setting half 18 208).cut tri_5_72 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_70_dead <|
  (fitL setting half 18 208).cut tri_5_79 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_74_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_75_dead <|
  (fitL setting half 18 208).cut tri_5_92 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_84_dead <|
  (fitL setting half 18 208).cut tri_5_99 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_86_dead <|
  (fitL setting half 18 208).cut tri_5_104 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_88_dead <|
  (fitL setting half 18 208).cut tri_5_110 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_91_dead <|
  (fitL setting half 18 208).cut tri_5_116 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_100_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_101_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_102_dead <|
  (fitL setting half 18 208).cut tri_5_131 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_104_dead <|
  (fitL setting half 18 208).cut tri_5_136 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_106_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_107_dead <|
  (fitL setting half 18 208).cut tri_5_151 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_117_dead <|
  (fitL setting half 18 208).cut tri_5_157 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_120_dead <|
  (fitL setting half 18 208).cut tri_5_162 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_122_dead <|
  (fitL setting half 18 208).cut tri_5_167 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_124_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_125_dead <|
  (fitL setting half 18 208).cut tri_5_178 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_133_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_134_dead <|
  (fitL setting half 18 208).cut tri_5_192 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_138_dead <|
  (fitL setting half 18 208).cut tri_5_198 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_140_dead <|
  (fitL setting half 18 208).cut tri_5_204 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_147_dead <|
  (fitL setting half 18 208).cut tri_5_209 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_155_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_156_dead <|
  (fitL setting half 18 208).cut tri_5_219 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_169_dead <|
  (fitL setting half 18 208).cut tri_5_224 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_174_dead <|
  (fitL setting half 18 208).cut tri_5_229 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_179_dead <|
  (fitL setting half 18 208).cut tri_5_235 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_182_dead <|
  (fitL setting half 18 208).cut tri_5_242 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_190_dead <|
  (fitL setting half 18 208).cut tri_5_247 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_196_dead <|
  (fitL setting half 18 208).cut tri_5_254 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_204_dead <|
  (fitL setting half 18 208).cut tri_5_265 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_212_dead <|
  (fitL setting half 18 208).cut tri_5_274 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_214_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_215_dead <|
  (fitL setting half 18 208).cut tri_5_281 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_219_dead <|
  (fitL setting half 18 208).cut tri_5_286 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_223_dead <|
  (fitL setting half 18 208).cut tri_5_290 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_227_dead <|
  (fitL setting half 18 208).cut tri_5_294 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_231_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_232_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_233_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_234_dead <|
  (fitL setting half 18 208).cut tri_5_309 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_237_dead <|
  (fitL setting half 18 208).cut tri_5_316 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_248_dead <|
  (fitL setting half 18 208).cut tri_5_321 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_258_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_259_dead <|
  (fitL setting half 18 208).cut tri_5_331 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_279_dead <|
  (fitL setting half 18 208).cut tri_5_336 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_281_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_282_dead <|
  (fitL setting half 18 208).cut tri_5_345 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_289_dead <|
  (fitL setting half 18 208).cut tri_5_349 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_291_dead <|
  (fitL setting half 18 208).cut tri_5_357 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_297_dead <|
  (fitL setting half 18 208).cut tri_5_360 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_299_dead <|
  (fitL setting half 18 208).cut tri_5_368 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_304_dead <|
  (fitL setting half 18 208).cut tri_5_372 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_312_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_313_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_314_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_315_dead <|
  (fitL setting half 18 208).cut tri_5_385 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_321_dead <|
  (fitL setting half 18 208).cut tri_5_389 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_325_dead <|
  (fitL setting half 18 208).cut tri_5_393 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_328_dead <|
  (fitL setting half 18 208).cut tri_5_397 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_333_dead <|
  (fitL setting half 18 208).cut tri_5_404 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_341_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_342_dead <|
  (fitL setting half 18 208).cut tri_5_413 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_346_dead <|
  (fitL setting half 18 208).cut tri_5_420 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_352_dead <|
  (fitL setting half 18 208).cut tri_5_424 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_359_dead <|
  (fitL setting half 18 208).cut tri_5_427 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_381_dead <|
  (fitL setting half 18 208).cut tri_5_431 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_390_dead <|
  (fitL setting half 18 208).cut tri_5_434 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_396_dead <|
  (fitL setting half 18 208).cut tri_5_437 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_398_dead <|
  (fitL setting half 18 208).cut tri_5_443 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_422_dead <|
  (fitL setting half 18 208).cut tri_5_450 <|
  (fitL setting half 18 208).cut tri_5_451 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_444_dead <|
  (fitL setting half 18 208).cut tri_5_454 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_457_dead <|
  (fitL setting half 18 208).cut tri_5_457 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_463_dead <|
  (fitL setting half 18 208).cut tri_5_460 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_466_dead <|
  (fitL setting half 18 208).cut tri_5_463 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_468_dead <|
  (fitL setting half 18 208).cut tri_5_469 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_490_dead <|
  (fitL setting half 18 208).cut tri_5_472 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_496_dead <|
  (fitL setting half 18 208).cut tri_5_477 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_498_dead <|
  (fitL setting half 18 208).cut tri_5_482 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_509_dead <|
  (fitL setting half 18 208).cut tri_5_487 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_513_dead <|
  (fitL setting half 18 208).cut tri_5_492 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_529_dead <|
  (fitL setting half 18 208).cut tri_5_495 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_536_dead <|
  (fitL setting half 18 208).cut tri_5_498 <|
  (fitL setting half 18 208).cut tri_5_499 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_547_dead <|
  (fitL setting half 18 208).cut tri_5_504 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_560_dead <|
  (fitL setting half 18 208).cut tri_5_507 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_567_dead <|
  (fitL setting half 18 208).cut tri_5_510 <|
  (fitL setting half 18 208).cut tri_5_511 <|
  (fitL setting half 18 208).cut tri_5_512 <|
  (fitL setting half 18 208).cut tri_5_513 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_584_dead <|
  (fitL setting half 18 208).cut tri_5_518 <|
  (fitL setting half 18 208).cut tri_5_519 <|
  (fitL setting half 18 208).cut tri_5_520 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_606_dead <|
  (fitL setting half 18 208).cut tri_5_523 <|
  (fitL setting half 18 208).cut tri_5_524 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_627_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_628_dead <|
  (fitL setting half 18 208).cut tri_5_533 <|
  (fitL setting half 18 208).cut tri_5_534 <|
  (fitL setting half 18 208).cut tri_5_535 <|
  (fitL setting half 18 208).cut tri_5_536 <|
  (fitL setting half 18 208).cut tri_5_537 <|
  (fitL setting half 18 208).cut tri_5_538 <|
  (fitL setting half 18 208).cut tri_5_539 <|
  (fitL setting half 18 208).cut tri_5_540 <|
  (fitL setting half 18 208).cut tri_5_541 <|
  (fitL setting half 18 208).cut tri_5_542 <|
  (fitL setting half 18 208).cut tri_5_543 <|
  (fitL setting half 18 208).point (path := []) tri_5_at_673_dead <|
  (fitL setting half 18 208).point (path := []) tri_5_at_674_dead <|
  (fitL setting half 18 208).cut tri_5_553 <|
  openL setting tri_5_second
theorem tri_6_at_2_second : SecondDead (triangleB 1 14 [2]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_8 <|
  (goodL setting half 18 14 _).cutZ tri_6_9 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_10 <|
  ColdY.none
theorem tri_6_at_2_dead : TriangleDead 1 14 [2] 0 :=
  (fitL setting half 18 1).cut tri_6_2 <|
  (fitL setting half 18 1).cut tri_6_3 <|
  (fitL setting half 18 1).cut tri_6_4 <|
  (fitL setting half 18 1).cut tri_6_5 <|
  (fitL setting half 18 1).cut tri_6_6 <|
  (fitL setting half 18 1).cut tri_6_7 <|
  openL setting tri_6_at_2_second
theorem tri_6_at_6_dead : TriangleDead 1 14 [6] 0 :=
  (fitL setting half 18 1).cut tri_6_12 <|
  (fitL setting half 18 1).cut tri_6_13 <|
  (fitL setting half 18 1).cut tri_6_14 <|
  (fitL setting half 18 1).stop tri_6_15
theorem tri_6_at_11_dead : TriangleDead 1 14 [11] 0 :=
  (fitL setting half 18 1).cut tri_6_17 <|
  (fitL setting half 18 1).cut tri_6_18 <|
  (fitL setting half 18 1).cut tri_6_19 <|
  (fitL setting half 18 1).stop tri_6_20
theorem tri_6_at_12_dead : TriangleDead 1 14 [12] 0 :=
  (fitL setting half 18 1).cut tri_6_21 <|
  (fitL setting half 18 1).cut tri_6_22 <|
  (fitL setting half 18 1).cut tri_6_23 <|
  (fitL setting half 18 1).cut tri_6_24 <|
  (fitL setting half 18 1).cut tri_6_25 <|
  (fitL setting half 18 1).stop tri_6_26
theorem tri_6_at_15_second : SecondDead (triangleB 1 14 [15]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_32 <|
  (goodL setting half 18 14 _).cutZ tri_6_33 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_34 <|
  ColdY.none
theorem tri_6_at_15_dead : TriangleDead 1 14 [15] 0 :=
  (fitL setting half 18 1).cut tri_6_28 <|
  (fitL setting half 18 1).cut tri_6_29 <|
  (fitL setting half 18 1).cut tri_6_30 <|
  (fitL setting half 18 1).cut tri_6_31 <|
  openL setting tri_6_at_15_second
theorem tri_6_at_19_dead : TriangleDead 1 14 [19] 0 :=
  (fitL setting half 18 1).cut tri_6_36 <|
  (fitL setting half 18 1).cut tri_6_37 <|
  (fitL setting half 18 1).cut tri_6_38 <|
  (fitL setting half 18 1).cut tri_6_39 <|
  (fitL setting half 18 1).stop tri_6_40
theorem tri_6_at_24_dead : TriangleDead 1 14 [24] 0 :=
  (fitL setting half 18 1).cut tri_6_42 <|
  (fitL setting half 18 1).cut tri_6_43 <|
  (fitL setting half 18 1).cut tri_6_44 <|
  (fitL setting half 18 1).stop tri_6_45
theorem tri_6_at_26_dead : TriangleDead 1 14 [26] 0 :=
  (fitL setting half 18 1).cut tri_6_47 <|
  (fitL setting half 18 1).cut tri_6_48 <|
  (fitL setting half 18 1).cut tri_6_49 <|
  (fitL setting half 18 1).stop tri_6_50
theorem tri_6_at_30_dead : TriangleDead 1 14 [30] 0 :=
  (fitL setting half 18 1).cut tri_6_52 <|
  (fitL setting half 18 1).cut tri_6_53 <|
  (fitL setting half 18 1).cut tri_6_54 <|
  (fitL setting half 18 1).stop tri_6_55
theorem tri_6_at_35_dead : TriangleDead 1 14 [35] 0 :=
  (fitL setting half 18 1).cut tri_6_57 <|
  (fitL setting half 18 1).cut tri_6_58 <|
  (fitL setting half 18 1).cut tri_6_59 <|
  (fitL setting half 18 1).stop tri_6_60
theorem tri_6_at_40_dead : TriangleDead 1 14 [40] 0 :=
  (fitL setting half 18 1).cut tri_6_62 <|
  (fitL setting half 18 1).cut tri_6_63 <|
  (fitL setting half 18 1).stop tri_6_64
theorem tri_6_at_44_second : SecondDead (triangleB 1 14 [44]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_69 <|
  (goodL setting half 18 14 _).cutZ tri_6_70 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_71 <|
  ColdY.none
theorem tri_6_at_44_dead : TriangleDead 1 14 [44] 0 :=
  (fitL setting half 18 1).cut tri_6_66 <|
  (fitL setting half 18 1).cut tri_6_67 <|
  (fitL setting half 18 1).cut tri_6_68 <|
  openL setting tri_6_at_44_second
theorem tri_6_at_52_dead : TriangleDead 1 14 [52] 0 :=
  (fitL setting half 18 1).cut tri_6_73 <|
  (fitL setting half 18 1).cut tri_6_74 <|
  (fitL setting half 18 1).cut tri_6_75 <|
  (fitL setting half 18 1).stop tri_6_76
theorem tri_6_at_53_second : SecondDead (triangleB 1 14 [53]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_83 <|
  (goodL setting half 18 14 _).cutZ tri_6_84 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_85 <|
  ColdY.none
theorem tri_6_at_53_dead : TriangleDead 1 14 [53] 0 :=
  (fitL setting half 18 1).cut tri_6_77 <|
  (fitL setting half 18 1).cut tri_6_78 <|
  (fitL setting half 18 1).cut tri_6_79 <|
  (fitL setting half 18 1).cut tri_6_80 <|
  (fitL setting half 18 1).cut tri_6_81 <|
  (fitL setting half 18 1).cut tri_6_82 <|
  openL setting tri_6_at_53_second
theorem tri_6_at_64_second : SecondDead (triangleB 1 14 [64]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_93 <|
  (goodL setting half 18 14 _).cutZ tri_6_94 <|
  (goodL setting half 18 14 _).cutZ tri_6_95 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_96 <|
  ColdY.none
theorem tri_6_at_64_dead : TriangleDead 1 14 [64] 0 :=
  (fitL setting half 18 1).cut tri_6_87 <|
  (fitL setting half 18 1).cut tri_6_88 <|
  (fitL setting half 18 1).cut tri_6_89 <|
  (fitL setting half 18 1).cut tri_6_90 <|
  (fitL setting half 18 1).cut tri_6_91 <|
  (fitL setting half 18 1).cut tri_6_92 <|
  openL setting tri_6_at_64_second
theorem tri_6_at_71_dead : TriangleDead 1 14 [71] 0 :=
  (fitL setting half 18 1).cut tri_6_98 <|
  (fitL setting half 18 1).cut tri_6_99 <|
  (fitL setting half 18 1).cut tri_6_100 <|
  (fitL setting half 18 1).stop tri_6_101
theorem tri_6_at_74_dead : TriangleDead 1 14 [74] 0 :=
  (fitL setting half 18 1).cut tri_6_103 <|
  (fitL setting half 18 1).cut tri_6_104 <|
  (fitL setting half 18 1).cut tri_6_105 <|
  (fitL setting half 18 1).cut tri_6_106 <|
  (fitL setting half 18 1).stop tri_6_107
theorem tri_6_at_75_dead : TriangleDead 1 14 [75] 0 :=
  (fitL setting half 18 1).cut tri_6_108 <|
  (fitL setting half 18 1).cut tri_6_109 <|
  (fitL setting half 18 1).stop tri_6_110
theorem tri_6_at_84_second : SecondDead (triangleB 1 14 [84]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_116 <|
  (goodL setting half 18 14 _).cutZ tri_6_117 <|
  (goodL setting half 18 14 _).cutZ tri_6_118 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_119 <|
  ColdY.none
theorem tri_6_at_84_dead : TriangleDead 1 14 [84] 0 :=
  (fitL setting half 18 1).cut tri_6_112 <|
  (fitL setting half 18 1).cut tri_6_113 <|
  (fitL setting half 18 1).cut tri_6_114 <|
  (fitL setting half 18 1).cut tri_6_115 <|
  openL setting tri_6_at_84_second
theorem tri_6_at_89_dead : TriangleDead 1 14 [89] 0 :=
  (fitL setting half 18 1).cut tri_6_121 <|
  (fitL setting half 18 1).cut tri_6_122 <|
  (fitL setting half 18 1).stop tri_6_123
theorem tri_6_at_90_dead : TriangleDead 1 14 [90] 0 :=
  (fitL setting half 18 1).cut tri_6_124 <|
  (fitL setting half 18 1).cut tri_6_125 <|
  (fitL setting half 18 1).stop tri_6_126
theorem tri_6_at_91_dead : TriangleDead 1 14 [91] 0 :=
  (fitL setting half 18 1).cut tri_6_127 <|
  (fitL setting half 18 1).cut tri_6_128 <|
  (fitL setting half 18 1).cut tri_6_129 <|
  (fitL setting half 18 1).stop tri_6_130
theorem tri_6_at_92_second : SecondDead (triangleB 1 14 [92]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_134 <|
  (goodL setting half 18 14 _).cutZ tri_6_135 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_136 <|
  ColdY.none
theorem tri_6_at_92_dead : TriangleDead 1 14 [92] 0 :=
  (fitL setting half 18 1).cut tri_6_131 <|
  (fitL setting half 18 1).cut tri_6_132 <|
  (fitL setting half 18 1).cut tri_6_133 <|
  openL setting tri_6_at_92_second
theorem tri_6_at_100_dead : TriangleDead 1 14 [100] 0 :=
  (fitL setting half 18 1).cut tri_6_138 <|
  (fitL setting half 18 1).cut tri_6_139 <|
  (fitL setting half 18 1).stop tri_6_140
theorem tri_6_at_101_dead : TriangleDead 1 14 [101] 0 :=
  (fitL setting half 18 1).cut tri_6_141 <|
  (fitL setting half 18 1).cut tri_6_142 <|
  (fitL setting half 18 1).stop tri_6_143
theorem tri_6_at_102_dead : TriangleDead 1 14 [102] 0 :=
  (fitL setting half 18 1).cut tri_6_144 <|
  (fitL setting half 18 1).cut tri_6_145 <|
  (fitL setting half 18 1).stop tri_6_146
theorem tri_6_at_105_dead : TriangleDead 1 14 [105] 0 :=
  (fitL setting half 18 1).cut tri_6_148 <|
  (fitL setting half 18 1).cut tri_6_149 <|
  (fitL setting half 18 1).stop tri_6_150
theorem tri_6_at_106_dead : TriangleDead 1 14 [106] 0 :=
  (fitL setting half 18 1).cut tri_6_151 <|
  (fitL setting half 18 1).cut tri_6_152 <|
  (fitL setting half 18 1).stop tri_6_153
theorem tri_6_at_107_dead : TriangleDead 1 14 [107] 0 :=
  (fitL setting half 18 1).cut tri_6_154 <|
  (fitL setting half 18 1).cut tri_6_155 <|
  (fitL setting half 18 1).stop tri_6_156
theorem tri_6_at_114_dead : TriangleDead 1 14 [114] 0 :=
  (fitL setting half 18 1).cut tri_6_158 <|
  (fitL setting half 18 1).cut tri_6_159 <|
  (fitL setting half 18 1).stop tri_6_160
theorem tri_6_at_125_dead : TriangleDead 1 14 [125] 0 :=
  (fitL setting half 18 1).cut tri_6_162 <|
  (fitL setting half 18 1).cut tri_6_163 <|
  (fitL setting half 18 1).stop tri_6_164
theorem tri_6_at_134_dead : TriangleDead 1 14 [134] 0 :=
  (fitL setting half 18 1).cut tri_6_166 <|
  (fitL setting half 18 1).cut tri_6_167 <|
  (fitL setting half 18 1).stop tri_6_168
theorem tri_6_at_139_dead : TriangleDead 1 14 [139] 0 :=
  (fitL setting half 18 1).cut tri_6_170 <|
  (fitL setting half 18 1).cut tri_6_171 <|
  (fitL setting half 18 1).stop tri_6_172
theorem tri_6_at_140_dead : TriangleDead 1 14 [140] 0 :=
  (fitL setting half 18 1).cut tri_6_173 <|
  (fitL setting half 18 1).stop tri_6_174
theorem tri_6_at_152_second : SecondDead (triangleB 1 14 [152]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_179 <|
  (goodL setting half 18 14 _).cutZ tri_6_180 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_181 <|
  ColdY.none
theorem tri_6_at_152_dead : TriangleDead 1 14 [152] 0 :=
  (fitL setting half 18 1).cut tri_6_176 <|
  (fitL setting half 18 1).cut tri_6_177 <|
  (fitL setting half 18 1).cut tri_6_178 <|
  openL setting tri_6_at_152_second
theorem tri_6_at_156_dead : TriangleDead 1 14 [156] 0 :=
  (fitL setting half 18 1).cut tri_6_183 <|
  (fitL setting half 18 1).cut tri_6_184 <|
  (fitL setting half 18 1).stop tri_6_185
theorem tri_6_at_172_dead : TriangleDead 1 14 [172] 0 :=
  (fitL setting half 18 1).cut tri_6_187 <|
  (fitL setting half 18 1).cut tri_6_188 <|
  (fitL setting half 18 1).stop tri_6_189
theorem tri_6_at_174_second : SecondDead (triangleB 1 14 [174]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_194 <|
  (goodL setting half 18 14 _).cutZ tri_6_195 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_196 <|
  ColdY.none
theorem tri_6_at_174_dead : TriangleDead 1 14 [174] 0 :=
  (fitL setting half 18 1).cut tri_6_191 <|
  (fitL setting half 18 1).cut tri_6_192 <|
  (fitL setting half 18 1).cut tri_6_193 <|
  openL setting tri_6_at_174_second
theorem tri_6_at_215_dead : TriangleDead 1 14 [215] 0 :=
  (fitL setting half 18 1).cut tri_6_198 <|
  (fitL setting half 18 1).cut tri_6_199 <|
  (fitL setting half 18 1).cut tri_6_200 <|
  (fitL setting half 18 1).stop tri_6_201
theorem tri_6_at_216_dead : TriangleDead 1 14 [216] 0 :=
  (fitL setting half 18 1).cut tri_6_202 <|
  (fitL setting half 18 1).cut tri_6_203 <|
  (fitL setting half 18 1).stop tri_6_204
theorem tri_6_at_217_dead : TriangleDead 1 14 [217] 0 :=
  (fitL setting half 18 1).cut tri_6_205 <|
  (fitL setting half 18 1).cut tri_6_206 <|
  (fitL setting half 18 1).stop tri_6_207
theorem tri_6_at_227_dead : TriangleDead 1 14 [227] 0 :=
  (fitL setting half 18 1).cut tri_6_209 <|
  (fitL setting half 18 1).cut tri_6_210 <|
  (fitL setting half 18 1).cut tri_6_211 <|
  (fitL setting half 18 1).stop tri_6_212
theorem tri_6_at_228_dead : TriangleDead 1 14 [228] 0 :=
  (fitL setting half 18 1).cut tri_6_213 <|
  (fitL setting half 18 1).cut tri_6_214 <|
  (fitL setting half 18 1).stop tri_6_215
theorem tri_6_at_231_dead : TriangleDead 1 14 [231] 0 :=
  (fitL setting half 18 1).cut tri_6_217 <|
  (fitL setting half 18 1).cut tri_6_218 <|
  (fitL setting half 18 1).cut tri_6_219 <|
  (fitL setting half 18 1).stop tri_6_220
theorem tri_6_at_232_dead : TriangleDead 1 14 [232] 0 :=
  (fitL setting half 18 1).cut tri_6_221 <|
  (fitL setting half 18 1).cut tri_6_222 <|
  (fitL setting half 18 1).stop tri_6_223
theorem tri_6_at_233_dead : TriangleDead 1 14 [233] 0 :=
  (fitL setting half 18 1).cut tri_6_224 <|
  (fitL setting half 18 1).cut tri_6_225 <|
  (fitL setting half 18 1).stop tri_6_226
theorem tri_6_at_237_second : SecondDead (triangleB 1 14 [237]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_230 <|
  (goodL setting half 18 14 _).cutZ tri_6_231 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_232 <|
  ColdY.none
theorem tri_6_at_237_dead : TriangleDead 1 14 [237] 0 :=
  (fitL setting half 18 1).cut tri_6_228 <|
  (fitL setting half 18 1).cut tri_6_229 <|
  openL setting tri_6_at_237_second
theorem tri_6_at_249_second : SecondDead (triangleB 1 14 [249]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_236 <|
  (goodL setting half 18 14 _).cutZ tri_6_237 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_238 <|
  ColdY.none
theorem tri_6_at_249_dead : TriangleDead 1 14 [249] 0 :=
  (fitL setting half 18 1).cut tri_6_234 <|
  (fitL setting half 18 1).cut tri_6_235 <|
  openL setting tri_6_at_249_second
theorem tri_6_at_255_dead : TriangleDead 1 14 [255] 0 :=
  (fitL setting half 18 1).cut tri_6_240 <|
  (fitL setting half 18 1).cut tri_6_241 <|
  (fitL setting half 18 1).stop tri_6_242
theorem tri_6_at_259_dead : TriangleDead 1 14 [259] 0 :=
  (fitL setting half 18 1).cut tri_6_244 <|
  (fitL setting half 18 1).cut tri_6_245 <|
  (fitL setting half 18 1).stop tri_6_246
theorem tri_6_at_262_second : SecondDead (triangleB 1 14 [262]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_251 <|
  (goodL setting half 18 14 _).cutZ tri_6_252 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_253 <|
  ColdY.none
theorem tri_6_at_262_dead : TriangleDead 1 14 [262] 0 :=
  (fitL setting half 18 1).cut tri_6_248 <|
  (fitL setting half 18 1).cut tri_6_249 <|
  (fitL setting half 18 1).cut tri_6_250 <|
  openL setting tri_6_at_262_second
theorem tri_6_at_282_dead : TriangleDead 1 14 [282] 0 :=
  (fitL setting half 18 1).cut tri_6_255 <|
  (fitL setting half 18 1).cut tri_6_256 <|
  (fitL setting half 18 1).stop tri_6_257
theorem tri_6_at_288_dead : TriangleDead 1 14 [288] 0 :=
  (fitL setting half 18 1).cut tri_6_259 <|
  (fitL setting half 18 1).cut tri_6_260 <|
  (fitL setting half 18 1).stop tri_6_261
theorem tri_6_at_289_second : SecondDead (triangleB 1 14 [289]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_264 <|
  (goodL setting half 18 14 _).cutZ tri_6_265 <|
  (goodL setting half 18 14 _).cutZ tri_6_266 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_267 <|
  ColdY.none
theorem tri_6_at_289_dead : TriangleDead 1 14 [289] 0 :=
  (fitL setting half 18 1).cut tri_6_262 <|
  (fitL setting half 18 1).cut tri_6_263 <|
  openL setting tri_6_at_289_second
theorem tri_6_at_291_dead : TriangleDead 1 14 [291] 0 :=
  (fitL setting half 18 1).cut tri_6_269 <|
  (fitL setting half 18 1).cut tri_6_270 <|
  (fitL setting half 18 1).stop tri_6_271
theorem tri_6_at_297_dead : TriangleDead 1 14 [297] 0 :=
  (fitL setting half 18 1).cut tri_6_273 <|
  (fitL setting half 18 1).stop tri_6_274
theorem tri_6_at_306_second : SecondDead (triangleB 1 14 [306]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_278 <|
  (goodL setting half 18 14 _).cutZ tri_6_279 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_280 <|
  ColdY.none
theorem tri_6_at_306_dead : TriangleDead 1 14 [306] 0 :=
  (fitL setting half 18 1).cut tri_6_276 <|
  (fitL setting half 18 1).cut tri_6_277 <|
  openL setting tri_6_at_306_second
theorem tri_6_at_314_dead : TriangleDead 1 14 [314] 0 :=
  (fitL setting half 18 1).cut tri_6_282 <|
  (fitL setting half 18 1).stop tri_6_283
theorem tri_6_at_334_dead : TriangleDead 1 14 [334] 0 :=
  (fitL setting half 18 1).cut tri_6_285 <|
  (fitL setting half 18 1).stop tri_6_286
theorem tri_6_at_341_second : SecondDead (triangleB 1 14 [341]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_292 <|
  (goodL setting half 18 14 _).cutZ tri_6_293 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_294 <|
  ColdY.none
theorem tri_6_at_341_dead : TriangleDead 1 14 [341] 0 :=
  (fitL setting half 18 1).cut tri_6_289 <|
  (fitL setting half 18 1).cut tri_6_290 <|
  (fitL setting half 18 1).cut tri_6_291 <|
  openL setting tri_6_at_341_second
theorem tri_6_at_342_dead : TriangleDead 1 14 [342] 0 :=
  (fitL setting half 18 1).cut tri_6_295 <|
  (fitL setting half 18 1).cut tri_6_296 <|
  (fitL setting half 18 1).stop tri_6_297
theorem tri_6_at_346_dead : TriangleDead 1 14 [346] 0 :=
  (fitL setting half 18 1).cut tri_6_299 <|
  (fitL setting half 18 1).stop tri_6_300
theorem tri_6_at_347_dead : TriangleDead 1 14 [347] 0 :=
  (fitL setting half 18 1).cut tri_6_301 <|
  (fitL setting half 18 1).stop tri_6_302
theorem tri_6_at_367_dead : TriangleDead 1 14 [367] 0 :=
  (fitL setting half 18 1).cut tri_6_304 <|
  (fitL setting half 18 1).stop tri_6_305
theorem tri_6_at_376_dead : TriangleDead 1 14 [376] 0 :=
  (fitL setting half 18 1).cut tri_6_307 <|
  (fitL setting half 18 1).cut tri_6_308 <|
  (fitL setting half 18 1).stop tri_6_309
theorem tri_6_at_384_dead : TriangleDead 1 14 [384] 0 :=
  (fitL setting half 18 1).cut tri_6_311 <|
  (fitL setting half 18 1).stop tri_6_312
theorem tri_6_at_393_second : SecondDead (triangleB 1 14 [393]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_317 <|
  (goodL setting half 18 14 _).cutZ tri_6_318 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_319 <|
  ColdY.none
theorem tri_6_at_393_dead : TriangleDead 1 14 [393] 0 :=
  (fitL setting half 18 1).cut tri_6_315 <|
  (fitL setting half 18 1).cut tri_6_316 <|
  openL setting tri_6_at_393_second
theorem tri_6_at_396_dead : TriangleDead 1 14 [396] 0 :=
  (fitL setting half 18 1).cut tri_6_321 <|
  (fitL setting half 18 1).stop tri_6_322
theorem tri_6_at_399_dead : TriangleDead 1 14 [399] 0 :=
  (fitL setting half 18 1).cut tri_6_324 <|
  (fitL setting half 18 1).stop tri_6_325
theorem tri_6_at_418_dead : TriangleDead 1 14 [418] 0 :=
  (fitL setting half 18 1).cut tri_6_327 <|
  (fitL setting half 18 1).stop tri_6_328
theorem tri_6_at_421_second : SecondDead (triangleB 1 14 [421]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_332 <|
  (goodL setting half 18 14 _).cutZ tri_6_333 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_334 <|
  ColdY.none
theorem tri_6_at_421_dead : TriangleDead 1 14 [421] 0 :=
  (fitL setting half 18 1).cut tri_6_330 <|
  (fitL setting half 18 1).cut tri_6_331 <|
  openL setting tri_6_at_421_second
theorem tri_6_at_426_dead : TriangleDead 1 14 [426] 0 :=
  (fitL setting half 18 1).cut tri_6_336 <|
  (fitL setting half 18 1).stop tri_6_337
theorem tri_6_at_432_dead : TriangleDead 1 14 [432] 0 :=
  (fitL setting half 18 1).cut tri_6_339 <|
  (fitL setting half 18 1).stop tri_6_340
theorem tri_6_at_443_dead : TriangleDead 1 14 [443] 0 :=
  (fitL setting half 18 1).cut tri_6_342 <|
  (fitL setting half 18 1).stop tri_6_343
theorem tri_6_at_453_dead : TriangleDead 1 14 [453] 0 :=
  (fitL setting half 18 1).cut tri_6_349 <|
  (fitL setting half 18 1).stop tri_6_350
theorem tri_6_at_508_dead : TriangleDead 1 14 [508] 0 :=
  (fitL setting half 18 1).cut tri_6_355 <|
  (fitL setting half 18 1).stop tri_6_356
theorem tri_6_at_509_dead : TriangleDead 1 14 [509] 0 :=
  (fitL setting half 18 1).cut tri_6_357 <|
  (fitL setting half 18 1).stop tri_6_358
theorem tri_6_at_525_second : SecondDead (triangleB 1 14 [525]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_361 <|
  (goodL setting half 18 14 _).cutZ tri_6_362 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_363 <|
  ColdY.none
theorem tri_6_at_525_dead : TriangleDead 1 14 [525] 0 :=
  (fitL setting half 18 1).cut tri_6_360 <|
  openL setting tri_6_at_525_second
theorem tri_6_at_529_dead : TriangleDead 1 14 [529] 0 :=
  (fitL setting half 18 1).cut tri_6_365 <|
  (fitL setting half 18 1).stop tri_6_366
theorem tri_6_at_541_dead : TriangleDead 1 14 [541] 0 :=
  (fitL setting half 18 1).cut tri_6_368 <|
  (fitL setting half 18 1).stop tri_6_369
theorem tri_6_at_547_second : SecondDead (triangleB 1 14 [547]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_372 <|
  (goodL setting half 18 14 _).cutZ tri_6_373 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_374 <|
  ColdY.none
theorem tri_6_at_547_dead : TriangleDead 1 14 [547] 0 :=
  (fitL setting half 18 1).cut tri_6_371 <|
  openL setting tri_6_at_547_second
theorem tri_6_at_556_dead : TriangleDead 1 14 [556] 0 :=
  (fitL setting half 18 1).cut tri_6_376 <|
  (fitL setting half 18 1).stop tri_6_377
theorem tri_6_at_573_dead : TriangleDead 1 14 [573] 0 :=
  (fitL setting half 18 1).cut tri_6_379 <|
  (fitL setting half 18 1).stop tri_6_380
theorem tri_6_at_576_dead : TriangleDead 1 14 [576] 0 :=
  (fitL setting half 18 1).cut tri_6_383 <|
  (fitL setting half 18 1).stop tri_6_384
theorem tri_6_at_579_second : SecondDead (triangleB 1 14 [579]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_387 <|
  (goodL setting half 18 14 _).cutZ tri_6_388 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_389 <|
  ColdY.none
theorem tri_6_at_579_dead : TriangleDead 1 14 [579] 0 :=
  (fitL setting half 18 1).cut tri_6_386 <|
  openL setting tri_6_at_579_second
theorem tri_6_at_591_second : SecondDead (triangleB 1 14 [591]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_395 <|
  (goodL setting half 18 14 _).cutZ tri_6_396 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_397 <|
  ColdY.none
theorem tri_6_at_591_dead : TriangleDead 1 14 [591] 0 :=
  (fitL setting half 18 1).cut tri_6_394 <|
  openL setting tri_6_at_591_second
theorem tri_6_at_666_second : SecondDead (triangleB 1 14 [666]) 14 [] 0 :=
  (goodL setting half 18 14 _).cutZ tri_6_412 <|
  (goodL setting half 18 14 _).cutZ tri_6_413 <|
  Cold.open <|
  (goodL setting half 18 14 _).cutY tri_6_414 <|
  ColdY.none
theorem tri_6_at_666_dead : TriangleDead 1 14 [666] 0 :=
  (fitL setting half 18 1).cut tri_6_411 <|
  openL setting tri_6_at_666_second
theorem tri_6_second : SecondDead (triangleB 1 15 []) 15 [] 0 :=
  (goodL setting half 18 15 _).cutZ tri_6_419 <|
  (goodL setting half 18 15 _).cutZ tri_6_420 <|
  (goodL setting half 18 15 _).cutZ tri_6_421 <|
  (goodL setting half 18 15 _).cutZ tri_6_422 <|
  (goodL setting half 18 15 _).cutZ tri_6_423 <|
  (goodL setting half 18 15 _).cutZ tri_6_424 <|
  (goodL setting half 18 15 _).cutZ tri_6_425 <|
  (goodL setting half 18 15 _).cutZ tri_6_426 <|
  (goodL setting half 18 15 _).cutZ tri_6_427 <|
  (goodL setting half 18 15 _).cutZ tri_6_428 <|
  (goodL setting half 18 15 _).cutZ tri_6_429 <|
  (goodL setting half 18 15 _).cutZ tri_6_430 <|
  (goodL setting half 18 15 _).cutZ tri_6_431 <|
  (goodL setting half 18 15 _).cutZ tri_6_432 <|
  (goodL setting half 18 15 _).cutZ tri_6_433 <|
  (goodL setting half 18 15 _).cutZ tri_6_434 <|
  (goodL setting half 18 15 _).cutZ tri_6_435 <|
  (goodL setting half 18 15 _).cutZ tri_6_436 <|
  (goodL setting half 18 15 _).cutZ tri_6_437 <|
  (goodL setting half 18 15 _).cutZ tri_6_438 <|
  (goodL setting half 18 15 _).cutZ tri_6_439 <|
  (goodL setting half 18 15 _).cutZ tri_6_440 <|
  (goodL setting half 18 15 _).cutZ tri_6_441 <|
  (goodL setting half 18 15 _).cutZ tri_6_442 <|
  (goodL setting half 18 15 _).cutZ tri_6_443 <|
  (goodL setting half 18 15 _).cutZ tri_6_444 <|
  (goodL setting half 18 15 _).cutZ tri_6_445 <|
  (goodL setting half 18 15 _).cutZ tri_6_446 <|
  (goodL setting half 18 15 _).cutZ tri_6_447 <|
  (goodL setting half 18 15 _).cutZ tri_6_448 <|
  (goodL setting half 18 15 _).cutZ tri_6_449 <|
  (goodL setting half 18 15 _).cutZ tri_6_450 <|
  (goodL setting half 18 15 _).cutZ tri_6_451 <|
  (goodL setting half 18 15 _).cutZ tri_6_452 <|
  (goodL setting half 18 15 _).cutZ tri_6_453 <|
  (goodL setting half 18 15 _).cutZ tri_6_454 <|
  (goodL setting half 18 15 _).cutZ tri_6_455 <|
  (goodL setting half 18 15 _).cutZ tri_6_456 <|
  (goodL setting half 18 15 _).cutZ tri_6_457 <|
  (goodL setting half 18 15 _).cutZ tri_6_458 <|
  (goodL setting half 18 15 _).cutZ tri_6_459 <|
  (goodL setting half 18 15 _).cutZ tri_6_460 <|
  (goodL setting half 18 15 _).cutZ tri_6_461 <|
  (goodL setting half 18 15 _).cutZ tri_6_462 <|
  (goodL setting half 18 15 _).cutZ tri_6_463 <|
  (goodL setting half 18 15 _).cutZ tri_6_464 <|
  (goodL setting half 18 15 _).cutZ tri_6_465 <|
  (goodL setting half 18 15 _).cutZ tri_6_466 <|
  (goodL setting half 18 15 _).cutZ tri_6_467 <|
  (goodL setting half 18 15 _).cutZ tri_6_468 <|
  (goodL setting half 18 15 _).cutZ tri_6_469 <|
  (goodL setting half 18 15 _).cutZ tri_6_470 <|
  (goodL setting half 18 15 _).cutZ tri_6_471 <|
  (goodL setting half 18 15 _).cutZ tri_6_472 <|
  (goodL setting half 18 15 _).cutZ tri_6_473 <|
  (goodL setting half 18 15 _).cutZ tri_6_474 <|
  (goodL setting half 18 15 _).cutZ tri_6_475 <|
  (goodL setting half 18 15 _).cutZ tri_6_476 <|
  (goodL setting half 18 15 _).cutZ tri_6_477 <|
  (goodL setting half 18 15 _).cutZ tri_6_478 <|
  (goodL setting half 18 15 _).cutZ tri_6_479 <|
  (goodL setting half 18 15 _).cutZ tri_6_480 <|
  (goodL setting half 18 15 _).cutZ tri_6_481 <|
  (goodL setting half 18 15 _).cutZ tri_6_482 <|
  (goodL setting half 18 15 _).cutZ tri_6_483 <|
  (goodL setting half 18 15 _).cutZ tri_6_484 <|
  (goodL setting half 18 15 _).cutZ tri_6_485 <|
  (goodL setting half 18 15 _).cutZ tri_6_486 <|
  (goodL setting half 18 15 _).cutZ tri_6_487 <|
  (goodL setting half 18 15 _).cutZ tri_6_488 <|
  (goodL setting half 18 15 _).cutZ tri_6_489 <|
  (goodL setting half 18 15 _).cutZ tri_6_490 <|
  (goodL setting half 18 15 _).cutZ tri_6_491 <|
  (goodL setting half 18 15 _).cutZ tri_6_492 <|
  (goodL setting half 18 15 _).cutZ tri_6_493 <|
  (goodL setting half 18 15 _).cutZ tri_6_494 <|
  (goodL setting half 18 15 _).cutZ tri_6_495 <|
  Cold.open <|
  (goodL setting half 18 15 _).cutY tri_6_496 <|
  (goodL setting half 18 15 _).cutY tri_6_497 <|
  (goodL setting half 18 15 _).cutY tri_6_498 <|
  (goodL setting half 18 15 _).cutY tri_6_499 <|
  (goodL setting half 18 15 _).cutY tri_6_500 <|
  (goodL setting half 18 15 _).cutY tri_6_501 <|
  (goodL setting half 18 15 _).cutY tri_6_502 <|
  (goodL setting half 18 15 _).cutY tri_6_503 <|
  (goodL setting half 18 15 _).cutY tri_6_504 <|
  (goodL setting half 18 15 _).cutY tri_6_505 <|
  (goodL setting half 18 15 _).cutY tri_6_506 <|
  (goodL setting half 18 15 _).cutY tri_6_507 <|
  (goodL setting half 18 15 _).cutY tri_6_508 <|
  (goodL setting half 18 15 _).cutY tri_6_509 <|
  (goodL setting half 18 15 _).cutY tri_6_510 <|
  (goodL setting half 18 15 _).cutY tri_6_511 <|
  (goodL setting half 18 15 _).cutY tri_6_512 <|
  (goodL setting half 18 15 _).cutY tri_6_513 <|
  (goodL setting half 18 15 _).cutY tri_6_514 <|
  (goodL setting half 18 15 _).cutY tri_6_515 <|
  (goodL setting half 18 15 _).cutY tri_6_516 <|
  ColdY.none
theorem tri_6 : TriangleDead 1 15 [] 0 :=
  (fitL setting half 18 1).cut tri_6_1 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_2_dead <|
  (fitL setting half 18 1).cut tri_6_11 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_6_dead <|
  (fitL setting half 18 1).cut tri_6_16 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_11_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_12_dead <|
  (fitL setting half 18 1).cut tri_6_27 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_15_dead <|
  (fitL setting half 18 1).cut tri_6_35 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_19_dead <|
  (fitL setting half 18 1).cut tri_6_41 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_24_dead <|
  (fitL setting half 18 1).cut tri_6_46 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_26_dead <|
  (fitL setting half 18 1).cut tri_6_51 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_30_dead <|
  (fitL setting half 18 1).cut tri_6_56 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_35_dead <|
  (fitL setting half 18 1).cut tri_6_61 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_40_dead <|
  (fitL setting half 18 1).cut tri_6_65 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_44_dead <|
  (fitL setting half 18 1).cut tri_6_72 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_52_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_53_dead <|
  (fitL setting half 18 1).cut tri_6_86 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_64_dead <|
  (fitL setting half 18 1).cut tri_6_97 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_71_dead <|
  (fitL setting half 18 1).cut tri_6_102 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_74_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_75_dead <|
  (fitL setting half 18 1).cut tri_6_111 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_84_dead <|
  (fitL setting half 18 1).cut tri_6_120 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_89_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_90_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_91_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_92_dead <|
  (fitL setting half 18 1).cut tri_6_137 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_100_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_101_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_102_dead <|
  (fitL setting half 18 1).cut tri_6_147 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_105_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_106_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_107_dead <|
  (fitL setting half 18 1).cut tri_6_157 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_114_dead <|
  (fitL setting half 18 1).cut tri_6_161 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_125_dead <|
  (fitL setting half 18 1).cut tri_6_165 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_134_dead <|
  (fitL setting half 18 1).cut tri_6_169 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_139_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_140_dead <|
  (fitL setting half 18 1).cut tri_6_175 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_152_dead <|
  (fitL setting half 18 1).cut tri_6_182 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_156_dead <|
  (fitL setting half 18 1).cut tri_6_186 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_172_dead <|
  (fitL setting half 18 1).cut tri_6_190 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_174_dead <|
  (fitL setting half 18 1).cut tri_6_197 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_215_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_216_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_217_dead <|
  (fitL setting half 18 1).cut tri_6_208 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_227_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_228_dead <|
  (fitL setting half 18 1).cut tri_6_216 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_231_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_232_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_233_dead <|
  (fitL setting half 18 1).cut tri_6_227 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_237_dead <|
  (fitL setting half 18 1).cut tri_6_233 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_249_dead <|
  (fitL setting half 18 1).cut tri_6_239 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_255_dead <|
  (fitL setting half 18 1).cut tri_6_243 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_259_dead <|
  (fitL setting half 18 1).cut tri_6_247 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_262_dead <|
  (fitL setting half 18 1).cut tri_6_254 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_282_dead <|
  (fitL setting half 18 1).cut tri_6_258 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_288_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_289_dead <|
  (fitL setting half 18 1).cut tri_6_268 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_291_dead <|
  (fitL setting half 18 1).cut tri_6_272 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_297_dead <|
  (fitL setting half 18 1).cut tri_6_275 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_306_dead <|
  (fitL setting half 18 1).cut tri_6_281 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_314_dead <|
  (fitL setting half 18 1).cut tri_6_284 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_334_dead <|
  (fitL setting half 18 1).cut tri_6_287 <|
  (fitL setting half 18 1).cut tri_6_288 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_341_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_342_dead <|
  (fitL setting half 18 1).cut tri_6_298 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_346_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_347_dead <|
  (fitL setting half 18 1).cut tri_6_303 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_367_dead <|
  (fitL setting half 18 1).cut tri_6_306 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_376_dead <|
  (fitL setting half 18 1).cut tri_6_310 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_384_dead <|
  (fitL setting half 18 1).cut tri_6_313 <|
  (fitL setting half 18 1).cut tri_6_314 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_393_dead <|
  (fitL setting half 18 1).cut tri_6_320 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_396_dead <|
  (fitL setting half 18 1).cut tri_6_323 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_399_dead <|
  (fitL setting half 18 1).cut tri_6_326 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_418_dead <|
  (fitL setting half 18 1).cut tri_6_329 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_421_dead <|
  (fitL setting half 18 1).cut tri_6_335 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_426_dead <|
  (fitL setting half 18 1).cut tri_6_338 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_432_dead <|
  (fitL setting half 18 1).cut tri_6_341 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_443_dead <|
  (fitL setting half 18 1).cut tri_6_344 <|
  (fitL setting half 18 1).cut tri_6_345 <|
  (fitL setting half 18 1).cut tri_6_346 <|
  (fitL setting half 18 1).cut tri_6_347 <|
  (fitL setting half 18 1).cut tri_6_348 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_453_dead <|
  (fitL setting half 18 1).cut tri_6_351 <|
  (fitL setting half 18 1).cut tri_6_352 <|
  (fitL setting half 18 1).cut tri_6_353 <|
  (fitL setting half 18 1).cut tri_6_354 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_508_dead <|
  (fitL setting half 18 1).point (path := []) tri_6_at_509_dead <|
  (fitL setting half 18 1).cut tri_6_359 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_525_dead <|
  (fitL setting half 18 1).cut tri_6_364 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_529_dead <|
  (fitL setting half 18 1).cut tri_6_367 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_541_dead <|
  (fitL setting half 18 1).cut tri_6_370 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_547_dead <|
  (fitL setting half 18 1).cut tri_6_375 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_556_dead <|
  (fitL setting half 18 1).cut tri_6_378 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_573_dead <|
  (fitL setting half 18 1).cut tri_6_381 <|
  (fitL setting half 18 1).cut tri_6_382 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_576_dead <|
  (fitL setting half 18 1).cut tri_6_385 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_579_dead <|
  (fitL setting half 18 1).cut tri_6_390 <|
  (fitL setting half 18 1).cut tri_6_391 <|
  (fitL setting half 18 1).cut tri_6_392 <|
  (fitL setting half 18 1).cut tri_6_393 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_591_dead <|
  (fitL setting half 18 1).cut tri_6_398 <|
  (fitL setting half 18 1).cut tri_6_399 <|
  (fitL setting half 18 1).cut tri_6_400 <|
  (fitL setting half 18 1).cut tri_6_401 <|
  (fitL setting half 18 1).cut tri_6_402 <|
  (fitL setting half 18 1).cut tri_6_403 <|
  (fitL setting half 18 1).cut tri_6_404 <|
  (fitL setting half 18 1).cut tri_6_405 <|
  (fitL setting half 18 1).cut tri_6_406 <|
  (fitL setting half 18 1).cut tri_6_407 <|
  (fitL setting half 18 1).cut tri_6_408 <|
  (fitL setting half 18 1).cut tri_6_409 <|
  (fitL setting half 18 1).cut tri_6_410 <|
  (fitL setting half 18 1).point (path := []) tri_6_at_666_dead <|
  (fitL setting half 18 1).cut tri_6_415 <|
  (fitL setting half 18 1).cut tri_6_416 <|
  (fitL setting half 18 1).cut tri_6_417 <|
  (fitL setting half 18 1).cut tri_6_418 <|
  openL setting tri_6_second

end Copies.Q1361
