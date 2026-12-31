/- The graph on 399 new points for m ≥ 19 copies.  Every point has at most two of the labels 0, …, 18; at most 4 pairwise joined points have a
   common label, at most 14 points are pairwise joined, at most 8 are pairwise unjoined, and these never have fewer labels than points. -/
import RamseyCopies.Ring399.Red01
import RamseyCopies.Ring399.Red02
import RamseyCopies.Ring399.Red03
import RamseyCopies.Ring399.Red04
import RamseyCopies.Ring399.Red05
import RamseyCopies.Ring399.Red06
import RamseyCopies.Ring399.Red07
import RamseyCopies.Ring399.Blue01
import RamseyCopies.Fast

namespace Copies.Ring399
open Copies.Rings Copies.Colour Copies.Spaced

theorem red_top0 : redFree 14 (redTop 0) :=
  red_all (red_down (red_all (red_part red001 (red_part red002 (red_part red003 (red_part red004 (red_part red005 (red_part red006 (red_part red007 (red_last red008))))))))) (red_down (red_all (red_part red009 (red_part red010 (red_part red011 (red_part red012 (red_part red013 (red_part red014 (red_part red015 (red_part red016 (red_last red017)))))))))) (red_down (red_all (red_part red018 (red_last red019))) (red_down (red_all (red_part red020 (red_part red021 (red_last red022)))) (red_down (red_all (red_part red023 (red_part red024 (red_part red025 (red_last red026))))) (red_down (red_all (red_part red027 (red_part red028 (red_part red029 (red_part red030 (red_part red031 (red_part red032 (red_last red033)))))))) (red_down (red_all (red_part red034 (red_part red035 (red_part red036 (red_part red037 (red_last red038)))))) (red_down (red_all (red_part red039 (red_part red040 (red_part red041 (red_part red042 (red_part red043 (red_last red044))))))) (red_down (red_all (red_part red045 (red_part red046 (red_part red047 (red_last red048))))) (red_down (red_all (red_part red049 (red_part red050 (red_part red051 (red_part red052 (red_part red053 (red_part red054 (red_last red055)))))))) (red_down (red_all (red_part red056 (red_part red057 (red_part red058 (red_last red059))))) (red_down (red_all (red_part red060 (red_part red061 (red_part red062 (red_last red063))))) (red_down (red_all (red_part red064 (red_part red065 (red_last red066)))) (red_down (red_all (red_part red067 (red_part red068 (red_part red069 (red_part red070 (red_last red071)))))) (red_down (red_all (red_part red072 (red_part red073 (red_last red074)))) (red_down (red_all (red_part red075 (red_part red076 (red_part red077 (red_part red078 (red_last red079)))))) (red_down (red_all (red_part red080 (red_part red081 (red_part red082 (red_part red083 (red_last red084)))))) (red_down (red_all (red_part red085 (red_part red086 (red_part red087 (red_part red088 (red_last red089)))))) (red_down (red_all (red_part red090 (red_last red091))) (red_down (red_all (red_part red092 (red_part red093 (red_part red094 (red_last red095))))) (red_down (red_all (red_part red096 (red_last red097))) (red_down (red_all (red_part red098 (red_last red099))) (red_down (red_all (red_part red100 (red_part red101 (red_part red102 (red_last red103))))) (red_down (red_all (red_part red104 (red_part red105 (red_last red106)))) (red_down (red_all (red_part red107 (red_last red108))) (red_down (red_all (red_part red109 (red_part red110 (red_last red111)))) (red_down (red_all (red_part red112 (red_part red113 (red_part red114 (red_last red115))))) (red_down (red_all (red_part red116 (red_part red117 (red_part red118 (red_last red119))))) (red_down (red_all (red_part red120 (red_part red121 (red_last red122)))) (red_down (red_all (red_part red123 (red_part red124 (red_last red125)))) (red_part red126 (red_down (red_all (red_part red127 (red_last red128))) (red_part red129 (red_down (red_all (red_part red130 (red_last red131))) (red_down (red_all (red_part red132 (red_last red133))) (red_down (red_all (red_part red134 (red_part red135 (red_last red136)))) (red_down (red_all (red_part red137 (red_last red138))) (red_down (red_all (red_part red139 (red_last red140))) (red_down (red_all (red_part red141 (red_part red142 (red_last red143)))) (red_part red144 (red_down (red_all (red_part red145 (red_last red146))) (red_part red147 (red_part red148 (red_part red149 (red_down (red_all (red_part red150 (red_last red151))) (red_down (red_all (red_part red152 (red_last red153))) (red_down (red_all (red_part red154 (red_last red155))) (red_down (red_all (red_part red156 (red_last red157))) (red_down (red_all (red_part red158 (red_last red159))) (red_down (red_all (red_part red160 (red_last red161))) (red_part red162 (red_part red163 (red_part red164 (red_part red165 (red_part red166 (red_part red167 (red_part red168 (red_down (red_all (red_part red169 (red_last red170))) (red_part red171 (red_part red172 (red_part red173 (red_part red174 (red_part red175 (red_part red176 (red_part red177 (red_part red178 (red_part red179 (red_part red180 (red_part red181 (red_part red182 (red_part red183 (red_part red184 (red_part red185 (red_last red186))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem red_top3 : redFree 14 (redTop 3) :=
  red_all (red_down (red_all (red_part red187 (red_part red188 (red_part red189 (red_part red190 (red_part red191 (red_part red192 (red_last red193)))))))) (red_down (red_all (red_part red194 (red_part red195 (red_part red196 (red_part red197 (red_last red198)))))) (red_down (red_all (red_part red199 (red_part red200 (red_last red201)))) (red_down (red_all (red_part red202 (red_part red203 (red_part red204 (red_part red205 (red_last red206)))))) (red_down (red_all (red_part red207 (red_part red208 (red_part red209 (red_last red210))))) (red_down (red_all (red_part red211 (red_part red212 (red_part red213 (red_last red214))))) (red_down (red_all (red_part red215 (red_part red216 (red_part red217 (red_part red218 (red_part red219 (red_last red220))))))) (red_down (red_all (red_part red221 (red_part red222 (red_part red223 (red_part red224 (red_part red225 (red_last red226))))))) (red_down (red_all (red_part red227 (red_part red228 (red_part red229 (red_last red230))))) (red_down (red_all (red_part red231 (red_part red232 (red_part red233 (red_last red234))))) (red_down (red_all (red_part red235 (red_part red236 (red_part red237 (red_part red238 (red_part red239 (red_part red240 (red_last red241)))))))) (red_down (red_all (red_part red242 (red_part red243 (red_part red244 (red_part red245 (red_last red246)))))) (red_down (red_all (red_part red247 (red_part red248 (red_last red249)))) (red_down (red_all (red_part red250 (red_part red251 (red_part red252 (red_last red253))))) (red_down (red_all (red_part red254 (red_part red255 (red_part red256 (red_last red257))))) (red_down (red_all (red_part red258 (red_part red259 (red_part red260 (red_part red261 (red_part red262 (red_last red263))))))) (red_down (red_all (red_part red264 (red_part red265 (red_last red266)))) (red_down (red_all (red_part red267 (red_last red268))) (red_down (red_all (red_part red269 (red_part red270 (red_part red271 (red_last red272))))) (red_down (red_all (red_part red273 (red_last red274))) (red_down (red_all (red_part red275 (red_part red276 (red_last red277)))) (red_down (red_all (red_part red278 (red_part red279 (red_part red280 (red_part red281 (red_part red282 (red_last red283))))))) (red_down (red_all (red_part red284 (red_last red285))) (red_down (red_all (red_part red286 (red_part red287 (red_last red288)))) (red_down (red_all (red_part red289 (red_last red290))) (red_down (red_all (red_part red291 (red_part red292 (red_last red293)))) (red_down (red_all (red_part red294 (red_part red295 (red_last red296)))) (red_part red297 (red_down (red_all (red_part red298 (red_part red299 (red_last red300)))) (red_down (red_all (red_part red301 (red_last red302))) (red_down (red_all (red_part red303 (red_last red304))) (red_down (red_all (red_part red305 (red_last red306))) (red_down (red_all (red_part red307 (red_part red308 (red_last red309)))) (red_down (red_all (red_part red310 (red_last red311))) (red_down (red_all (red_part red312 (red_last red313))) (red_part red314 (red_down (red_all (red_part red315 (red_last red316))) (red_down (red_all (red_part red317 (red_last red318))) (red_down (red_all (red_part red319 (red_last red320))) (red_part red321 (red_part red322 (red_part red323 (red_part red324 (red_part red325 (red_part red326 (red_part red327 (red_down (red_all (red_part red328 (red_last red329))) (red_part red330 (red_part red331 (red_part red332 (red_part red333 (red_part red334 (red_part red335 (red_part red336 (red_part red337 (red_part red338 (red_part red339 (red_part red340 (red_part red341 (red_part red342 (red_part red343 (red_part red344 (red_part red345 (red_part red346 (red_part red347 (red_part red348 (red_last red349)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem red_top6 : redFree 14 (redTop 6) :=
  red_all (red_down (red_all (red_part red350 (red_part red351 (red_part red352 (red_last red353))))) (red_down (red_all (red_part red354 (red_part red355 (red_last red356)))) (red_down (red_all (red_part red357 (red_part red358 (red_last red359)))) (red_down (red_all (red_part red360 (red_last red361))) (red_down (red_all (red_part red362 (red_part red363 (red_last red364)))) (red_down (red_all (red_part red365 (red_last red366))) (red_down (red_all (red_part red367 (red_last red368))) (red_down (red_all (red_part red369 (red_part red370 (red_last red371)))) (red_down (red_all (red_part red372 (red_last red373))) (red_down (red_all (red_part red374 (red_part red375 (red_part red376 (red_part red377 (red_last red378)))))) (red_down (red_all (red_part red379 (red_part red380 (red_last red381)))) (red_down (red_all (red_part red382 (red_part red383 (red_last red384)))) (red_part red385 (red_part red386 (red_down (red_all (red_part red387 (red_part red388 (red_last red389)))) (red_down (red_all (red_part red390 (red_part red391 (red_last red392)))) (red_down (red_all (red_part red393 (red_part red394 (red_part red395 (red_part red396 (red_last red397)))))) (red_down (red_all (red_part red398 (red_part red399 (red_last red400)))) (red_part red401 (red_part red402 (red_down (red_all (red_part red403 (red_last red404))) (red_part red405 (red_part red406 (red_down (red_all (red_part red407 (red_last red408))) (red_part red409 (red_part red410 (red_down (red_all (red_part red411 (red_last red412))) (red_down (red_all (red_part red413 (red_last red414))) (red_part red415 (red_part red416 (red_part red417 (red_part red418 (red_part red419 (red_down (red_all (red_part red420 (red_last red421))) (red_part red422 (red_part red423 (red_part red424 (red_part red425 (red_part red426 (red_part red427 (red_part red428 (red_part red429 (red_part red430 (red_part red431 (red_part red432 (red_part red433 (red_last red434)))))))))))))))))))))))))))))))))))))))))))))))
theorem red_top9 : redFree 14 (redTop 9) :=
  red_all (red_part red435 (red_part red436 (red_part red437 (red_part red438 (red_part red439 (red_down (red_all (red_part red440 (red_last red441))) (red_part red442 (red_part red443 (red_part red444 (red_part red445 (red_part red446 (red_part red447 (red_part red448 (red_part red449 (red_part red450 (red_part red451 (red_last red452)))))))))))))))))
theorem red_top12 : redFree 14 (redTop 12) :=
  red_all (red_part red453 (red_part red454 (red_part red455 (red_part red456 (red_last red457)))))
theorem red_top15 : redFree 14 (redTop 15) :=
  red_ok red458
theorem red_top18 : redFree 14 (redTop 18) :=
  red_ok red459
theorem red_tops : ∀ o < 21, cl o = o → redFree 14 (redTop o) := fun o h => match o, h with
  | 0, _ => fun _ => red_top0
  | 1, _ => fun h => absurd h (by decide)
  | 2, _ => fun h => absurd h (by decide)
  | 3, _ => fun _ => red_top3
  | 4, _ => fun h => absurd h (by decide)
  | 5, _ => fun h => absurd h (by decide)
  | 6, _ => fun _ => red_top6
  | 7, _ => fun h => absurd h (by decide)
  | 8, _ => fun h => absurd h (by decide)
  | 9, _ => fun _ => red_top9
  | 10, _ => fun h => absurd h (by decide)
  | 11, _ => fun h => absurd h (by decide)
  | 12, _ => fun _ => red_top12
  | 13, _ => fun h => absurd h (by decide)
  | 14, _ => fun h => absurd h (by decide)
  | 15, _ => fun _ => red_top15
  | 16, _ => fun h => absurd h (by decide)
  | 17, _ => fun h => absurd h (by decide)
  | 18, _ => fun _ => red_top18
  | 19, _ => fun h => absurd h (by decide)
  | 20, _ => fun h => absurd h (by decide)
  | n+21, h => absurd h (by omega)

theorem blue_top0 : blueFree 8 (blueTop 0) :=
  blue_all (blue_part blue001 (blue_part blue002 (blue_last blue003)))
theorem blue_top3 : blueFree 8 (blueTop 3) :=
  blue_ok blue004
theorem blue_top6 : blueFree 8 (blueTop 6) :=
  blue_ok blue005
theorem blue_top9 : blueFree 8 (blueTop 9) :=
  blue_ok blue006
theorem blue_top12 : blueFree 8 (blueTop 12) :=
  blue_ok blue007
theorem blue_top15 : blueFree 8 (blueTop 15) :=
  blue_ok blue008
theorem blue_top18 : blueFree 8 (blueTop 18) :=
  blue_ok blue009
theorem blue_tops : ∀ o < 21, cl o = o → blueFree 8 (blueTop o) := fun o h => match o, h with
  | 0, _ => fun _ => blue_top0
  | 1, _ => fun h => absurd h (by decide)
  | 2, _ => fun h => absurd h (by decide)
  | 3, _ => fun _ => blue_top3
  | 4, _ => fun h => absurd h (by decide)
  | 5, _ => fun h => absurd h (by decide)
  | 6, _ => fun _ => blue_top6
  | 7, _ => fun h => absurd h (by decide)
  | 8, _ => fun h => absurd h (by decide)
  | 9, _ => fun _ => blue_top9
  | 10, _ => fun h => absurd h (by decide)
  | 11, _ => fun h => absurd h (by decide)
  | 12, _ => fun _ => blue_top12
  | 13, _ => fun h => absurd h (by decide)
  | 14, _ => fun h => absurd h (by decide)
  | 15, _ => fun _ => blue_top15
  | 16, _ => fun h => absurd h (by decide)
  | 17, _ => fun h => absurd h (by decide)
  | 18, _ => fun _ => blue_top18
  | 19, _ => fun h => absurd h (by decide)
  | 20, _ => fun h => absurd h (by decide)
  | n+21, h => absurd h (by omega)

theorem red_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 21*19) (cq : Clique (fun t u => hit 9 21 19 B t u = true) K) : K.card ≤ 14 :=
  clique_card facts second red_tops sub cq
theorem blue_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 21*19) (cq : Clique (fun t u => hit 9 21 19 B t u = false) K) : K.card ≤ 8 :=
  clique_card facts second blue_tops sub cq

/-- No 5 pairwise joined points with a common label. -/
theorem stars : every 19 (fun a => col (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (2^9-1) (21*19) (row 9 21 (21*19) (2^9-1) B) (corow 9 21 (21*19) (2^9-1) B) 8 (4+1)
    (owners1 9 21 19 (21*19) P (a*31))) = true := by decide +kernel
/-- At most two labels. -/
theorem pairs : every (21*19) (fun t => Nat.ble (Nat.mod (names1 19 21 19 (2^9-1) P (t*(2^9-1))) 31) 2) = true := by decide +kernel
/-! Hall's condition: the search from the slot o. -/
theorem hunt0 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 0) (names1 19 21 19 (2^9-1) P (0*(2^9-1))) (names1 19 21 19 (2^9-1) P (0*(2^9-1))) = true := by decide +kernel
theorem hunt1 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 1) (names1 19 21 19 (2^9-1) P (1*(2^9-1))) (names1 19 21 19 (2^9-1) P (1*(2^9-1))) = true := by decide +kernel
theorem hunt2 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 2) (names1 19 21 19 (2^9-1) P (2*(2^9-1))) (names1 19 21 19 (2^9-1) P (2*(2^9-1))) = true := by decide +kernel
theorem hunt3 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 3) (names1 19 21 19 (2^9-1) P (3*(2^9-1))) (names1 19 21 19 (2^9-1) P (3*(2^9-1))) = true := by decide +kernel
theorem hunt4 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 4) (names1 19 21 19 (2^9-1) P (4*(2^9-1))) (names1 19 21 19 (2^9-1) P (4*(2^9-1))) = true := by decide +kernel
theorem hunt5 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 5) (names1 19 21 19 (2^9-1) P (5*(2^9-1))) (names1 19 21 19 (2^9-1) P (5*(2^9-1))) = true := by decide +kernel
theorem hunt6 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 6) (names1 19 21 19 (2^9-1) P (6*(2^9-1))) (names1 19 21 19 (2^9-1) P (6*(2^9-1))) = true := by decide +kernel
theorem hunt7 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 7) (names1 19 21 19 (2^9-1) P (7*(2^9-1))) (names1 19 21 19 (2^9-1) P (7*(2^9-1))) = true := by decide +kernel
theorem hunt8 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 8) (names1 19 21 19 (2^9-1) P (8*(2^9-1))) (names1 19 21 19 (2^9-1) P (8*(2^9-1))) = true := by decide +kernel
theorem hunt9 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 9) (names1 19 21 19 (2^9-1) P (9*(2^9-1))) (names1 19 21 19 (2^9-1) P (9*(2^9-1))) = true := by decide +kernel
theorem hunt10 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 10) (names1 19 21 19 (2^9-1) P (10*(2^9-1))) (names1 19 21 19 (2^9-1) P (10*(2^9-1))) = true := by decide +kernel
theorem hunt11 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 11) (names1 19 21 19 (2^9-1) P (11*(2^9-1))) (names1 19 21 19 (2^9-1) P (11*(2^9-1))) = true := by decide +kernel
theorem hunt12 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 12) (names1 19 21 19 (2^9-1) P (12*(2^9-1))) (names1 19 21 19 (2^9-1) P (12*(2^9-1))) = true := by decide +kernel
theorem hunt13 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 13) (names1 19 21 19 (2^9-1) P (13*(2^9-1))) (names1 19 21 19 (2^9-1) P (13*(2^9-1))) = true := by decide +kernel
theorem hunt14 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 14) (names1 19 21 19 (2^9-1) P (14*(2^9-1))) (names1 19 21 19 (2^9-1) P (14*(2^9-1))) = true := by decide +kernel
theorem hunt15 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 15) (names1 19 21 19 (2^9-1) P (15*(2^9-1))) (names1 19 21 19 (2^9-1) P (15*(2^9-1))) = true := by decide +kernel
theorem hunt16 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 16) (names1 19 21 19 (2^9-1) P (16*(2^9-1))) (names1 19 21 19 (2^9-1) P (16*(2^9-1))) = true := by decide +kernel
theorem hunt17 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 17) (names1 19 21 19 (2^9-1) P (17*(2^9-1))) (names1 19 21 19 (2^9-1) P (17*(2^9-1))) = true := by decide +kernel
theorem hunt18 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 18) (names1 19 21 19 (2^9-1) P (18*(2^9-1))) (names1 19 21 19 (2^9-1) P (18*(2^9-1))) = true := by decide +kernel
theorem hunt19 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 19) (names1 19 21 19 (2^9-1) P (19*(2^9-1))) (names1 19 21 19 (2^9-1) P (19*(2^9-1))) = true := by decide +kernel
theorem hunt20 : hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false 20) (names1 19 21 19 (2^9-1) P (20*(2^9-1))) (names1 19 21 19 (2^9-1) P (20*(2^9-1))) = true := by decide +kernel
theorem hunts : ∀ o < 21, hunt (2^(9*(21*19))) ((2^9-1)*(2^9-1)) (21*19) (7+1) (corow 9 21 (21*19) (2^9-1) B) (names1 19 21 19 (2^9-1) P) (pick1 9 19 21 19 (21*19) P) 7 1
    (next 9 21 19 B false o) (names1 19 21 19 (2^9-1) P (o*(2^9-1))) (names1 19 21 19 (2^9-1) P (o*(2^9-1))) = true := fun o h => match o, h with
  | 0, _ => hunt0
  | 1, _ => hunt1
  | 2, _ => hunt2
  | 3, _ => hunt3
  | 4, _ => hunt4
  | 5, _ => hunt5
  | 6, _ => hunt6
  | 7, _ => hunt7
  | 8, _ => hunt8
  | 9, _ => hunt9
  | 10, _ => hunt10
  | 11, _ => hunt11
  | 12, _ => hunt12
  | 13, _ => hunt13
  | 14, _ => hunt14
  | 15, _ => hunt15
  | 16, _ => hunt16
  | 17, _ => hunt17
  | 18, _ => hunt18
  | 19, _ => hunt19
  | 20, _ => hunt20
  | n+21, h => absurd h (by omega)

theorem conditions : New 9 21 19 19 4 14 8 B P where
  rows := facts
  two := two1 (by decide) (by decide) pairs
  star := star1 facts stars
  red := red_le
  blue := blue_le
  hall := hall1 facts (by decide) (by decide) blue_le hunts

end Copies.Ring399

#print axioms Copies.Ring399.conditions
