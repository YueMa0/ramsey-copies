/- q = 733: pieces of the searches, part 14 of 20, 1078185 choices. -/
import RamseyCopies.Q733.Data

namespace Copies.Q733
open Copies.Wheel

theorem second_6_11 : (second 120 []).cut 10 366 12 [] 259 46 = true := by decide +kernel
theorem second_6_12 : (second 120 []).cut 10 366 12 [] 305 44 = true := by decide +kernel
theorem second_6_13 : (second 120 []).cut 10 366 12 [] 349 17 = true := by decide +kernel
theorem rest_6_1 : (second 120 []).rest 10 366 12 [] 0 46 = true := by decide +kernel
theorem rest_6_2 : (second 120 []).rest 10 366 12 [] 46 43 = true := by decide +kernel
theorem rest_6_3 : (second 120 []).rest 10 366 12 [] 89 277 = true := by decide +kernel
theorem tri_7_1 : (triangle 58).cut 10 366 12 [] 0 113 = true := by decide +kernel
theorem tri_7_2 : (triangle 58).cut 10 366 12 [] 113 177 = true := by decide +kernel
theorem tri_7_3 : (triangle 58).cut 10 366 12 [] 290 76 = true := by decide +kernel
theorem second_7_1 : (second 58 []).cut 10 366 12 [] 0 13 = true := by decide +kernel
theorem second_7_2 : (second 58 []).cut 10 366 12 [] 13 7 = true := by decide +kernel
theorem second_7_3 : (second 58 []).cut 10 366 12 [] 20 28 = true := by decide +kernel
theorem second_7_4 : (second 58 []).cut 10 366 12 [] 48 39 = true := by decide +kernel
theorem second_7_5 : (second 58 []).cut 10 366 12 [] 87 27 = true := by decide +kernel
theorem second_7_6 : (second 58 []).cut 10 366 12 [] 114 20 = true := by decide +kernel
theorem second_7_7 : (second 58 []).cut 10 366 12 [] 134 48 = true := by decide +kernel
theorem second_7_8 : (second 58 []).cut 10 366 12 [] 182 41 = true := by decide +kernel
theorem second_7_9 : (second 58 []).cut 10 366 12 [] 223 50 = true := by decide +kernel
theorem second_7_10 : (second 58 []).cut 10 366 12 [] 273 51 = true := by decide +kernel
theorem second_7_11 : (second 58 []).cut 10 366 12 [] 324 42 = true := by decide +kernel
theorem rest_7_1 : (second 58 []).rest 10 366 12 [] 0 35 = true := by decide +kernel
theorem rest_7_2 : (second 58 []).rest 10 366 12 [] 35 25 = true := by decide +kernel
theorem rest_7_3 : (second 58 []).rest 10 366 12 [] 60 306 = true := by decide +kernel
theorem tri_8_1 : (triangle 10).cut 10 366 12 [] 0 237 = true := by decide +kernel
theorem tri_8_2 : (triangle 10).cut 10 366 12 [] 237 129 = true := by decide +kernel
theorem second_8_1 : (second 10 []).cut 10 366 12 [] 0 16 = true := by decide +kernel
theorem second_8_2 : (second 10 []).cut 10 366 12 [] 16 32 = true := by decide +kernel
theorem second_8_3 : (second 10 []).cut 10 366 12 [] 48 101 = true := by decide +kernel
theorem second_8_4 : (second 10 []).cut 10 366 12 [] 149 156 = true := by decide +kernel
theorem second_8_5 : (second 10 []).cut 10 366 12 [] 305 61 = true := by decide +kernel
theorem second_8_6 : (second 10 []).stop 10 366 13 [] = true := by decide +kernel
theorem tri_9_1 : (triangle 13).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem second_9_1 : (second 13 []).cut 10 366 12 [] 0 25 = true := by decide +kernel
theorem second_9_2 : (second 13 []).cut 10 366 12 [] 25 62 = true := by decide +kernel
theorem second_9_3 : (second 13 []).cut 10 366 12 [] 87 155 = true := by decide +kernel
theorem second_9_4 : (second 13 []).cut 10 366 12 [] 242 124 = true := by decide +kernel
theorem second_9_5 : (second 13 []).stop 10 366 13 [] = true := by decide +kernel
theorem tri_10_1 : (triangle 5).cut 10 366 12 [] 0 366 = true := by decide +kernel
theorem second_10_1 : (second 5 []).cut 10 366 12 [] 0 61 = true := by decide +kernel
theorem second_10_2 : (second 5 []).cut 10 366 12 [] 61 68 = true := by decide +kernel
theorem second_10_3 : (second 5 []).cut 10 366 12 [] 129 121 = true := by decide +kernel
theorem second_10_4 : (second 5 []).cut 10 366 12 [] 250 116 = true := by decide +kernel
theorem second_10_5 : (second 5 []).stop 10 366 13 [] = true := by decide +kernel

end Copies.Q733
