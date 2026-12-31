/- The graph on 224 new points for m ≥ 16 copies.  Every point has at most two of the labels 0, …, 15; at most 4 pairwise joined points have a
   common label, at most 14 points are pairwise joined, at most 5 are pairwise unjoined, and these never have fewer labels than points. -/
import RamseyCopies.Ring224.Red01
import RamseyCopies.Ring224.Red02
import RamseyCopies.Ring224.Red03
import RamseyCopies.Ring224.Blue01
import RamseyCopies.Fast

namespace Copies.Ring224
open Copies.Rings Copies.Colour Copies.Spaced

theorem red_top0 : redFree 14 (redTop 0) :=
  red_all (red_down (red_all (red_part red001 (red_part red002 (red_part red003 (red_part red004 (red_last red005)))))) (red_down (red_all (red_part red006 (red_last red007))) (red_down (red_all (red_part red008 (red_part red009 (red_last red010)))) (red_down (red_all (red_part red011 (red_part red012 (red_part red013 (red_part red014 (red_last red015)))))) (red_down (red_all (red_part red016 (red_part red017 (red_last red018)))) (red_down (red_all (red_part red019 (red_part red020 (red_part red021 (red_part red022 (red_last red023)))))) (red_down (red_all (red_part red024 (red_part red025 (red_last red026)))) (red_down (red_all (red_part red027 (red_last red028))) (red_down (red_all (red_part red029 (red_last red030))) (red_down (red_all (red_part red031 (red_part red032 (red_part red033 (red_last red034))))) (red_down (red_all (red_part red035 (red_part red036 (red_last red037)))) (red_down (red_all (red_part red038 (red_part red039 (red_last red040)))) (red_part red041 (red_down (red_all (red_part red042 (red_last red043))) (red_down (red_all (red_part red044 (red_last red045))) (red_down (red_all (red_part red046 (red_last red047))) (red_down (red_all (red_part red048 (red_last red049))) (red_down (red_all (red_part red050 (red_last red051))) (red_part red052 (red_part red053 (red_down (red_all (red_part red054 (red_last red055))) (red_part red056 (red_down (red_all (red_part red057 (red_last red058))) (red_down (red_all (red_part red059 (red_last red060))) (red_part red061 (red_part red062 (red_part red063 (red_part red064 (red_part red065 (red_part red066 (red_part red067 (red_part red068 (red_part red069 (red_part red070 (red_part red071 (red_part red072 (red_part red073 (red_part red074 (red_last red075)))))))))))))))))))))))))))))))))))))))
theorem red_top1 : redFree 14 (redTop 1) :=
  red_all (red_down (red_all (red_part red076 (red_last red077))) (red_down (red_all (red_part red078 (red_last red079))) (red_down (red_all (red_part red080 (red_part red081 (red_part red082 (red_last red083))))) (red_part red084 (red_part red085 (red_down (red_all (red_part red086 (red_last red087))) (red_down (red_all (red_part red088 (red_last red089))) (red_down (red_all (red_part red090 (red_last red091))) (red_down (red_all (red_part red092 (red_last red093))) (red_part red094 (red_part red095 (red_down (red_all (red_part red096 (red_last red097))) (red_part red098 (red_part red099 (red_down (red_all (red_part red100 (red_last red101))) (red_part red102 (red_down (red_all (red_part red103 (red_last red104))) (red_part red105 (red_part red106 (red_part red107 (red_part red108 (red_part red109 (red_part red110 (red_part red111 (red_last red112)))))))))))))))))))))))))
theorem red_top2 : redFree 14 (redTop 2) :=
  red_all (red_part red113 (red_down (red_all (red_part red114 (red_last red115))) (red_part red116 (red_down (red_all (red_part red117 (red_last red118))) (red_down (red_all (red_part red119 (red_last red120))) (red_part red121 (red_part red122 (red_part red123 (red_part red124 (red_part red125 (red_part red126 (red_part red127 (red_part red128 (red_part red129 (red_part red130 (red_last red131))))))))))))))))
theorem red_top3 : redFree 14 (redTop 3) :=
  red_all (red_part red132 (red_part red133 (red_part red134 (red_part red135 (red_part red136 (red_part red137 (red_part red138 (red_part red139 (red_last red140)))))))))
theorem red_top4 : redFree 14 (redTop 4) :=
  red_all (red_part red141 (red_part red142 (red_part red143 (red_part red144 (red_part red145 (red_part red146 (red_last red147)))))))
theorem red_top5 : redFree 14 (redTop 5) :=
  red_all (red_part red148 (red_part red149 (red_part red150 (red_last red151))))
theorem red_top6 : redFree 14 (redTop 6) :=
  red_all (red_part red152 (red_part red153 (red_part red154 (red_part red155 (red_last red156)))))
theorem red_top7 : redFree 14 (redTop 7) :=
  red_ok red157
theorem red_top8 : redFree 14 (redTop 8) :=
  red_ok red158
theorem red_top9 : redFree 14 (redTop 9) :=
  red_ok red159
theorem red_top10 : redFree 14 (redTop 10) :=
  red_ok red160
theorem red_top11 : redFree 14 (redTop 11) :=
  red_ok red161
theorem red_top12 : redFree 14 (redTop 12) :=
  red_ok red162
theorem red_top13 : redFree 14 (redTop 13) :=
  red_ok red163
theorem red_tops : ∀ o < 14, o = o → redFree 14 (redTop o) := fun o h => match o, h with
  | 0, _ => fun _ => red_top0
  | 1, _ => fun _ => red_top1
  | 2, _ => fun _ => red_top2
  | 3, _ => fun _ => red_top3
  | 4, _ => fun _ => red_top4
  | 5, _ => fun _ => red_top5
  | 6, _ => fun _ => red_top6
  | 7, _ => fun _ => red_top7
  | 8, _ => fun _ => red_top8
  | 9, _ => fun _ => red_top9
  | 10, _ => fun _ => red_top10
  | 11, _ => fun _ => red_top11
  | 12, _ => fun _ => red_top12
  | 13, _ => fun _ => red_top13
  | n+14, h => absurd h (by omega)

theorem blue_top0 : blueFree 5 (blueTop 0) :=
  blue_ok blue001
theorem blue_top1 : blueFree 5 (blueTop 1) :=
  blue_ok blue002
theorem blue_top2 : blueFree 5 (blueTop 2) :=
  blue_ok blue003
theorem blue_top3 : blueFree 5 (blueTop 3) :=
  blue_ok blue004
theorem blue_top4 : blueFree 5 (blueTop 4) :=
  blue_ok blue005
theorem blue_top5 : blueFree 5 (blueTop 5) :=
  blue_ok blue006
theorem blue_top6 : blueFree 5 (blueTop 6) :=
  blue_ok blue007
theorem blue_top7 : blueFree 5 (blueTop 7) :=
  blue_ok blue008
theorem blue_top8 : blueFree 5 (blueTop 8) :=
  blue_ok blue009
theorem blue_top9 : blueFree 5 (blueTop 9) :=
  blue_ok blue010
theorem blue_top10 : blueFree 5 (blueTop 10) :=
  blue_ok blue011
theorem blue_top11 : blueFree 5 (blueTop 11) :=
  blue_ok blue012
theorem blue_top12 : blueFree 5 (blueTop 12) :=
  blue_ok blue013
theorem blue_top13 : blueFree 5 (blueTop 13) :=
  blue_ok blue014
theorem blue_tops : ∀ o < 14, o = o → blueFree 5 (blueTop o) := fun o h => match o, h with
  | 0, _ => fun _ => blue_top0
  | 1, _ => fun _ => blue_top1
  | 2, _ => fun _ => blue_top2
  | 3, _ => fun _ => blue_top3
  | 4, _ => fun _ => blue_top4
  | 5, _ => fun _ => blue_top5
  | 6, _ => fun _ => blue_top6
  | 7, _ => fun _ => blue_top7
  | 8, _ => fun _ => blue_top8
  | 9, _ => fun _ => blue_top9
  | 10, _ => fun _ => blue_top10
  | 11, _ => fun _ => blue_top11
  | 12, _ => fun _ => blue_top12
  | 13, _ => fun _ => blue_top13
  | n+14, h => absurd h (by omega)

theorem red_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 14*16) (cq : Clique (fun t u => hit 8 14 16 B t u = true) K) : K.card ≤ 14 :=
  clique_card facts (Turn.id 8 14 16 B) red_tops sub cq
theorem blue_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 14*16) (cq : Clique (fun t u => hit 8 14 16 B t u = false) K) : K.card ≤ 5 :=
  clique_card facts (Turn.id 8 14 16 B) blue_tops sub cq

/-- No 5 pairwise joined points with a common label. -/
theorem stars : every 16 (fun a => col (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (2^8-1) (14*16) (row 8 14 (14*16) (2^8-1) B) (corow 8 14 (14*16) (2^8-1) B) 5 (4+1)
    (owners1 8 14 16 (14*16) P (a*31))) = true := by decide +kernel
/-- At most two labels. -/
theorem pairs : every (14*16) (fun t => Nat.ble (Nat.mod (names1 16 14 16 (2^8-1) P (t*(2^8-1))) 31) 2) = true := by decide +kernel
/-! Hall's condition: the search from the slot o. -/
theorem hunt0 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 0) (names1 16 14 16 (2^8-1) P (0*(2^8-1))) (names1 16 14 16 (2^8-1) P (0*(2^8-1))) = true := by decide +kernel
theorem hunt1 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 1) (names1 16 14 16 (2^8-1) P (1*(2^8-1))) (names1 16 14 16 (2^8-1) P (1*(2^8-1))) = true := by decide +kernel
theorem hunt2 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 2) (names1 16 14 16 (2^8-1) P (2*(2^8-1))) (names1 16 14 16 (2^8-1) P (2*(2^8-1))) = true := by decide +kernel
theorem hunt3 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 3) (names1 16 14 16 (2^8-1) P (3*(2^8-1))) (names1 16 14 16 (2^8-1) P (3*(2^8-1))) = true := by decide +kernel
theorem hunt4 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 4) (names1 16 14 16 (2^8-1) P (4*(2^8-1))) (names1 16 14 16 (2^8-1) P (4*(2^8-1))) = true := by decide +kernel
theorem hunt5 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 5) (names1 16 14 16 (2^8-1) P (5*(2^8-1))) (names1 16 14 16 (2^8-1) P (5*(2^8-1))) = true := by decide +kernel
theorem hunt6 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 6) (names1 16 14 16 (2^8-1) P (6*(2^8-1))) (names1 16 14 16 (2^8-1) P (6*(2^8-1))) = true := by decide +kernel
theorem hunt7 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 7) (names1 16 14 16 (2^8-1) P (7*(2^8-1))) (names1 16 14 16 (2^8-1) P (7*(2^8-1))) = true := by decide +kernel
theorem hunt8 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 8) (names1 16 14 16 (2^8-1) P (8*(2^8-1))) (names1 16 14 16 (2^8-1) P (8*(2^8-1))) = true := by decide +kernel
theorem hunt9 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 9) (names1 16 14 16 (2^8-1) P (9*(2^8-1))) (names1 16 14 16 (2^8-1) P (9*(2^8-1))) = true := by decide +kernel
theorem hunt10 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 10) (names1 16 14 16 (2^8-1) P (10*(2^8-1))) (names1 16 14 16 (2^8-1) P (10*(2^8-1))) = true := by decide +kernel
theorem hunt11 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 11) (names1 16 14 16 (2^8-1) P (11*(2^8-1))) (names1 16 14 16 (2^8-1) P (11*(2^8-1))) = true := by decide +kernel
theorem hunt12 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 12) (names1 16 14 16 (2^8-1) P (12*(2^8-1))) (names1 16 14 16 (2^8-1) P (12*(2^8-1))) = true := by decide +kernel
theorem hunt13 : hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false 13) (names1 16 14 16 (2^8-1) P (13*(2^8-1))) (names1 16 14 16 (2^8-1) P (13*(2^8-1))) = true := by decide +kernel
theorem hunts : ∀ o < 14, hunt (2^(8*(14*16))) ((2^8-1)*(2^8-1)) (14*16) (4+1) (corow 8 14 (14*16) (2^8-1) B) (names1 16 14 16 (2^8-1) P) (pick1 8 16 14 16 (14*16) P) 4 1
    (next 8 14 16 B false o) (names1 16 14 16 (2^8-1) P (o*(2^8-1))) (names1 16 14 16 (2^8-1) P (o*(2^8-1))) = true := fun o h => match o, h with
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
  | n+14, h => absurd h (by omega)

theorem conditions : New 8 14 16 16 4 14 5 B P where
  rows := facts
  two := two1 (by decide) (by decide) pairs
  star := star1 facts stars
  red := red_le
  blue := blue_le
  hall := hall1 facts (by decide) (by decide) blue_le hunts

end Copies.Ring224

#print axioms Copies.Ring224.conditions
