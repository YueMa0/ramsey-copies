/- The graph on 150 new points for m ≥ 15 copies.  Every point has at most two of the labels 0, …, 14; at most 4 pairwise joined points have a
   common label, at most 14 points are pairwise joined, at most 4 are pairwise unjoined, and these never have fewer labels than points. -/
import RamseyCopies.Ring150.Red01
import RamseyCopies.Ring150.Blue01
import RamseyCopies.Fast

namespace Copies.Ring150
open Copies.Rings Copies.Colour Copies.Spaced

theorem red_top0 : redFree 14 (redTop 0) :=
  red_all (red_down (red_all (red_part red001 (red_last red002))) (red_down (red_all (red_part red003 (red_last red004))) (red_down (red_all (red_part red005 (red_last red006))) (red_part red007 (red_down (red_all (red_part red008 (red_last red009))) (red_down (red_all (red_part red010 (red_last red011))) (red_down (red_all (red_part red012 (red_last red013))) (red_part red014 (red_down (red_all (red_part red015 (red_last red016))) (red_down (red_all (red_part red017 (red_last red018))) (red_part red019 (red_down (red_all (red_part red020 (red_last red021))) (red_part red022 (red_part red023 (red_part red024 (red_part red025 (red_part red026 (red_part red027 (red_part red028 (red_last red029))))))))))))))))))))
theorem red_top1 : redFree 14 (redTop 1) :=
  red_all (red_part red030 (red_part red031 (red_part red032 (red_part red033 (red_part red034 (red_part red035 (red_part red036 (red_last red037))))))))
theorem red_top2 : redFree 14 (redTop 2) :=
  red_all (red_part red038 (red_part red039 (red_last red040)))
theorem red_top3 : redFree 14 (redTop 3) :=
  red_all (red_part red041 (red_down (red_all (red_part red042 (red_last red043))) (red_part red044 (red_down (red_all (red_part red045 (red_last red046))) (red_part red047 (red_part red048 (red_last red049)))))))
theorem red_top4 : redFree 14 (redTop 4) :=
  red_ok red050
theorem red_top5 : redFree 14 (redTop 5) :=
  red_ok red051
theorem red_top6 : redFree 14 (redTop 6) :=
  red_ok red052
theorem red_top7 : redFree 14 (redTop 7) :=
  red_ok red053
theorem red_top8 : redFree 14 (redTop 8) :=
  red_ok red054
theorem red_top9 : redFree 14 (redTop 9) :=
  red_ok red055
theorem red_tops : ∀ o < 10, o = o → redFree 14 (redTop o) := fun o h => match o, h with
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
  | n+10, h => absurd h (by omega)

theorem blue_top0 : blueFree 4 (blueTop 0) :=
  blue_ok blue001
theorem blue_top1 : blueFree 4 (blueTop 1) :=
  blue_ok blue002
theorem blue_top2 : blueFree 4 (blueTop 2) :=
  blue_ok blue003
theorem blue_top3 : blueFree 4 (blueTop 3) :=
  blue_ok blue004
theorem blue_top4 : blueFree 4 (blueTop 4) :=
  blue_ok blue005
theorem blue_top5 : blueFree 4 (blueTop 5) :=
  blue_ok blue006
theorem blue_top6 : blueFree 4 (blueTop 6) :=
  blue_ok blue007
theorem blue_top7 : blueFree 4 (blueTop 7) :=
  blue_ok blue008
theorem blue_top8 : blueFree 4 (blueTop 8) :=
  blue_ok blue009
theorem blue_top9 : blueFree 4 (blueTop 9) :=
  blue_ok blue010
theorem blue_tops : ∀ o < 10, o = o → blueFree 4 (blueTop o) := fun o h => match o, h with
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
  | n+10, h => absurd h (by omega)

theorem red_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 10*15) (cq : Clique (fun t u => hit 8 10 15 B t u = true) K) : K.card ≤ 14 :=
  clique_card facts (Turn.id 8 10 15 B) red_tops sub cq
theorem blue_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 10*15) (cq : Clique (fun t u => hit 8 10 15 B t u = false) K) : K.card ≤ 4 :=
  clique_card facts (Turn.id 8 10 15 B) blue_tops sub cq

/-- No 5 pairwise joined points with a common label. -/
theorem stars : every 15 (fun a => col (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (2^8-1) (10*15) (row 8 10 (10*15) (2^8-1) B) (corow 8 10 (10*15) (2^8-1) B) 4 (4+1)
    (owners1 8 10 15 (10*15) P (a*31))) = true := by decide +kernel
/-- At most two labels. -/
theorem pairs : every (10*15) (fun t => Nat.ble (Nat.mod (names1 15 10 15 (2^8-1) P (t*(2^8-1))) 31) 2) = true := by decide +kernel
/-! Hall's condition: the search from the slot o. -/
theorem hunt0 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 0) (names1 15 10 15 (2^8-1) P (0*(2^8-1))) (names1 15 10 15 (2^8-1) P (0*(2^8-1))) = true := by decide +kernel
theorem hunt1 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 1) (names1 15 10 15 (2^8-1) P (1*(2^8-1))) (names1 15 10 15 (2^8-1) P (1*(2^8-1))) = true := by decide +kernel
theorem hunt2 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 2) (names1 15 10 15 (2^8-1) P (2*(2^8-1))) (names1 15 10 15 (2^8-1) P (2*(2^8-1))) = true := by decide +kernel
theorem hunt3 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 3) (names1 15 10 15 (2^8-1) P (3*(2^8-1))) (names1 15 10 15 (2^8-1) P (3*(2^8-1))) = true := by decide +kernel
theorem hunt4 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 4) (names1 15 10 15 (2^8-1) P (4*(2^8-1))) (names1 15 10 15 (2^8-1) P (4*(2^8-1))) = true := by decide +kernel
theorem hunt5 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 5) (names1 15 10 15 (2^8-1) P (5*(2^8-1))) (names1 15 10 15 (2^8-1) P (5*(2^8-1))) = true := by decide +kernel
theorem hunt6 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 6) (names1 15 10 15 (2^8-1) P (6*(2^8-1))) (names1 15 10 15 (2^8-1) P (6*(2^8-1))) = true := by decide +kernel
theorem hunt7 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 7) (names1 15 10 15 (2^8-1) P (7*(2^8-1))) (names1 15 10 15 (2^8-1) P (7*(2^8-1))) = true := by decide +kernel
theorem hunt8 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 8) (names1 15 10 15 (2^8-1) P (8*(2^8-1))) (names1 15 10 15 (2^8-1) P (8*(2^8-1))) = true := by decide +kernel
theorem hunt9 : hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false 9) (names1 15 10 15 (2^8-1) P (9*(2^8-1))) (names1 15 10 15 (2^8-1) P (9*(2^8-1))) = true := by decide +kernel
theorem hunts : ∀ o < 10, hunt (2^(8*(10*15))) ((2^8-1)*(2^8-1)) (10*15) (3+1) (corow 8 10 (10*15) (2^8-1) B) (names1 15 10 15 (2^8-1) P) (pick1 8 15 10 15 (10*15) P) 3 1
    (next 8 10 15 B false o) (names1 15 10 15 (2^8-1) P (o*(2^8-1))) (names1 15 10 15 (2^8-1) P (o*(2^8-1))) = true := fun o h => match o, h with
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
  | n+10, h => absurd h (by omega)

theorem conditions : New 8 10 15 15 4 14 4 B P where
  rows := facts
  two := two1 (by decide) (by decide) pairs
  star := star1 facts stars
  red := red_le
  blue := blue_le
  hall := hall1 facts (by decide) (by decide) blue_le hunts

end Copies.Ring150

#print axioms Copies.Ring150.conditions
