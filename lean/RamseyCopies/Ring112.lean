/- The graph on 112 new points for m ≥ 14 copies.  Every point has at most two of the labels 0, …, 13; at most 4 pairwise joined points have a
   common label, at most 14 points are pairwise joined, at most 3 are pairwise unjoined, and these never have fewer labels than points. -/
import RamseyCopies.Ring112.Red01
import RamseyCopies.Ring112.Blue01
import RamseyCopies.Fast

namespace Copies.Ring112
open Copies.Rings Copies.Colour Copies.Spaced

theorem red_top0 : redFree 14 (redTop 0) :=
  red_all (red_part red001 (red_part red002 (red_part red003 (red_part red004 (red_part red005 (red_part red006 (red_last red007)))))))
theorem red_top1 : redFree 14 (redTop 1) :=
  red_all (red_part red008 (red_last red009))
theorem red_top2 : redFree 14 (redTop 2) :=
  red_ok red010
theorem red_top3 : redFree 14 (redTop 3) :=
  red_ok red011
theorem red_top4 : redFree 14 (redTop 4) :=
  red_ok red012
theorem red_top5 : redFree 14 (redTop 5) :=
  red_ok red013
theorem red_top6 : redFree 14 (redTop 6) :=
  red_ok red014
theorem red_top7 : redFree 14 (redTop 7) :=
  red_ok red015
theorem red_tops : ∀ o < 8, o = o → redFree 14 (redTop o) := fun o h => match o, h with
  | 0, _ => fun _ => red_top0
  | 1, _ => fun _ => red_top1
  | 2, _ => fun _ => red_top2
  | 3, _ => fun _ => red_top3
  | 4, _ => fun _ => red_top4
  | 5, _ => fun _ => red_top5
  | 6, _ => fun _ => red_top6
  | 7, _ => fun _ => red_top7
  | n+8, h => absurd h (by omega)

theorem blue_top0 : blueFree 3 (blueTop 0) :=
  blue_ok blue001
theorem blue_top1 : blueFree 3 (blueTop 1) :=
  blue_ok blue002
theorem blue_top2 : blueFree 3 (blueTop 2) :=
  blue_ok blue003
theorem blue_top3 : blueFree 3 (blueTop 3) :=
  blue_ok blue004
theorem blue_top4 : blueFree 3 (blueTop 4) :=
  blue_ok blue005
theorem blue_top5 : blueFree 3 (blueTop 5) :=
  blue_ok blue006
theorem blue_top6 : blueFree 3 (blueTop 6) :=
  blue_ok blue007
theorem blue_top7 : blueFree 3 (blueTop 7) :=
  blue_ok blue008
theorem blue_tops : ∀ o < 8, o = o → blueFree 3 (blueTop o) := fun o h => match o, h with
  | 0, _ => fun _ => blue_top0
  | 1, _ => fun _ => blue_top1
  | 2, _ => fun _ => blue_top2
  | 3, _ => fun _ => blue_top3
  | 4, _ => fun _ => blue_top4
  | 5, _ => fun _ => blue_top5
  | 6, _ => fun _ => blue_top6
  | 7, _ => fun _ => blue_top7
  | n+8, h => absurd h (by omega)

theorem red_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 8*14) (cq : Clique (fun t u => hit 7 8 14 B t u = true) K) : K.card ≤ 14 :=
  clique_card facts (Turn.id 7 8 14 B) red_tops sub cq
theorem blue_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 8*14) (cq : Clique (fun t u => hit 7 8 14 B t u = false) K) : K.card ≤ 3 :=
  clique_card facts (Turn.id 7 8 14 B) blue_tops sub cq

/-- No 5 pairwise joined points with a common label. -/
theorem stars : every 14 (fun a => col (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (2^7-1) (8*14) (row 7 8 (8*14) (2^7-1) B) (corow 7 8 (8*14) (2^7-1) B) 3 (4+1)
    (owners1 7 8 14 (8*14) P (a*31))) = true := by decide +kernel
/-- At most two labels. -/
theorem pairs : every (8*14) (fun t => Nat.ble (Nat.mod (names1 14 8 14 (2^7-1) P (t*(2^7-1))) 31) 2) = true := by decide +kernel
/-! Hall's condition: the search from the slot o. -/
theorem hunt0 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 0) (names1 14 8 14 (2^7-1) P (0*(2^7-1))) (names1 14 8 14 (2^7-1) P (0*(2^7-1))) = true := by decide +kernel
theorem hunt1 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 1) (names1 14 8 14 (2^7-1) P (1*(2^7-1))) (names1 14 8 14 (2^7-1) P (1*(2^7-1))) = true := by decide +kernel
theorem hunt2 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 2) (names1 14 8 14 (2^7-1) P (2*(2^7-1))) (names1 14 8 14 (2^7-1) P (2*(2^7-1))) = true := by decide +kernel
theorem hunt3 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 3) (names1 14 8 14 (2^7-1) P (3*(2^7-1))) (names1 14 8 14 (2^7-1) P (3*(2^7-1))) = true := by decide +kernel
theorem hunt4 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 4) (names1 14 8 14 (2^7-1) P (4*(2^7-1))) (names1 14 8 14 (2^7-1) P (4*(2^7-1))) = true := by decide +kernel
theorem hunt5 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 5) (names1 14 8 14 (2^7-1) P (5*(2^7-1))) (names1 14 8 14 (2^7-1) P (5*(2^7-1))) = true := by decide +kernel
theorem hunt6 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 6) (names1 14 8 14 (2^7-1) P (6*(2^7-1))) (names1 14 8 14 (2^7-1) P (6*(2^7-1))) = true := by decide +kernel
theorem hunt7 : hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false 7) (names1 14 8 14 (2^7-1) P (7*(2^7-1))) (names1 14 8 14 (2^7-1) P (7*(2^7-1))) = true := by decide +kernel
theorem hunts : ∀ o < 8, hunt (2^(7*(8*14))) ((2^7-1)*(2^7-1)) (8*14) (2+1) (corow 7 8 (8*14) (2^7-1) B) (names1 14 8 14 (2^7-1) P) (pick1 7 14 8 14 (8*14) P) 2 1
    (next 7 8 14 B false o) (names1 14 8 14 (2^7-1) P (o*(2^7-1))) (names1 14 8 14 (2^7-1) P (o*(2^7-1))) = true := fun o h => match o, h with
  | 0, _ => hunt0
  | 1, _ => hunt1
  | 2, _ => hunt2
  | 3, _ => hunt3
  | 4, _ => hunt4
  | 5, _ => hunt5
  | 6, _ => hunt6
  | 7, _ => hunt7
  | n+8, h => absurd h (by omega)

theorem conditions : New 7 8 14 14 4 14 3 B P where
  rows := facts
  two := two1 (by decide) (by decide) pairs
  star := star1 facts stars
  red := red_le
  blue := blue_le
  hall := hall1 facts (by decide) (by decide) blue_le hunts

end Copies.Ring112

#print axioms Copies.Ring112.conditions
