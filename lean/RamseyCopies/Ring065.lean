/- The graph on 65 new points for m ≥ 13 copies.  Every point has at most two of the labels 0, …, 12; at most 4 pairwise joined points have a
   common label, at most 14 points are pairwise joined, at most 2 are pairwise unjoined, and these never have fewer labels than points. -/
import RamseyCopies.Ring065.Red01
import RamseyCopies.Ring065.Blue01
import RamseyCopies.Fast

namespace Copies.Ring065
open Copies.Rings Copies.Colour Copies.Spaced

theorem red_top0 : redFree 14 (redTop 0) :=
  red_all (red_part red001 (red_part red002 (red_last red003)))
theorem red_top1 : redFree 14 (redTop 1) :=
  red_ok red004
theorem red_top2 : redFree 14 (redTop 2) :=
  red_ok red005
theorem red_top3 : redFree 14 (redTop 3) :=
  red_ok red006
theorem red_top4 : redFree 14 (redTop 4) :=
  red_ok red007
theorem red_tops : ∀ o < 5, o = o → redFree 14 (redTop o) := fun o h => match o, h with
  | 0, _ => fun _ => red_top0
  | 1, _ => fun _ => red_top1
  | 2, _ => fun _ => red_top2
  | 3, _ => fun _ => red_top3
  | 4, _ => fun _ => red_top4
  | n+5, h => absurd h (by omega)

theorem blue_top0 : blueFree 2 (blueTop 0) :=
  blue_ok blue001
theorem blue_top1 : blueFree 2 (blueTop 1) :=
  blue_ok blue002
theorem blue_top2 : blueFree 2 (blueTop 2) :=
  blue_ok blue003
theorem blue_top3 : blueFree 2 (blueTop 3) :=
  blue_ok blue004
theorem blue_top4 : blueFree 2 (blueTop 4) :=
  blue_ok blue005
theorem blue_tops : ∀ o < 5, o = o → blueFree 2 (blueTop o) := fun o h => match o, h with
  | 0, _ => fun _ => blue_top0
  | 1, _ => fun _ => blue_top1
  | 2, _ => fun _ => blue_top2
  | 3, _ => fun _ => blue_top3
  | 4, _ => fun _ => blue_top4
  | n+5, h => absurd h (by omega)

theorem red_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 5*13) (cq : Clique (fun t u => hit 7 5 13 B t u = true) K) : K.card ≤ 14 :=
  clique_card facts (Turn.id 7 5 13 B) red_tops sub cq
theorem blue_le (K : Finset ℕ) (sub : ∀ t ∈ K, t < 5*13) (cq : Clique (fun t u => hit 7 5 13 B t u = false) K) : K.card ≤ 2 :=
  clique_card facts (Turn.id 7 5 13 B) blue_tops sub cq

/-- No 5 pairwise joined points with a common label. -/
theorem stars : every 13 (fun a => col (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (2^7-1) (5*13) (row 7 5 (5*13) (2^7-1) B) (corow 7 5 (5*13) (2^7-1) B) 2 (4+1)
    (owners1 7 5 13 (5*13) P (a*31))) = true := by decide +kernel
/-- At most two labels. -/
theorem pairs : every (5*13) (fun t => Nat.ble (Nat.mod (names1 13 5 13 (2^7-1) P (t*(2^7-1))) 31) 2) = true := by decide +kernel
/-! Hall's condition: the search from the slot o. -/
theorem hunt0 : hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false 0) (names1 13 5 13 (2^7-1) P (0*(2^7-1))) (names1 13 5 13 (2^7-1) P (0*(2^7-1))) = true := by decide +kernel
theorem hunt1 : hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false 1) (names1 13 5 13 (2^7-1) P (1*(2^7-1))) (names1 13 5 13 (2^7-1) P (1*(2^7-1))) = true := by decide +kernel
theorem hunt2 : hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false 2) (names1 13 5 13 (2^7-1) P (2*(2^7-1))) (names1 13 5 13 (2^7-1) P (2*(2^7-1))) = true := by decide +kernel
theorem hunt3 : hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false 3) (names1 13 5 13 (2^7-1) P (3*(2^7-1))) (names1 13 5 13 (2^7-1) P (3*(2^7-1))) = true := by decide +kernel
theorem hunt4 : hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false 4) (names1 13 5 13 (2^7-1) P (4*(2^7-1))) (names1 13 5 13 (2^7-1) P (4*(2^7-1))) = true := by decide +kernel
theorem hunts : ∀ o < 5, hunt (2^(7*(5*13))) ((2^7-1)*(2^7-1)) (5*13) (1+1) (corow 7 5 (5*13) (2^7-1) B) (names1 13 5 13 (2^7-1) P) (pick1 7 13 5 13 (5*13) P) 1 1
    (next 7 5 13 B false o) (names1 13 5 13 (2^7-1) P (o*(2^7-1))) (names1 13 5 13 (2^7-1) P (o*(2^7-1))) = true := fun o h => match o, h with
  | 0, _ => hunt0
  | 1, _ => hunt1
  | 2, _ => hunt2
  | 3, _ => hunt3
  | 4, _ => hunt4
  | n+5, h => absurd h (by omega)

theorem conditions : New 7 5 13 13 4 14 2 B P where
  rows := facts
  two := two1 (by decide) (by decide) pairs
  star := star1 facts stars
  red := red_le
  blue := blue_le
  hall := hall1 facts (by decide) (by decide) blue_le hunts

end Copies.Ring065

#print axioms Copies.Ring065.conditions
