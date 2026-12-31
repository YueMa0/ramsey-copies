/- The graph on 112 new points for m ≥ 14 copies: data and symmetries.  The points are the slots t = o + 8*i with o < 8, i < 14; the shift
   i → i+1 is a symmetry.  The digit number u in base 2^7 of the row o is 1 if the slots o and u are joined. -/
import RamseyCopies.Checks

namespace Copies.Ring112
open Copies.Rings Copies.Colour Copies.Spaced

def rows : List ℕ := [
  0x81000408100040810204080020400100040810204081000408100040810000081020400000040810204080020408000040810004081020408102040010004080000408102000000004081020008102040800200080020408102040810204080,
  0x200001020008100000810000001020408100040010204081020408102040010204000020408000040810204081020408100000810204081000408102040010004000020408102040010204001020008102040010200080000408102040810204001,
  0x4081020408100000810204081000008102040810000001020408102040010204081000000102040810200081000008102000810004081020408102040800004081020408102040000204081000008102040010204001020400100040810200081,
  0x204001020400102040010204081000400102040800200000020408002040810204081000008002000800204081020008102040010204000000408102040800004001020408002040810204000020408102040010204080020408002040810004081,
  0x4001000400002040800204081020408102000800204081020400002040800204081020000002040810200081020408002000800004000020408002040810000081000408102000810204081000000002040810204081020408102040800204081,
  0x204001020008102040800204081020400102000000200001000400102040810204081020408100040810204081020408102040800200080020008102000010200001000008102040010004080020408100040810204000000400102040010204081,
  0x4081020400002040800200000020408002040800204000020408102040010204081020408002000010200080020008102040800000081020408102040810204001000008102040810200081000408102000010004081020400002000810204081,
  0x200081020408102000800200081020408102040810204080000000000040810004001020408102040000204081020408102040810000081000408102040800204081020008102040810000081020408102000000200080020008000040810200081]
/-- The row of the slot o < 8. -/
def B (o : ℕ) : ℕ := rows.getD o 0
def labels : List ℕ := [512, 256, 3, 4608, 5, 33, 1040, 34]
/-- The labels of the slot o < 8, as bits. -/
def P (o : ℕ) : ℕ := labels.getD o 0

theorem facts : Rows 7 8 14 B := rows_ok ⟨by decide,by decide⟩ (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The slots joined to a slot, and the slots not joined to it. -/
abbrev near : ℕ → ℕ := row 7 8 112 127 B
abbrev far : ℕ → ℕ := corow 7 8 112 127 B

/-- Cliques of joined points: the search, a part of it, a step down. -/
noncomputable abbrev red (k X : ℕ) : Bool := col (2^(7*112)) (127*127) 127 112 near far 3 k X
noncomputable abbrev redPart (k i n X : ℕ) : Bool := Colour.part (2^(7*112)) (127*127) 127 112 near far 3 k i n X
noncomputable abbrev redDown (k i X : ℕ) : ℕ := Colour.down (2^(7*112)) (127*127) near far 3 k i X
/-- The slots next to o in the orbits from o on. -/
abbrev redTop (o : ℕ) : ℕ := next 7 8 14 B true o
abbrev redFree (k X : ℕ) : Prop := Free 7 112 (fun t u => hit 7 8 14 B t u = true) X k
abbrev redRest (k i X : ℕ) : Prop := Rest 7 112 far (fun t u => hit 7 8 14 B t u = true) 3 k i X
theorem red_net : Net 7 112 near far (fun t u => hit 7 8 14 B t u = true) := Rings.red_net facts
theorem red_ok {k X : ℕ} (h : red k X = true) : redFree k X := col_ok red_net 3 k X h
theorem red_all {k X : ℕ} (h : redRest k 0 X) : redFree (k+1) X := Rest.all h
theorem red_part {k i n X : ℕ} (h : redPart k i n X = true) (g : redRest k (i+n) X) : redRest k i X := Rest.part red_net h g
theorem red_last {k i X : ℕ} (h : redPart k i 112 X = true) : redRest k i X := Rest.last red_net (Nat.le_refl 112) h
theorem red_down {k i X : ℕ} (h : redFree k (redDown k i X)) (g : redRest k (i+1) X) : redRest k i X := Rest.down red_net h g

/-- The same for unjoined points. -/
noncomputable abbrev blue (k X : ℕ) : Bool := col (2^(7*112)) (127*127) 127 112 far near 14 k X
noncomputable abbrev bluePart (k i n X : ℕ) : Bool := Colour.part (2^(7*112)) (127*127) 127 112 far near 14 k i n X
noncomputable abbrev blueDown (k i X : ℕ) : ℕ := Colour.down (2^(7*112)) (127*127) far near 14 k i X
/-- The slots next to o in the orbits from o on. -/
abbrev blueTop (o : ℕ) : ℕ := next 7 8 14 B false o
abbrev blueFree (k X : ℕ) : Prop := Free 7 112 (fun t u => hit 7 8 14 B t u = false) X k
abbrev blueRest (k i X : ℕ) : Prop := Rest 7 112 near (fun t u => hit 7 8 14 B t u = false) 14 k i X
theorem blue_net : Net 7 112 far near (fun t u => hit 7 8 14 B t u = false) := Rings.blue_net facts
theorem blue_ok {k X : ℕ} (h : blue k X = true) : blueFree k X := col_ok blue_net 14 k X h
theorem blue_all {k X : ℕ} (h : blueRest k 0 X) : blueFree (k+1) X := Rest.all h
theorem blue_part {k i n X : ℕ} (h : bluePart k i n X = true) (g : blueRest k (i+n) X) : blueRest k i X := Rest.part blue_net h g
theorem blue_last {k i X : ℕ} (h : bluePart k i 112 X = true) : blueRest k i X := Rest.last blue_net (Nat.le_refl 112) h
theorem blue_down {k i X : ℕ} (h : blueFree k (blueDown k i X)) (g : blueRest k (i+1) X) : blueRest k i X := Rest.down blue_net h g

end Copies.Ring112

#print axioms Copies.Ring112.facts
