/- The graph on 65 new points for m ≥ 13 copies: data and symmetries.  The points are the slots t = o + 5*i with o < 5, i < 13; the shift
   i → i+1 is a symmetry.  The digit number u in base 2^7 of the row o is 1 if the slots o and u are joined. -/
import RamseyCopies.Checks

namespace Copies.Ring065
open Copies.Rings Copies.Colour Copies.Spaced

def rows : List ℕ := [
  0x10204001020000102040010200081020400002040810204081020008102040810204081020408002000810004081020408102040810204080,
  0x10204081000408002040010204080020408002040810204081020400102040800004080020408102040810204081000400002040010004001,
  0x10200081000408102040010204081020408102040010000081020408102040810204080020408102040810200001020008100040800200081,
  0x10204001020000102040810200081020408102040010204080020408002040810204081020400102040000004001020008102040810004001,
  0x204001020400102040810204081000008102040810204081000408002040810200001020408102040810204080000400102040800200081]
/-- The row of the slot o < 5. -/
def B (o : ℕ) : ℕ := rows.getD o 0
def labels : List ℕ := [1, 3, 5, 9, 17]
/-- The labels of the slot o < 5, as bits. -/
def P (o : ℕ) : ℕ := labels.getD o 0

theorem facts : Rows 7 5 13 B := rows_ok ⟨by decide,by decide⟩ (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The slots joined to a slot, and the slots not joined to it. -/
abbrev near : ℕ → ℕ := row 7 5 65 127 B
abbrev far : ℕ → ℕ := corow 7 5 65 127 B

/-- Cliques of joined points: the search, a part of it, a step down. -/
noncomputable abbrev red (k X : ℕ) : Bool := col (2^(7*65)) (127*127) 127 65 near far 2 k X
noncomputable abbrev redPart (k i n X : ℕ) : Bool := Colour.part (2^(7*65)) (127*127) 127 65 near far 2 k i n X
noncomputable abbrev redDown (k i X : ℕ) : ℕ := Colour.down (2^(7*65)) (127*127) near far 2 k i X
/-- The slots next to o in the orbits from o on. -/
abbrev redTop (o : ℕ) : ℕ := next 7 5 13 B true o
abbrev redFree (k X : ℕ) : Prop := Free 7 65 (fun t u => hit 7 5 13 B t u = true) X k
abbrev redRest (k i X : ℕ) : Prop := Rest 7 65 far (fun t u => hit 7 5 13 B t u = true) 2 k i X
theorem red_net : Net 7 65 near far (fun t u => hit 7 5 13 B t u = true) := Rings.red_net facts
theorem red_ok {k X : ℕ} (h : red k X = true) : redFree k X := col_ok red_net 2 k X h
theorem red_all {k X : ℕ} (h : redRest k 0 X) : redFree (k+1) X := Rest.all h
theorem red_part {k i n X : ℕ} (h : redPart k i n X = true) (g : redRest k (i+n) X) : redRest k i X := Rest.part red_net h g
theorem red_last {k i X : ℕ} (h : redPart k i 65 X = true) : redRest k i X := Rest.last red_net (Nat.le_refl 65) h
theorem red_down {k i X : ℕ} (h : redFree k (redDown k i X)) (g : redRest k (i+1) X) : redRest k i X := Rest.down red_net h g

/-- The same for unjoined points. -/
noncomputable abbrev blue (k X : ℕ) : Bool := col (2^(7*65)) (127*127) 127 65 far near 14 k X
noncomputable abbrev bluePart (k i n X : ℕ) : Bool := Colour.part (2^(7*65)) (127*127) 127 65 far near 14 k i n X
noncomputable abbrev blueDown (k i X : ℕ) : ℕ := Colour.down (2^(7*65)) (127*127) far near 14 k i X
/-- The slots next to o in the orbits from o on. -/
abbrev blueTop (o : ℕ) : ℕ := next 7 5 13 B false o
abbrev blueFree (k X : ℕ) : Prop := Free 7 65 (fun t u => hit 7 5 13 B t u = false) X k
abbrev blueRest (k i X : ℕ) : Prop := Rest 7 65 near (fun t u => hit 7 5 13 B t u = false) 14 k i X
theorem blue_net : Net 7 65 far near (fun t u => hit 7 5 13 B t u = false) := Rings.blue_net facts
theorem blue_ok {k X : ℕ} (h : blue k X = true) : blueFree k X := col_ok blue_net 14 k X h
theorem blue_all {k X : ℕ} (h : blueRest k 0 X) : blueFree (k+1) X := Rest.all h
theorem blue_part {k i n X : ℕ} (h : bluePart k i n X = true) (g : blueRest k (i+n) X) : blueRest k i X := Rest.part blue_net h g
theorem blue_last {k i X : ℕ} (h : bluePart k i 65 X = true) : blueRest k i X := Rest.last blue_net (Nat.le_refl 65) h
theorem blue_down {k i X : ℕ} (h : blueFree k (blueDown k i X)) (g : blueRest k (i+1) X) : blueRest k i X := Rest.down blue_net h g

end Copies.Ring065

#print axioms Copies.Ring065.facts
