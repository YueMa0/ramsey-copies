/- q = 373: what the proof uses about the squares and the pattern, checked by the kernel. -/
import RamseyCopies.ExcessFast
import RamseyCopies.Primitive
import RamseyCopies.S373

namespace Copies.Q373
open Copies.Double Copies.Circle Copies.Spaced

instance : NeZero 373 := ⟨by decide⟩

set_option maxRecDepth 40000 in
theorem primitive : Primitive 373 sq 2267 2 2 where
  small := by decide +kernel
  even := by decide +kernel
  two := by decide +kernel
  zero := by decide +kernel
  per := by decide +kernel
  pow := by decide +kernel
  ord := by decide +kernel
  minus := by decide +kernel
  non := by decide +kernel
  turn1 := by decide +kernel
  turn3 := by decide +kernel
  odd := by decide +kernel
  dist := by decide +kernel
  large := by decide +kernel

theorem facts : Facts 373 sq 2267 2 := facts_of_small (small_of_primitive primitive)

set_option maxRecDepth 40000 in
theorem par : Par 10 186 b nb where
  room := ⟨by decide +kernel,by decide +kernel⟩
  pos := by decide +kernel
  b_lt := by decide +kernel
  nb_lt := by decide +kernel
  non := by decide +kernel
  symm := by decide +kernel

theorem powers : Powers 373 sq 4 10 186 b nb :=
  powers_of_primitive primitive (by decide +kernel) (by decide +kernel) par (by decide +kernel)

end Copies.Q373
