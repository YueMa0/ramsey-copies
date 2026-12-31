/- q = 461: the squares, the key tables and the parameters of the searches.
   The nonzero squares are h^j with h = 4 and j < 230.  All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Jobs
import RamseyCopies.Setup

namespace Copies.Q461
open Copies.Double Copies.Search Copies.Wheel Finset

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
def sq : ℕ := 0x1390b7f8925511ada69b3377f2f5dc318a1de0d387d6030156cd4370752b83b0acdaa0301af872c1ee14630eebd3fbb336596d622a9247fb4272
/-- The key of x is the digit x of `T` in base 256.  The search for the pair (∞, 0, 1, x) only uses squares with a larger key. -/
def T : ℕ := 0x2050000000000000000000005600006f4445446d313f00000000000000000000000000000000000000000000000000000036000000006700000700000000000700000000001b00004f0000001a000000020000372c00004e204b62316d00000000004a6326000000002a370000491e00000000001a000000006900000000000000000000000d5a00000215560000000000006700000000005c0d00000000002661303e000000000900000000000000002400000000000000000000000000003d00005b0000002c0000000000000000000c00001457000000000000130000000000000000000000000314000000000000541300000f0000000000000000002b0000005c00003e000000000000000000000000000027000000000000000006000000003d33622500000000000e5b00000000006800000000000055120100005d0e00000000000000000000006600000000190000000000214a0000382d0000000025604900000000006e3261481f5100002b38000001000000190000005000001800000000000800000000000800006800000000390000000000000000000000000000000000000000000000000000003c326e4342436c000055000000000000000000004f1f0000000000
/-- The exponents of the representatives of the classes of x under x ↦ 1/x and x ↦ x/(x-1), for x and x-1 squares. -/
def reps : List ℕ := [17,13,7,62,8,23,21,47,9,6,18,45,87,32,51,31,19,11,25]
/-- The same for the searches with points and pairs only, where the classes are x, 1/x. -/
def T2 : ℕ := 0x4d2d00000000000000000000510000056f5859231f290000000000000000000000000000000000000000000000000000005a000000001300004a000000000043000000000056000015000000470000006800005b3f000014611c27210700000000002b266b00000000366700002a3a000000000057000000000b000000000000000000000039020000705231000000000000010000000000095e000000000033252028000000004800000000000000006c00000000000000000000000000000d0000080000003d0000000000000000003800005d300000000000005c6400000000000000000000006953000000000000344f000062000000000000000000370000001100001800000000000000000000000000003200000000000000004200000000192f176a00000000006303000000000012000000000000504e650000105f000000000000000000000000000000004600000000004c1d0000403e000000006d241b0000000000041e161a3b2c00003c66000071000000450000000f00004400000000004b00000000004900000a00000000410000000000000000000000000000000000000000000000000000000c2e066e545522000035000000000000000000000e600000000000
def reps2 : List ℕ := [11,31,33,57,41,43,18,56,105,61,32,106,30,87,92,58,9,25,19,28,67,110,91,48,53,40,51,47,7,23,93,69,63,13,8,89,78,50,114,62,113,98,45,34,70,6,79,84,24,38,17,46,71,96,21,90,27]

/-- The digit x of `L` in base 1024 is the exponent k with 2^k = x. -/
def L : ℕ := 0xe639d553a1165581d3a5c445d3f55d09079853a8807158a4608c5019a561464286707d51618493adae2044d718f562d78465a4234fe5042866d935652051cef42c0c1a16f0802d5493c61c64128fb3b1396bdb22083d138c371c443d9b5630765e499468d669485238b03fdc0509a00a440670b8651ba5692848451521113c038430bc034c61a45e5c164084dc0b9ca54c1b4f583621981944712d763f1913b56d4e8f96c0c16cc9720dbe0f9b813c3631162721811158f3dc956d9606355e1dc795e8a82687b46cd135d7c69812218aa23d2c2c49c400e37047d50dab6851d0a936104d3675252e4d96556a6ed7e56cce4a5a8488cb1481452455448883c4080e4ac434172f4910393231d2e1a94c17cb35c4a35949e08858375020bc6e72ce555115071c34f9086107f6248b6654519950121ad130f45dda33f4276491f3b80b5b82c4ec633e9386c43c308436d075260d5210af6fd9f0fcb76e527141100dcbb3145d58cdb7241a60997119756416c3e0c0259bd6dc35585806389457d5d1e0a71e8d05ec112a52b26ce21f1aa4713534924361695f4cd69cca04c5421c072ac16241314b54b2c8a2274574046d39114709071f88a5114f6b0f3688264780a0ac624dc3b10874350ae678b64990f2e85c36819659745acbf6f0345fc93570a633c104a8e16a53448d68330c914c0605530528a11586c44d062254e3c825024610e8732b4b54385b061732f833248a503ce04cd67320054bca01ad0553424180722d05a5c832290df5980427d0408c71164313780340c700c0021bc0100000

set_option maxRecDepth 20000 in
theorem logs : Logs 461 sq 2789 2 L 2 where
  small := by decide +kernel
  even := by decide +kernel
  two := by decide +kernel
  zero := by decide +kernel
  per := by decide +kernel
  pow := by decide +kernel
  log := by decide +kernel
  minus := by decide +kernel
  non := by decide +kernel
  inv := by decide +kernel
  turn1 := by decide +kernel
  turn3 := by decide +kernel
  odd := by decide +kernel
  dist := by decide +kernel
  large := by decide +kernel

theorem small : Small 461 sq 2789 2 2 := small_of_logs logs
/-- The bits of `sq` are the nonzero squares. -/
theorem sq_spec : ∀ i : Fin 461, qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 461, j*j = i := sq_bits small

theorem setting : Setting 461 sq 2789 4 230 9 2 where
  facts := facts_of_small small
  circle := circle_of_small small
  two := by decide
  room := by decide

theorem facts : Facts 461 sq 2789 2 := setting.facts

theorem reps_ok : Reps 461 sq 4 230 T reps := by decide +kernel
theorem reps2_ok : Reps2 461 sq 4 230 T2 reps2 := by decide +kernel

/-! The searches, in the notation of the module Jobs. -/

noncomputable abbrev triangle (r : ℕ) : Job := jobT 461 sq 4 230 9 T r
noncomputable abbrev second (r : ℕ) (path : List ℕ) : Job := jobG 461 sq 4 230 9 ((triangle r).state 9 230 path)
noncomputable abbrev two (r : ℕ) : Job := jobA 461 sq 4 230 9 T 0 6 r
noncomputable abbrev three (r : ℕ) : Job := jobA 461 sq 4 230 9 T 1 9 r
noncomputable abbrev clique : Job := jobK 461 sq 4 230 9
noncomputable abbrev pair (r lo m : ℕ) : Bool := pairs 461 sq 4 230 9 T2 11 r lo m

/-! What the pieces show together. -/

abbrev TriangleDead (r k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  (triangle r).Dead 9 230 (Js 461 sq 4 230) (Is 461 sq 4 230 T r) (fun B => 0 ∉ B ∧ Clu 230 (Js 461 sq 4 230) (insert 0 B)) k path lo
abbrev SecondDead (r : ℕ) (path : List ℕ) (k : ℕ) (path2 : List ℕ) (lo : ℕ) : Prop :=
  (second r path).Dead 9 230 (Js 461 sq 4 230) (range 230 \ Js 461 sq 4 230) (Clu 230 (Js 461 sq 4 230)) k path2 lo
abbrev RestDead (r : ℕ) (path : List ℕ) (k : ℕ) (path2 : List ℕ) (lo : ℕ) : Prop :=
  DeadR 9 230 (Js 461 sq 4 230) k ((second r path).state 9 230 path2).2 lo
abbrev TwoDead (r k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  (two r).Dead 9 230 (Js 461 sq 4 230) (Js 461 sq 4 230) (fun B => (Clu 230 (Js 461 sq 4 230) B ∧ Few 230 (Js 461 sq 4 230) (0+1) B) ∧ B.card ≤ 6) k path lo
abbrev ThreeDead (r k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  (three r).Dead 9 230 (Js 461 sq 4 230) (Js 461 sq 4 230) (fun B => (Clu 230 (Js 461 sq 4 230) B ∧ Few 230 (Js 461 sq 4 230) (1+1) B) ∧ B.card ≤ 9) k path lo
abbrev PairDead (r lo : ℕ) : Prop := DeadP 9 230 (Js 461 sq 4 230) (Is 461 sq 4 230 T2 r) 12 (wR 461 sq 4 230 9 r) lo
abbrev CliqueDead (k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  clique.Dead 9 230 (Js 461 sq 4 230) (Js 461 sq 4 230) (fun B => B = ∅) k path lo

end Copies.Q461

#print axioms Copies.Q461.sq_spec
#print axioms Copies.Q461.setting
#print axioms Copies.Q461.reps_ok
#print axioms Copies.Q461.reps2_ok
