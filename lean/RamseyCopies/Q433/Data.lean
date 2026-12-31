/- q = 433: the squares, the key tables and the parameters of the searches.
   The nonzero squares are h^j with h = 25 and j < 216.  All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Jobs
import RamseyCopies.Setup

namespace Copies.Q433
open Copies.Double Copies.Search Copies.Wheel Finset

/-- Bit i of `sq` is 1 exactly when i is a nonzero square. -/
def sq : ℕ := 0x1eb738bc3f523f842aacd8206ebb459463367696da503404e3e62e79d19f1c80b0296da5b9b318a68b75d8106cd55087f12bf0f473b5e
/-- The key of x is the digit x of `T` in base 256.  The search for the pair (∞, 0, 1, x) only uses squares with a larger key. -/
def T : ℕ := 0x6e2603000000004200001f490000006313000000000000152c610000000000394f1a4b210000000000000000000000442d62142b4400000000000000000000000000000000000000006800000031000056000000000000000000000000003d00001b4a00000000385000000100000000000000001f0000000000000000006600000000540000005d0000550000000124000030000000000000005b00006700003200000000000000000000000000005c000000000000000000000000001a51000000003e090d0700000038000000000000073c000000266d250000003f0800000000000037000000080c063d000000004e19000000000000000000000000005b00000000000000000000000000003100006800005c0000000000000033000027020000005600005a0000005700000000690000000000000000002000000000000000000200004f3700000000491800003e0000000000000000000000000055000032000000670000000000000000000000000000000000000000432c13612a4300000000000000000000001e481950360000000000622b1200000000000014600000004a200000450000000000256c0000
/-- The exponents of the representatives of the classes of x under x ↦ 1/x and x ↦ x/(x-1), for x and x-1 squares. -/
def reps : List ℕ := [78,72,36,1,33,3,16,40,25,49,26,9,46,2,19,12,8,15,39]
/-- The same for the searches with points and pairs only, where the classes are x, 1/x. -/
def T2 : ℕ := 0x641440000000034000027430000004c5d000000000000654710000000000020154956390000000000000000000000606a115c46580000000000000000000000000000000000000000290000003c000002000000000000000000000000004a0000505700000000331400003b00000000000000002b0000000000000000001800000000080000000a0000030000002c6200005e000000000000000000002800003d000000000000000000000000000001000000000000000000000000005113000000004b5a1d31000000210000000000005236000000550d400000001e5b00000000000032000000531c3037000000000e48000000000000000000000000001700000000000000000000000000005f00001b00000b000000000000004e000054450000000400001600000005000000001a0000000000000000002600000000000000002d00000f2500000000223e00001f000000000000000000000000000900004f000000190000000000000000000000000000000000000000356b692f665900000000000000000000002a423f122400000000004d6768000000000000642e0000002338000061000000003a630c0000
def reps2 : List ℕ := [103,44,45,108,19,17,39,2,68,47,59,12,15,57,36,37,87,79,49,43,66,3,94,8,72,70,9,26,62,78,52,33,69,46,92,107,61,97,48,81,80,98,55,75,67,82,100,25,32,16,7,40,1,41]

/-- The digit x of `L` in base 1024 is the exponent k with 5^k = x. -/
def L : ℕ := 0xd8498b85d0d9418950489849d5a5503a38cb9180e8398c15d4756a18b688da220784c54541ccd2b93a4d8964d0de43c1a04c6430d41118990a48f100524a0c8358863195b5fca164ce05547146c553f03b621776116b3913f608ab4b0ba575171a036184582c80d444e963d252515339da71dcad374c2238d52811a5d981458b149076351154501c6a4be074253bd8c0c5aa4b8a568c2c2fc445a4db28c1e529212250b0987e05479088f0025584c86f634bc081463e4325e903421956aca8594ce2d92f210662bd482999f4013b16da457d4c4dc810b5af5cc97388c0685444d41911451314df3ed6a4ac35441523711948c1b3b8a45a1200515707d02590653fd4b5c943310344891f58d425888a1a88b11c4a4319c1ac9a1cc274f48c0a8f71fcec120905f0163cc4b104041e838434532482301d9d4a51d3c45d1b0c96600a5bc9b35d055645f1d0873313318c2831d7e1c1874f95c15d8e6988d600d32f4300aca2428211b8f8650b551c5a200e1060fa544ed558fe0cd61124723d97b00c9147197410cb5f456349092d0173f4f5658d13d03c0f5ac5384c6243e2a49e109786b566668056154f33c0f1ed6c134b7044393958a4c139439400fc856485460caa19c0c24cac27cb044c244b4435247d020bb5e4a720d9e579ae680504a91859d015c51e1a59b4f0eb3c8370185c5b85e189866942f1b45954160008ca2ccd05349d6640e041386440b4487c2084f5c0ea5b42e0049c6404e00000

set_option maxRecDepth 20000 in
theorem logs : Logs 433 sq 2621 5 L 5 where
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

theorem small : Small 433 sq 2621 5 5 := small_of_logs logs
/-- The bits of `sq` are the nonzero squares. -/
theorem sq_spec : ∀ i : Fin 433, qr sq i = true ↔ i ≠ 0 ∧ ∃ j : Fin 433, j*j = i := sq_bits small

theorem setting : Setting 433 sq 2621 25 216 9 5 where
  facts := facts_of_small small
  circle := circle_of_small small
  two := by decide
  room := by decide

theorem facts : Facts 433 sq 2621 5 := setting.facts

theorem reps_ok : Reps 433 sq 25 216 T reps := by decide +kernel
theorem reps2_ok : Reps2 433 sq 25 216 T2 reps2 := by decide +kernel

/-! The searches, in the notation of the module Jobs. -/

noncomputable abbrev triangle (r : ℕ) : Job := jobT 433 sq 25 216 9 T r
noncomputable abbrev second (r : ℕ) (path : List ℕ) : Job := jobG 433 sq 25 216 9 ((triangle r).state 9 216 path)
noncomputable abbrev two (r : ℕ) : Job := jobA 433 sq 25 216 9 T 0 6 r
noncomputable abbrev clique : Job := jobK 433 sq 25 216 9
noncomputable abbrev pair (r lo m : ℕ) : Bool := pairs 433 sq 25 216 9 T2 10 r lo m

/-! What the pieces show together. -/

abbrev TriangleDead (r k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  (triangle r).Dead 9 216 (Js 433 sq 25 216) (Is 433 sq 25 216 T r) (fun B => 0 ∉ B ∧ Clu 216 (Js 433 sq 25 216) (insert 0 B)) k path lo
abbrev SecondDead (r : ℕ) (path : List ℕ) (k : ℕ) (path2 : List ℕ) (lo : ℕ) : Prop :=
  (second r path).Dead 9 216 (Js 433 sq 25 216) (range 216 \ Js 433 sq 25 216) (Clu 216 (Js 433 sq 25 216)) k path2 lo
abbrev RestDead (r : ℕ) (path : List ℕ) (k : ℕ) (path2 : List ℕ) (lo : ℕ) : Prop :=
  DeadR 9 216 (Js 433 sq 25 216) k ((second r path).state 9 216 path2).2 lo
abbrev TwoDead (r k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  (two r).Dead 9 216 (Js 433 sq 25 216) (Js 433 sq 25 216) (fun B => (Clu 216 (Js 433 sq 25 216) B ∧ Few 216 (Js 433 sq 25 216) (0+1) B) ∧ B.card ≤ 6) k path lo
abbrev PairDead (r lo : ℕ) : Prop := DeadP 9 216 (Js 433 sq 25 216) (Is 433 sq 25 216 T2 r) 11 (wR 433 sq 25 216 9 r) lo
abbrev CliqueDead (k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  clique.Dead 9 216 (Js 433 sq 25 216) (Js 433 sq 25 216) (fun B => B = ∅) k path lo

end Copies.Q433

#print axioms Copies.Q433.sq_spec
#print axioms Copies.Q433.setting
#print axioms Copies.Q433.reps_ok
#print axioms Copies.Q433.reps2_ok
