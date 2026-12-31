/- q = 821: the base graph has 1644 points, clique number at most 13, no induced disjoint union of cliques with more than 17 points, and
   e(P) ≤ 11.  Part of the antipodal pairs between two copies is red (lemma B): the points are divided into classes without 5 pairwise
   adjacent points.  15 copies without 778 points give R(18,27) ≥ 23883; 16 copies without 728 points give R(18,28) ≥ 25577; 17 copies without 672 points give R(18,29) ≥ 27277; 18 copies without 618 points give R(18,30) ≥ 28975.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Q821.Numbers
import RamseyCopies.Q821.Flips
import RamseyCopies.Flip
import RamseyCopies.Plain

namespace Copies.Q821
open Copies.Double RamseyIncrement

set_option maxRecDepth 20000

/-! 15 copies: no class contains 5 pairwise adjacent points. -/
theorem free27_1 : Search.run 821 sq 4957 5 (C27.getD 1 0) = true := by decide +kernel
theorem free27_2 : Search.run 821 sq 4957 5 (C27.getD 2 0) = true := by decide +kernel
theorem free27_3 : Search.run 821 sq 4957 5 (C27.getD 3 0) = true := by decide +kernel
theorem free27_4 : Search.run 821 sq 4957 5 (C27.getD 4 0) = true := by decide +kernel
theorem free27_5 : Search.run 821 sq 4957 5 (C27.getD 5 0) = true := by decide +kernel
theorem free27_6 : Search.run 821 sq 4957 5 (C27.getD 6 0) = true := by decide +kernel
theorem free27_7 : Search.run 821 sq 4957 5 (C27.getD 7 0) = true := by decide +kernel
theorem free27_8 : Search.run 821 sq 4957 5 (C27.getD 8 0) = true := by decide +kernel
theorem free27_9 : Search.run 821 sq 4957 5 (C27.getD 9 0) = true := by decide +kernel
theorem free27_10 : Search.run 821 sq 4957 5 (C27.getD 10 0) = true := by decide +kernel
theorem free27_11 : Search.run 821 sq 4957 5 (C27.getD 11 0) = true := by decide +kernel
theorem free27_12 : Search.run 821 sq 4957 5 (C27.getD 12 0) = true := by decide +kernel
theorem free27_13 : Search.run 821 sq 4957 5 (C27.getD 13 0) = true := by decide +kernel
theorem free27_14 : Search.run 821 sq 4957 5 (C27.getD 14 0) = true := by decide +kernel

theorem table27 : FlipTable 821 sq 4957 15 S27 C27 778 4 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := fun
    | 0, _, no => absurd rfl no
    | 1, _, _ => free27_1
    | 2, _, _ => free27_2
    | 3, _, _ => free27_3
    | 4, _, _ => free27_4
    | 5, _, _ => free27_5
    | 6, _, _ => free27_6
    | 7, _, _ => free27_7
    | 8, _, _ => free27_8
    | 9, _, _ => free27_9
    | 10, _, _ => free27_10
    | 11, _, _ => free27_11
    | 12, _, _ => free27_12
    | 13, _, _ => free27_13
    | 14, _, _ => free27_14
    | j+15, lt, _ => absurd lt (by omega)

/-- The explicit graph with 15 copies: no red K_18 and no blue K_27. -/
theorem graph27 : IsRamseyFree (shifted (antipodal facts) (flipOf 15 S27) table27.odd) 18 27 := table27.graph facts w13 c17 e11

/-- It has 23882 points. -/
theorem points27 : Fintype.card {p : Fin 15 × W 821 // p.1 ≠ 0 ∨ flipOf 15 S27 p.2 ≠ 0} = 23882 := Nat.add_right_cancel table27.points

/-- R(18,27) ≥ 23883. -/
theorem bound27 : 23883 ≤ ramseyNumber 18 27 := table27.bound facts w13 c17 e11


/-! 16 copies: no class contains 5 pairwise adjacent points. -/
theorem free28_1 : Search.run 821 sq 4957 5 (C28.getD 1 0) = true := by decide +kernel
theorem free28_2 : Search.run 821 sq 4957 5 (C28.getD 2 0) = true := by decide +kernel
theorem free28_3 : Search.run 821 sq 4957 5 (C28.getD 3 0) = true := by decide +kernel
theorem free28_4 : Search.run 821 sq 4957 5 (C28.getD 4 0) = true := by decide +kernel
theorem free28_5 : Search.run 821 sq 4957 5 (C28.getD 5 0) = true := by decide +kernel
theorem free28_6 : Search.run 821 sq 4957 5 (C28.getD 6 0) = true := by decide +kernel
theorem free28_7 : Search.run 821 sq 4957 5 (C28.getD 7 0) = true := by decide +kernel
theorem free28_8 : Search.run 821 sq 4957 5 (C28.getD 8 0) = true := by decide +kernel
theorem free28_9 : Search.run 821 sq 4957 5 (C28.getD 9 0) = true := by decide +kernel
theorem free28_10 : Search.run 821 sq 4957 5 (C28.getD 10 0) = true := by decide +kernel
theorem free28_11 : Search.run 821 sq 4957 5 (C28.getD 11 0) = true := by decide +kernel
theorem free28_12 : Search.run 821 sq 4957 5 (C28.getD 12 0) = true := by decide +kernel
theorem free28_13 : Search.run 821 sq 4957 5 (C28.getD 13 0) = true := by decide +kernel
theorem free28_14 : Search.run 821 sq 4957 5 (C28.getD 14 0) = true := by decide +kernel
theorem free28_15 : Search.run 821 sq 4957 5 (C28.getD 15 0) = true := by decide +kernel

theorem table28 : FlipTable 821 sq 4957 16 S28 C28 728 4 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := fun
    | 0, _, no => absurd rfl no
    | 1, _, _ => free28_1
    | 2, _, _ => free28_2
    | 3, _, _ => free28_3
    | 4, _, _ => free28_4
    | 5, _, _ => free28_5
    | 6, _, _ => free28_6
    | 7, _, _ => free28_7
    | 8, _, _ => free28_8
    | 9, _, _ => free28_9
    | 10, _, _ => free28_10
    | 11, _, _ => free28_11
    | 12, _, _ => free28_12
    | 13, _, _ => free28_13
    | 14, _, _ => free28_14
    | 15, _, _ => free28_15
    | j+16, lt, _ => absurd lt (by omega)

/-- The explicit graph with 16 copies: no red K_18 and no blue K_28. -/
theorem graph28 : IsRamseyFree (shifted (antipodal facts) (flipOf 16 S28) table28.odd) 18 28 := table28.graph facts w13 c17 e11

/-- It has 25576 points. -/
theorem points28 : Fintype.card {p : Fin 16 × W 821 // p.1 ≠ 0 ∨ flipOf 16 S28 p.2 ≠ 0} = 25576 := Nat.add_right_cancel table28.points

/-- R(18,28) ≥ 25577. -/
theorem bound28 : 25577 ≤ ramseyNumber 18 28 := table28.bound facts w13 c17 e11


/-! 17 copies: no class contains 5 pairwise adjacent points. -/
theorem free29_1 : Search.run 821 sq 4957 5 (C29.getD 1 0) = true := by decide +kernel
theorem free29_2 : Search.run 821 sq 4957 5 (C29.getD 2 0) = true := by decide +kernel
theorem free29_3 : Search.run 821 sq 4957 5 (C29.getD 3 0) = true := by decide +kernel
theorem free29_4 : Search.run 821 sq 4957 5 (C29.getD 4 0) = true := by decide +kernel
theorem free29_5 : Search.run 821 sq 4957 5 (C29.getD 5 0) = true := by decide +kernel
theorem free29_6 : Search.run 821 sq 4957 5 (C29.getD 6 0) = true := by decide +kernel
theorem free29_7 : Search.run 821 sq 4957 5 (C29.getD 7 0) = true := by decide +kernel
theorem free29_8 : Search.run 821 sq 4957 5 (C29.getD 8 0) = true := by decide +kernel
theorem free29_9 : Search.run 821 sq 4957 5 (C29.getD 9 0) = true := by decide +kernel
theorem free29_10 : Search.run 821 sq 4957 5 (C29.getD 10 0) = true := by decide +kernel
theorem free29_11 : Search.run 821 sq 4957 5 (C29.getD 11 0) = true := by decide +kernel
theorem free29_12 : Search.run 821 sq 4957 5 (C29.getD 12 0) = true := by decide +kernel
theorem free29_13 : Search.run 821 sq 4957 5 (C29.getD 13 0) = true := by decide +kernel
theorem free29_14 : Search.run 821 sq 4957 5 (C29.getD 14 0) = true := by decide +kernel
theorem free29_15 : Search.run 821 sq 4957 5 (C29.getD 15 0) = true := by decide +kernel
theorem free29_16 : Search.run 821 sq 4957 5 (C29.getD 16 0) = true := by decide +kernel

theorem table29 : FlipTable 821 sq 4957 17 S29 C29 672 4 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := fun
    | 0, _, no => absurd rfl no
    | 1, _, _ => free29_1
    | 2, _, _ => free29_2
    | 3, _, _ => free29_3
    | 4, _, _ => free29_4
    | 5, _, _ => free29_5
    | 6, _, _ => free29_6
    | 7, _, _ => free29_7
    | 8, _, _ => free29_8
    | 9, _, _ => free29_9
    | 10, _, _ => free29_10
    | 11, _, _ => free29_11
    | 12, _, _ => free29_12
    | 13, _, _ => free29_13
    | 14, _, _ => free29_14
    | 15, _, _ => free29_15
    | 16, _, _ => free29_16
    | j+17, lt, _ => absurd lt (by omega)

/-- The explicit graph with 17 copies: no red K_18 and no blue K_29. -/
theorem graph29 : IsRamseyFree (shifted (antipodal facts) (flipOf 17 S29) table29.odd) 18 29 := table29.graph facts w13 c17 e11

/-- It has 27276 points. -/
theorem points29 : Fintype.card {p : Fin 17 × W 821 // p.1 ≠ 0 ∨ flipOf 17 S29 p.2 ≠ 0} = 27276 := Nat.add_right_cancel table29.points

/-- R(18,29) ≥ 27277. -/
theorem bound29 : 27277 ≤ ramseyNumber 18 29 := table29.bound facts w13 c17 e11


/-! 18 copies: no class contains 5 pairwise adjacent points. -/
theorem free30_1 : Search.run 821 sq 4957 5 (C30.getD 1 0) = true := by decide +kernel
theorem free30_2 : Search.run 821 sq 4957 5 (C30.getD 2 0) = true := by decide +kernel
theorem free30_3 : Search.run 821 sq 4957 5 (C30.getD 3 0) = true := by decide +kernel
theorem free30_4 : Search.run 821 sq 4957 5 (C30.getD 4 0) = true := by decide +kernel
theorem free30_5 : Search.run 821 sq 4957 5 (C30.getD 5 0) = true := by decide +kernel
theorem free30_6 : Search.run 821 sq 4957 5 (C30.getD 6 0) = true := by decide +kernel
theorem free30_7 : Search.run 821 sq 4957 5 (C30.getD 7 0) = true := by decide +kernel
theorem free30_8 : Search.run 821 sq 4957 5 (C30.getD 8 0) = true := by decide +kernel
theorem free30_9 : Search.run 821 sq 4957 5 (C30.getD 9 0) = true := by decide +kernel
theorem free30_10 : Search.run 821 sq 4957 5 (C30.getD 10 0) = true := by decide +kernel
theorem free30_11 : Search.run 821 sq 4957 5 (C30.getD 11 0) = true := by decide +kernel
theorem free30_12 : Search.run 821 sq 4957 5 (C30.getD 12 0) = true := by decide +kernel
theorem free30_13 : Search.run 821 sq 4957 5 (C30.getD 13 0) = true := by decide +kernel
theorem free30_14 : Search.run 821 sq 4957 5 (C30.getD 14 0) = true := by decide +kernel
theorem free30_15 : Search.run 821 sq 4957 5 (C30.getD 15 0) = true := by decide +kernel
theorem free30_16 : Search.run 821 sq 4957 5 (C30.getD 16 0) = true := by decide +kernel
theorem free30_17 : Search.run 821 sq 4957 5 (C30.getD 17 0) = true := by decide +kernel

theorem table30 : FlipTable 821 sq 4957 18 S30 C30 618 4 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := fun
    | 0, _, no => absurd rfl no
    | 1, _, _ => free30_1
    | 2, _, _ => free30_2
    | 3, _, _ => free30_3
    | 4, _, _ => free30_4
    | 5, _, _ => free30_5
    | 6, _, _ => free30_6
    | 7, _, _ => free30_7
    | 8, _, _ => free30_8
    | 9, _, _ => free30_9
    | 10, _, _ => free30_10
    | 11, _, _ => free30_11
    | 12, _, _ => free30_12
    | 13, _, _ => free30_13
    | 14, _, _ => free30_14
    | 15, _, _ => free30_15
    | 16, _, _ => free30_16
    | 17, _, _ => free30_17
    | j+18, lt, _ => absurd lt (by omega)

/-- The explicit graph with 18 copies: no red K_18 and no blue K_30. -/
theorem graph30 : IsRamseyFree (shifted (antipodal facts) (flipOf 18 S30) table30.odd) 18 30 := table30.graph facts w13 c17 e11

/-- It has 28974 points. -/
theorem points30 : Fintype.card {p : Fin 18 × W 821 // p.1 ≠ 0 ∨ flipOf 18 S30 p.2 ≠ 0} = 28974 := Nat.add_right_cancel table30.points

/-- R(18,30) ≥ 28975. -/
theorem bound30 : 28975 ≤ ramseyNumber 18 30 := table30.bound facts w13 c17 e11


end Copies.Q821

#print axioms Copies.Q821.table27
#print axioms Copies.Q821.graph27
#print axioms Copies.Q821.points27
#print axioms Copies.Q821.bound27
#print axioms Copies.Q821.table28
#print axioms Copies.Q821.graph28
#print axioms Copies.Q821.points28
#print axioms Copies.Q821.bound28
#print axioms Copies.Q821.table29
#print axioms Copies.Q821.graph29
#print axioms Copies.Q821.points29
#print axioms Copies.Q821.bound29
#print axioms Copies.Q821.table30
#print axioms Copies.Q821.graph30
#print axioms Copies.Q821.points30
#print axioms Copies.Q821.bound30
