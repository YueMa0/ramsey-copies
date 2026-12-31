/- q = 61 with part of the antipodal pairs between two copies in red (lemma B): the base graph has clique number 6, no induced
   disjoint union of cliques with 9 points, and e(P) ≤ 4; the points are divided into classes without triangles.
   8, 9 and 10 copies give R(9,13) ≥ 975, R(9,14) ≥ 1113 and R(9,15) ≥ 1241.
   All computations are done by the Lean kernel (`decide +kernel`), no native code. -/
import RamseyCopies.Far
import RamseyCopies.Q61
import RamseyCopies.Flip61Data

namespace Copies.Flip61
open Finset Copies.Double Copies.Search Copies.Q61 RamseyIncrement

set_option maxRecDepth 20000 in
/-- No 5 more points in two cliques, the first with ∞ and 0, joined neither to each other nor to (1,true). -/
theorem searchE : run 61 sq 373 5 (startE 61 sq) = true := by decide +kernel

/-- e(P) ≤ 4: the excess of a neighbourhood without the antipode. -/
theorem e4 (x : W 61) (H : Finset (W 61)) (nb : ∀ y ∈ H, (base 61 sq).Adj x y) (far : bar x ∉ H) (mu : Multi (base 61 sq) H) :
    H.card ≤ parts (base 61 sq) H + 4 :=
  excess_far facts (factsE_of_small small) w6 c8 (by decide) (by decide) searchE x H nb far mu

/-- The map s: the digits of `T` in base 16. -/
def sOf (m : ℕ) [NeZero m] (T : ℕ) (u : W 61) : Fin m := Fin.ofNat m ((T >>> (4 * num u)) % 16)

/-- What is computed for a map s: it is odd, it vanishes at z points, the j-th mask of the list C contains the class s = j, and
these classes contain no triangle. -/
structure Table (m : ℕ) [NeZero m] (T : ℕ) (C : List ℕ) (z : ℕ) : Prop where
  odd : ∀ u : W 61, sOf m T (bar u) = -sOf m T u
  zero : (univ.filter fun u : W 61 => sOf m T u = 0).card = z
  mem : ∀ u : W 61, sOf m T u ≠ 0 → (C.getD (sOf m T u).val 0).testBit (num u) = true
  free : ∀ j < m, j ≠ 0 → run 61 sq 373 3 (C.getD j 0) = true

variable {m : ℕ} [NeZero m] {T z : ℕ} {C : List ℕ}

/-- A clique in one class has at most two points. -/
theorem Table.class_le (t : Table m T C z) (j : Fin m) (hj : j ≠ 0) (S : Finset (W 61)) (hS : ∀ u ∈ S, sOf m T u = j)
    (cl : Joined (base 61 sq) S) : S.card ≤ 2 := by
  have ok := srch_ok (setup facts) 3 _ (t.free j.val j.isLt fun e => hj (Fin.ext e)) S ∅ ∅
    (fun u hu => by
      have := t.mem u (by rw [hS u hu]; exact hj)
      rwa [hS u hu] at this)
    (by simp) (by simp) ⟨cl,by simp,by simp,by simp,by simp,by simp⟩
  simp only [card_empty] at ok
  omega

/-- The explicit graph on m copies without the points s = 0 of the first copy: no red K_9, no blue K_(max(12,m+4)+1). -/
theorem Table.graph (t : Table m T C z) :
    IsRamseyFree (shifted (antipodal facts) (sOf m T) t.odd) 9 (max 12 (m+4) + 1) :=
  flipped_free (δ := 2) (antipodal facts) w6 c8 (fun _ ind => indep_le facts w6 ind) (fun _ mu => multi_le facts w6 c8 mu) e4
    (sOf m T) t.odd t.class_le

theorem Table.bound (t : Table m T C z) : m*124 - z + 1 ≤ ramseyNumber 9 (max 12 (m+4) + 1) := by
  have := ramsey_flipped (δ := 2) (antipodal facts) w6 c8 (fun _ ind => indep_le facts w6 ind) (fun _ mu => multi_le facts w6 c8 mu)
    e4 (sOf m T) t.odd t.class_le t.zero
  rwa [card_W] at this

set_option maxRecDepth 20000

theorem table8 : Table 8 T8 C8 18 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

theorem table9 : Table 9 T9 C9 4 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

theorem table10 : Table 10 T10 C10 0 where
  odd := by decide +kernel
  zero := by decide +kernel
  mem := by decide +kernel
  free := by decide +kernel

/-- The explicit graphs with 974, 1112 and 1240 points: no red K_9 and no blue K_13, K_14, K_15. -/
theorem graph13 : IsRamseyFree (shifted (antipodal facts) (sOf 8 T8) table8.odd) 9 13 := table8.graph
theorem graph14 : IsRamseyFree (shifted (antipodal facts) (sOf 9 T9) table9.odd) 9 14 := table9.graph
theorem graph15 : IsRamseyFree (shifted (antipodal facts) (sOf 10 T10) table10.odd) 9 15 := table10.graph

theorem Table.points (t : Table m T C z) : Fintype.card {p : Fin m × W 61 // p.1 ≠ 0 ∨ sOf m T p.2 ≠ 0} + z = m*124 := by
  have := card_left (sOf m T)
  rwa [t.zero,card_W] at this
theorem points13 : Fintype.card {p : Fin 8 × W 61 // p.1 ≠ 0 ∨ sOf 8 T8 p.2 ≠ 0} = 974 := Nat.add_right_cancel table8.points
theorem points14 : Fintype.card {p : Fin 9 × W 61 // p.1 ≠ 0 ∨ sOf 9 T9 p.2 ≠ 0} = 1112 := Nat.add_right_cancel table9.points
theorem points15 : Fintype.card {p : Fin 10 × W 61 // p.1 ≠ 0 ∨ sOf 10 T10 p.2 ≠ 0} = 1240 := Nat.add_right_cancel table10.points

/-- R(9,13) ≥ 975: 8 copies without 18 points. -/
theorem bound13 : 975 ≤ ramseyNumber 9 13 := table8.bound
/-- R(9,14) ≥ 1113: 9 copies without 4 points. -/
theorem bound14 : 1113 ≤ ramseyNumber 9 14 := table9.bound
/-- R(9,15) ≥ 1241: 10 copies. -/
theorem bound15 : 1241 ≤ ramseyNumber 9 15 := table10.bound

end Copies.Flip61

#print axioms Copies.Flip61.table8
#print axioms Copies.Flip61.table9
#print axioms Copies.Flip61.table10
#print axioms Copies.Flip61.graph13
#print axioms Copies.Flip61.graph14
#print axioms Copies.Flip61.graph15
#print axioms Copies.Flip61.points13
#print axioms Copies.Flip61.points14
#print axioms Copies.Flip61.points15
#print axioms Copies.Flip61.bound13
#print axioms Copies.Flip61.bound14
#print axioms Copies.Flip61.bound15
