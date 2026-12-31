/- Lemma B for the graph G(q), with a map s : W q → Z_m given by the digits of a number: the points of m copies are (a,u); two antipodal
   points u, bar u in the copies a, b are joined when b - a = s u, and the points u with s u = 0 are left out in the copy 0. -/
import RamseyCopies.Far
import RamseyCopies.Boost

namespace Copies.Double
open Finset SimpleGraph Search RamseyIncrement

variable {q sq p : ℕ} [NeZero q] {nu : Fin q}

/-- The map s: the digits of `T` in base 256. -/
def flipOf (m : ℕ) [NeZero m] (T : ℕ) (u : W q) : Fin m := Fin.ofNat m ((T >>> (8 * num u)) % 256)

/-- What is computed for a map s: it is odd, it vanishes at z points, the j-th mask of the list C contains the class s = j, and
no class contains δ+1 pairwise adjacent points. -/
structure FlipTable (q sq p m : ℕ) [NeZero q] [NeZero m] (T : ℕ) (C : List ℕ) (z δ : ℕ) : Prop where
  odd : ∀ u : W q, flipOf m T (bar u) = -flipOf m T u
  zero : (univ.filter fun u : W q => flipOf m T u = 0).card = z
  mem : ∀ u : W q, flipOf m T u ≠ 0 → (C.getD (flipOf m T u).val 0).testBit (num u) = true
  free : ∀ j < m, j ≠ 0 → run q sq p (δ+1) (C.getD j 0) = true

variable {m : ℕ} [NeZero m] {T z δ w c e : ℕ} {C : List ℕ}

/-- A clique in one class has at most δ points. -/
theorem FlipTable.class_le (t : FlipTable q sq p m T C z δ) (h : Facts q sq p nu) (j : Fin m) (hj : j ≠ 0) (S : Finset (W q))
    (hS : ∀ u ∈ S, flipOf m T u = j) (cl : Joined (base q sq) S) : S.card ≤ δ := by
  have ok := srch_ok (setup h) (δ+1) _ (t.free j.val j.isLt fun e => hj (Fin.ext e)) S ∅ ∅
    (fun u hu => by
      have := t.mem u (by rw [hS u hu]; exact hj)
      rwa [hS u hu] at this)
    (by simp) (by simp) ⟨cl,by simp,by simp,by simp,by simp,by simp⟩
  simp only [card_empty] at ok
  omega

/-- The explicit graph on m copies without the points s = 0 of the first copy. -/
theorem FlipTable.graph (t : FlipTable q sq p m T C z δ) (h : Facts q sq p nu) (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (ce : ∀ x (H : Finset (W q)), (∀ y ∈ H, (base q sq).Adj x y) → bar x ∉ H → Multi (base q sq) H → H.card ≤ parts (base q sq) H + e) :
    IsRamseyFree (shifted (antipodal h) (flipOf m T) t.odd) (max c (w+δ) + 1) (max (max (2*w) c) (m + max e (w-2)) + 1) :=
  flipped_free (antipodal h) cw cc (fun _ ind => indep_le h cw ind) (fun _ mu => multi_le h cw cc mu) ce (flipOf m T) t.odd (t.class_le h)

theorem FlipTable.points (t : FlipTable q sq p m T C z δ) :
    Fintype.card {p : Fin m × W q // p.1 ≠ 0 ∨ flipOf m T p.2 ≠ 0} + z = m*(2*(q+1)) := by
  have := card_left (flipOf (q := q) m T)
  rwa [t.zero,card_W] at this

theorem FlipTable.bound (t : FlipTable q sq p m T C z δ) (h : Facts q sq p nu) (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (ce : ∀ x (H : Finset (W q)), (∀ y ∈ H, (base q sq).Adj x y) → bar x ∉ H → Multi (base q sq) H → H.card ≤ parts (base q sq) H + e) :
    m*(2*(q+1)) - z + 1 ≤ ramseyNumber (max c (w+δ) + 1) (max (max (2*w) c) (m + max e (w-2)) + 1) := by
  have := ramsey_flipped (antipodal h) cw cc (fun _ ind => indep_le h cw ind) (fun _ mu => multi_le h cw cc mu) ce
    (flipOf m T) t.odd (t.class_le h) t.zero
  rwa [card_W] at this

end Copies.Double

#print axioms Copies.Double.FlipTable.graph
#print axioms Copies.Double.FlipTable.bound
