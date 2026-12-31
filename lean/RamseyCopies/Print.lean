/- Prints rows of the adjacency matrices of the graphs in the theorems; tools/compare.py uses it.  No theorem depends on this module.
   The order of the points: copy 0, 1, …, m-1; in a copy x = 0, …, q-1, ∞; for each x first the point (x,false), then (x,true).  New points
   (lemma A) come last, in their own order.  In a graph of lemma B the points of copy 0 with s = 0 do not exist. -/
import RamseyCopies.Flip61
import RamseyCopies.Flip
import RamseyCopies.Clique
import RamseyCopies.Added

namespace Copies.Print
open Copies.Double Copies.Bits Copies.Rings

/-! ### Adjacency can be decided in every graph that is printed -/

instance (q sq : ℕ) : DecidableRel (base q sq).Adj :=
  fun u v => inferInstanceAs (Decidable (mat sq u v = true ∧ mat sq v u = true))

instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : DecidableRel (copies G m).Adj :=
  fun p r => inferInstanceAs (Decidable ((p.1 = r.1 ∧ G.Adj p.2 r.2) ∨ (p.1 ≠ r.1 ∧ p.2 ≠ r.2 ∧ ¬G.Adj p.2 r.2)))

/-- The graphs of lemma B. -/
instance {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {bar : V → V} (A : Antipodal G bar) {m : ℕ} [NeZero m]
    (s : V → Fin m) (odd : ∀ x, s (bar x) = -s x) : DecidableRel (shifted A s odd).Adj :=
  fun p r => inferInstanceAs (Decidable ((copies G m).Adj p.1 r.1 ∨ (p.1.1 ≠ r.1.1 ∧ r.1.2 = bar p.1.2 ∧ s p.1.2 = r.1.1 - p.1.1)))

/-- New points whose rows are written as the bits of one number. -/
instance (n R : ℕ) : DecidableRel (graphOf n R).Adj :=
  fun u v => inferInstanceAs (Decidable ((u < v ∧ R.testBit (n*u.val+v.val) = true) ∨ (v < u ∧ R.testBit (n*v.val+u.val) = true)))

instance {m n : ℕ} (st : List ℕ) (a : Fin m) (v : Fin n) : Decidable (a ∈ labels m st v) :=
  decidable_of_iff ((st.getD a.val 0).testBit v.val = true) (by simp [labels])

/-- New points with a cyclic symmetry, given by one row for each orbit. -/
instance (s k r : ℕ) (B : ℕ → ℕ) : DecidableRel (ring s k r B).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ hit s k r B u v = true ∧ hit s k r B v u = true))

instance (M m k r : ℕ) (P : ℕ → ℕ) (a : Fin M) (v : Fin (k*r)) : Decidable (a ∈ tags M m k r P v) :=
  decidable_of_iff (a.val < m ∧ has k r P a.val v.val = true) (by simp [tags,labs])

/-- The graphs of lemma A. -/
instance {V N : Type} (G : SimpleGraph V) {m : ℕ} [DecidableRel (copies G m).Adj] (S : N → Finset (Fin m)) [∀ a v, Decidable (a ∈ S v)]
    (H : SimpleGraph N) [DecidableRel H.Adj] : DecidableRel (added G S H).Adj := fun p r => match p, r with
  | .inl p, .inl r => inferInstanceAs (Decidable ((copies G m).Adj p r))
  | .inl p, .inr v => inferInstanceAs (Decidable (p.1 ∈ S v))
  | .inr v, .inl p => inferInstanceAs (Decidable (p.1 ∈ S v))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))

/-! ### The points in their order, and the printing -/

/-- The points of m copies. -/
def points (q m : ℕ) : List (Fin m × W q) :=
  (List.finRange m).flatMap fun a => ((List.finRange q).map some ++ [none]).flatMap fun x => [(a,(x,false)),(a,(x,true))]

/-- The points of m copies and N new points. -/
def withNew (q m N : ℕ) : List ((Fin m × W q) ⊕ Fin N) := (points q m).map .inl ++ (List.finRange N).map .inr

/-- The points of a graph of lemma B with the map s. -/
def kept {q m : ℕ} [NeZero m] (s : W q → Fin m) : List {p : Fin m × W q // p.1 ≠ 0 ∨ s p.2 ≠ 0} :=
  (points q m).filterMap fun p => if h : p.1 ≠ 0 ∨ s p.2 ≠ 0 then some ⟨p,h⟩ else none

/-- Prints the rows with the chosen numbers, 1 = joined (red); the columns are all points of L. -/
def printRows {P : Type} (G : SimpleGraph P) [DecidableRel G.Adj] (L : List P) (chosen : ℕ → Bool) : IO Unit := do
  for (p,i) in L.zipIdx do
    if chosen i then IO.println (String.ofList (L.map fun r => if G.Adj p r then '1' else '0'))

end Copies.Print
