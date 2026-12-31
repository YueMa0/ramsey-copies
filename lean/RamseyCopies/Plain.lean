/- Restatements that use only Finset, Fin and SimpleGraph.Adj. -/
import RamseyCopies.Boost

namespace Copies

/-- The general lemma with nothing hidden: for every finite graph G on n points and all numbers c, F, e such that
 * every set of points on which adjacency is transitive has at most c points,
 * every set on which non-adjacency is transitive has at most F points,
 * every set H of the second kind inside the neighbourhood of a point contains a clique T with |H| ≤ |T| + e,
and for every m, there is a graph on m n points without c+1 pairwise adjacent points and without
max(F, m+e) + 1 pairwise non-adjacent points. -/
theorem plain_copies {n : ℕ} (G : SimpleGraph (Fin n)) (c F e m : ℕ)
    (hc : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) → S.card ≤ c)
    (hF : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) → S.card ≤ F)
    (he : ∀ (v : Fin n) (H : Finset (Fin n)), (∀ y ∈ H, G.Adj v y) →
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) →
      ∃ T ⊆ H, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) ∧ H.card ≤ T.card + e) :
    ∃ H : SimpleGraph (Fin (m*n)),
      (∀ s : Finset (Fin (m*n)), s.card = c+1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬H.Adj x y) ∧
      (∀ s : Finset (Fin (m*n)), s.card = max F (m+e) + 1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ H.Adj x y) := by
  have free := copies_free (G := G) (c := c) (F := F) (e := e) hc hF (fun v H nb mu => by
    obtain ⟨T,sub,cl,le⟩ := he v H nb mu
    have := clique_le_parts (G := G) sub cl
    omega) m
  have size : Fintype.card (Fin m × Fin n) = m*n := by simp
  obtain ⟨a,b⟩ := free.overFin size
  refine ⟨(copies G m).overFin size,fun s hs => ?_,fun s hs => ?_⟩
  · by_contra! w
    exact a s ⟨fun x hx y hy ne => w x hx y hy ne,hs⟩
  · by_contra! w
    exact b s ⟨fun x hx y hy ne => (SimpleGraph.compl_adj _ x y).mpr ⟨ne,w x hx y hy ne⟩,hs⟩

/-- A Ramsey lower bound in elementary terms. -/
theorem plain_of_lt {n k s : ℕ} (h : n < RamseyIncrement.ramseyNumber k s) :
    ∃ G : SimpleGraph (Fin n),
      (∀ t : Finset (Fin n), t.card = k → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
      (∀ t : Finset (Fin n), t.card = s → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := by
  obtain ⟨G,a,b⟩ := RamseyIncrement.hasRamseyColoring_of_lt_ramseyNumber h
  refine ⟨G,fun t ht => ?_,fun t ht => ?_⟩
  · by_contra! w
    exact a t ⟨fun x hx y hy ne => w x hx y hy ne,ht⟩
  · by_contra! w
    exact b t ⟨fun x hx y hy ne => (G.compl_adj x y).mpr ⟨ne,w x hx y hy ne⟩,ht⟩

/-! ## The two improvements for a graph with an antipodal map -/
open Finset

/-- Lemma A with nothing hidden.  G is a graph on n points with an antipodal map `bar`: x and bar x are joined, and every other point is
joined to exactly one of them.  Suppose that
 * w, c, F bound the sets of pairwise adjacent points, the sets on which adjacency is transitive, and those on which non-adjacency is;
 * every set T of the third kind in the neighbourhood of a point contains a clique C with |T| ≤ |C| + e;
 * H is a graph on k new points v, each with a set S v of at most two of the m labels;
 * a clique of H whose points have a common label has at most c - w points, and every clique of H has at most c points;
 * an independent set B of H has at most f points, and at most as many points as there are labels on its points.
Then there is a graph on m n + k points without c+1 pairwise adjacent and without max(F+f, m+e) + 1 pairwise non-adjacent points. -/
theorem plain_added {n m k : ℕ} (G : SimpleGraph (Fin n)) (bar : Fin n → Fin n) (H : SimpleGraph (Fin k))
    (S : Fin k → Finset (Fin m)) (w c F e f : ℕ)
    (b1 : ∀ x, bar x ≠ x) (b2 : ∀ x, bar (bar x) = x) (b3 : ∀ x, G.Adj x (bar x))
    (b4 : ∀ x y, y ≠ x → y ≠ bar x → (G.Adj y (bar x) ↔ ¬G.Adj y x))
    (hw : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) → T.card ≤ w)
    (hc : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) → T.card ≤ c)
    (hF : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) → T.card ≤ F)
    (he : ∀ (v : Fin n) (T : Finset (Fin n)), (∀ y ∈ T, G.Adj v y) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) →
      ∃ C ⊆ T, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧ T.card ≤ C.card + e)
    (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ (a : Fin m) (R : Finset (Fin k)), (∀ u ∈ R, ∀ v ∈ R, u ≠ v → H.Adj u v) → (∀ v ∈ R, a ∈ S v) → R.card + w ≤ c)
    (red : ∀ R : Finset (Fin k), (∀ u ∈ R, ∀ v ∈ R, u ≠ v → H.Adj u v) → R.card ≤ c)
    (blue : ∀ B : Finset (Fin k), (∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) → B.card ≤ f ∧ B.card ≤ (B.biUnion S).card) :
    ∃ K : SimpleGraph (Fin (m*n+k)),
      (∀ s : Finset (Fin (m*n+k)), s.card = c+1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬K.Adj x y) ∧
      (∀ s : Finset (Fin (m*n+k)), s.card = max (F+f) (m+e) + 1 → ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ K.Adj x y) := by
  have := ramsey_added (G := G) (bar := bar) (e := e) ⟨b1,b2,b3,b4⟩ hw hc hF (fun v T nb mu => by
    obtain ⟨C,sub,cl,le⟩ := he v T nb mu
    have := clique_le_parts (G := G) sub cl
    omega) S H two star red blue
  rw [Fintype.card_fin,Fintype.card_fin] at this
  exact plain_of_lt this

/-- Lemma B with nothing hidden.  G and `bar` as before;  w, c, F as before, and i bounds the independent sets.  Suppose that
 * every set T on which non-adjacency is transitive, in the neighbourhood of a point v and without bar v, contains a clique C with
   |T| ≤ |C| + e;
 * s is a map from the points to the residues modulo m with s(bar x) = - s(x), and for every j ≠ 0 a clique inside the class
   {x : s(x) = j} has at most δ points.
Let z be the number of points with s(x) = 0.  Then there is a graph on m n - z points without max(c, w+δ) + 1 pairwise adjacent and
without max(F, m + max(e, i-2)) + 1 pairwise non-adjacent points. -/
theorem plain_flipped {n m : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (bar : Fin n → Fin n) (s : Fin n → Fin m)
    (w c i F e δ : ℕ)
    (b1 : ∀ x, bar x ≠ x) (b2 : ∀ x, bar (bar x) = x) (b3 : ∀ x, G.Adj x (bar x))
    (b4 : ∀ x y, y ≠ x → y ≠ bar x → (G.Adj y (bar x) ↔ ¬G.Adj y x))
    (hw : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) → T.card ≤ w)
    (hc : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z) → T.card ≤ c)
    (hi : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) → T.card ≤ i)
    (hF : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) → T.card ≤ F)
    (he : ∀ (v : Fin n) (T : Finset (Fin n)), (∀ y ∈ T, G.Adj v y) → bar v ∉ T →
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z) →
      ∃ C ⊆ T, (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) ∧ T.card ≤ C.card + e)
    (odd : ∀ x, s (bar x) = -s x)
    (hs : ∀ j, j ≠ 0 → ∀ T : Finset (Fin n), (∀ x ∈ T, s x = j) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) → T.card ≤ δ)
    {N : ℕ} (size : N = m*n - (univ.filter fun x => s x = 0).card) :
    ∃ K : SimpleGraph (Fin N),
      (∀ t : Finset (Fin N), t.card = max c (w+δ) + 1 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬K.Adj x y) ∧
      (∀ t : Finset (Fin N), t.card = max F (m + max e (i-2)) + 1 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ K.Adj x y) := by
  have := ramsey_flipped (G := G) (bar := bar) (e := e) ⟨b1,b2,b3,b4⟩ hw hc hi hF (fun v T nb far mu => by
    obtain ⟨C,sub,cl,le⟩ := he v T nb far mu
    have := clique_le_parts (G := G) sub cl
    omega) s odd hs rfl
  rw [Fintype.card_fin,← size] at this
  exact plain_of_lt this

end Copies

#print axioms Copies.plain_copies
#print axioms Copies.plain_of_lt
#print axioms Copies.plain_added
#print axioms Copies.plain_flipped
