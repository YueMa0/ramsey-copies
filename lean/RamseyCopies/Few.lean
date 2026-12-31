/- New points that are pairwise joined (f = 1).  Every new point has one or two labels, and no label is used too often. -/
import RamseyCopies.Boost

namespace Copies
open Finset SimpleGraph RamseyIncrement

variable {V : Type*} {G : SimpleGraph V} {bar : V → V}

/-- The explicit graph: m copies of G and n ≤ c new points, all pairs of new points red, at most c - w new points for each label. -/
theorem few_free (A : Antipodal G bar) {w c F e m n : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (S : Fin n → Finset (Fin m)) (one : ∀ v, 0 < (S v).card) (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ a, (univ.filter fun v => a ∈ S v).card + w ≤ c) (nc : n ≤ c) :
    IsRamseyFree (added G S (⊤ : SimpleGraph (Fin n))) (c+1) (max (F+1) (m+e) + 1) := by
  classical
  exact added_free (f := 1) A hw hc hF he S (⊤ : SimpleGraph (Fin n)) two
    (fun a R _ all => by
      have := card_le_card (show R ⊆ univ.filter fun v => a ∈ S v from fun v hv => mem_filter.mpr ⟨mem_univ v,all v hv⟩)
      have := star a
      omega)
    (fun R _ => (card_le_univ R).trans (by simpa using nc))
    (fun B ap => by
      have small : B.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        by_contra ne
        exact ap x hx y hy ((top_adj x y).mpr ne)
      refine ⟨small,?_⟩
      rcases B.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp
      · have := card_le_card (subset_biUnion_of_mem S hv)
        have := one v
        omega)

/-- The bound with n more points. -/
theorem ramsey_few [Fintype V] (A : Antipodal G bar) {w c F e m n : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (S : Fin n → Finset (Fin m)) (one : ∀ v, 0 < (S v).card) (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ a, (univ.filter fun v => a ∈ S v).card + w ≤ c) (nc : n ≤ c) :
    m * Fintype.card V + n + 1 ≤ ramseyNumber (c+1) (max (F+1) (m+e) + 1) := by
  classical
  have size : Fintype.card ((Fin m × V) ⊕ Fin n) = m * Fintype.card V + n := by simp
  exact ramseyNumber_lower_bound ⟨_,(few_free A hw hc hF he S one two star nc).overFin size⟩

end Copies

#print axioms Copies.few_free
#print axioms Copies.ramsey_few
