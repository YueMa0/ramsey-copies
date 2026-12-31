/- m copies of a finite graph.

   Take m copies of the vertex set of G.  Inside a copy, edges of G are red and the other pairs are
   blue; between two copies the colours are exchanged, and two copies of one vertex are joined in blue.
   Red cliques have at most c(G) points and blue cliques at most max (F(G), m + e(G)) points, so
       R(c+1, max(F, m+e)+1) ≥ m |V| + 1.
   Here c(G) is the largest induced disjoint union of cliques, F(G) the largest induced complete
   multipartite graph, and e(G) the largest |H| - (number of parts of H) over the induced complete
   multipartite graphs H inside the neighbourhood of one vertex. -/
import RamseyIncrement.RamseyNumber
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset

namespace Copies
open Finset SimpleGraph RamseyIncrement

universe u
variable {V : Type u}

/-! ## The three base numbers -/

/-- `S` induces a disjoint union of cliques: adjacency is transitive on `S`. -/
def Cluster (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → G.Adj x y → G.Adj y z → G.Adj x z

/-- `S` induces a complete multipartite graph: non-adjacency is transitive on `S`. -/
def Multi (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬G.Adj x y → ¬G.Adj y z → ¬G.Adj x z

open scoped Classical in
/-- The part of `x` in `H`: the points of `H` not adjacent to `x`, with `x` itself. -/
noncomputable def part (G : SimpleGraph V) (H : Finset V) (x : V) : Finset V :=
  H.filter fun y => ¬G.Adj x y

open scoped Classical in
/-- The number of parts of a complete multipartite set. -/
noncomputable def parts (G : SimpleGraph V) (H : Finset V) : ℕ := (H.image (part G H)).card

open scoped Classical in
/-- c(G): the largest number of points of an induced disjoint union of cliques. -/
noncomputable def clusterNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => Cluster G S).sup card

open scoped Classical in
/-- F(G): the largest number of points of an induced complete multipartite graph. -/
noncomputable def multiNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => Multi G S).sup card

open scoped Classical in
/-- e(G): the largest |H| - (number of parts), H complete multipartite inside one neighbourhood. -/
noncomputable def excess [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.filter fun p : V × Finset V => (∀ y ∈ p.2, G.Adj p.1 y) ∧ Multi G p.2).sup
    fun p => p.2.card - parts G p.2

/-! ## The construction -/

/-- Red graph on `m` copies of `V`. -/
def copies (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) where
  Adj p q := (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨ (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ¬G.Adj p.2 q.2)
  symm := ⟨fun p q h => by
    rcases h with ⟨a,b⟩|⟨a,b,c⟩
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr ⟨a.symm,b.symm,fun h => c h.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_,b⟩|⟨a,_⟩
    · exact G.loopless.irrefl _ b
    · exact a rfl⟩

variable {G : SimpleGraph V} {m : ℕ} {K : Finset (Fin m × V)}

/-- A red clique projects injectively onto a disjoint union of cliques of `G`. -/
theorem red_image [DecidableEq V] (h : (copies G m).IsClique (K : Set (Fin m × V))) :
    Cluster G (K.image Prod.snd) ∧ (K.image Prod.snd).card = K.card := by
  have adj : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨
      (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ¬G.Adj p.2 q.2) := fun p hp q hq ne => h hp hq ne
  have inj : ∀ p ∈ K, ∀ q ∈ K, p.2 = q.2 → p = q := by
    intro p hp q hq e
    by_contra ne
    rcases adj p hp q hq ne with ⟨_,b⟩|⟨_,b,_⟩
    · exact G.loopless.irrefl _ (e ▸ b)
    · exact b e
  have copy : ∀ p ∈ K, ∀ q ∈ K, G.Adj p.2 q.2 → p.1 = q.1 := by
    intro p hp q hq b
    have ne : p ≠ q := fun e => G.loopless.irrefl _ (e ▸ b)
    rcases adj p hp q hq ne with ⟨a,_⟩|⟨_,_,c⟩
    · exact a
    · exact (c b).elim
  refine ⟨?_,card_image_of_injOn fun p hp q hq e => inj p hp q hq e⟩
  intro x hx y hy z hz ne a b
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  have e := (copy p hp q hq a).trans (copy q hq r hr b)
  rcases adj p hp r hr (fun e => ne (congrArg _ e)) with ⟨_,c⟩|⟨c,_⟩
  · exact c
  · exact (c e).elim

/-- A blue clique is a complete multipartite set of `G`, or it has at most `m + |H| - parts H` points
for a complete multipartite set `H` inside one neighbourhood. -/
theorem blue_image (h : (copies G m)ᶜ.IsClique (K : Set (Fin m × V))) :
    (∃ S : Finset V, Multi G S ∧ S.card = K.card) ∨
    ∃ (x : V) (H : Finset V), (∀ y ∈ H, G.Adj x y) ∧ Multi G H ∧ K.card + parts G H ≤ m + H.card := by
  classical
  have non : ∀ p ∈ K, ∀ q ∈ K, ¬(copies G m).Adj p q := by
    intro p hp q hq a
    have ne : p ≠ q := a.ne
    exact ((compl_adj _ _ _).mp (h hp hq ne)).2 a
  -- one copy: not adjacent;  two copies: equal or adjacent
  have same : ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → ¬G.Adj p.2 q.2 :=
    fun p hp q hq e a => non p hp q hq (Or.inl ⟨e,a⟩)
  have diff : ∀ p ∈ K, ∀ q ∈ K, p.1 ≠ q.1 → p.2 = q.2 ∨ G.Adj p.2 q.2 := by
    intro p hp q hq e
    by_contra! w
    exact non p hp q hq (Or.inr ⟨e,w.1,w.2⟩)
  -- a repeated point is alone in its copy
  have alone : ∀ p ∈ K, ∀ q ∈ K, p.1 ≠ q.1 → p.2 = q.2 → ∀ r ∈ K, r.1 = p.1 → r = p := by
    intro p hp q hq ne e r hr c
    rcases diff r hr q hq (by rwa [c]) with a|a
    · exact Prod.ext c (a.trans e.symm)
    · exact (same r hr p hp c (e ▸ a)).elim
  -- a set of points of K on which the projection is injective gives a complete multipartite set
  have multi : ∀ L ⊆ K, (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1) → Multi G (L.image Prod.snd) := by
    intro L sub inj x hx y hy z hz a b
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    have e1 : p.1 = q.1 := by
      by_contra ne
      rcases diff p (sub hp) q (sub hq) ne with c|c
      · exact ne (inj p hp q hq c)
      · exact a c
    have e2 : q.1 = r.1 := by
      by_contra ne
      rcases diff q (sub hq) r (sub hr) ne with c|c
      · exact ne (inj q hq r hr c)
      · exact b c
    exact same p (sub hp) r (sub hr) (e1.trans e2)
  by_cases inj : ∀ p ∈ K, ∀ q ∈ K, p.2 = q.2 → p.1 = q.1
  · exact Or.inl ⟨_,multi K (Subset.refl _) inj,
      card_image_of_injOn fun p hp q hq e => Prod.ext (inj p hp q hq e) e⟩
  · right
    push Not at inj
    obtain ⟨s,hs,t,ht,e,ne⟩ := inj
    -- the points whose copy holds at least two points of K
    let L := K.filter fun p => ∃ q ∈ K, q.1 = p.1 ∧ q ≠ p
    have sub : L ⊆ K := filter_subset _ _
    have two : ∀ p ∈ L, ∃ q ∈ K, q.1 = p.1 ∧ q ≠ p := fun p hp => (mem_filter.mp hp).2
    have linj : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1 := by
      intro p hp q hq e
      by_contra c
      obtain ⟨r,hr,a,b⟩ := two p hp
      exact b (alone p (sub hp) q (sub hq) c e r hr a)
    refine ⟨s.2,L.image Prod.snd,?_,multi L sub linj,?_⟩
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      obtain ⟨r,hr,a,b⟩ := two p hp
      have c : s.1 ≠ p.1 := by
        intro c
        have e1 := alone s hs t ht ne e p (sub hp) c.symm
        have e2 := alone s hs t ht ne e r hr (a.trans c.symm)
        exact b (e2.trans e1.symm)
      rcases diff s hs p (sub hp) c with d|d
      · exact (b (alone p (sub hp) s hs c.symm d.symm r hr a)).elim
      · exact d
    · -- counting
      have size : (L.image Prod.snd).card = L.card :=
        card_image_of_injOn fun p hp q hq e => Prod.ext (linj p hp q hq e) e
      -- the part of a point is determined by its copy
      have few : parts G (L.image Prod.snd) ≤ (L.image Prod.fst).card := by
        unfold parts
        have cover : (L.image Prod.snd).image (part G (L.image Prod.snd)) ⊆
            (L.image Prod.fst).image fun a => (L.filter fun p => p.1 = a).image Prod.snd := by
          intro P hP
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
          refine mem_image.mpr ⟨p.1,mem_image_of_mem _ hp,?_⟩
          ext y
          simp only [part,mem_image,mem_filter]
          constructor
          · rintro ⟨q,⟨hq,c⟩,rfl⟩
            exact ⟨⟨q,hq,rfl⟩,same p (sub hp) q (sub hq) c.symm⟩
          · rintro ⟨⟨q,hq,rfl⟩,c⟩
            refine ⟨q,⟨hq,?_⟩,rfl⟩
            by_contra d
            rcases diff p (sub hp) q (sub hq) (Ne.symm d) with g|g
            · exact d (linj p hp q hq g).symm
            · exact c g
        exact (card_le_card cover).trans card_image_le
      -- the other points are alone in their copies
      have rest : ((K \ L).image Prod.fst).card = (K \ L).card := by
        refine card_image_of_injOn fun p hp q hq e => ?_
        obtain ⟨hp,np⟩ := mem_sdiff.mp hp
        obtain ⟨hq,_⟩ := mem_sdiff.mp hq
        by_contra c
        exact np (mem_filter.mpr ⟨hp,q,hq,e.symm,Ne.symm c⟩)
      have disj : Disjoint ((K \ L).image Prod.fst) (L.image Prod.fst) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
        obtain ⟨q,hq,e⟩ := mem_image.mp hb
        obtain ⟨hp,np⟩ := mem_sdiff.mp hp
        exact np (mem_filter.mpr ⟨hp,q,sub hq,e,fun c => np (c ▸ hq)⟩)
      have all : ((K \ L).image Prod.fst).card + (L.image Prod.fst).card ≤ m := by
        rw [← card_union_of_disjoint disj]
        exact (card_le_univ _).trans_eq (Fintype.card_fin m)
      have split := card_sdiff_add_card_eq_card sub
      omega

/-! ## Ramsey numbers -/

/-- The copy graph has no red `K_{c+1}` and no blue `K_{max(F,m+e)+1}`. -/
theorem copies_free {c F e : ℕ} (hc : ∀ S, Cluster G S → S.card ≤ c)
    (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) (m : ℕ) :
    IsRamseyFree (copies G m) (c+1) (max F (m+e) + 1) := by
  classical
  constructor
  · intro K q
    obtain ⟨a,b⟩ := red_image q.isClique
    have := hc _ a
    have := q.card_eq
    omega
  · intro K q
    have size := q.card_eq
    rcases blue_image q.isClique with ⟨S,a,b⟩|⟨x,H,a,b,d⟩
    · have := hF _ a
      omega
    · have := he x H a b
      omega

/-- R(c+1, max(F,m+e)+1) ≥ m |V| + 1 for upper bounds c, F, e of the three base numbers. -/
theorem ramsey_of_bounds [Fintype V] {c F e : ℕ} (hc : ∀ S, Cluster G S → S.card ≤ c)
    (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) (m : ℕ) :
    m * Fintype.card V + 1 ≤ ramseyNumber (c+1) (max F (m+e) + 1) := by
  classical
  have size : Fintype.card (Fin m × V) = m * Fintype.card V := by simp
  exact ramseyNumber_lower_bound ⟨_,(copies_free hc hF he m).overFin size⟩

/-- The lemma with the three numbers themselves; every finite graph and every m. -/
theorem ramsey_copies [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    m * Fintype.card V + 1 ≤
      ramseyNumber (clusterNumber G + 1) (max (multiNumber G) (m + excess G) + 1) := by
  classical
  refine ramsey_of_bounds (G := G) (fun S h => ?_) (fun S h => ?_) (fun x H a h => ?_) m
  · exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ S,h⟩)
  · exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ S,h⟩)
  · have mem : (x,H) ∈ univ.filter fun p : V × Finset V =>
        (∀ y ∈ p.2, G.Adj p.1 y) ∧ Multi G p.2 := mem_filter.mpr ⟨mem_univ _,a,h⟩
    have top : H.card - parts G H ≤ excess G :=
      le_sup (f := fun p : V × Finset V => p.2.card - parts G p.2) mem
    omega

/-- A clique inside `H` has at most one point in every part. -/
theorem clique_le_parts {H T : Finset V} (sub : T ⊆ H)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) : T.card ≤ parts G H := by
  classical
  unfold parts
  refine card_le_card_of_injOn (part G H) (fun x hx => mem_image_of_mem _ (sub hx)) ?_
  intro x hx y hy e
  by_contra ne
  have m : x ∈ part G H x := mem_filter.mpr ⟨sub hx,G.loopless.irrefl x⟩
  rw [e] at m
  exact (mem_filter.mp m).2 (h y hy x hx (Ne.symm ne))

end Copies

#print axioms Copies.ramsey_copies
#print axioms Copies.ramsey_of_bounds
#print axioms Copies.copies_free
