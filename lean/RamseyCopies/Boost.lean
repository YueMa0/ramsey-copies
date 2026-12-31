/- Two improvements of the m-copy lemma for a graph with an antipodal map.
   Lemma A (`added_free`, `ramsey_added`): new points, each red to all points of at most two copies and blue to the others.
   Lemma B (`flipped_free`, `ramsey_flipped`): part of the antipodal pairs between two copies is recoloured red. -/
import RamseyCopies.Copies
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.Fin.Basic

namespace Copies
open Finset SimpleGraph RamseyIncrement

universe u v
variable {V : Type u}

/-- The points of `S` are pairwise joined. -/
def Joined (G : SimpleGraph V) (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

/-- No two points of `S` are joined. -/
def Apart (G : SimpleGraph V) (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

/-- An antipodal map: the points fall into pairs `x`, `bar x`; the two points of a pair are joined, and every other
point is joined to exactly one of them. -/
structure Antipodal (G : SimpleGraph V) (bar : V → V) : Prop where
  ne : ∀ x, bar x ≠ x
  inv : ∀ x, bar (bar x) = x
  adj : ∀ x, G.Adj x (bar x)
  other : ∀ x y, y ≠ x → y ≠ bar x → (G.Adj y (bar x) ↔ ¬G.Adj y x)

variable {G : SimpleGraph V} {bar : V → V} {m : ℕ}

theorem Antipodal.inj (A : Antipodal G bar) : Function.Injective bar := Function.LeftInverse.injective A.inv

/-- The antipodal map keeps adjacency. -/
theorem Antipodal.auto (A : Antipodal G bar) {x y : V} (h : G.Adj x y) : G.Adj (bar x) (bar y) := by
  by_cases e : y = bar x
  · rw [e,A.inv]
    exact (A.adj x).symm
  · have a := (A.other x y h.ne' e).not.mpr (not_not.mpr h.symm)
    have b : bar x ≠ bar y := fun f => h.ne (A.inj f)
    exact (A.other y (bar x) (Ne.symm e) b).mpr fun c => a c.symm

/-! ## Two copies -/

/-- Two cliques K and L such that every pair between them is not joined, or antipodal and of the kind C. -/
theorem two_cliques (A : Antipodal G bar) {w δ : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w) {K L : Finset V}
    (hK : Joined G K) (hL : Joined G L) (C : V → Prop) (hC : ∀ S, (∀ x ∈ S, C x) → Joined G S → S.card ≤ δ)
    (cross : ∀ y ∈ K, ∀ z ∈ L, (y ≠ z ∧ ¬G.Adj y z) ∨ (z = bar y ∧ C y)) : K.card + L.card ≤ w + δ := by
  classical
  have size : (L.image bar).card = L.card := card_image_of_injective _ A.inj
  have mixed : ∀ y ∈ K, ∀ z ∈ L, y ≠ bar z → G.Adj y (bar z) := by
    intro y hy z hz ne
    rcases cross y hy z hz with ⟨a,b⟩|⟨a,_⟩
    · exact (A.other z y a ne).mpr b
    · exact (ne (by rw [a,A.inv])).elim
  have all : Joined G (K ∪ L.image bar) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hK x hx y hy ne
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mixed x hx z hz ne
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (mixed y hy z hz (Ne.symm ne)).symm
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      exact A.auto (hL z hz t ht fun e => ne (by rw [e]))
  have both : ∀ y ∈ K ∩ L.image bar, C y := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_inter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rcases cross _ hy z hz with ⟨_,b⟩|⟨_,b⟩
    · exact (b (A.adj z).symm).elim
    · exact b
  have a := hw _ all
  have b := hC _ both fun x hx y hy => hK x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have := card_union_add_card_inter K (L.image bar)
  omega

/-- The points of `K` in the copy `a`. -/
def layer [DecidableEq V] (K : Finset (Fin m × V)) (a : Fin m) : Finset V := (K.filter fun p => p.1 = a).image Prod.snd

theorem mem_layer [DecidableEq V] {K : Finset (Fin m × V)} {a : Fin m} {x : V} : x ∈ layer K a ↔ (a,x) ∈ K := by
  constructor
  · intro h
    obtain ⟨⟨b,y⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hq,rfl⟩ := mem_filter.mp hp
    exact hq
  · exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem card_layer [DecidableEq V] {K : Finset (Fin m × V)} {a : Fin m} :
    (layer K a).card = (K.filter fun p => p.1 = a).card := by
  refine card_image_of_injOn fun p hp q hq e => ?_
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e

theorem card_two [DecidableEq V] {K : Finset (Fin m × V)} {a b : Fin m} (two : ∀ p ∈ K, p.1 = a ∨ p.1 = b) :
    K.card ≤ (layer K a).card + (layer K b).card := by
  rw [card_layer,card_layer]
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  rcases two p hp with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hp,e⟩)

/-- A red clique in at most two copies has at most w points (c_2 = w). -/
theorem red_two (A : Antipodal G bar) {w : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w) {K : Finset (Fin m × V)}
    (h : (copies G m).IsClique (K : Set (Fin m × V))) {T : Finset (Fin m)} (small : T.card ≤ 2)
    (sub : ∀ p ∈ K, p.1 ∈ T) : K.card ≤ w := by
  classical
  have clique : ∀ a, Joined G (layer K a) := by
    intro a x hx y hy ne
    rcases h (mem_layer.mp hx) (mem_layer.mp hy) fun e => ne (congrArg Prod.snd e) with ⟨_,b⟩|⟨b,_⟩
    · exact b
    · exact (b rfl).elim
  rcases K.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simp
  by_cases one : ∀ q ∈ K, q.1 = p.1
  · have : K.card = (layer K p.1).card := by rw [card_layer,filter_true_of_mem one]
    exact this.trans_le (hw _ (clique _))
  · push Not at one
    obtain ⟨q,hq,ne⟩ := one
    have two : ∀ r ∈ K, r.1 = p.1 ∨ r.1 = q.1 := by
      intro r hr
      by_contra! no
      have : ({r.1,p.1,q.1} : Finset (Fin m)) ⊆ T := by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl
        · exact sub r hr
        · exact sub p hp
        · exact sub q hq
      have := card_le_card this
      rw [card_eq_three.mpr ⟨r.1,p.1,q.1,no.1,no.2,Ne.symm ne,rfl⟩] at this
      omega
    have := two_cliques (δ := 0) A hw (clique p.1) (clique q.1) (fun _ => False)
      (fun S no _ => by rw [eq_empty_of_forall_notMem fun x hx => no x hx,card_empty]) fun y hy z hz => by
        rcases h (mem_layer.mp hy) (mem_layer.mp hz) fun e => ne (congrArg Prod.fst e).symm with ⟨c,_⟩|⟨_,c⟩
        · exact (ne c.symm).elim
        · exact Or.inl c
    have := card_two two
    omega

/-! ## Blue cliques, with more detail than in `blue_image` -/

/-- As `blue_image`; m is replaced by the number of copies that are used, the point `x` lies in two copies, and `H` consists of
points that occur in `K`. -/
theorem blue_image' {K : Finset (Fin m × V)} (h : (copies G m)ᶜ.IsClique (K : Set (Fin m × V))) :
    (∃ S : Finset V, Multi G S ∧ S.card = K.card) ∨
    ∃ (x : V) (H : Finset V), (∃ a b : Fin m, a ≠ b ∧ (a,x) ∈ K ∧ (b,x) ∈ K) ∧ (∀ y ∈ H, ∃ a, (a,y) ∈ K) ∧
      (∀ y ∈ H, G.Adj x y) ∧ Multi G H ∧ K.card + parts G H ≤ (K.image Prod.fst).card + H.card := by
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
    refine ⟨s.2,L.image Prod.snd,⟨s.1,t.1,ne,hs,by rw [e]; exact ht⟩,?_,?_,multi L sub linj,?_⟩
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact ⟨p.1,sub hp⟩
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
      have all : ((K \ L).image Prod.fst).card + (L.image Prod.fst).card ≤ (K.image Prod.fst).card := by
        rw [← card_union_of_disjoint disj]
        exact card_le_card (union_subset (image_subset_image sdiff_subset) (image_subset_image sub))
      have split := card_sdiff_add_card_eq_card sub
      omega

/-! ## Lemma A: new points -/

section added
variable {N : Type v}

/-- The red graph of lemma A.  A new point `v` is red to all points of the copies in `S v` and blue to all other copies;
`H` is the red graph on the new points. -/
def added (G : SimpleGraph V) (S : N → Finset (Fin m)) (H : SimpleGraph N) : SimpleGraph ((Fin m × V) ⊕ N) where
  Adj p q := match p, q with
    | .inl p, .inl q => (copies G m).Adj p q
    | .inl p, .inr v => p.1 ∈ S v
    | .inr v, .inl p => p.1 ∈ S v
    | .inr u, .inr v => H.Adj u v
  symm := ⟨fun p q h => by
    rcases p with p|u <;> rcases q with q|v
    · exact (copies G m).symm.symm _ _ h
    · exact h
    · exact h
    · exact H.symm.symm _ _ h⟩
  loopless := ⟨fun p h => by
    rcases p with p|u
    · exact (copies G m).loopless.irrefl _ h
    · exact H.loopless.irrefl _ h⟩

/-- Lemma A.  w, c, F, e are bounds for the base graph as in `copies_free` (w for cliques).  Every new point has at most two
labels;  (a) red cliques of new points with a common label have at most c - w points;  (b) red cliques of new points have at most
c points;  (c) a blue clique B of new points has at most f points, and at most as many points as there are labels on it. -/
theorem added_free (A : Antipodal G bar) {w c F e f : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (S : N → Finset (Fin m)) (H : SimpleGraph N) (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ (a : Fin m) (R : Finset N), Joined H R → (∀ v ∈ R, a ∈ S v) → R.card + w ≤ c)
    (red : ∀ R : Finset N, Joined H R → R.card ≤ c)
    (blue : ∀ B : Finset N, Apart H B → B.card ≤ f ∧ B.card ≤ (B.biUnion S).card) :
    IsRamseyFree (added G S H) (c+1) (max (F+f) (m+e) + 1) := by
  classical
  constructor
  · intro Q q
    have size := q.card_eq
    have split := card_toLeft_add_card_toRight (u := Q)
    have join : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (added G S H).Adj p q := fun p hp r hr ne => q.isClique hp hr ne
    have k : (copies G m).IsClique (Q.toLeft : Set (Fin m × V)) := fun p hp r hr ne =>
      join (.inl p) (mem_toLeft.mp hp) (.inl r) (mem_toLeft.mp hr) fun e => ne (Sum.inl.inj e)
    have r : Joined H Q.toRight := fun u hu v hv ne =>
      join (.inr u) (mem_toRight.mp hu) (.inr v) (mem_toRight.mp hv) fun e => ne (Sum.inr.inj e)
    have mixed : ∀ p ∈ Q.toLeft, ∀ v ∈ Q.toRight, p.1 ∈ S v := fun p hp v hv =>
      join (.inl p) (mem_toLeft.mp hp) (.inr v) (mem_toRight.mp hv) Sum.inl_ne_inr
    rcases Q.toRight.eq_empty_or_nonempty with z|⟨v,hv⟩
    · obtain ⟨a,b⟩ := red_image k
      have := hc _ a
      rw [z,card_empty] at split
      omega
    · rcases Q.toLeft.eq_empty_or_nonempty with z|⟨p,hp⟩
      · have := red _ r
        rw [z,card_empty] at split
        omega
      · have := red_two A hw k (two v) fun p hp => mixed p hp v hv
        have := star p.1 _ r fun v hv => mixed p hp v hv
        omega
  · intro Q q
    have size := q.card_eq
    have split := card_toLeft_add_card_toRight (u := Q)
    have join : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬(added G S H).Adj p q := fun p hp r hr ne =>
      ((compl_adj _ _ _).mp (q.isClique hp hr ne)).2
    have k : (copies G m)ᶜ.IsClique (Q.toLeft : Set (Fin m × V)) := fun p hp r hr ne =>
      (compl_adj _ _ _).mpr ⟨ne,join (.inl p) (mem_toLeft.mp hp) (.inl r) (mem_toLeft.mp hr) fun e => ne (Sum.inl.inj e)⟩
    have b : Apart H Q.toRight := by
      intro u hu v hv a
      exact join (.inr u) (mem_toRight.mp hu) (.inr v) (mem_toRight.mp hv) (fun e => a.ne (Sum.inr.inj e)) a
    obtain ⟨b1,b2⟩ := blue _ b
    have free : (Q.toLeft.image Prod.fst).card + (Q.toRight.biUnion S).card ≤ m := by
      have disj : Disjoint (Q.toLeft.image Prod.fst) (Q.toRight.biUnion S) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
        obtain ⟨v,hv,h⟩ := mem_biUnion.mp hb
        exact join (.inl p) (mem_toLeft.mp hp) (.inr v) (mem_toRight.mp hv) Sum.inl_ne_inr h
      rw [← card_union_of_disjoint disj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin m)
    rcases blue_image' k with ⟨T,x,y⟩|⟨x,T,_,_,nb,mu,d⟩
    · have := hF _ x
      omega
    · have := he x T nb mu
      omega

/-- Lemma A as a Ramsey bound. -/
theorem ramsey_added [Fintype V] [Fintype N] (A : Antipodal G bar) {w c F e f : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (S : N → Finset (Fin m)) (H : SimpleGraph N) (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ (a : Fin m) (R : Finset N), Joined H R → (∀ v ∈ R, a ∈ S v) → R.card + w ≤ c)
    (red : ∀ R : Finset N, Joined H R → R.card ≤ c)
    (blue : ∀ B : Finset N, Apart H B → B.card ≤ f ∧ B.card ≤ (B.biUnion S).card) :
    m * Fintype.card V + Fintype.card N + 1 ≤ ramseyNumber (c+1) (max (F+f) (m+e) + 1) := by
  classical
  have size : Fintype.card ((Fin m × V) ⊕ N) = m * Fintype.card V + Fintype.card N := by simp
  exact ramseyNumber_lower_bound ⟨_,(added_free A hw hc hF he S H two star red blue).overFin size⟩

end added

/-! ## Lemma B: red antipodal pairs between the copies -/

section flipped

/-- The red graph of lemma B: `copies G m`, and besides (a,x) and (b, bar x) are red for a ≠ b when `flip a b x` holds. -/
def flipped (A : Antipodal G bar) (flip : Fin m → Fin m → V → Prop) (sym : ∀ a b x, flip a b x → flip b a (bar x)) :
    SimpleGraph (Fin m × V) where
  Adj p q := (copies G m).Adj p q ∨ (p.1 ≠ q.1 ∧ q.2 = bar p.2 ∧ flip p.1 q.1 p.2)
  symm := ⟨fun p q h => by
    rcases h with a|⟨a,b,c⟩
    · exact Or.inl a.symm
    · exact Or.inr ⟨a.symm,by rw [b,A.inv],by rw [b]; exact sym _ _ _ c⟩⟩
  loopless := ⟨fun p h => by
    rcases h with a|⟨a,_⟩
    · exact (copies G m).loopless.irrefl _ a
    · exact a rfl⟩

variable {A : Antipodal G bar} {flip : Fin m → Fin m → V → Prop} {sym : ∀ a b x, flip a b x → flip b a (bar x)}
  {K : Finset (Fin m × V)}

/-- Red cliques: at most max(c, w+δ) points. -/
theorem flipped_red {w c δ : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w) (hc : ∀ S, Cluster G S → S.card ≤ c)
    (hδ : ∀ a b, a ≠ b → ∀ S, (∀ x ∈ S, flip a b x) → Joined G S → S.card ≤ δ)
    (h : (flipped A flip sym).IsClique (K : Set (Fin m × V))) : K.card ≤ max c (w+δ) := by
  classical
  by_cases no : ∀ p ∈ K, ∀ q ∈ K, p.1 ≠ q.1 → q.2 ≠ bar p.2
  · have k : (copies G m).IsClique (K : Set (Fin m × V)) := by
      intro p hp q hq ne
      rcases h hp hq ne with a|⟨a,b,_⟩
      · exact a
      · exact (no p hp q hq a b).elim
    obtain ⟨a,b⟩ := red_image k
    have := hc _ a
    omega
  · push Not at no
    obtain ⟨⟨a,x⟩,hp,⟨b,y⟩,hq,ne,e⟩ := no
    change a ≠ b at ne
    change y = bar x at e
    subst e
    -- a point of a third copy would be joined to neither x nor bar x
    have two : ∀ r ∈ K, r.1 = a ∨ r.1 = b := by
      rintro ⟨d,y⟩ hr
      by_contra! w
      obtain ⟨da,db⟩ := w
      change d ≠ a at da
      change d ≠ b at db
      have h1 : y ≠ x ∧ (y = bar x ∨ ¬G.Adj y x) := by
        rcases h hr hp (fun f => da (congrArg Prod.fst f)) with (⟨f,_⟩|⟨_,f,g⟩)|⟨_,f,_⟩
        · exact (da f).elim
        · exact ⟨f,Or.inr g⟩
        · change x = bar y at f
          refine ⟨fun g => A.ne y (by rw [← f,g]),Or.inl (by rw [f,A.inv])⟩
      have h2 : y ≠ bar x ∧ (y = x ∨ ¬G.Adj y (bar x)) := by
        rcases h hr hq (fun f => db (congrArg Prod.fst f)) with (⟨f,_⟩|⟨_,f,g⟩)|⟨_,f,_⟩
        · exact (db f).elim
        · exact ⟨f,Or.inr g⟩
        · change bar x = bar y at f
          have := A.inj f
          subst this
          exact ⟨Ne.symm (A.ne x),Or.inl rfl⟩
      have n1 := h1.2.resolve_left h2.1
      have n2 := h2.2.resolve_left h1.1
      exact n2 ((A.other x y h1.1 h2.1).mpr n1)
    have clique : ∀ a, Joined G (layer K a) := by
      intro a y hy z hz ne
      rcases h (mem_layer.mp hy) (mem_layer.mp hz) fun e => ne (congrArg Prod.snd e) with (⟨_,b⟩|⟨b,_⟩)|⟨b,_⟩
      · exact b
      · exact (b rfl).elim
      · exact (b rfl).elim
    have := two_cliques A hw (clique a) (clique b) (flip a b) (hδ a b ne) fun y hy z hz => by
      rcases h (mem_layer.mp hy) (mem_layer.mp hz) fun e => ne (congrArg Prod.fst e) with (⟨c,_⟩|⟨_,c⟩)|⟨_,c,d⟩
      · exact (ne c).elim
      · exact Or.inl c
      · exact Or.inr ⟨c,d⟩
    have := card_two two
    omega

/-- Blue cliques inside a set `P` of points: at most max(F, m + max(e, i-2)) points.  Here i bounds the independent sets, e the
complete multipartite sets in a neighbourhood without the antipode, and for every point (a,y) of `P` there is a second copy b in which
the antipode of y is missing or red to (a,y). -/
theorem flipped_blue {i F e : ℕ} (hi : ∀ S, Apart G S → S.card ≤ i) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → bar x ∉ H → Multi G H → H.card ≤ parts G H + e)
    (P : Fin m × V → Prop) (second : ∀ a y, P (a,y) → ∃ b, b ≠ a ∧ (P (b,bar y) → flip a b y))
    (h : (flipped A flip sym)ᶜ.IsClique (K : Set (Fin m × V))) (sub : ∀ p ∈ K, P p) :
    K.card ≤ max F (m + max e (i-2)) := by
  classical
  have non : ∀ p ∈ K, ∀ q ∈ K, ¬(flipped A flip sym).Adj p q := by
    intro p hp q hq a
    have ne : p ≠ q := a.ne
    exact ((compl_adj _ _ _).mp (h hp hq ne)).2 a
  have same : ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → ¬G.Adj p.2 q.2 :=
    fun p hp q hq e a => non p hp q hq (Or.inl (Or.inl ⟨e,a⟩))
  have diff : ∀ p ∈ K, ∀ q ∈ K, p.1 ≠ q.1 → p.2 = q.2 ∨ G.Adj p.2 q.2 := by
    intro p hp q hq e
    by_contra! w
    exact non p hp q hq (Or.inl (Or.inr ⟨e,w.1,w.2⟩))
  have k : (copies G m)ᶜ.IsClique (K : Set (Fin m × V)) := fun p hp q hq ne =>
    (compl_adj _ _ _).mpr ⟨ne,fun a => non p hp q hq (Or.inl a)⟩
  have most : (K.image Prod.fst).card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  rcases blue_image' k with ⟨S,a,b⟩|⟨x,H,⟨a1,a2,ne,h1,h2⟩,inK,nb,mu,d⟩
  · have := hF _ a
    omega
  by_cases anti : ∃ a, (a,bar x) ∈ K
  swap
  · have := he x H nb (fun c => anti (inK _ c)) mu
    omega
  -- the antipode of the repeated point x occurs, in the copy a
  obtain ⟨a,ha⟩ := anti
  -- a point of another line is joined to x
  have join : ∀ b y, (b,y) ∈ K → y ≠ x → y ≠ bar x → G.Adj y x := by
    intro b y hy n1 n2
    by_cases c : b = a1
    · have c' : b ≠ a2 := fun e => ne (c.symm.trans e)
      exact (diff _ hy _ h2 c').resolve_left n1
    · exact (diff _ hy _ h1 c).resolve_left n1
  -- so it lies in the copy of every antipode of x
  have near : ∀ b y, (b,y) ∈ K → y ≠ x → y ≠ bar x → ∀ c, (c,bar x) ∈ K → b = c := by
    intro b y hy n1 n2 c hc
    by_contra e
    have := (diff _ hy _ hc e).resolve_left n2
    exact (A.other x y n1 n2).mp this (join b y hy n1 n2)
  -- the copies of x hold no other point
  have only : ∀ b y, (b,y) ∈ K → (b,x) ∈ K → y = x := by
    intro b y hy hx
    by_contra n1
    by_cases n2 : y = bar x
    · subst n2
      exact same _ hx _ hy rfl (A.adj x)
    · exact same _ hy _ hx rfl (join b y hy n1 n2)
  by_cases one : ∀ b y, (b,y) ∈ K → y ≠ x → b = a
  · -- all points except the copies of x lie in the copy a
    let X := K.filter fun p => p.2 = x
    let Y := K.filter fun p => ¬p.2 = x
    have split : X.card + Y.card = K.card := card_filter_add_card_filter_not _
    have inX : ∀ p ∈ X, p ∈ K ∧ p.2 = x := fun p hp => mem_filter.mp hp
    have inY : ∀ p ∈ Y, p ∈ K ∧ p.2 ≠ x := fun p hp => mem_filter.mp hp
    have ycard : Y.card ≤ i := by
      have : (Y.image Prod.snd).card = Y.card := by
        refine card_image_of_injOn fun p hp q hq f => ?_
        obtain ⟨hp,np⟩ := inY p hp
        obtain ⟨hq,nq⟩ := inY q hq
        exact Prod.ext ((one _ _ hp np).trans (one _ _ hq nq).symm) f
      rw [← this]
      refine hi _ fun y hy z hz => ?_
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      obtain ⟨hp,np⟩ := inY p hp
      obtain ⟨hq,nq⟩ := inY q hq
      exact same p hp q hq ((one _ _ hp np).trans (one _ _ hq nq).symm)
    obtain ⟨b,ba,red⟩ := second a (bar x) (sub _ ha)
    rw [A.inv] at red
    have xcard : X.card + 2 ≤ m := by
      have size : (X.image Prod.fst).card = X.card := by
        refine card_image_of_injOn fun p hp q hq f => ?_
        exact Prod.ext f ((inX p hp).2.trans (inX q hq).2.symm)
      have na : a ∉ X.image Prod.fst := by
        intro c
        obtain ⟨⟨a',y⟩,hp,e⟩ := mem_image.mp c
        obtain ⟨hq,f⟩ := inX _ hp
        change a' = a at e
        change y = x at f
        rw [e,f] at hq
        exact A.ne _ (only _ _ ha hq)
      have nb' : b ∉ X.image Prod.fst := by
        intro c
        obtain ⟨⟨b',y⟩,hp,e⟩ := mem_image.mp c
        obtain ⟨hq,f⟩ := inX _ hp
        change b' = b at e
        change y = x at f
        rw [e,f] at hq
        exact non _ ha _ hq (Or.inr ⟨Ne.symm ba,(A.inv _).symm,red (sub _ hq)⟩)
      have := card_le_univ (insert a (insert b (X.image Prod.fst)))
      rw [card_insert_of_notMem (by simp only [mem_insert,not_or]; exact ⟨Ne.symm ba,na⟩),card_insert_of_notMem nb',
        Fintype.card_fin,size] at this
      omega
    omega
  · -- the antipode occurs in two copies: the line of x holds all points
    push Not at one
    obtain ⟨b,y,hy,n1,nba⟩ := one
    have e : y = bar x := by
      by_contra n2
      exact nba (near b y hy n1 n2 a ha)
    subst e
    have line : ∀ p ∈ K, p.2 = x ∨ p.2 = bar x := by
      intro p hp
      by_contra! w
      exact nba ((near p.1 p.2 hp w.1 w.2 b hy).symm.trans (near p.1 p.2 hp w.1 w.2 a ha))
    have size : (K.image Prod.fst).card = K.card := by
      refine card_image_of_injOn fun p hp q hq f => Prod.ext f ?_
      change p.1 = q.1 at f
      have flat := same p hp q hq f
      rcases line p hp with c|c <;> rcases line q hq with d|d <;> rw [c,d] at flat ⊢
      · exact (flat (A.adj x)).elim
      · exact (flat (A.adj x).symm).elim
    omega

variable [NeZero m]

/-- The colouring of lemma B for a map s to the residues modulo m with s(bar x) = - s(x): (a,x) and (b, bar x) are red when
s(x) = b - a ≠ 0.  The points with s(x) = 0 are left out of the copy 0. -/
def shifted (A : Antipodal G bar) (s : V → Fin m) (odd : ∀ x, s (bar x) = -s x) :
    SimpleGraph {p : Fin m × V // p.1 ≠ 0 ∨ s p.2 ≠ 0} :=
  (flipped A (fun a b x => s x = b - a) fun a b x h => by rw [odd,h,neg_sub]).comap Subtype.val

/-- Lemma B.  w, c, i, F, e bound the cliques, the disjoint unions of cliques, the independent sets, the complete multipartite sets,
and |H| - (parts of H) for the complete multipartite sets H in the neighbourhood of a point x without bar x;  no class
{x : s(x) = j}, j ≠ 0, contains a clique with more than δ points. -/
theorem flipped_free (A : Antipodal G bar) {w c i F e δ : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hi : ∀ S, Apart G S → S.card ≤ i) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → bar x ∉ H → Multi G H → H.card ≤ parts G H + e)
    (s : V → Fin m) (odd : ∀ x, s (bar x) = -s x)
    (hs : ∀ j, j ≠ 0 → ∀ S, (∀ x ∈ S, s x = j) → Joined G S → S.card ≤ δ) :
    IsRamseyFree (shifted A s odd) (max c (w+δ) + 1) (max F (m + max e (i-2)) + 1) := by
  classical
  let f : {p : Fin m × V // p.1 ≠ 0 ∨ s p.2 ≠ 0} ↪ Fin m × V := Function.Embedding.subtype _
  constructor
  · intro K q
    have size := q.card_eq
    have k : (flipped A (fun a b x => s x = b - a) fun a b x h => by rw [odd,h,neg_sub]).IsClique
        ((K.map f : Finset (Fin m × V)) : Set (Fin m × V)) := by
      intro p hp r hr ne
      obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
      obtain ⟨r',hr',rfl⟩ := mem_map.mp hr
      exact q.isClique hp' hr' fun e => ne (congrArg f e)
    have := flipped_red hw hc (fun a b ne S hS => hs (b-a) (sub_ne_zero.mpr (Ne.symm ne)) S hS) k
    rw [card_map] at this
    omega
  · intro K q
    have size := q.card_eq
    have k : (flipped A (fun a b x => s x = b - a) fun a b x h => by rw [odd,h,neg_sub])ᶜ.IsClique
        ((K.map f : Finset (Fin m × V)) : Set (Fin m × V)) := by
      intro p hp r hr ne
      obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
      obtain ⟨r',hr',rfl⟩ := mem_map.mp hr
      have := (compl_adj _ _ _).mp (q.isClique hp' hr' fun e => ne (congrArg f e))
      exact (compl_adj _ _ _).mpr ⟨ne,this.2⟩
    have := flipped_blue hi hF he (fun p => p.1 ≠ 0 ∨ s p.2 ≠ 0) (fun a y h => ?_) k (fun p hp => ?_)
    · rw [card_map] at this
      omega
    · by_cases z : s y = 0
      · -- y is left out of the copy 0, and so is bar y
        refine ⟨0,Ne.symm (h.resolve_right fun c => c z),fun c => ?_⟩
        rcases c with c|c
        · exact (c rfl).elim
        · exact (c (by change s (bar y) = 0; rw [odd,z,neg_zero])).elim
      · exact ⟨a + s y,fun c => z (left_eq_add.mp c.symm),fun _ => by rw [add_sub_cancel_left]⟩
    · obtain ⟨p,_,rfl⟩ := mem_map.mp hp
      exact p.2

omit [NeZero m] in
theorem card_left [Fintype V] [NeZero m] (s : V → Fin m) :
    Fintype.card {p : Fin m × V // p.1 ≠ 0 ∨ s p.2 ≠ 0} + (univ.filter fun x => s x = 0).card = m * Fintype.card V := by
  classical
  have a := card_filter_add_card_filter_not (s := (univ : Finset (Fin m × V))) fun p => p.1 ≠ 0 ∨ s p.2 ≠ 0
  have b : (univ.filter fun p : Fin m × V => ¬(p.1 ≠ 0 ∨ s p.2 ≠ 0)).card = (univ.filter fun x => s x = 0).card := by
    have : (univ.filter fun p : Fin m × V => ¬(p.1 ≠ 0 ∨ s p.2 ≠ 0)) = (univ.filter fun x => s x = 0).image fun x => ((0:Fin m),x) := by
      ext ⟨a,x⟩
      simp only [mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq]
      constructor
      · intro h
        push Not at h
        exact ⟨x,h.2,h.1.symm,rfl⟩
      · rintro ⟨y,h,rfl,rfl⟩
        push Not
        exact ⟨rfl,h⟩
    rw [this,card_image_of_injective _ fun x y e => (Prod.mk.inj e).2]
  rw [Fintype.card_subtype,← b,a,card_univ,Fintype.card_prod,Fintype.card_fin]

/-- Lemma B as a Ramsey bound: m |V| points without the points of the class 0. -/
theorem ramsey_flipped [Fintype V] (A : Antipodal G bar) {w c i F e δ : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hi : ∀ S, Apart G S → S.card ≤ i) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → bar x ∉ H → Multi G H → H.card ≤ parts G H + e)
    (s : V → Fin m) (odd : ∀ x, s (bar x) = -s x)
    (hs : ∀ j, j ≠ 0 → ∀ S, (∀ x ∈ S, s x = j) → Joined G S → S.card ≤ δ) {z : ℕ}
    (zero : (univ.filter fun x => s x = 0).card = z) :
    m * Fintype.card V - z + 1 ≤ ramseyNumber (max c (w+δ) + 1) (max F (m + max e (i-2)) + 1) := by
  classical
  have size : Fintype.card {p : Fin m × V // p.1 ≠ 0 ∨ s p.2 ≠ 0} = m * Fintype.card V - z := by
    have := card_left s
    omega
  exact ramseyNumber_lower_bound ⟨_,(flipped_free A hw hc hi hF he s odd hs).overFin size⟩

end flipped

end Copies

#print axioms Copies.added_free
#print axioms Copies.ramsey_added
#print axioms Copies.flipped_free
#print axioms Copies.ramsey_flipped
