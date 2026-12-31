/- From the base graph G(q) to pairs of sets of squares, and the numbers w, c, e of G(q) from the bounds of Least.lean. -/
import RamseyCopies.Least
import RamseyCopies.Far

namespace Copies.Wheel
open Finset SimpleGraph Search Copies.Double
open scoped Fin.CommRing

variable {q : ℕ} [NeZero q] {sq p : ℕ} {nu : Fin q}

/-- The differences of points of the second sign. -/
theorem mat_true (x y : Fin q) : mat sq (some x,true) (some y,true) = true ↔ x ≠ y ∧ qr sq (x-y) = true := by
  by_cases e : x = y <;> simp [mat,link,e]
theorem mat_false (x y : Fin q) : mat sq (some x,false) (some y,false) = true ↔ x ≠ y ∧ qr sq (x-y) = true := by
  by_cases e : x = y <;> simp [mat,link,e]
theorem mat_mixed (x y : Fin q) : mat sq (some x,false) (some y,true) = false ↔ x ≠ y ∧ qr sq (x-y) = true := by
  by_cases e : x = y <;> simp [mat,link,e]

/-- A disjoint union of cliques S with joined points u, v and a third point z that is joined to neither is, up to an automorphism, a
pair (A,B) with ∞ and 0.  `G y` is the point of S that belongs to y ∈ B. -/
theorem place (F : Facts q sq p nu) {S : Finset (W q)} (cl : Cluster (base q sq) S) (thin : Thin S) {u v z : W q} (hu : u ∈ S) (hv : v ∈ S)
    (hz : z ∈ S) (uv : (base q sq).Adj u v) (uz : u ≠ z) (no : ¬(base q sq).Adj u z) : ∃ (A B : Finset (Fin q)) (G : Fin q → W q),
      Pair sq A B ∧ (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) ∧
      S.card ≤ A.card + B.card + 2 ∧ ((∃ a ∈ S, (base q sq).Adj u a ∧ a ≠ v) ↔ A.Nonempty) ∧ G 1 = z ∧
      (∀ y ∈ B, G y ∈ S ∧ G y ≠ u ∧ ¬(base q sq).Adj u (G y)) ∧ (∀ y ∈ B, ∀ y' ∈ B, G y = G y' → y = y') ∧
      (∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → (qr sq (y-y') = true ↔ (base q sq).Adj (G y) (G y'))) ∧
      ∀ s ∈ S, s ≠ u → ¬(base q sq).Adj u s → ∃ y ∈ B, G y = s := by
  classical
  have vz : v ≠ z := fun e => no (e ▸ uv)
  have no' : ¬(base q sq).Adj v z := fun a => no (cl u hu v hv z hz uz uv a)
  obtain ⟨g,ag,e1,e2,e3⟩ := to_triple F ((adj_iff F).mp uv) (thin u hu v hv uv.ne) uz vz ((not_adj F).mp no) ((not_adj F).mp no')
  have ga : ∀ {x y}, (base q sq).Adj (g x) (g y) ↔ (base q sq).Adj x y := fun {x y} => by rw [adj_iff F,adj_iff F,ag.mat]
  -- the three kinds of points
  have kind : ∀ s ∈ S, s ≠ u → s ≠ v → (∃ x : Fin q, x ≠ 0 ∧ g s = (some x,false) ∧ (base q sq).Adj u s) ∨
      ∃ y : Fin q, g s = (some y,true) ∧ ¬(base q sq).Adj u s := by
    intro s hs su sv
    rcases gs : g s with ⟨x,i⟩
    have m := ag.mat u s
    rw [e1,gs] at m
    obtain _|x := x
    · refine absurd (ag.line s u ?_) (thin s hs u hu su)
      rw [gs,e1]
    · cases i
      · refine Or.inl ⟨x,fun e => sv (ag.inj (by rw [gs,e2,e])),rfl,(adj_iff F).mpr m.symm⟩
      · exact Or.inr ⟨x,rfl,(not_adj F).mpr m.symm⟩
  have far : ∀ s ∈ S, s ≠ u → ¬(base q sq).Adj u s → ∃ y : Fin q, g s = (some y,true) := by
    intro s hs su n
    rcases kind s hs su (fun e => n (e ▸ uv)) with ⟨_,_,_,b⟩|⟨y,b,_⟩
    · exact (n b).elim
    · exact ⟨y,b⟩
  let A : Finset (Fin q) := univ.filter fun x => x ≠ 0 ∧ ∃ s ∈ S, g s = (some x,false)
  let B : Finset (Fin q) := univ.filter fun y => ∃ s ∈ S, g s = (some y,true)
  have inA : ∀ x ∈ A, ∃ s ∈ S, g s = (some x,false) ∧ x ≠ 0 ∧ (base q sq).Adj u s := by
    intro x hx
    obtain ⟨n,s,hs,e⟩ := (mem_filter.mp hx).2
    refine ⟨s,hs,e,n,ga.mp ?_⟩
    rw [adj_iff F,e1,e]
    rfl
  have inB : ∀ y ∈ B, ∃ s ∈ S, g s = (some y,true) ∧ s ≠ u ∧ ¬(base q sq).Adj u s := by
    intro y hy
    obtain ⟨s,hs,e⟩ := (mem_filter.mp hy).2
    refine ⟨s,hs,e,fun f => ?_,fun f => ?_⟩
    · rw [f,e1] at e
      cases e
    · rw [← ga,adj_iff F,e1,e] at f
      cases f
  have hG : ∀ y : Fin q, ∃ s : W q, y ∈ B → s ∈ S ∧ g s = (some y,true) ∧ s ≠ u ∧ ¬(base q sq).Adj u s := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨s,a,b,c⟩ := inB y hy
      exact ⟨s,fun _ => ⟨a,b,c⟩⟩
    · exact ⟨u,fun a => (hy a).elim⟩
  choose G hG using hG
  have dif : ∀ x y : Fin q, qr sq (x-y) = true → x ≠ y := fun x y a e => by
    rw [e,sub_self,F.zero] at a
    cases a
  have one : (1 : Fin q) ∈ B := mem_filter.mpr ⟨mem_univ _,z,hz,e3⟩
  refine ⟨A,B,G,⟨?_,?_,one,?_,?_⟩,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · -- points of A are squares
    intro x hx
    obtain ⟨s,hs,e,n,us⟩ := inA x hx
    have sv : s ≠ v := fun f => n (by rw [f,e2] at e; simpa using (congrArg Prod.fst e).symm)
    have vs := cl v hv u hu s hs (Ne.symm sv) uv.symm us
    rw [← ga,adj_iff F,e2,e] at vs
    have := (mat_false (sq := sq) 0 x).mp vs
    rw [← F.neg,← zero_sub]
    exact this.2
  · intro y hy
    obtain ⟨s,hs,e,n,us⟩ := inB y hy
    have vs : ¬(base q sq).Adj v s := fun a => us (cl u hu v hv s hs (Ne.symm n) uv a)
    rw [← ga,not_adj F,e2,e] at vs
    have := (mat_mixed (sq := sq) 0 y).mp vs
    rw [← F.neg,← zero_sub]
    exact this.2
  · intro x hx y hy ne
    obtain ⟨s,hs,e,_,us⟩ := inA x hx
    obtain ⟨t,ht,f,_,ut⟩ := inA y hy
    have st := cl s hs u hu t ht (fun c => ne (by rw [c,f] at e; simpa using (congrArg Prod.fst e).symm)) us.symm ut
    rw [← ga,adj_iff F,e,f] at st
    exact ((mat_false (sq := sq) x y).mp st).2
  · intro x hx y hy
    obtain ⟨s,hs,e,_,us⟩ := inA x hx
    obtain ⟨t,ht,f,n,ut⟩ := inB y hy
    have st : ¬(base q sq).Adj s t := fun a => ut (cl u hu s hs t ht (Ne.symm n) us a)
    rw [← ga,not_adj F,e,f] at st
    exact ((mat_mixed (sq := sq) x y).mp st).2
  · intro x hx y hy z hz ne a b
    obtain ⟨s,hs,e,_⟩ := inB x hx
    obtain ⟨t,ht,f,_⟩ := inB y hy
    obtain ⟨r,hr,k,_⟩ := inB z hz
    have st : (base q sq).Adj s t := by
      rw [← ga,adj_iff F,e,f]
      exact (mat_true (sq := sq) x y).mpr ⟨dif x y a,a⟩
    have tr : (base q sq).Adj t r := by
      rw [← ga,adj_iff F,f,k]
      exact (mat_true (sq := sq) y z).mpr ⟨dif y z b,b⟩
    have sr := cl s hs t ht r hr (fun c => ne (by rw [c,k] at e; simpa using (congrArg Prod.fst e).symm)) st tr
    rw [← ga,adj_iff F,e,k] at sr
    exact ((mat_true (sq := sq) x z).mp sr).2
  · -- the number of points
    have cover : S.image g ⊆ {inf q,Double.zero q} ∪ A.image (fun x => (some x,false)) ∪ B.image (fun y => (some y,true)) := by
      intro r hr
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
      by_cases su : s = u
      · rw [su,e1]
        simp
      by_cases sv : s = v
      · rw [sv,e2]
        simp
      rcases kind s hs su sv with ⟨x,n,e,_⟩|⟨y,e,_⟩
      · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,n,s,hs,e⟩,e.symm⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,s,hs,e⟩,e.symm⟩)
    have a0 := card_le_card cover
    rw [card_image_of_injective _ ag.inj] at a0
    have a1 := card_union_le ({inf q,Double.zero q} ∪ A.image (fun x => (some x,false))) (B.image (fun y => ((some y,true) : W q)))
    have a2 := card_union_le {inf q,Double.zero q} (A.image (fun x => ((some x,false) : W q)))
    have a3 := card_le_two (a := inf q) (b := Double.zero q)
    have a4 := card_image_le (s := A) (f := fun x => ((some x,false) : W q))
    have a5 := card_image_le (s := B) (f := fun y => ((some y,true) : W q))
    omega
  · rintro ⟨a,ha,ua,av⟩
    rcases kind a ha ua.ne' av with ⟨x,n,e,_⟩|⟨y,_,b⟩
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,n,a,ha,e⟩⟩
    · exact (b ua).elim
  · rintro ⟨x,hx⟩
    obtain ⟨s,hs,e,n,us⟩ := inA x hx
    exact ⟨s,hs,us,fun f => n (by rw [f,e2] at e; simpa using (congrArg Prod.fst e).symm)⟩
  · exact ag.inj ((hG 1 one).2.1.trans e3.symm)
  · exact fun y hy => ⟨(hG y hy).1,(hG y hy).2.2⟩
  · intro y hy y' hy' e
    have a := (hG y hy).2.1
    rw [e,(hG y' hy').2.1] at a
    simpa using (congrArg Prod.fst a).symm
  · intro y hy y' hy' ne
    rw [← ga,adj_iff F,(hG y hy).2.1,(hG y' hy').2.1,mat_true]
    simp [ne]
  · intro s hs su n
    obtain ⟨y,e⟩ := far s hs su n
    have hy : y ∈ B := mem_filter.mpr ⟨mem_univ _,s,hs,e⟩
    exact ⟨y,hy,ag.inj ((hG y hy).2.1.trans e.symm)⟩

/-- The clique number. -/
theorem clique_wheel (F : Facts q sq p nu) {w : ℕ} (two : 2 ≤ w)
    (bound : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2) :
    CliqueLe q sq w := by
  classical
  intro S cl
  by_contra! big
  have clu : Cluster (base q sq) S := fun x hx y _ z hz ne _ _ => cl x hx z hz ne
  have thin := cluster_thin F clu (by omega)
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨g,ag,e1,e2⟩ := to_pair F ((adj_iff F).mp (cl u hu v hv ne)) (thin u hu v hv ne)
  have ga : ∀ {x y}, (base q sq).Adj (g x) (g y) ↔ (base q sq).Adj x y := fun {x y} => by rw [adj_iff F,adj_iff F,ag.mat]
  have kind : ∀ s ∈ S, s ≠ u → s ≠ v → ∃ x : Fin q, x ≠ 0 ∧ g s = (some x,false) := by
    intro s hs su sv
    rcases gs : g s with ⟨x,i⟩
    have m := (adj_iff F).mp (ga.mpr (cl u hu s hs (Ne.symm su)))
    rw [e1,gs] at m
    obtain _|x := x
    · refine absurd (ag.line s u ?_) (thin s hs u hu su)
      rw [gs,e1]
    · cases i
      · exact ⟨x,fun e => sv (ag.inj (by rw [gs,e2,e])),rfl⟩
      · cases m
  let A : Finset (Fin q) := univ.filter fun x => x ≠ 0 ∧ ∃ s ∈ S, g s = (some x,false)
  have := bound A
    (fun x hx => by
      obtain ⟨n,s,hs,e⟩ := (mem_filter.mp hx).2
      have vs := cl v hv s hs fun f => n (by rw [← f,e2] at e; simpa using (congrArg Prod.fst e).symm)
      rw [← ga,adj_iff F,e2,e] at vs
      rw [← F.neg,← zero_sub]
      exact ((mat_false (sq := sq) 0 x).mp vs).2)
    (fun x hx y hy ne => by
      obtain ⟨_,s,hs,e⟩ := (mem_filter.mp hx).2
      obtain ⟨_,t,ht,f⟩ := (mem_filter.mp hy).2
      have st := cl s hs t ht fun c => ne (by rw [c,f] at e; simpa using (congrArg Prod.fst e).symm)
      rw [← ga,adj_iff F,e,f] at st
      exact ((mat_false (sq := sq) x y).mp st).2)
  have cover : S.image g ⊆ {inf q,Double.zero q} ∪ A.image (fun x => (some x,false)) := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    by_cases su : s = u
    · rw [su,e1]
      simp
    by_cases sv : s = v
    · rw [sv,e2]
      simp
    obtain ⟨x,n,e⟩ := kind s hs su sv
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,n,s,hs,e⟩,e.symm⟩)
  have a0 := card_le_card cover
  rw [card_image_of_injective _ ag.inj] at a0
  have a2 := card_union_le {inf q,Double.zero q} (A.image (fun x => ((some x,false) : W q)))
  have a3 := card_le_two (a := inf q) (b := Double.zero q)
  have a4 := card_image_le (s := A) (f := fun x => ((some x,false) : W q))
  omega

/-- The largest induced disjoint union of cliques: with a triangle, or with points and pairs only. -/
theorem cluster_wheel (F : Facts q sq p nu) {w c : ℕ} (cw : CliqueLe q sq w) (wc : w < c) (three : 3 ≤ c)
    (tri : ∀ A B : Finset (Fin q), Pair sq A B →
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) → A.Nonempty →
      A.card + B.card < c-3+2)
    (pairs : ∀ B : Finset (Fin q), Pair sq ∅ B → (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, qr sq (y-x) = true → qr sq (z-x) = true → y = z) →
      ∀ x ∈ B, qr sq (x-1) = true → B.card < c-3+2) : ClusterLe q sq c := by
  classical
  intro S cl
  by_contra! big
  have thin := cluster_thin F cl (by omega)
  by_cases t : ∃ u ∈ S, ∃ v ∈ S, ∃ a ∈ S, (base q sq).Adj u v ∧ (base q sq).Adj u a ∧ a ≠ v
  · obtain ⟨u,hu,v,hv,a,ha,uv,ua,av⟩ := t
    obtain ⟨z,hz,uz,no⟩ : ∃ z ∈ S, u ≠ z ∧ ¬(base q sq).Adj u z := by
      by_contra! all
      have := cw S fun x hx y hy ne => by
        by_cases a : u = x
        · exact a ▸ all y hy (by rwa [a])
        · by_cases b : u = y
          · exact b ▸ (all x hx a).symm
          · exact cl x hx u hu y hy ne (all x hx a).symm (all y hy b)
      omega
    obtain ⟨A,B,_,P,clB,size,ne,_⟩ := place F cl thin hu hv hz uv uz no
    have := tri A B P clB (ne.mp ⟨a,ha,ua,av⟩)
    omega
  · push Not at t
    obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ S, ∃ v ∈ S, (base q sq).Adj u v := by
      by_contra! no
      have := indep_le F cw no
      omega
    obtain ⟨a,ha,b,hb,ab⟩ : ∃ a ∈ S.erase u, ∃ b ∈ S.erase u, (base q sq).Adj a b := by
      by_contra! no
      have := indep_le F cw no
      rw [card_erase_of_mem hu] at this
      omega
    obtain ⟨au,ha⟩ := mem_erase.mp ha
    obtain ⟨bu,hb⟩ := mem_erase.mp hb
    have no : ¬(base q sq).Adj u a := fun c => bu (t a ha u hu b hb c.symm ab)
    have no' : ¬(base q sq).Adj u b := fun c => au (t b hb u hu a ha c.symm ab.symm)
    obtain ⟨A,B,G,P,_,size,ne,g1,gS,gi,gA,gs⟩ := place F cl thin hu hv ha uv (Ne.symm au) no
    have empty : A = ∅ := by
      rw [← not_nonempty_iff_eq_empty,← ne]
      rintro ⟨c,hc,uc,cv⟩
      exact cv (t u hu v hv c hc uv uc)
    subst empty
    obtain ⟨y,hy,ey⟩ := gs b hb bu no'
    have one := P.one
    have y1 : y ≠ 1 := fun e => ab.ne (by rw [← g1,← e,ey])
    have := pairs B P (fun x hx y hy z hz a b => by
      have q1 : y ≠ x := fun e => by rw [e,sub_self,F.zero] at a; cases a
      have q2 : z ≠ x := fun e => by rw [e,sub_self,F.zero] at b; cases b
      have a' := (gA y hy x hx q1).mp a
      have b' := (gA z hz x hx q2).mp b
      exact (gi z hz y hy (t _ (gS x hx).1 _ (gS y hy).1 _ (gS z hz).1 a'.symm b'.symm)).symm) y hy ((gA y hy 1 one y1).mpr (by rw [ey,g1]; exact ab.symm))
    rw [card_empty] at size
    omega

end Copies.Wheel
