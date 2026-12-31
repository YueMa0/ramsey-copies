/- A sharper bound for the number e(G) of the base graph, for the case c = e+4.
   A complete multipartite set H in the neighbourhood of x with three or more parts has at most c-1 = e+3 points, and one
   part has at most w ≤ e+1 points.  Two parts become, after the colour exchange, two cliques and the single point x, and
   one more search (`startE`) shows that they have at most e+2 points together. -/
import RamseyCopies.Numbers

namespace Copies
open Finset

/-- Bounds for all sets are bounds for the three numbers. -/
theorem numbers_le {V : Type*} [Fintype V] {G : SimpleGraph V} {c F e : ℕ} (hc : ∀ S, Cluster G S → S.card ≤ c)
    (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) :
    clusterNumber G ≤ c ∧ multiNumber G ≤ F ∧ excess G ≤ e := by
  classical
  refine ⟨Finset.sup_le fun S m => hc S (mem_filter.mp m).2,Finset.sup_le fun S m => hF S (mem_filter.mp m).2,
    Finset.sup_le fun r m => ?_⟩
  have := he r.1 r.2 (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
  omega

end Copies

namespace Copies.Double
open Finset SimpleGraph Search

variable {q : ℕ} [NeZero q] {sq p : ℕ} {nu : Fin q}

/-- What the start word of the extra search contains (proved in Root.lean). -/
structure FactsE (q sq : ℕ) [NeZero q] : Prop where
  e0 : ∀ u : W q, mat sq (inf q) u = true → mat sq (zero q) u = true → mat sq (one q) u = false →
    (startE q sq).testBit (num u) = true
  e1 : ∀ u : W q, mat sq (inf q) u = false → mat sq (zero q) u = false → mat sq (one q) u = false →
    u ≠ inf q → u ≠ zero q → u ≠ one q → (startE q sq).testBit (2*(q+1) + num u) = true

theorem excess_two (h : Facts q sq p nu) (h' : FactsE q sq) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (e1 : w ≤ e+1) (e2 : c ≤ e+4) (test : run q sq p (e+1) (startE q sq) = true)
    (x : W q) (H : Finset (W q)) (nb : ∀ y ∈ H, (base q sq).Adj x y)
    (mu : Multi (base q sq) H) : H.card ≤ parts (base q sq) H + e := by
  classical
  by_cases ind : ∀ u ∈ H, ∀ v ∈ H, ¬(base q sq).Adj u v
  · rcases H.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    · have := indep_le h cw ind
      have := clique_le_parts (G := base q sq) (H := H) (T := {a}) (by simpa using ha) (by simp)
      rw [card_singleton] at this
      omega
  push Not at ind
  obtain ⟨a,ha,b,hb,ab⟩ := ind
  have thin := nbhd_thin h nb mu ha hb ab
  have nx : x ∉ H := fun m => (base q sq).loopless.irrefl x (nb x m)
  by_cases tri : ∃ d ∈ H, (base q sq).Adj a d ∧ (base q sq).Adj b d
  · -- three parts
    obtain ⟨d,hd,ad,bd⟩ := tri
    have := cc _ (multi_swap h thin (multi_insert nb mu))
    rw [card_image_of_injective _ (swap_inj h),card_insert_of_notMem nx] at this
    have three := clique_le_parts (G := base q sq) (H := H) (T := {a,b,d})
      (by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl|rfl <;> assumption)
      (by
        intro y hy z hz ne
        simp only [mem_insert,mem_singleton] at hy hz
        rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
          first | exact (ne rfl).elim | assumption | (exact ab.symm) | (exact ad.symm) | exact bd.symm)
    rw [card_eq_three.mpr ⟨a,b,d,ab.ne,ad.ne,bd.ne,rfl⟩] at three
    omega
  have two := clique_le_parts (G := base q sq) (H := H) (T := {a,b})
    (by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption)
    (by
      intro y hy z hz ne
      simp only [mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        first | exact (ne rfl).elim | assumption | exact ab.symm)
  rw [card_pair ab.ne] at two
  -- two parts, one of them with a second point a'
  have key : ∀ a ∈ H, ∀ b ∈ H, (∀ d ∈ H, (base q sq).Adj a d → ¬(base q sq).Adj b d) →
      ∀ a' ∈ H, a ≠ a' → ¬(base q sq).Adj a a' → H.card ≤ e+2 := by
    intro a ha b hb no a' ha' ne aa
    have xa : x ≠ a := fun c => nx (c ▸ ha)
    have xa' : x ≠ a' := fun c => nx (c ▸ ha')
    have mx := mem_insert_self x H
    have mH : ∀ {y}, y ∈ H → y ∈ insert x H := fun hy => mem_insert_of_mem hy
    have sw : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v →
        mat sq (swapMap nu u) (swapMap nu v) = !mat sq u v := fun u hu v hv ne => swap_mat h (thin u hu v hv ne)
    have l : (swapMap nu a).1 ≠ (swapMap nu a').1 := by
      intro c
      have t := swap_mat h (thin a (mH ha) a' (mH ha') ne)
      have d : swapMap nu a ≠ swapMap nu a' := fun f => ne (swap_inj h f)
      have big := cluster_thin h (multi_swap h thin (multi_insert nb mu)) (by
        rw [card_image_of_injective _ (swap_inj h),card_insert_of_notMem nx]
        have := card_le_card (show ({a,a'} : Finset (W q)) ⊆ H from by
          intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption)
        rw [card_pair ne] at this
        omega)
      exact big _ (mem_image_of_mem _ (mH ha)) _ (mem_image_of_mem _ (mH ha')) d c
    obtain ⟨g,ag,g1,g2,g3⟩ := to_triple h (u := swapMap nu a) (v := swapMap nu a') (w := swapMap nu x)
      (by rw [sw a (mH ha) a' (mH ha') ne,(not_adj h).mp aa]; rfl) l
      (fun c => xa (swap_inj h c).symm) (fun c => xa' (swap_inj h c).symm)
      (by rw [sw a (mH ha) x mx (Ne.symm xa),(adj_iff h).mp (nb a ha).symm]; rfl)
      (by rw [sw a' (mH ha') x mx (Ne.symm xa'),(adj_iff h).mp (nb a' ha').symm]; rfl)
    let f : W q → W q := fun u => g (swapMap nu u)
    have finj : Function.Injective f := fun u v c => swap_inj h (ag.inj c)
    have join : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v → ¬(base q sq).Adj u v → mat sq (f u) (f v) = true := by
      intro u hu v hv d n
      change mat sq (g _) (g _) = true
      rw [ag.mat,sw u hu v hv d,(not_adj h).mp n]
      rfl
    have cut : ∀ u ∈ insert x H, ∀ v ∈ insert x H, (base q sq).Adj u v → mat sq (f u) (f v) = false := by
      intro u hu v hv n
      change mat sq (g _) (g _) = false
      rw [ag.mat,sw u hu v hv n.ne,(adj_iff h).mp n]
      rfl
    let A := H.filter fun y => ¬(base q sq).Adj a y ∧ y ≠ a ∧ y ≠ a'
    let Z := H.filter fun y => (base q sq).Adj a y
    have inA : ∀ y ∈ A, y ∈ H ∧ ¬(base q sq).Adj a y ∧ y ≠ a ∧ y ≠ a' := fun y hy => mem_filter.mp hy
    have inZ : ∀ y ∈ Z, y ∈ H ∧ (base q sq).Adj a y := fun y hy => mem_filter.mp hy
    have cover : H ⊆ {a,a'} ∪ A ∪ Z := by
      intro y hy
      by_cases c1 : (base q sq).Adj a y <;> by_cases c2 : y = a <;> by_cases c3 : y = a' <;>
        simp [A,Z,hy,c1,c2,c3]
    have count : H.card ≤ 2 + A.card + Z.card := by
      refine (card_le_card cover).trans ?_
      have a1 := card_union_le ({a,a'} ∪ A) Z
      have a2 := card_union_le {a,a'} A
      have a3 := card_le_two (a := a) (b := a')
      omega
    have ok := srch_ok (setup h) (e+1) _ test (A.image f) (Z.image f) ∅
      (fun y hy => by
        obtain ⟨y,my,rfl⟩ := mem_image.mp hy
        obtain ⟨hy,c1,c2,c3⟩ := inA y my
        refine h'.e0 _ ?_ ?_ ?_
        · rw [← g1]
          exact join a (mH ha) y (mH hy) (Ne.symm c2) c1
        · rw [← g2]
          exact join a' (mH ha') y (mH hy) (Ne.symm c3) (mu a' ha' a ha y hy (fun d => aa d.symm) c1)
        · rw [← g3]
          exact cut x mx y (mH hy) (nb y hy))
      (fun y hy => by
        obtain ⟨y,my,rfl⟩ := mem_image.mp hy
        obtain ⟨hy,c1⟩ := inZ y my
        have c2 : (base q sq).Adj a' y := by
          by_contra d
          exact mu a ha a' ha' y hy aa d c1
        refine h'.e1 _ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [← g1]
          exact cut a (mH ha) y (mH hy) c1
        · rw [← g2]
          exact cut a' (mH ha') y (mH hy) c2
        · rw [← g3]
          exact cut x mx y (mH hy) (nb y hy)
        · rw [← g1]
          exact fun d => c1.ne (finj d).symm
        · rw [← g2]
          exact fun d => c2.ne (finj d).symm
        · rw [← g3]
          exact fun d => (nb y hy).ne (finj d).symm)
      (by simp)
      (by
        refine ⟨?_,?_,by simp,?_,by simp,by simp⟩
        · intro y hy z hz d
          obtain ⟨y,my,rfl⟩ := mem_image.mp hy
          obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
          obtain ⟨hy,c1,_⟩ := inA y my
          obtain ⟨hz,c2,_⟩ := inA z mz
          exact (adj_iff h).mpr (join y (mH hy) z (mH hz) (fun c => d (by rw [c]))
            (mu y hy a ha z hz (fun c => c1 c.symm) c2))
        · intro y hy z hz d
          obtain ⟨y,my,rfl⟩ := mem_image.mp hy
          obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
          obtain ⟨hy,c1⟩ := inZ y my
          obtain ⟨hz,c2⟩ := inZ z mz
          exact (adj_iff h).mpr (join y (mH hy) z (mH hz) (fun c => d (by rw [c]))
            (mu y hy b hb z hz (fun c => no y hy c1 c.symm) (no z hz c2)))
        · intro y hy z hz
          obtain ⟨y,my,rfl⟩ := mem_image.mp hy
          obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
          obtain ⟨hy,c1,_⟩ := inA y my
          obtain ⟨hz,c2⟩ := inZ z mz
          refine (not_adj h).mpr (cut y (mH hy) z (mH hz) ?_)
          by_contra d
          exact mu a ha y hy z hz c1 d c2)
    rw [card_image_of_injective _ finj,card_image_of_injective _ finj,card_empty] at ok
    omega
  by_cases one : ∃ a' ∈ H, a ≠ a' ∧ ¬(base q sq).Adj a a'
  · obtain ⟨a',ha',ne,aa⟩ := one
    have := key a ha b hb (fun d hd c1 c2 => tri ⟨d,hd,c1,c2⟩) a' ha' ne aa
    omega
  by_cases other : ∃ b' ∈ H, b ≠ b' ∧ ¬(base q sq).Adj b b'
  · obtain ⟨b',hb',ne,bb⟩ := other
    have := key b hb a ha (fun d hd c1 c2 => tri ⟨d,hd,c2,c1⟩) b' hb' ne bb
    omega
  · -- H = {a,b}
    push Not at one other
    have cover : H ⊆ {a,b} := by
      intro y hy
      by_contra d
      simp only [mem_insert,mem_singleton,not_or] at d
      exact tri ⟨y,hy,one y hy (Ne.symm d.1),other y hy (Ne.symm d.2)⟩
    have := card_le_card cover
    have := card_le_two (a := a) (b := b)
    omega

/-! ### The three numbers -/

/-- The three numbers of the general lemma for G(q). -/
theorem three_numbers (h : Facts q sq p nu) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (ce : ∀ (x : W q) (H : Finset (W q)), (∀ y ∈ H, (base q sq).Adj x y) → Multi (base q sq) H →
      H.card ≤ parts (base q sq) H + e) :
    clusterNumber (base q sq) ≤ c ∧ multiNumber (base q sq) ≤ max (2*w) c ∧ excess (base q sq) ≤ e :=
  numbers_le cc (fun _ mu => multi_le h cw cc mu) ce

end Copies.Double
