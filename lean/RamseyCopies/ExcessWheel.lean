/- The bound |H| ≤ parts(H) + e for complete multipartite sets H in the neighbourhood of a point x, one search for every number of parts.
   After the colour exchange H is a disjoint union of cliques, one for each part, and x is a further point alone.  If H has r parts and
   |H| > r+e, then r+e+2 ≤ c.  The largest clique C has at least 1/r of the points and contains a triangle, so the reduction of Least.lean
   applies with x as the point 1; of the other cliques at most (e+r+1)(r-1)/r points are needed. -/
import RamseyCopies.Shape

namespace Copies.Wheel
open Finset SimpleGraph Search Copies.Double
open scoped Fin.CommRing

variable {q : ℕ} [NeZero q] {sq p h N d : ℕ} {nu : Fin q}

/-- 1 alone, and at most s further cliques with together at most m points. -/
def Alone (sq s m : ℕ) (B : Finset (Fin q)) : Prop :=
  (∀ y ∈ B, y ≠ 1 → qr sq (y-1) = false) ∧
  (∀ x ∈ B.erase 1, ∀ y ∈ B.erase 1, ∀ z ∈ B.erase 1, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) ∧
  (∀ I ⊆ B.erase 1, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → qr sq (x-y) = false) → I.card ≤ s) ∧ (B.erase 1).card ≤ m

theorem image_erase {φ : Fin q → Fin q} {B : Finset (Fin q)} (s : Same sq φ B) (one : 1 ∈ B) (e : φ 1 = 1) :
    (B.image φ).erase 1 = (B.erase 1).image φ := by
  ext y
  constructor
  · intro hy
    obtain ⟨n,hy⟩ := mem_erase.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨fun f => n (by rw [f,e]),hx⟩,rfl⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨n,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun f => n (s.2 x hx 1 one (f.trans e.symm)),mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem keep_iso {φ : Fin q → Fin q} {B : Finset (Fin q)} (s : Same sq φ B) (one : 1 ∈ B) (e : φ 1 = 1)
    (iso : ∀ y ∈ B, y ≠ 1 → qr sq (y-1) = false) : ∀ y ∈ B.image φ, y ≠ 1 → qr sq (y-1) = false := by
  intro y hy n
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have := s.1 x hx 1 one
  rw [e] at this
  rw [this]
  exact iso x hx fun f => n (by rw [f,e])

theorem keep_alone (s m : ℕ) : Keep sq (Alone (q := q) sq s m) := by
  classical
  intro φ B sm one e ⟨iso,cl,few,le⟩
  refine ⟨keep_iso sm one e iso,?_,?_,?_⟩ <;> rw [image_erase sm one e]
  · intro x hx y hy z hz n a b
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    rw [sm.1 x (mem_of_mem_erase hx') y (mem_of_mem_erase hy')] at a
    rw [sm.1 y (mem_of_mem_erase hy') z (mem_of_mem_erase hz')] at b
    rw [sm.1 x (mem_of_mem_erase hx') z (mem_of_mem_erase hz')]
    exact cl x hx' y hy' z hz' (fun f => n (by rw [f])) a b
  · intro I hI no
    have back : I ⊆ ((B.erase 1).filter fun x => φ x ∈ I).image φ := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hI hy)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
    refine ((card_le_card back).trans card_image_le).trans (few _ (filter_subset _ _) fun x hx y hy n => ?_)
    obtain ⟨x1,x2⟩ := mem_filter.mp hx
    obtain ⟨y1,y2⟩ := mem_filter.mp hy
    rw [← sm.1 x (mem_of_mem_erase x1) y (mem_of_mem_erase y1)]
    exact no _ x2 _ y2 fun f => n (sm.2 x (mem_of_mem_erase x1) y (mem_of_mem_erase y1) f)
  · exact card_image_le.trans le

theorem alone_bound (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) {T : ℕ} {reps : List ℕ} (R : Reps q sq h N T reps) {k s m : ℕ}
    (dead : ∀ r ∈ reps, Dead d N (Js q sq h N) (Js q sq h N) (fun B => (Clu N (Js q sq h N) B ∧ Few N (Js q sq h N) s B) ∧ B.card ≤ m) k
      (wA q sq h N d T r,wE q sq h N d r) 0) (A B : Finset (Fin q)) (P : Pair sq A B) (b : Alone sq s m B) (ne : A.Nonempty) :
    A.card + B.card < k+2 := by
  classical
  refine iso_bound F c two R (keep_alone s m) (fun _ b => b.1) (fun B b X hX inj size => ?_) dead P b ne
  refine ⟨⟨clu_index F c b.2.1 hX inj,fun I hI no => ?_⟩,size.trans_le b.2.2.2⟩
  have := b.2.2.1 (I.image (pt q h)) (fun x hx => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (hX i (hI hi)).2) (fun x hx y hy n => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have := no j hj i hi fun f => n (by rw [f])
      rwa [c.near F (hX j (hI hj)).1 (hX i (hI hi)).1,Bool.not_eq_true] at this)
  rwa [card_image_of_injOn fun i hi j hj e => inj i (hI hi) j (hI hj) e] at this

/-! ### The excess -/

/-- A disjoint union of at most s cliques with at most t points each has at most s*t points. -/
theorem cluster_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V} {s t : ℕ}
    (few : ∀ T ⊆ D, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬G.Adj a b) → T.card ≤ s)
    (small : ∀ u ∈ D, ∀ X ⊆ D, (∀ v ∈ X, v = u ∨ G.Adj u v) → X.card ≤ t) : D.card ≤ s*t := by
  classical
  obtain ⟨Ind,ind⟩ : ∃ Ind : Finset V → Prop, ∀ T, Ind T ↔ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬G.Adj a b := ⟨_,fun _ => Iff.rfl⟩
  obtain ⟨T,hT,most⟩ := (D.powerset.filter Ind).exists_max_image card ⟨∅,by simp [ind]⟩
  obtain ⟨sub,no⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp sub
  rw [ind] at no
  have cover : D ⊆ T.biUnion fun u => D.filter fun v => v = u ∨ G.Adj u v := by
    intro v hv
    by_contra out
    have out : ∀ u ∈ T, v ≠ u ∧ ¬G.Adj u v := by
      intro u hu
      by_contra c
      exact out (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hv,by tauto⟩⟩)
    have nv : v ∉ T := fun h => (out v h).1 rfl
    have := most (insert v T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv sub),(ind _).mpr <| by
      intro a ha b hb ne
      rcases mem_insert.mp ha with e|ha' <;> rcases mem_insert.mp hb with f|hb'
      · exact (ne (e.trans f.symm)).elim
      · rw [e]
        exact fun c => (out b hb').2 c.symm
      · rw [f]
        exact (out a ha').2
      · exact no a ha' b hb' ne⟩)
    rw [card_insert_of_notMem nv] at this
    omega
  refine (card_le_card cover).trans ((card_biUnion_le_card_mul T _ t fun u hu => ?_).trans (Nat.mul_le_mul_right t (few T sub no)))
  exact small u (sub hu) _ (filter_subset _ _) fun v hv => (mem_filter.mp hv).2

/-- The largest of s+1 cliques with together at least n points, and enough points of the others. -/
theorem enough {n s C D : ℕ} (le : D ≤ s*C) (big : n ≤ C + D) : n ≤ C + min D (n*s/(s+1)) := by
  rcases Nat.le_total D (n*s/(s+1)) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  by_contra! less
  generalize hm : n*s/(s+1) = m at h less
  have a1 := Nat.lt_mul_div_succ (n*s) (show 0 < s+1 by omega)
  rw [hm] at a1
  have a2 := Nat.mul_le_mul_left s (show C+m+1 ≤ n by omega)
  rcases Nat.eq_or_lt_of_le h with e|h
  · omega
  · nlinarith

/-- The excess, from one search for every number r of parts with r+e+2 ≤ c.  The antipode of x may be left out of H when w = e+2. -/
theorem excess_parts (F : Facts q sq p nu) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c) (e2 : c ≤ 2*e+2)
    (bound : ∀ s, 1 ≤ s → s+e+3 ≤ c → ∀ A B : Finset (Fin q), Pair sq A B → Alone sq s ((e+s+2)*s/(s+1)) B → A.Nonempty →
      A.card + B.card < e+s-1+2)
    (x : W q) (H : Finset (W q)) (nb : ∀ y ∈ H, (base q sq).Adj x y) (side : w ≤ e+1 ∨ (w ≤ e+2 ∧ bar x ∉ H))
    (mu : Multi (base q sq) H) : H.card ≤ parts (base q sq) H + e := by
  classical
  by_cases ind : ∀ u ∈ H, ∀ v ∈ H, ¬(base q sq).Adj u v
  · rcases H.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have one := clique_le_parts (G := base q sq) (H := H) (T := {a}) (by simpa using ha) (by simp)
    rw [card_singleton] at one
    rcases side with s|⟨s,far⟩
    · have := indep_le F cw ind
      omega
    · -- H and the antipode of x together are independent
      have no : ∀ y ∈ H, ¬(base q sq).Adj y (bar x) := by
        intro y hy
        rw [(antipodal F).other x y (nb y hy).ne' fun c => far (c ▸ hy),not_not]
        exact (nb y hy).symm
      have more := indep_le F cw (S := insert (bar x) H) (by
        intro u hu v hv
        rcases mem_insert.mp hu with a|hu' <;> rcases mem_insert.mp hv with b|hv'
        · rw [a,b]
          exact (base q sq).loopless.irrefl _
        · rw [a]
          exact fun d => no v hv' d.symm
        · rw [b]
          exact no u hu'
        · exact ind u hu' v hv')
      rw [card_insert_of_notMem far] at more
      omega
  push Not at ind
  obtain ⟨a,ha,b,hb,ab⟩ := ind
  have thin := nbhd_thin F nb mu ha hb ab
  have nx : x ∉ H := fun m => (base q sq).loopless.irrefl x (nb x m)
  by_contra! big
  -- the exchanged set
  have clS := multi_swap F thin (multi_insert nb mu)
  have cS : ((insert x H).image (swapMap nu)).card = H.card + 1 := by
    rw [card_image_of_injective _ (swap_inj F),card_insert_of_notMem nx]
  have two := clique_le_parts (G := base q sq) (H := H) (T := {a,b})
    (by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption)
    (by
      intro y hy z hz ne
      simp only [mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> first | exact (ne rfl).elim | assumption | exact ab.symm)
  rw [card_pair ab.ne] at two
  have cs := cc _ clS
  obtain ⟨s,hs⟩ : ∃ s, parts (base q sq) H = s+1 := ⟨parts (base q sq) H - 1,by omega⟩
  have thS := cluster_thin F clS (by omega)
  have sub : H.image (swapMap nu) ⊆ (insert x H).image (swapMap nu) := image_subset_image (subset_insert _ _)
  have zS : swapMap nu x ∈ (insert x H).image (swapMap nu) := mem_image_of_mem _ (mem_insert_self _ _)
  have cH : (H.image (swapMap nu)).card = H.card := card_image_of_injective _ (swap_inj F)
  have zH : ∀ s ∈ H.image (swapMap nu), s ≠ swapMap nu x ∧ ¬(base q sq).Adj s (swapMap nu x) := by
    intro s hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    have ne : y ≠ x := fun e => nx (e ▸ hy)
    refine ⟨fun e => ne (swap_inj F e),?_⟩
    rw [not_adj F,swap_mat F (thin y (mem_insert_of_mem hy) x (mem_insert_self _ _) ne),(adj_iff F).mp (nb y hy).symm]
    rfl
  generalize hz : swapMap nu x = z at zS zH
  -- independent sets come from cliques of H
  have par : ∀ T ⊆ H.image (swapMap nu), (∀ s ∈ T, ∀ t ∈ T, s ≠ t → ¬(base q sq).Adj s t) → T.card ≤ s+1 := by
    intro T hT no
    have e : (H.filter fun y => swapMap nu y ∈ T).image (swapMap nu) = T := by
      ext s
      constructor
      · intro hs
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
        exact (mem_filter.mp hy).2
      · intro hs
        obtain ⟨y,hy,rfl⟩ := mem_image.mp (hT hs)
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hs⟩,rfl⟩
    rw [← e,card_image_of_injective _ (swap_inj F),← hs]
    refine clique_le_parts (filter_subset _ _) fun y hy y' hy' ne => ?_
    obtain ⟨y1,y2⟩ := mem_filter.mp hy
    obtain ⟨z1,z2⟩ := mem_filter.mp hy'
    have := no _ y2 _ z2 fun e => ne (swap_inj F e)
    rw [not_adj F,swap_mat F (thin y (mem_insert_of_mem y1) y' (mem_insert_of_mem z1) ne)] at this
    rw [adj_iff F]
    simpa using this
  have clH : Cluster (base q sq) (H.image (swapMap nu)) := fun a ha b hb c hc => clS a (sub ha) b (sub hb) c (sub hc)
  -- the largest clique C, and the rest D
  obtain ⟨u,hu,max⟩ := (H.image (swapMap nu)).exists_max_image
    (fun u => ((H.image (swapMap nu)).filter fun v => v = u ∨ (base q sq).Adj u v).card) ⟨_,mem_image_of_mem _ ha⟩
  generalize H.image (swapMap nu) = K at *
  have split := card_filter_add_card_filter_not (s := K) fun v => v = u ∨ (base q sq).Adj u v
  have inD : ∀ v ∈ K.filter (fun v => ¬(v = u ∨ (base q sq).Adj u v)), v ∈ K ∧ v ≠ u ∧ ¬(base q sq).Adj u v := by
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact ⟨a,fun e => b (Or.inl e),fun e => b (Or.inr e)⟩
  set C := K.filter fun v => v = u ∨ (base q sq).Adj u v with hC
  set D := K.filter fun v => ¬(v = u ∨ (base q sq).Adj u v) with hD
  have uC : u ∈ C := mem_filter.mpr ⟨hu,Or.inl rfl⟩
  have CK : C ⊆ K := filter_subset _ _
  have DK : D ⊆ K := filter_subset _ _
  have few : ∀ T ⊆ D, (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬(base q sq).Adj a b) → T.card ≤ s := by
    intro T hT no
    have := par (insert u T) (insert_subset hu (hT.trans DK)) (by
      intro a ha b hb ne
      rcases mem_insert.mp ha with e|ha' <;> rcases mem_insert.mp hb with f|hb'
      · exact (ne (e.trans f.symm)).elim
      · rw [e]
        exact (inD b (hT hb')).2.2
      · rw [f]
        exact fun c => (inD a (hT ha')).2.2 c.symm
      · exact no a ha' b hb' ne)
    rw [card_insert_of_notMem fun m => (inD u (hT m)).2.1 rfl] at this
    omega
  have dc : D.card ≤ s*C.card := cluster_card few fun v hv X hX a => by
    refine (card_le_card fun y hy => ?_).trans (max v (DK hv))
    exact mem_filter.mpr ⟨DK (hX hy),a y hy⟩
  have three : 3 ≤ C.card := by
    by_contra! less
    have := Nat.mul_le_mul_left s (show C.card ≤ 2 by omega)
    omega
  have total := enough (n := e+s+2) dc (by omega)
  obtain ⟨D',sD,cD⟩ := exists_subset_card_eq (show min D.card ((e+s+2)*s/(s+1)) ≤ D.card from min_le_left _ _)
  rw [← cD] at total
  have DK' : D' ⊆ K := sD.trans DK
  -- the pair of the points C, D' and z
  obtain ⟨v,hv,v',hv',vv⟩ := one_lt_card.mp (show 1 < (C.erase u).card by rw [card_erase_of_mem uC]; omega)
  have inC : ∀ {v}, v ∈ C.erase u → (base q sq).Adj u v := fun h =>
    (mem_filter.mp (mem_of_mem_erase h)).2.resolve_left (ne_of_mem_erase h)
  have zC : z ∉ C ∪ D' := fun m => (zH z ((mem_union.mp m).elim (fun h => CK h) fun h => DK' h)).1 rfl
  have sS : insert z (C ∪ D') ⊆ (insert x H).image (swapMap nu) := insert_subset zS ((union_subset CK DK').trans sub)
  have dis : Disjoint C D' := disjoint_left.mpr fun s s1 s2 => (mem_filter.mp (sD s2)).2 (mem_filter.mp s1).2
  have m1 : ∀ {s}, s ∈ C → s ∈ insert z (C ∪ D') := fun h => mem_insert_of_mem (mem_union_left _ h)
  obtain ⟨A,B,G,P,clB,size,ne,g1,gS,gi,gA,_⟩ := place F (S := insert z (C ∪ D')) (fun a ha b hb c hc => clS a (sS ha) b (sS hb) c (sS hc))
    (fun a ha b hb => thS a (sS ha) b (sS hb)) (m1 uC) (m1 (mem_of_mem_erase hv)) (mem_insert_self _ _) (inC hv) (zH u hu).1 (zH u hu).2
  rw [card_insert_of_notMem zC,card_union_of_disjoint dis] at size
  have gD : ∀ y ∈ B.erase 1, G y ∈ D' := by
    intro y hy
    obtain ⟨n,hy⟩ := mem_erase.mp hy
    obtain ⟨a1,a2,a3⟩ := gS y hy
    rcases mem_insert.mp a1 with e|a1
    · exact (n (gi y hy 1 P.one (e.trans g1.symm))).elim
    · rcases mem_union.mp a1 with a1|a1
      · rcases (mem_filter.mp a1).2 with e|e
        · exact (a2 e).elim
        · exact (a3 e).elim
      · exact a1
  have := bound s (by omega) (by omega) A B P ⟨?_,?_,?_,?_⟩ (ne.mp ⟨v',m1 (mem_of_mem_erase hv'),inC hv',Ne.symm vv⟩)
  · omega
  · intro y hy n
    rw [← Bool.not_eq_true,gA y hy 1 P.one n,g1]
    exact (zH _ (DK' (gD y (mem_erase.mpr ⟨n,hy⟩)))).2
  · exact fun x hx y hy z hz => clB x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
  · intro I hI no
    have inj : ∀ y ∈ I, ∀ y' ∈ I, G y = G y' → y = y' := fun y hy y' hy' =>
      gi y (mem_of_mem_erase (hI hy)) y' (mem_of_mem_erase (hI hy'))
    rw [← card_image_of_injOn inj]
    refine few _ (fun g hg => ?_) fun g hg g' hg' n => ?_
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      exact sD (gD y (hI hy))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      obtain ⟨y',hy',rfl⟩ := mem_image.mp hg'
      have d : y ≠ y' := fun f => n (by rw [f])
      rw [← gA y (mem_of_mem_erase (hI hy)) y' (mem_of_mem_erase (hI hy')) d,Bool.not_eq_true]
      exact no y hy y' hy' d
  · refine (card_le_card_of_injOn G gD fun y hy y' hy' e => gi y (mem_of_mem_erase hy) y' (mem_of_mem_erase hy') e).trans ?_
    rw [cD]
    exact min_le_right _ _

end Copies.Wheel
