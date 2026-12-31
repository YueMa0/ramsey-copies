/- The first clique as a largest one.  In a disjoint union of cliques choose the point u in a largest clique; then no other clique has more
   points, and the first clique and a clique of B together are a clique of squares.  Both bounds and the size of the first clique are kept by
   the maps of Moves.lean, so the reduction to a representative with the least key works as before.  This gives the numbers c and e of G(q)
   from the searches of Sized.lean. -/
import RamseyCopies.Sized

namespace Copies.Wheel
open Finset SimpleGraph Search Copies.Double
open scoped Fin.CommRing

variable {q : ℕ} [NeZero q] {sq p h N d T : ℕ} {nu : Fin q} {reps : List ℕ}

/-- Every clique of B has at most m points. -/
def Rooms (sq m : ℕ) (B : Finset (Fin q)) : Prop := ∀ X ⊆ B, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → qr sq (x-y) = true) → X.card ≤ m

omit [NeZero q] in
theorem keep_rooms {φ : Fin q → Fin q} {B : Finset (Fin q)} (s : Same sq φ B) {m : ℕ} (h : Rooms sq m B) : Rooms sq m (B.image φ) := by
  classical
  intro X hX cl
  have back : X ⊆ (B.filter fun x => φ x ∈ X).image φ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hX hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  refine ((card_le_card back).trans card_image_le).trans (h _ (filter_subset _ _) fun x hx y hy n => ?_)
  obtain ⟨x1,x2⟩ := mem_filter.mp hx
  obtain ⟨y1,y2⟩ := mem_filter.mp hy
  rw [← s.1 x x1 y y1]
  exact cl _ x2 _ y2 fun f => n (s.2 x x1 y y1 f)

/-- The property Q, the number of points, and the bound for the cliques. -/
def Whole (sq : ℕ) (Q : Finset (Fin q) → Prop) (b m : ℕ) (B : Finset (Fin q)) : Prop := Q B ∧ B.card = b ∧ Rooms sq m B

omit [NeZero q] in
theorem keep_whole {Q : Finset (Fin q) → Prop} {b m : ℕ} {φ : Fin q → Fin q} {B : Finset (Fin q)} (s : Same sq φ B) (a : Q (B.image φ))
    (h : Whole sq Q b m B) : Whole sq Q b m (B.image φ) :=
  ⟨a,(card_image_of_injOn fun x hx y hy e => s.2 x hx y hy e).trans h.2.1,keep_rooms s h.2.2⟩

/-- A representative with the least key; the clique A2 that contains it has as many points as the given one. -/
theorem find_whole (F : Facts q sq p nu) (c : Circle q sq h N) {Q : Finset (Fin q) → Prop} (K : Keep sq Q) (R : Reps q sq h N T reps)
    {A B : Finset (Fin q)} (P : Pair sq A B) (b : Q B) {m : ℕ} (rm : Rooms sq m B) (ne : A.Nonempty) : ∃ r ∈ reps, ∃ A1 A2 B1, A2 ⊆ A1 ∧
      A2.card = A.card ∧ Pair sq A1 B1 ∧ Whole sq Q B.card m B1 ∧ A.card + B.card ≤ A1.card + B1.card ∧ pt q h r ∈ A2 ∧
      ∀ y, Hit sq (Whole sq Q B.card m) (A.card + B.card) y → key T (pt q h r) ≤ key T y := by
  obtain ⟨r,mr,A1,B1,P1,b1,le,ha,least⟩ := find_rep (n := A.card + B.card) F c (Bp := Whole sq Q B.card m)
    (fun φ B s one e h => keep_whole s (K φ B s one e h.1) h) R P ⟨b,rfl,rm⟩ le_rfl ne
  have big : A.card ≤ A1.card := by
    have := b1.2.1
    omega
  obtain ⟨A2,h1,h2,h3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha) (by simpa using card_pos.mpr ne) big
  exact ⟨r,mr,A1,A2,B1,h2,h3,P1,b1,le,h1 (mem_singleton_self _),least⟩

/-- The bound for the cliques, for the exponents. -/
theorem deg_index (F : Facts q sq p nu) (c : Circle q sq h N) {S : Finset (Fin q)}
    (cl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) {m : ℕ} (rm : Rooms sq m S)
    {X : Finset ℕ} (hX : ∀ i ∈ X, i < N ∧ pt q h i ∈ S) (inj : ∀ i ∈ X, ∀ j ∈ X, pt q h i = pt q h j → i = j) : Deg N (Js q sq h N) m X := by
  classical
  intro a ha
  have cx := clu_index F c cl hX inj
  have nn : a ∉ X.filter (· ∈ spin N a (Js q sq h N)) := fun m => by
    have := (mem_filter.mp m).2
    rw [c.near F (hX a ha).1 (hX a ha).1,sub_self,F.zero] at this
    cases this
  rw [← card_insert_of_notMem nn]
  have sub : insert a (X.filter (· ∈ spin N a (Js q sq h N))) ⊆ X := insert_subset ha (filter_subset _ _)
  rw [← card_image_of_injOn (f := pt q h) fun x hx y hy e => inj x (sub hx) y (sub hy) e]
  refine rm _ (fun x hx => ?_) (fun x hx y hy n => ?_)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hX i (sub hi)).2
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have ij : i ≠ j := fun f => n (by rw [f])
    have back : ∀ {i}, i ∈ X → i ∈ spin N a (Js q sq h N) → a ∈ spin N i (Js q sq h N) := fun {i} hi m =>
      (c.near F (hX i hi).1 (hX a ha).1).mpr ((sym_sq F _ _).trans ((c.near F (hX a ha).1 (hX i hi).1).mp m))
    have near : j ∈ spin N i (Js q sq h N) := by
      rcases mem_insert.mp hi with e|hi' <;> rcases mem_insert.mp hj with f|hj'
      · exact (ij (e.trans f.symm)).elim
      · rw [e]
        exact (mem_filter.mp hj').2
      · rw [f]
        exact back (sub hi) (mem_filter.mp hi').2
      · exact cx i (sub hi) a ha j (sub hj) ij (back (sub hi) (mem_filter.mp hi').2) (mem_filter.mp hj').2
    exact (sym_sq F _ _).trans ((c.near F (hX i (sub hi)).1 (hX j (sub hj)).1).mp near)

/-- The pairs with a point in A, where B is a disjoint union of cliques that are not larger than the first one. -/
theorem tri_room (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) (R : Reps q sq h N T reps) {k w g : ℕ} (hg : g = k+3)
    (dead : ∀ r ∈ reps, DeadK d N (Js q sq h N) (Is q sq h N T r) (With0 N (Js q sq h N) w g) k (wA q sq h N d T r,wB q sq h N d T r) 0)
    {A B : Finset (Fin q)} (P : Pair sq A B)
    (cl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true)
    (rm : Rooms sq (min (A.card+2) (w-(A.card+2))) B) (ne : A.Nonempty) (small : A.card + 2 ≤ g) : A.card + B.card < k+2 := by
  classical
  by_contra! big
  let Q : Finset (Fin q) → Prop := fun B =>
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true
  have K0 : ∀ (φ : Fin q → Fin q) (B : Finset (Fin q)), Same sq φ B → Q B → Q (B.image φ) := by
    intro φ B s cl x hx y hy z hz ne a b
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    rw [s.1 x hx' y hy'] at a
    rw [s.1 y hy' z hz'] at b
    rw [s.1 x hx' z hz']
    exact cl x hx' y hy' z hz' (fun e => ne (by rw [e])) a b
  obtain ⟨r,mr,A1,A2,B1,sub,size,P1,b1,le,ha,least⟩ := find_whole F c (Q := Q) (fun φ B s _ _ => K0 φ B s) R P cl rm ne
  have K : ∀ (φ : Fin q → Fin q) (X : Finset (Fin q)), Same sq φ X → Whole sq Q B.card (min (A.card+2) (w-(A.card+2))) X →
      Whole sq Q B.card (min (A.card+2) (w-(A.card+2))) (X.image φ) := fun φ X s h => keep_whole s (K0 φ X s h.1) h
  have K1 : Keep sq (Whole sq Q B.card (min (A.card+2) (w-(A.card+2)))) := fun φ B s _ _ => K φ B s
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨ca,ia,ja⟩ := hf (A2.erase (pt q h r)) fun x hx => P1.a1 x (sub (mem_of_mem_erase hx))
  obtain ⟨cb,ib,jb⟩ := hf (B1.erase 1) fun x hx => P1.b1 x (mem_of_mem_erase hx)
  have hd : 0 < d := by omega
  have ia' : ∀ i ∈ f (A2.erase (pt q h r)), i < N ∧ pt q h i ∈ A1 := fun i hi => ⟨(ia i hi).1,sub (mem_of_mem_erase (ia i hi).2)⟩
  have ib' : ∀ i ∈ f (B1.erase 1), i < N ∧ pt q h i ∈ B1 := fun i hi => ⟨(ib i hi).1,mem_of_mem_erase (ib i hi).2⟩
  have i0 : ∀ i ∈ insert 0 (f (B1.erase 1)), i < N ∧ pt q h i ∈ B1 := by
    intro i hi
    rcases mem_insert.mp hi with e|hi
    · rw [e,pt_zero]
      exact ⟨c.pos,P1.one⟩
    · exact ib' i hi
  have j0 : ∀ i ∈ insert 0 (f (B1.erase 1)), ∀ j ∈ insert 0 (f (B1.erase 1)), pt q h i = pt q h j → i = j := by
    intro i hi j hj e
    rcases mem_insert.mp hi with e1|hi <;> rcases mem_insert.mp hj with e2|hj
    · rw [e1,e2]
    · rw [e1,pt_zero] at e
      exact (ne_of_mem_erase (ib j hj).2 e.symm).elim
    · rw [e2,pt_zero] at e
      exact (ne_of_mem_erase (ib i hi).2 e).elim
    · exact jb i hi j hj e
  have a0 := card_pos.mpr ne
  have b0 := card_pos.mpr ⟨_,P1.one⟩
  have b2 := b1.2.1
  rw [card_erase_of_mem ha] at ca
  rw [card_erase_of_mem P1.one] at cb
  have := dead r mr (f (A2.erase (pt q h r))) (f (B1.erase 1)) (cl_index F c P1.aa ia' ja)
    (fun i hi j hj => by
      obtain ⟨iN,hx⟩ := ia' i hi
      obtain ⟨jN,hy⟩ := ib' j hj
      have m := (c.near F iN jN).mpr ((sym_sq F _ _).trans (P1.ab _ hx _ hy))
      rw [mem_spin (J := Js q sq h N) (filter_subset _ _) iN jN] at m
      rw [mem_spin (Is_sub r) iN jN]
      obtain ⟨m1,m2⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨m1,?_⟩
      have e : pt q h ((j+(N-i)) % N) * pt q h i = pt q h j := by
        rw [c.mod,pt_mul,show j+(N-i)+i = j+N*1 by omega,← c.mod,Nat.add_mul_mod_self_left,c.mod]
      have H := (hit_div F K P1 b1 le hx hy (c.rcp' F (P1.b1 _ hy))).turn F K1 (y := pt q h ((j+(N-i)) % N)) (by
        calc pt q h ((j+(N-i)) % N) * (rcp (pt q h j) * pt q h i) = rcp (pt q h j) * (pt q h ((j+(N-i)) % N) * pt q h i) := by ring
          _ = 1 := by rw [e]; exact c.rcp' F (P1.b1 _ hy))
      rw [m2,Nat.ble_eq.mpr (least _ H)]
      rfl)
    (by
      refine ⟨fun m => (ne_of_mem_erase (ib 0 m).2) (pt_zero (q := q) (h := h)),clu_index F c b1.1 i0 j0,?_⟩
      have e : room w g (k - (f (A2.erase (pt q h r))).card) = min (A.card+2) (w-(A.card+2)) := by
        rw [room_min,show g - (k - (f (A2.erase (pt q h r))).card) = A.card+2 by omega]
      rw [e]
      exact deg_index F c b1.1 b1.2.2 i0 j0)
    (fun i hi => ⟨(ia i hi).1,Nat.zero_le _,start_a F c hd K1 P1 b1 le (sub ha) least (ia i hi).1 (ia' i hi).2 (ne_of_mem_erase (ia i hi).2)⟩)
    (fun j hj => by
      obtain ⟨jN,hy⟩ := ib' j hj
      refine ⟨jN,mk_bit hd jN ?_⟩
      change (!(Nat.beq j 0) && (qr sq (pt q h r - pt q h j) && Nat.ble (key T (pt q h r)) (key T (rcp (pt q h j) * pt q h r)))) = true
      rw [pt_ne (ne_of_mem_erase (ib j hj).2),P1.ab _ (sub ha) _ hy,
        Nat.ble_eq.mpr (least _ (hit_div F K P1 b1 le (sub ha) hy (c.rcp' F (P1.b1 _ hy))))]
      rfl)
  omega

/-- The pairs with a point in A, where 1 is a clique of its own in B and there are at most s further cliques, not larger than the first one. -/
theorem iso_room (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) (R : Reps q sq h N T reps) {k w g s : ℕ} (hg : g = k+3)
    (dead : ∀ r ∈ reps, DeadK d N (Js q sq h N) (Js q sq h N) (Isolated N (Js q sq h N) s w g) k (wA q sq h N d T r,wE q sq h N d r) 0)
    {A B : Finset (Fin q)} (P : Pair sq A B) (b : Alone sq s B.card B)
    (rm : Rooms sq (min (A.card+2) (w-(A.card+2))) B) (ne : A.Nonempty) (small : A.card + 2 ≤ g) : A.card + B.card < k+2 := by
  classical
  by_contra! big
  obtain ⟨r,mr,A1,A2,B1,sub,size,P1,b1,le,ha,least⟩ := find_whole F c (keep_alone s B.card) R P b rm ne
  have K : Keep sq (Whole sq (Alone sq s B.card) B.card (min (A.card+2) (w-(A.card+2)))) := fun φ X s' one e h =>
    keep_whole s' (keep_alone (q := q) (sq := sq) s B.card φ X s' one e h.1) h
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨ca,ia,ja⟩ := hf (A2.erase (pt q h r)) fun x hx => P1.a1 x (sub (mem_of_mem_erase hx))
  obtain ⟨cb,ib,jb⟩ := hf (B1.erase 1) fun x hx => P1.b1 x (mem_of_mem_erase hx)
  have hd : 0 < d := by omega
  have ia' : ∀ i ∈ f (A2.erase (pt q h r)), i < N ∧ pt q h i ∈ A1 := fun i hi => ⟨(ia i hi).1,sub (mem_of_mem_erase (ia i hi).2)⟩
  have a0 := card_pos.mpr ne
  have b0 := card_pos.mpr ⟨_,P1.one⟩
  have b2 := b1.2.1
  obtain ⟨iso,cl,few,_⟩ := b1.1
  rw [card_erase_of_mem ha] at ca
  rw [card_erase_of_mem P1.one] at cb
  have := dead r mr (f (A2.erase (pt q h r))) (f (B1.erase 1)) (cl_index F c P1.aa ia' ja)
    (fun i hi j hj => (c.near F (ia i hi).1 (ib j hj).1).mpr
      ((sym_sq F _ _).trans (P1.ab _ (ia' i hi).2 _ (mem_of_mem_erase (ib j hj).2))))
    (by
      refine ⟨clu_index F c cl ib jb,fun I hI no => ?_,?_⟩
      · have := few (I.image (pt q h)) (fun x hx => by
            obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
            exact (ib i (hI hi)).2) (fun x hx y hy n => by
            obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
            obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
            have := no j hj i hi fun f => n (by rw [f])
            rwa [c.near F (ib j (hI hj)).1 (ib i (hI hi)).1,Bool.not_eq_true] at this)
        rwa [card_image_of_injOn fun i hi j hj e => jb i (hI hi) j (hI hj) e] at this
      · have e : room w g (k - (f (A2.erase (pt q h r))).card) = min (A.card+2) (w-(A.card+2)) := by
          rw [room_min,show g - (k - (f (A2.erase (pt q h r))).card) = A.card+2 by omega]
        rw [e]
        exact deg_index F c cl (fun X hX => b1.2.2 X (hX.trans (erase_subset _ _))) ib jb)
    (fun i hi => ⟨(ia i hi).1,Nat.zero_le _,start_a F c hd K P1 b1 le (sub ha) least (ia i hi).1 (ia' i hi).2 (ne_of_mem_erase (ia i hi).2)⟩)
    (fun j hj => by
      obtain ⟨jN,m⟩ := ib j hj
      refine ⟨jN,mk_bit hd jN ?_⟩
      change (!(Nat.beq j 0) && (qr sq (pt q h r - pt q h j) && !(qr sq (pt q h j - 1)))) = true
      rw [pt_ne (ne_of_mem_erase m),P1.ab _ (sub ha) _ (mem_of_mem_erase m),iso _ (mem_of_mem_erase m) (ne_of_mem_erase m)]
      rfl)
  omega

/-! ### The base graph -/

/-- The first clique and a clique of B are together a clique of squares. -/
theorem union_room (F : Facts q sq p nu) {w : ℕ}
    (bd : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2)
    {A B : Finset (Fin q)} (P : Pair sq A B) {X : Finset (Fin q)} (hX : X ⊆ B) (cl : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → qr sq (x-y) = true) :
    A.card + X.card ≤ w-2 := by
  classical
  have dis : Disjoint A X := disjoint_left.mpr fun x a b => by
    have := P.ab x a x (hX b)
    rw [sub_self,F.zero] at this
    cases this
  rw [← card_union_of_disjoint dis]
  refine bd _ (fun x hx => ?_) (fun x hx y hy ne => ?_)
  · rcases mem_union.mp hx with h|h
    · exact P.a1 x h
    · exact P.b1 x (hX h)
  · rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with h'|h'
    · exact P.aa x h y h' ne
    · exact P.ab x h y (hX h')
    · rw [sym_sq F]
      exact P.ab y h' x (hX h)
    · exact cl x h y h' ne

/-- The largest induced disjoint union of cliques: with a triangle, where the first clique is a largest one, or with points and pairs only. -/
theorem cluster_rooms (F : Facts q sq p nu) {w c : ℕ} (cw : CliqueLe q sq w) (wc : w < c) (three : 3 ≤ c)
    (bd : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2)
    (tri : ∀ A B : Finset (Fin q), Pair sq A B →
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) →
      Rooms sq (min (A.card+2) (w-(A.card+2))) B → A.Nonempty → A.card + B.card < c-3+2)
    (pairs : ∀ B : Finset (Fin q), Pair sq ∅ B → (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, qr sq (y-x) = true → qr sq (z-x) = true → y = z) →
      ∀ x ∈ B, qr sq (x-1) = true → B.card < c-3+2) : ClusterLe q sq c := by
  classical
  intro S cl
  by_contra! big
  have thin := cluster_thin F cl (by omega)
  by_cases t : ∃ u ∈ S, ∃ v ∈ S, ∃ a ∈ S, (base q sq).Adj u v ∧ (base q sq).Adj u a ∧ a ≠ v
  · obtain ⟨u1,hu1,v1,hv1,a1,ha1,uv1,ua1,av1⟩ := t
    -- a point u of a largest clique
    obtain ⟨u,hu,max⟩ := S.exists_max_image (fun u => (S.filter fun v => v = u ∨ (base q sq).Adj u v).card) ⟨u1,hu1⟩
    have k3 : 2 < (S.filter fun v => v = u1 ∨ (base q sq).Adj u1 v).card := two_lt_card.mpr
      ⟨u1,mem_filter.mpr ⟨hu1,Or.inl rfl⟩,v1,mem_filter.mpr ⟨hv1,Or.inr uv1⟩,a1,mem_filter.mpr ⟨ha1,Or.inr ua1⟩,uv1.ne,ua1.ne,av1.symm⟩
    have k4 := max u1 hu1
    obtain ⟨v,hv,a,ha,va⟩ := one_lt_card.mp (show 1 < ((S.filter fun v => v = u ∨ (base q sq).Adj u v).erase u).card by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hu,Or.inl rfl⟩)]
      omega)
    have inC : ∀ {v}, v ∈ (S.filter fun v => v = u ∨ (base q sq).Adj u v).erase u → v ∈ S ∧ (base q sq).Adj u v := fun h =>
      ⟨(mem_filter.mp (mem_of_mem_erase h)).1,(mem_filter.mp (mem_of_mem_erase h)).2.resolve_left (ne_of_mem_erase h)⟩
    obtain ⟨hv,uv⟩ := inC hv
    obtain ⟨ha,ua⟩ := inC ha
    obtain ⟨z,hz,uz,no⟩ : ∃ z ∈ S, u ≠ z ∧ ¬(base q sq).Adj u z := by
      by_contra! all
      have := cw S fun x hx y hy ne => by
        by_cases a : u = x
        · exact a ▸ all y hy (by rwa [a])
        · by_cases b : u = y
          · exact b ▸ (all x hx a).symm
          · exact cl x hx u hu y hy ne (all x hx a).symm (all y hy b)
      omega
    obtain ⟨A,B,G,P,clB,size,ne,_,gS,gi,gA,_⟩ := place F cl thin hu hv hz uv uz no
    have split := card_filter_add_card_filter_not (s := S) fun v => v = u ∨ (base q sq).Adj u v
    have others : B.card ≤ (S.filter fun v => ¬(v = u ∨ (base q sq).Adj u v)).card := card_le_card_of_injOn G
      (fun y hy => mem_filter.mpr ⟨(gS y hy).1,fun h => h.elim (gS y hy).2.1 (gS y hy).2.2⟩) fun y hy y' hy' e => gi y hy y' hy' e
    have rm : Rooms sq (min (A.card+2) (w-(A.card+2))) B := fun X hX cx => le_min
      (by
        rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
        · simp
        have one : X.card ≤ (S.filter fun v => v = G x ∨ (base q sq).Adj (G x) v).card := card_le_card_of_injOn G
          (fun y hy => mem_filter.mpr ⟨(gS y (hX hy)).1,by
            by_cases e : y = x
            · exact Or.inl (by rw [e])
            · exact Or.inr ((gA x (hX hx) y (hX hy) (Ne.symm e)).mp (cx x hx y hy (Ne.symm e)))⟩)
          fun y hy y' hy' e => gi y (hX hy) y' (hX hy') e
        have := max (G x) (gS x (hX hx)).1
        omega)
      (by
        have := union_room F bd P hX cx
        have := card_pos.mpr (ne.mp ⟨a,ha,ua,Ne.symm va⟩)
        omega)
    have := tri A B P clB rm (ne.mp ⟨a,ha,ua,Ne.symm va⟩)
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

/-- The excess, from one search for every number s+1 ≥ 3 of parts with s+e+3 ≤ c.  Two parts need no search: two cliques of a disjoint union
have together at most w points.  The antipode of x may be left out of H when w = e+2. -/
theorem excess_rooms (F : Facts q sq p nu) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c) (e2 : c ≤ 2*e+2)
    (bd : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2)
    (bound : ∀ s, 2 ≤ s → s+e+3 ≤ c → ∀ A B : Finset (Fin q), Pair sq A B → Alone sq s B.card B →
      Rooms sq (min (A.card+2) (w-(A.card+2))) B → A.Nonempty → A.card + B.card < e+s-1+2)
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
  -- the pair of the points of K and z
  obtain ⟨v,hv,v',hv',vv⟩ := one_lt_card.mp (show 1 < (C.erase u).card by rw [card_erase_of_mem uC]; omega)
  have inC : ∀ {v}, v ∈ C.erase u → (base q sq).Adj u v := fun h =>
    (mem_filter.mp (mem_of_mem_erase h)).2.resolve_left (ne_of_mem_erase h)
  have zK : z ∉ K := fun m => (zH z m).1 rfl
  have sS : insert z K ⊆ (insert x H).image (swapMap nu) := insert_subset zS sub
  have m1 : ∀ {s}, s ∈ C → s ∈ insert z K := fun h => mem_insert_of_mem (CK h)
  obtain ⟨A,B,G,P,clB,size,ne,g1,gS,gi,gA,_⟩ := place F (S := insert z K) (fun a ha b hb c hc => clS a (sS ha) b (sS hb) c (sS hc))
    (fun a ha b hb => thS a (sS ha) b (sS hb)) (m1 uC) (m1 (mem_of_mem_erase hv)) (mem_insert_self _ _) (inC hv) (zH u hu).1 (zH u hu).2
  rw [card_insert_of_notMem zK] at size
  have gD : ∀ y ∈ B.erase 1, G y ∈ D := by
    intro y hy
    obtain ⟨n,hy⟩ := mem_erase.mp hy
    obtain ⟨a1,a2,a3⟩ := gS y hy
    rcases mem_insert.mp a1 with e|a1
    · exact (n (gi y hy 1 P.one (e.trans g1.symm))).elim
    · exact mem_filter.mpr ⟨a1,fun h => h.elim a2 a3⟩
  have others : (B.erase 1).card ≤ D.card := card_le_card_of_injOn G gD fun y hy y' hy' e =>
    gi y (mem_of_mem_erase hy) y' (mem_of_mem_erase hy') e
  have b0 := card_erase_of_mem P.one
  have b1 := card_pos.mpr ⟨_,P.one⟩
  have ne' : A.Nonempty := ne.mp ⟨v',m1 (mem_of_mem_erase hv'),inC hv',Ne.symm vv⟩
  have a0 := card_pos.mpr ne'
  have iso : ∀ y ∈ B, y ≠ 1 → qr sq (y-1) = false := by
    intro y hy n
    rw [← Bool.not_eq_true,gA y hy 1 P.one n,g1]
    exact (zH _ (DK (gD y (mem_erase.mpr ⟨n,hy⟩)))).2
  have few' : ∀ I ⊆ B.erase 1, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → qr sq (x-y) = false) → I.card ≤ s := by
    intro I hI no
    have inj : ∀ y ∈ I, ∀ y' ∈ I, G y = G y' → y = y' := fun y hy y' hy' =>
      gi y (mem_of_mem_erase (hI hy)) y' (mem_of_mem_erase (hI hy'))
    rw [← card_image_of_injOn inj]
    refine few _ (fun g hg => ?_) fun g hg g' hg' n => ?_
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      exact gD y (hI hy)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      obtain ⟨y',hy',rfl⟩ := mem_image.mp hg'
      have d : y ≠ y' := fun f => n (by rw [f])
      rw [← gA y (mem_of_mem_erase (hI hy)) y' (mem_of_mem_erase (hI hy')) d,Bool.not_eq_true]
      exact no y hy y' hy' d
  rcases Nat.lt_or_ge s 2 with s1|s2
  · -- two parts: the points of B apart from 1 are a clique
    have := union_room F bd P (erase_subset 1 B) fun x hx y hy n => by
      by_contra no
      rw [Bool.not_eq_true] at no
      have := few' {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) fun a ha b hb ne => by
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · exact (ne rfl).elim
        · exact no
        · rw [sym_sq F]
          exact no
        · exact (ne rfl).elim
      rw [card_pair n] at this
      omega
    omega
  have rm : Rooms sq (min (A.card+2) (w-(A.card+2))) B := fun X hX cx => le_min
    (by
      rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · simp
      by_cases o : 1 ∈ X
      · have : X ⊆ {1} := fun y hy => by
          by_contra n
          have n : y ≠ 1 := fun e => n (mem_singleton.mpr e)
          have := cx y hy 1 o n
          rw [iso y (hX hy) n] at this
          cases this
        have := card_le_card this
        rw [card_singleton] at this
        omega
      have hX' : X ⊆ B.erase 1 := fun y hy => mem_erase.mpr ⟨fun e => o (e ▸ hy),hX hy⟩
      have one : X.card ≤ (K.filter fun v => v = G x ∨ (base q sq).Adj (G x) v).card := card_le_card_of_injOn G
        (fun y hy => mem_filter.mpr ⟨DK (gD y (hX' hy)),by
          by_cases e : y = x
          · exact Or.inl (by rw [e])
          · exact Or.inr ((gA x (hX hx) y (hX hy) (Ne.symm e)).mp (cx x hx y hy (Ne.symm e)))⟩)
        fun y hy y' hy' e => gi y (hX hy) y' (hX hy') e
      have := max (G x) (DK (gD x (hX' hx)))
      omega)
    (by
      have := union_room F bd P hX cx
      omega)
  have := bound s s2 (by omega) A B P
    ⟨iso,fun x hx y hy z hz => clB x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z (mem_of_mem_erase hz),few',card_le_card (erase_subset _ _)⟩ rm ne'
  omega

end Copies.Wheel
