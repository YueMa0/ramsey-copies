/- The first search when the condition on the second set B depends on the size of the first clique, that is, on the number k of points
   that are still needed.  The first clique is a largest one: with a points in it, every clique of B has at most `room` = min(a, w-a)
   points.  The second search is `seek`, with the clique of the point 1 as its first clique, or without a clique at the start. -/
import RamseyCopies.Stages
import RamseyCopies.Jobs

namespace Copies.Wheel
open Finset Search

variable {d N : ℕ} {J I : Finset ℕ} {M w t : ℕ} {Bs : ℕ → Finset ℕ → Prop} {e : ℕ → ℕ → ℕ → Bool}

/-- The search e finds every set B with the property Bs(k) when k points are needed. -/
def EndK (d N : ℕ) (Bs : ℕ → Finset ℕ → Prop) (e : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ k T B n, 1 ≤ k → T ⊆ range N → B ⊆ T → Bs k B → T.card ≤ n → k ≤ B.card → e k (word d T) n = false

theorem erase_need {A : Finset ℕ} {x k : ℕ} (hx : x ∈ A) : k - (A.erase x).card = k+1 - A.card := by
  rw [card_erase_of_mem hx]
  have := card_pos.mpr ⟨x,hx⟩
  omega

theorem fph_sized (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) (E : EndK d N Bs e) :
    ∀ k P Y A B n, P ⊆ range N → Y ⊆ range N → A ⊆ P → B ⊆ Y → Cl N J A → (∀ a ∈ A, ∀ b ∈ B, b ∈ spin N a I) → Bs (k - A.card) B →
    P.card + Y.card ≤ n → k ≤ A.card + B.card → fph (word d J) (word d I) M w t e k (word d P) (word d Y) n = false := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro P Y A B n hP hY hA hB cl far bs hn hk
    rw [fph_succ]
    refine loop_ok (k := k) c.hd (range N) A B.card Y.card (card_le_card hB) (by omega) ?_ ?_ t P n hP hA hn
    · intro x hx X hX hA' n' _
      change fph (word d J) (word d I) M w t e k (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
        (Nat.land (word d Y) (Nat.mod (Nat.mul (word d I) (2^(d*x))) M))
        (Nat.mod (Nat.add (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
          (Nat.land (word d Y) (Nat.mod (Nat.mul (word d I) (2^(d*x))) M))) w) = false
      have s1 : X ∩ spin N x J ⊆ range N := inter_subset_left.trans hX
      have s2 : Y ∩ spin N x I ⊆ range N := inter_subset_left.trans hY
      have q : Nat.mod (Nat.add (word d (X ∩ spin N x J)) (word d (Y ∩ spin N x I))) w = (X ∩ spin N x J).card + (Y ∩ spin N x I).card := by
        rw [hw]
        exact count2 _ _ (c.count s1 s2)
      rw [c.turn hM c.sub,c.turn hM hI,word_land c.hd,word_land c.hd,q]
      refine ih _ _ (A.erase x) B _ s1 s2 ?_ ?_ (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
        (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) (by rwa [erase_need hx]) le_rfl ?_
      · intro i hi
        exact mem_inter.mpr ⟨hA' hi,cl x hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm⟩
      · intro b hb
        exact mem_inter.mpr ⟨hB hb,far x hx b hb⟩
      · rw [card_erase_of_mem hx]
        have := card_pos.mpr ⟨x,hx⟩
        omega
    · intro z n' hn'
      rw [z,card_empty] at hk bs
      exact E (k+1) Y B n' (by omega) hY hB bs hn' (by omega)

/-- In the state s there is no solution with k points whose points in A are all at least lo. -/
def DeadK (d N : ℕ) (J I : Finset ℕ) (Bs : ℕ → Finset ℕ → Prop) (k : ℕ) (s : ℕ × ℕ) (lo : ℕ) : Prop :=
  ∀ A B : Finset ℕ, Cl N J A → (∀ a ∈ A, ∀ b ∈ B, b ∈ spin N a I) → Bs (k - A.card) B →
    (∀ a ∈ A, a < N ∧ lo ≤ a ∧ s.1.testBit (d*a) = true) → (∀ b ∈ B, b < N ∧ s.2.testBit (d*b) = true) → A.card + B.card < k

/-- A range of first points. -/
theorem DeadK.part (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) (E : EndK d N Bs e) {k lo m : ℕ} {s : ℕ × ℕ}
    (h : Wheel.part d (word d J) (word d I) M w t e k s lo m = true) (r : DeadK d N J I Bs (k+1) s (lo+m)) : DeadK d N J I Bs (k+1) s lo := by
  intro A B cl far bs hA hB
  by_cases ex : ∃ a ∈ A, a < lo+m
  · obtain ⟨a,ha,lt⟩ := ex
    have ne : A.Nonempty := ⟨a,ha⟩
    have hx := A.min'_mem ne
    have least : ∀ i ∈ A, A.min' ne ≤ i := fun i hi => A.min'_le i hi
    obtain ⟨_,x1,x2⟩ := hA _ hx
    have yes := part_ok m h (A.min' ne) x1 (lt_of_le_of_lt (least a ha) lt) x2
    obtain ⟨S,sN,e1,s1⟩ := go_fst c hM (word d I) s (A.min' ne)
    obtain ⟨T,tN,e2,t1⟩ := go_snd c hM hI (word d J) s (A.min' ne)
    have q : Nat.mod (Nat.add (word d S) (word d T)) w = S.card + T.card := by
      rw [hw]
      exact count2 _ _ (c.count sN tN)
    rw [e1,e2,q] at yes
    by_contra big
    have no := fph_sized (t := t) c hM hw hI E k S T (A.erase (A.min' ne)) B _ sN tN
      (fun i hi => s1 i (lt_of_le_of_ne (least i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm) (hA i (mem_of_mem_erase hi)).2.2
        (cl _ hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm))
      (fun b hb => t1 b (hB b hb).2 (far _ hx b hb)) (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
      (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) (by rwa [erase_need hx]) le_rfl
      (by
        rw [card_erase_of_mem hx]
        have := card_pos.mpr ne
        omega)
    rw [no] at yes
    cases yes
  · push Not at ex
    exact r A B cl far bs (fun a ha => ⟨(hA a ha).1,ex a ha,(hA a ha).2.2⟩) hB

/-- One first point, from its own state. -/
theorem DeadK.point (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hI : I ⊆ range N) {k x : ℕ} {s : ℕ × ℕ}
    (h : DeadK d N J I Bs k (go d (word d J) (word d I) M s x) 0) (r : DeadK d N J I Bs (k+1) s (x+1)) : DeadK d N J I Bs (k+1) s x := by
  intro A B cl far bs hA hB
  by_cases hx : x ∈ A
  · obtain ⟨S,_,e1,s1⟩ := go_fst c hM (word d I) s x
    obtain ⟨T,_,e2,t1⟩ := go_snd c hM hI (word d J) s x
    have := h (A.erase x) B (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
      (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) (by rwa [erase_need hx])
      (fun a ha => by
        obtain ⟨a1,a2,a3⟩ := hA a (mem_of_mem_erase ha)
        refine ⟨a1,Nat.zero_le _,?_⟩
        rw [e1,word_digit c.hd]
        exact decide_eq_true (s1 a (lt_of_le_of_ne a2 (ne_of_mem_erase ha).symm) a3 (cl x hx a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm)))
      (fun b hb => by
        refine ⟨(hB b hb).1,?_⟩
        rw [e2,word_digit c.hd]
        exact decide_eq_true (t1 b (hB b hb).2 (far x hx b hb)))
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x,hx⟩
    omega
  · refine r A B cl far bs (fun a ha => ⟨(hA a ha).1,?_,(hA a ha).2.2⟩) hB
    have := (hA a ha).2.1
    have : x ≠ a := fun e => hx (e ▸ ha)
    omega

/-- When A is complete, only B is left. -/
theorem DeadK.done {k : ℕ} {s : ℕ × ℕ} (h : ∀ B : Finset ℕ, Bs k B → (∀ b ∈ B, b < N ∧ s.2.testBit (d*b) = true) → B.card < k) :
    DeadK d N J I Bs k s N := by
  intro A B _ _ bs hA hB
  have none : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
    have := hA a ha
    omega
  rw [none,card_empty] at bs ⊢
  rw [zero_add]
  exact h B bs hB

/-- No first point is left: the second search. -/
theorem DeadK.last (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (E : EndK d N Bs e) {k : ℕ} {s : ℕ × ℕ}
    (h : Wheel.last M w e (k+1) s.2 = true) : DeadK d N J I Bs (k+1) s N := by
  refine DeadK.done fun B bs hB => ?_
  by_contra big
  have f : Wheel.last M w e (k+1) s.2 = e (k+1) (Nat.land s.2 (Nat.div M w)) (Nat.mod (Nat.land s.2 (Nat.div M w)) w) := rfl
  rw [f,full_word c hM hw,land_word c.hd] at h
  have sN : ((range N).filter fun i => s.2.testBit (d*i) = true) ⊆ range N := filter_subset _ _
  rw [E (k+1) _ B _ (by omega) sN (fun b hb => mem_filter.mpr ⟨mem_range.mpr (hB b hb).1,(hB b hb).2⟩) bs ?_ (by omega)] at h
  · cases h
  · rw [hw]
    exact (Wheel.count1 _ (by have := c.count sN (empty_subset _); simpa using this)).ge

/-! ### Jobs -/

variable {b : Job} {k lo m x : ℕ} {path : List ℕ}

/-- What is known about a job whose condition depends on k. -/
structure Job.Fit (d N : ℕ) (J I : Finset ℕ) (Bs : ℕ → Finset ℕ → Prop) (b : Job) : Prop where
  ctx : Ctx d N J
  sub : I ⊆ range N
  jw : b.j = word d J
  iw : b.i = word d I
  e : EndK d N Bs b.e

/-- After the path there is no solution with k further points whose points in A are all at least lo. -/
def Job.DeadK (d N : ℕ) (J I : Finset ℕ) (Bs : ℕ → Finset ℕ → Prop) (b : Job) (k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  Wheel.DeadK d N J I Bs k (b.state d N path) lo

theorem Job.Fit.cut (g : b.Fit d N J I Bs) (h : b.cut d N k path lo m = true) (r : b.DeadK d N J I Bs (k+1) path (lo+m)) :
    b.DeadK d N J I Bs (k+1) path lo := by
  unfold Job.cut at h
  rw [g.jw,g.iw] at h
  exact Wheel.DeadK.part g.ctx rfl rfl g.sub g.e h r

theorem Job.Fit.point (g : b.Fit d N J I Bs) (h : b.DeadK d N J I Bs k (path ++ [x]) 0) (r : b.DeadK d N J I Bs (k+1) path (x+1)) :
    b.DeadK d N J I Bs (k+1) path x := by
  unfold Job.DeadK Job.state at h
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at h
  change Wheel.DeadK d N J I Bs k (go d b.j b.i (2^(d*N)-1) (b.state d N path) x) 0 at h
  rw [g.jw,g.iw] at h
  exact Wheel.DeadK.point g.ctx rfl g.sub h r

theorem Job.Fit.stop (g : b.Fit d N J I Bs) (h : b.stop d N (k+1) path = true) : b.DeadK d N J I Bs (k+1) path N :=
  Wheel.DeadK.last g.ctx rfl rfl g.e h

/-! ### The conditions on B, and the second searches -/

/-- The number of points that a clique of B can have when g-k points belong to the first clique, a largest one. -/
noncomputable def room (w g k : ℕ) : ℕ := (fun a : ℕ => Bool.rec (Nat.sub w a) a (Nat.ble a (Nat.sub w a))) (Nat.sub g k)

theorem room_min (w g k : ℕ) : room w g k = min (g-k) (w-(g-k)) := by
  change (Bool.rec (w-(g-k)) (g-k) (Nat.ble (g-k) (w-(g-k))) : ℕ) = _
  cases e : Nat.ble (g-k) (w-(g-k))
  · rw [← Bool.not_eq_true,Nat.ble_eq] at e
    change w-(g-k) = _
    exact (min_eq_right (by omega)).symm
  · change g-k = _
    exact (min_eq_left (Nat.ble_eq.mp e)).symm

variable {g : ℕ}

theorem room_le : room w g k ≤ w := by
  rw [room_min]
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

/-- Every point of B is joined to less than m points of B. -/
def Deg (N : ℕ) (J : Finset ℕ) (m : ℕ) (B : Finset ℕ) : Prop := ∀ a ∈ B, (B.filter (· ∈ spin N a J)).card + 1 ≤ m

/-- B and the point 0 are together a disjoint union of cliques. -/
def With0 (N : ℕ) (J : Finset ℕ) (w g k : ℕ) (B : Finset ℕ) : Prop := 0 ∉ B ∧ Clu N J (insert 0 B) ∧ Deg N J (room w g k) (insert 0 B)

/-- B is a disjoint union of at most s cliques, each with at most `room` points. -/
def Isolated (N : ℕ) (J : Finset ℕ) (s w g k : ℕ) (B : Finset ℕ) : Prop := Clu N J B ∧ Few N J s B ∧ Deg N J (room w g k) B

theorem few_all {B : Finset ℕ} (h : B ⊆ range N) : Few N J N B := fun _ hT _ => card_range (hT.trans h)

theorem Deg.rest {p s : ℕ} {B : Finset ℕ} (cl : Clu N J B) (few : Few N J s B) (deg : Deg N J (p+1) B) : Rest N J J p s B :=
  ⟨cl,fun _ _ _ _ h => h,fun a ha => by have := deg a ha; omega,few⟩

/-- At most s cliques with at most p+1 points each. -/
theorem Rest.size {p : ℕ} (c : Ctx d N J) : ∀ s (B : Finset ℕ), B ⊆ range N → Rest N J I p s B → B.card ≤ s*(p+1) := by
  intro s
  induction s with
  | zero => intro B _ h; rw [h.none]; simp
  | succ s ih =>
    intro B hB h
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    obtain ⟨C,B',_,hB',_,_,b',cp,size,_⟩ := h.split c hB hx
    have := ih B' ((hB'.trans (erase_subset _ _)).trans hB) b'
    rw [Nat.succ_mul]
    omega

noncomputable def with0 (N j n p Y : ℕ) : Stage := ⟨N,p,Nat.land Y j,Nat.land Y n⟩

noncomputable def huntT (N j n w g k Y : ℕ) : Hunt := ⟨j,j,n,Nat.pred (room w g k),with0 N j n (Nat.pred (room w g k)) Y⟩
noncomputable def huntA (j n s w g k Y : ℕ) : Hunt := ⟨j,j,n,Nat.pred (room w g k),⟨s,0,0,Y⟩⟩

/-- The second search with the clique of 0, or false when there is no room for it. -/
noncomputable def endT (d N j n w g : ℕ) (k Y _n : ℕ) : Bool :=
  Nat.rec true (fun p _ => (with0 N j n p Y).run d N j j p k) (room w g k)

/-- The second search without a clique at the start. -/
noncomputable def endA (d N j s w g : ℕ) (k Y _n : ℕ) : Bool :=
  Nat.rec true (fun p _ => Bool.rec true ((⟨s,0,0,Y⟩ : Stage).run d N j j p k) (Nat.ble k (s*(p+1)))) (room w g k)

theorem with0_cold (c : Ctx d N J) {p Y : ℕ} (e : room w g k = p+1) (h : Cold d N J J p k (with0 N (word d J) (word d (range N \ J)) p Y) 0)
    (B : Finset ℕ) (bs : With0 N J w g k B) (hB : ∀ b ∈ B, b < N ∧ Y.testBit (d*b) = true) : B.card < k := by
  obtain ⟨h0,cl,deg⟩ := bs
  rw [e] at deg
  have sub : insert 0 B ⊆ range N := insert_subset (mem_range.mpr c.pos) fun b hb => mem_range.mpr (hB b hb).1
  have few : Few N J (N+1) (insert 0 B) := fun T hT no => (few_all sub T hT no).trans (Nat.le_succ N)
  obtain ⟨C,B',hC,hB',cl',off,b',cp,size,near,far⟩ := (deg.rest cl few).split c sub (mem_insert_self 0 B)
  rw [erase_insert h0] at hC hB'
  rw [card_insert_of_notMem h0] at size
  rw [spin_zero c.sub] at near far
  have := h C B' cl' off b' cp
    (fun a ha => by
      refine ⟨(hB a (hC ha)).1,Nat.zero_le _,?_⟩
      change (Y &&& word d J).testBit (d*a) = true
      rw [Nat.testBit_and,(hB a (hC ha)).2,word_digit c.hd,decide_eq_true (near a ha)]
      rfl)
    (fun b hb => by
      refine ⟨(hB b (hB' hb)).1,?_⟩
      change (Y &&& word d (range N \ J)).testBit (d*b) = true
      rw [Nat.testBit_and,(hB b (hB' hb)).2,word_digit c.hd,
        decide_eq_true (mem_sdiff.mpr ⟨mem_range.mpr (hB b (hB' hb)).1,far b hb⟩)]
      rfl)
  omega

theorem isolated_cold {p s Y : ℕ} (e : room w g k = p+1) (h : ColdY d N J J p k ⟨s,0,0,Y⟩ 0)
    (B : Finset ℕ) (bs : Isolated N J s w g k B) (hB : ∀ b ∈ B, b < N ∧ Y.testBit (d*b) = true) : B.card < k := by
  obtain ⟨cl,few,deg⟩ := bs
  rw [e] at deg
  exact h B (deg.rest cl few) fun b hb => ⟨(hB b hb).1,Nat.zero_le _,(hB b hb).2⟩

theorem word_bits (hd : 0 < d) {T B : Finset ℕ} (hT : T ⊆ range N) (hB : B ⊆ T) : ∀ b ∈ B, b < N ∧ (word d T).testBit (d*b) = true := fun b hb => by
  refine ⟨mem_range.mp (hT (hB hb)),?_⟩
  rw [word_digit hd]
  exact decide_eq_true (hB hb)

theorem endT_ok (c : Ctx d N J) (half : N + 2*w ≤ 2^(d-1)) : EndK d N (With0 N J w g) (endT d N (word d J) (word d (range N \ J)) w g) := by
  intro k T B n hk hT hB bs _ big
  rw [← Bool.not_eq_true]
  intro yes
  unfold endT at yes
  have pos := bs.2.2 0 (mem_insert_self 0 B)
  have le := room_le (w := w) (g := g) (k := k)
  cases e : room w g k with
  | zero => omega
  | succ p =>
    rw [e] at yes
    have := with0_cold c e (run_cold c (by omega) c.sub le_rfl
      ⟨⟨_,inter_subset_left.trans hT,word_land c.hd T J⟩,_,inter_subset_left.trans hT,word_land c.hd T (range N \ J)⟩ yes) B bs (word_bits c.hd hT hB)
    omega

theorem endA_ok (c : Ctx d N J) (half : N + 2*w ≤ 2^(d-1)) {s : ℕ} : EndK d N (Isolated N J s w g) (endA d N (word d J) s w g) := by
  intro k T B n hk hT hB bs _ big
  rw [← Bool.not_eq_true]
  intro yes
  unfold endA at yes
  have le := room_le (w := w) (g := g) (k := k)
  cases e : room w g k with
  | zero =>
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have := bs.2.2 b hb
    omega
  | succ p =>
    rw [e] at yes
    obtain ⟨cl,few,deg⟩ := id bs
    rw [e] at deg
    have size := (deg.rest cl few).size c s B (hB.trans hT)
    have y : Nat.ble k (s*(p+1)) = true := Nat.ble_eq.mpr (big.trans size)
    change (Bool.rec true ((⟨s,0,0,word d T⟩ : Stage).run d N (word d J) (word d J) p k) (Nat.ble k (s*(p+1))) : Bool) = true at yes
    rw [y] at yes
    have cold := run_cold c (by omega) c.sub (S := ⟨s,0,0,word d T⟩) (Nat.zero_le _) ⟨⟨∅,empty_subset _,word_empty.symm⟩,T,hT,rfl⟩ yes
    have := cold ∅ B (by intro a ha; simp at ha) (by intro a ha; simp at ha) (deg.rest cl few) (by simp) (by intro a ha; simp at ha) (word_bits c.hd hT hB)
    rw [card_empty] at this
    omega

/-- The clique A is complete, and the second search is cut into pieces. -/
theorem with0_open (c : Ctx d N J) {s : ℕ × ℕ} (h : Cold d N J J (huntT N (word d J) (word d (range N \ J)) w g k s.2).p k
    ((huntT N (word d J) (word d (range N \ J)) w g k s.2).stage d N []) 0) : DeadK d N J I (With0 N J w g) k s N :=
  DeadK.done fun B bs hB => by
    have pos := bs.2.2 0 (mem_insert_self 0 B)
    exact with0_cold c (Nat.succ_pred_eq_of_pos (by omega)).symm h B bs hB

theorem isolated_open {n s' : ℕ} {s : ℕ × ℕ} (h : ColdY d N J J (huntA (word d J) n s' w g k s.2).p k ((huntA (word d J) n s' w g k s.2).stage d N []) 0)
    (hk : 0 < k) : DeadK d N J I (Isolated N J s' w g) k s N :=
  DeadK.done fun B bs hB => by
    rcases B.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simpa using hk
    have pos := bs.2.2 b hb
    exact isolated_cold (Nat.succ_pred_eq_of_pos (by omega)).symm h B bs hB

theorem huntT_good (c : Ctx d N J) (half : N + 2*w ≤ 2^(d-1)) {Y : ℕ} : (huntT N (word d J) (word d (range N \ J)) w g k Y).Good d N J J :=
  ⟨c,c.sub,rfl,rfl,rfl,by have := room_le (w := w) (g := g) (k := k); change N + 2*(room w g k - 1) ≤ _; omega,le_rfl⟩

theorem huntA_good (c : Ctx d N J) (half : N + 2*w ≤ 2^(d-1)) {s Y : ℕ} : (huntA (word d J) (word d (range N \ J)) s w g k Y).Good d N J J :=
  ⟨c,c.sub,rfl,rfl,rfl,by have := room_le (w := w) (g := g) (k := k); change N + 2*(room w g k - 1) ≤ _; omega,Nat.zero_le _⟩

/-- Points and pairs. -/
noncomputable def huntP (N j i n R : ℕ) : Hunt := ⟨j,i,n,1,⟨N,0,0,R⟩⟩

theorem huntP_good (c : Ctx d N J) (half : N + 2 ≤ 2^(d-1)) (hI : I ⊆ range N) {R : ℕ} :
    (huntP N (word d J) (word d I) (word d (range N \ J)) R).Good d N J I := ⟨c,hI,rfl,rfl,rfl,half,Nat.zero_le _⟩

theorem pairs_cold (c : Ctx d N J) {R : ℕ} (h : ColdY d N J I 1 k ⟨N,0,0,R⟩ 0) : DeadP d N J I k R 0 := by
  intro B mat near hB
  have sub : B ⊆ range N := fun b hb => mem_range.mpr (hB b hb).1
  refine h B ⟨fun x hx y hy z hz ne a b => ?_,near,fun a ha => card_le_one.mpr fun x hx y hy => ?_,few_all sub⟩ hB
  · exact (ne (mat y hy x hx z hz (c.sym x (hB x hx).1 y (hB y hy).1 a) b)).elim
  · obtain ⟨x1,x2⟩ := mem_filter.mp hx
    obtain ⟨y1,y2⟩ := mem_filter.mp hy
    exact mat a ha x x1 y y1 x2 y2

end Copies.Wheel
