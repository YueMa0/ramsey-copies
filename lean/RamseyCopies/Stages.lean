/- Pieces of the second search.  `Stage` is a state of the search, `more` and `fresh` are the two kinds of choices, and `Cold` says that a
   state has no solution.  The answer for a state is put together from the ranges of its first points; a point with a long search of
   its own is replaced by its state. -/
import RamseyCopies.Rooms

namespace Copies.Wheel
open Finset Search

variable {d N : ℕ} {J I : Finset ℕ} {p : ℕ}

/-- The digit 1 in n places. -/
theorem ones_word (hd : 0 < d) (n : ℕ) : Nat.div (2^(d*n)-1) (2^d-1) = word d (range n) := by
  have two : 2 ≤ 2^d := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  have := Nat.geomSum_eq two n
  change (2^(d*n)-1) / (2^d-1) = _
  rw [pow_mul,← this]
  exact sum_congr rfl fun i _ => (pow_mul 2 d i).symm

/-- The search with its constants, from the words j of J and i of I. -/
noncomputable def seek (d N j i p : ℕ) : Srch :=
  (fun E => srch (Nat.mul j (2^(d*N)+1)) (Nat.mul i (2^(d*N)+1)) E (2^d-1) (d*N+(d-1)) (d*N) (2^(d-1)-1) (2^(d-1)-1+p) p (Nat.mul p E) (4*N))
    (Nat.div (2^(d*(3*N))-1) (2^d-1))

theorem seek_ok (c : Ctx d N J) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) : Finds d N J I p (seek d N (word d J) (word d I) p) := by
  have := srch_ok c (w := 2^d-1) rfl half hI (4*N)
  rw [← word_twice c.sub,← word_twice hI,← ones_word c.hd] at this
  exact this

/-- At most r further points of the present clique are taken from z, and y contains the points of at most s further cliques. -/
structure Stage where
  s : ℕ
  r : ℕ
  z : ℕ
  y : ℕ

noncomputable def Stage.run (d N j i p K : ℕ) (S : Stage) : Bool := seek d N j i p K S.s S.r S.z S.y (Nat.mod S.z (2^d-1)) (Nat.mod S.y (2^d-1))

/-- The clique takes the point x, the lowest of its further points; n is the word of the differences that do not belong to J. -/
noncomputable def Stage.more (d N j n : ℕ) (S : Stage) (x : ℕ) : Stage where
  s := S.s
  r := S.r-1
  z := Nat.land (cut (d*(x+1)) S.z) (Nat.mod (Nat.mul j (2^(d*x))) (2^(d*N)-1))
  y := Nat.land S.y (Nat.mod (Nat.mul n (2^(d*x))) (2^(d*N)-1))

/-- The clique is complete, and x, the lowest of the other points, begins the next one. -/
noncomputable def Stage.fresh (d N i n p : ℕ) (S : Stage) (x : ℕ) : Stage where
  s := S.s-1
  r := p
  z := Nat.land (cut (d*(x+1)) S.y) (Nat.mod (Nat.mul i (2^(d*x))) (2^(d*N)-1))
  y := Nat.rec 0 (fun _ _ => Nat.land (cut (d*(x+1)) S.y) (Nat.mod (Nat.mul n (2^(d*x))) (2^(d*N)-1))) (S.s-1)

/-- The state has no solution with K points in which the further points of the clique are all at least lo. -/
def Cold (d N : ℕ) (J I : Finset ℕ) (p K : ℕ) (S : Stage) (lo : ℕ) : Prop :=
  ∀ C B : Finset ℕ, Cl N J C → Off N J C B → Rest N J I p S.s B → C.card ≤ S.r →
    (∀ a ∈ C, a < N ∧ lo ≤ a ∧ S.z.testBit (d*a) = true) → (∀ b ∈ B, b < N ∧ S.y.testBit (d*b) = true) → C.card + B.card < K

/-- The same without a clique, for points that are all at least lo. -/
def ColdY (d N : ℕ) (J I : Finset ℕ) (p K : ℕ) (S : Stage) (lo : ℕ) : Prop :=
  ∀ B : Finset ℕ, Rest N J I p S.s B → (∀ b ∈ B, b < N ∧ lo ≤ b ∧ S.y.testBit (d*b) = true) → B.card < K

/-- z and y are words. -/
def Stage.Words (d N : ℕ) (S : Stage) : Prop := (∃ Z ⊆ range N, S.z = word d Z) ∧ ∃ R ⊆ range N, S.y = word d R

theorem run_cold (c : Ctx d N J) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) {K : ℕ} {S : Stage} (rp : S.r ≤ p) (ws : S.Words d N)
    (h : S.run d N (word d J) (word d I) p K = true) : Cold d N J I p K S 0 := by
  obtain ⟨⟨Z,hZ,ez⟩,R,hR,ey⟩ := ws
  intro C B cl off b cr hC hB
  by_contra! big
  unfold Stage.run at h
  rw [ez,ey,c.count1 rfl hZ,c.count1 rfl hR] at h
  rw [seek_ok c half hI K S.s S.r Z R C B rp hZ hR (fun a ha => ?_) (fun b hb => ?_) cl off b cr big] at h
  · cases h
  · have := (hC a ha).2.2
    rw [ez,word_digit c.hd] at this
    exact of_decide_eq_true this
  · have := (hB b hb).2
    rw [ey,word_digit c.hd] at this
    exact of_decide_eq_true this

theorem land_turn (c : Ctx d N J) {T : Finset ℕ} (hT : T ⊆ range N) (X x : ℕ) :
    Nat.land X (Nat.mod (Nat.mul (word d T) (2^(d*x))) (2^(d*N)-1)) = word d ((spin N x T).filter fun i => X.testBit (d*i) = true) := by
  rw [c.turn rfl hT,land_word c.hd]

theorem land_turn_sub (c : Ctx d N J) (T : Finset ℕ) (X x : ℕ) : ((spin N x T).filter fun i => X.testBit (d*i) = true) ⊆ range N :=
  (filter_subset _ _).trans (spin_sub c.pos x T)

theorem more_words (c : Ctx d N J) (S : Stage) (x : ℕ) : (S.more d N (word d J) (word d (range N \ J)) x).Words d N :=
  ⟨⟨_,land_turn_sub c J _ x,land_turn c c.sub _ x⟩,_,land_turn_sub c _ _ x,land_turn c sdiff_subset _ x⟩

theorem fresh_words (c : Ctx d N J) (hI : I ⊆ range N) (S : Stage) (x : ℕ) : (S.fresh d N (word d I) (word d (range N \ J)) p x).Words d N := by
  refine ⟨⟨_,land_turn_sub c I _ x,land_turn c hI _ x⟩,?_⟩
  change ∃ R ⊆ range N, (Nat.rec 0 (fun _ _ => Nat.land (cut (d*(x+1)) S.y) (Nat.mod (Nat.mul (word d (range N \ J)) (2^(d*x))) (2^(d*N)-1))) (S.s-1) : ℕ) = word d R
  cases S.s-1 with
  | zero => exact ⟨∅,empty_subset _,word_empty.symm⟩
  | succ n => exact ⟨_,land_turn_sub c _ _ x,land_turn c sdiff_subset _ x⟩

/-- A point that is not joined to x. -/
theorem not_spin (c : Ctx d N J) {x b : ℕ} (hx : x < N) (hb : b < N) (h : b ∉ spin N x J) : b ∈ spin N x (range N \ J) := by
  rw [mem_spin c.sub hx hb] at h
  rw [mem_spin sdiff_subset hx hb]
  exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ c.pos),h⟩

theorem land_bit (c : Ctx d N J) {T : Finset ℕ} (hT : T ⊆ range N) {X x a : ℕ} (h : X.testBit (d*a) = true) (m : a ∈ spin N x T) :
    (Nat.land X (Nat.mod (Nat.mul (word d T) (2^(d*x))) (2^(d*N)-1))).testBit (d*a) = true := by
  rw [land_turn c hT,word_digit c.hd]
  exact decide_eq_true (mem_filter.mpr ⟨m,h⟩)

theorem cut_high {X x a : ℕ} (h : X.testBit (d*a) = true) (lt : x < a) : (cut (d*(x+1)) X).testBit (d*a) = true := by
  rw [cut_bit,h,Bool.and_true]
  exact decide_eq_true (Nat.mul_le_mul_left d lt)

/-- The point x as the lowest further point of the clique, from its own state. -/
theorem Cold.point (c : Ctx d N J) {K x : ℕ} {S : Stage}
    (h : S.z.testBit (d*x) = true → Cold d N J I p K (S.more d N (word d J) (word d (range N \ J)) x) 0) (r : Cold d N J I p (K+1) S (x+1)) :
    Cold d N J I p (K+1) S x := by
  intro C B cl off b cr hC hB
  by_cases hx : x ∈ C
  · obtain ⟨xN,_,x1⟩ := hC x hx
    have cc := card_erase_of_mem hx
    have pos := card_pos.mpr ⟨x,hx⟩
    have := h x1 (C.erase x) B (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
      (fun a ha b hb => off a (mem_of_mem_erase ha) b hb) b (by change _ ≤ S.r-1; omega)
      (fun a ha => by
        obtain ⟨a1,a2,a3⟩ := hC a (mem_of_mem_erase ha)
        have lt : x < a := lt_of_le_of_ne a2 (ne_of_mem_erase ha).symm
        exact ⟨a1,Nat.zero_le _,land_bit c c.sub (cut_high a3 lt) (cl x hx a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm)⟩)
      (fun b hb => ⟨(hB b hb).1,land_bit c sdiff_subset (hB b hb).2 (not_spin c xN (hB b hb).1 (off x hx b hb))⟩)
    omega
  · refine r C B cl off b cr (fun a ha => ⟨(hC a ha).1,?_,(hC a ha).2.2⟩) hB
    have := (hC a ha).2.1
    have : x ≠ a := fun e => hx (e ▸ ha)
    omega

/-- The point x as the lowest of the other points when the clique is complete. -/
theorem ColdY.point (c : Ctx d N J) (hI : I ⊆ range N) {K x : ℕ} {S : Stage}
    (h : S.y.testBit (d*x) = true → Cold d N J I p K (S.fresh d N (word d I) (word d (range N \ J)) p x) 0) (r : ColdY d N J I p (K+1) S (x+1)) :
    ColdY d N J I p (K+1) S x := by
  intro B b hB
  by_cases hx : x ∈ B
  · obtain ⟨xN,_,x1⟩ := hB x hx
    have BN : B ⊆ range N := fun a ha => mem_range.mpr (hB a ha).1
    obtain ⟨s,es⟩ : ∃ s, S.s = s+1 := by
      cases e : S.s with
      | zero => rw [e] at b; rw [b.none] at hx; simp at hx
      | succ s => exact ⟨s,rfl⟩
    rw [es] at b
    obtain ⟨C,B',hC,hB',cl,off,b',cp,size,near,far⟩ := b.split c BN hx
    have high : ∀ a ∈ B.erase x, a < N ∧ (cut (d*(x+1)) S.y).testBit (d*a) = true := fun a ha => by
      obtain ⟨a1,a2,a3⟩ := hB a (mem_of_mem_erase ha)
      exact ⟨a1,cut_high a3 (lt_of_le_of_ne a2 (ne_of_mem_erase ha).symm)⟩
    have := h x1 C B' cl off (by change Rest N J I p (S.s-1) B'; rwa [es]) cp
      (fun a ha => ⟨(high a (hC ha)).1,Nat.zero_le _,land_bit c hI (high a (hC ha)).2 (near a ha)⟩)
      (fun a ha => by
        refine ⟨(high a (hB' ha)).1,?_⟩
        change (Nat.rec 0 (fun _ _ => Nat.land (cut (d*(x+1)) S.y) (Nat.mod (Nat.mul (word d (range N \ J)) (2^(d*x))) (2^(d*N)-1))) (S.s-1) : ℕ).testBit (d*a) = true
        cases e : S.s-1 with
        | zero =>
          have : s = 0 := by omega
          rw [this] at b'
          rw [b'.none] at ha
          simp at ha
        | succ n => exact land_bit c sdiff_subset (high a (hB' ha)).2 (not_spin c xN (high a (hB' ha)).1 (far a ha)))
    omega
  · refine r B b fun a ha => ⟨(hB a ha).1,?_,(hB a ha).2.2⟩
    have := (hB a ha).2.1
    have : x ≠ a := fun e => hx (e ▸ ha)
    omega

/-! ### Ranges -/

/-- All points x of the word X with lo ≤ x < lo+m pass the test g. -/
noncomputable def sweep (d X : ℕ) (g : ℕ → Bool) (lo m : ℕ) : Bool :=
  Nat.rec true (fun j rest => Bool.rec rest (Bool.rec false rest (g (lo+j))) (Nat.testBit X (d*(lo+j)))) m

theorem sweep_ok {X lo : ℕ} {g : ℕ → Bool} : ∀ m, sweep d X g lo m = true → ∀ x, lo ≤ x → x < lo+m → X.testBit (d*x) = true → g x = true := by
  intro m
  induction m with
  | zero => intro _ x a b; omega
  | succ m ih =>
    intro h x a b hx
    have step : (Bool.rec (sweep d X g lo m) (Bool.rec false (sweep d X g lo m) (g (lo+m)) : Bool) (Nat.testBit X (d*(lo+m))) : Bool) = true := h
    by_cases l : x = lo+m
    · subst l
      rw [hx] at step
      revert step
      cases g (lo+m)
      · intro step; cases step
      · intro _; rfl
    · refine ih ?_ x a (by omega) hx
      revert step
      cases Nat.testBit X (d*(lo+m))
      · exact fun step => step
      · cases g (lo+m)
        · intro step; cases step
        · exact fun step => step

/-- The first further points x of the clique with lo ≤ x < lo+m. -/
theorem Cold.range (c : Ctx d N J) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) {K lo : ℕ} {S : Stage} (rp : S.r ≤ p) :
    ∀ m, sweep d S.z (fun x => (S.more d N (word d J) (word d (Finset.range N \ J)) x).run d N (word d J) (word d I) p K) lo m = true →
      Cold d N J I p (K+1) S (lo+m) → Cold d N J I p (K+1) S lo := by
  intro m h r
  have all := sweep_ok m h
  have down : ∀ j ≤ m, Cold d N J I p (K+1) S (lo+(m-j)) := by
    intro j
    induction j with
    | zero => exact fun _ => r
    | succ j ih =>
      intro le
      refine Cold.point c (fun hx => ?_) (by have := ih (by omega); rwa [show lo+(m-j) = lo+(m-(j+1))+1 by omega] at this)
      exact run_cold c half hI (by change S.r-1 ≤ p; omega) (more_words c S _) (all _ (by omega) (by omega) hx)
  have := down m le_rfl
  rwa [Nat.sub_self,Nat.add_zero] at this

/-- The first points x with lo ≤ x < lo+m of the next clique. -/
theorem ColdY.range (c : Ctx d N J) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) {K lo : ℕ} {S : Stage} :
    ∀ m, sweep d S.y (fun x => (S.fresh d N (word d I) (word d (Finset.range N \ J)) p x).run d N (word d J) (word d I) p K) lo m = true →
      ColdY d N J I p (K+1) S (lo+m) → ColdY d N J I p (K+1) S lo := by
  intro m h r
  have all := sweep_ok m h
  have down : ∀ j ≤ m, ColdY d N J I p (K+1) S (lo+(m-j)) := by
    intro j
    induction j with
    | zero => exact fun _ => r
    | succ j ih =>
      intro le
      refine ColdY.point c hI (fun hx => ?_) (by have := ih (by omega); rwa [show lo+(m-j) = lo+(m-(j+1))+1 by omega] at this)
      exact run_cold c half hI le_rfl (fresh_words c hI S _) (all _ (by omega) (by omega) hx)
  have := down m le_rfl
  rwa [Nat.sub_self,Nat.add_zero] at this

theorem ColdY.none {K : ℕ} {S : Stage} : ColdY d N J I p (K+1) S N := by
  intro B _ hB
  have : B = ∅ := eq_empty_of_forall_notMem fun b hb => by
    have := hB b hb
    omega
  rw [this,card_empty]
  omega

/-- The clique has no further point. -/
theorem Cold.open {K : ℕ} {S : Stage} (h : ColdY d N J I p K S 0) : Cold d N J I p K S N := by
  intro C B _ _ b _ hC hB
  have : C = ∅ := eq_empty_of_forall_notMem fun a ha => by
    have := hC a ha
    omega
  rw [this,card_empty,zero_add]
  exact h B b fun b hb => ⟨(hB b hb).1,Nat.zero_le _,(hB b hb).2⟩

/-- There is no clique at present. -/
theorem Cold.zero {K : ℕ} {S : Stage} (e : S.r = 0) (h : ColdY d N J I p K S 0) : Cold d N J I p K S 0 := by
  intro C B _ _ b cr _ hB
  have : C = ∅ := card_eq_zero.mp (by omega)
  rw [this,card_empty,zero_add]
  exact h B b fun b hb => ⟨(hB b hb).1,Nat.zero_le _,(hB b hb).2⟩

/-! ### Searches with their start states -/

/-- The words of J, of I and of the other differences, the bound p, and the start state. -/
structure Hunt where
  j : ℕ
  i : ℕ
  n : ℕ
  p : ℕ
  start : Stage

/-- The state after a list of choices: (true,x) for a further point of the clique, (false,x) for the first point of the next one. -/
noncomputable def Hunt.stage (d N : ℕ) (h : Hunt) (ways : List (Bool × ℕ)) : Stage :=
  ways.foldl (fun S v => Bool.rec (S.fresh d N h.i h.n h.p v.2) (S.more d N h.j h.n v.2) v.1) h.start

noncomputable def Hunt.cutZ (d N : ℕ) (h : Hunt) (K : ℕ) (ways : List (Bool × ℕ)) (lo m : ℕ) : Bool :=
  (fun S : Stage => sweep d S.z (fun x => (S.more d N h.j h.n x).run d N h.j h.i h.p K) lo m) (h.stage d N ways)

noncomputable def Hunt.cutY (d N : ℕ) (h : Hunt) (K : ℕ) (ways : List (Bool × ℕ)) (lo m : ℕ) : Bool :=
  (fun S : Stage => sweep d S.y (fun x => (S.fresh d N h.i h.n h.p x).run d N h.j h.i h.p K) lo m) (h.stage d N ways)

structure Hunt.Good (d N : ℕ) (J I : Finset ℕ) (h : Hunt) : Prop where
  ctx : Ctx d N J
  sub : I ⊆ range N
  jw : h.j = word d J
  iw : h.i = word d I
  nw : h.n = word d (range N \ J)
  half : N + 2*h.p ≤ 2^(d-1)
  small : h.start.r ≤ h.p

variable {h : Hunt} {K lo m x : ℕ} {ways : List (Bool × ℕ)}

theorem Hunt.Good.r_le (g : h.Good d N J I) (ways : List (Bool × ℕ)) : (h.stage d N ways).r ≤ h.p := by
  unfold Hunt.stage
  have : ∀ (l : List (Bool × ℕ)) (S : Stage), S.r ≤ h.p →
      (l.foldl (fun S v => Bool.rec (S.fresh d N h.i h.n h.p v.2) (S.more d N h.j h.n v.2) v.1) S).r ≤ h.p := by
    intro l
    induction l with
    | nil => exact fun S a => a
    | cons v l ih =>
      intro S a
      refine ih _ ?_
      obtain ⟨v1,v2⟩ := v
      cases v1
      · exact le_rfl
      · change S.r-1 ≤ h.p
        omega
  exact this ways _ g.small

theorem Hunt.Good.cutZ (g : h.Good d N J I) (a : h.cutZ d N K ways lo m = true) (r : Cold d N J I h.p (K+1) (h.stage d N ways) (lo+m)) :
    Cold d N J I h.p (K+1) (h.stage d N ways) lo := by
  unfold Hunt.cutZ at a
  rw [g.jw,g.iw,g.nw] at a
  exact Cold.range g.ctx g.half g.sub (g.r_le ways) m a r

theorem Hunt.Good.cutY (g : h.Good d N J I) (a : h.cutY d N K ways lo m = true) (r : ColdY d N J I h.p (K+1) (h.stage d N ways) (lo+m)) :
    ColdY d N J I h.p (K+1) (h.stage d N ways) lo := by
  unfold Hunt.cutY at a
  rw [g.jw,g.iw,g.nw] at a
  exact ColdY.range g.ctx g.half g.sub m a r

theorem Hunt.Good.pointZ (g : h.Good d N J I) (a : Cold d N J I h.p K (h.stage d N (ways ++ [(true,x)])) 0)
    (r : Cold d N J I h.p (K+1) (h.stage d N ways) (x+1)) : Cold d N J I h.p (K+1) (h.stage d N ways) x := by
  unfold Hunt.stage at a
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at a
  change Cold d N J I h.p K ((h.stage d N ways).more d N h.j h.n x) 0 at a
  rw [g.jw,g.nw] at a
  exact Cold.point g.ctx (fun _ => a) r

theorem Hunt.Good.pointY (g : h.Good d N J I) (a : Cold d N J I h.p K (h.stage d N (ways ++ [(false,x)])) 0)
    (r : ColdY d N J I h.p (K+1) (h.stage d N ways) (x+1)) : ColdY d N J I h.p (K+1) (h.stage d N ways) x := by
  unfold Hunt.stage at a
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at a
  change Cold d N J I h.p K ((h.stage d N ways).fresh d N h.i h.n h.p x) 0 at a
  rw [g.iw,g.nw] at a
  exact ColdY.point g.ctx g.sub (fun _ => a) r

end Copies.Wheel
