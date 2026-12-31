/- Cutting a search into pieces: a state is a pair of numbers (P,Y), `go` is the state after the choice of the lowest point of A,
   and `Dead` says that a state has no solution.  The answer for a state is put together from the ranges of its first points. -/
import RamseyCopies.Wheel
import RamseyCopies.Pieces

namespace Copies.Wheel
open Finset Search

variable {d N : ℕ} {J I : Finset ℕ} {M w t : ℕ} {Bs : Finset ℕ → Prop} {e : ℕ → ℕ → ℕ → Bool}

theorem fph_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) (E : End d N Bs e) :
    ∀ k P Y A B n, P ⊆ range N → Y ⊆ range N → A ⊆ P → B ⊆ Y → Cl N J A → (∀ a ∈ A, ∀ b ∈ B, b ∈ spin N a I) → Bs B →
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
        (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) bs le_rfl ?_
      · intro i hi
        exact mem_inter.mpr ⟨hA' hi,cl x hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm⟩
      · intro b hb
        exact mem_inter.mpr ⟨hB hb,far x hx b hb⟩
      · rw [card_erase_of_mem hx]
        have := card_pos.mpr ⟨x,hx⟩
        omega
    · intro z n' hn'
      rw [z,card_empty] at hk
      exact E (k+1) Y B n' (by omega) hY hB bs hn' (by omega)

/-! ### States -/

/-- The state after the choice of x as the lowest point of A. -/
def go (d J I M : ℕ) (s : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (Nat.land (cut (d*(x+1)) s.1) (Nat.mod (Nat.mul J (2^(d*x))) M),Nat.land s.2 (Nat.mod (Nat.mul I (2^(d*x))) M))

/-- All choices of x with lo ≤ x < lo+m in the state s. -/
noncomputable def part (d J I M w t : ℕ) (e : ℕ → ℕ → ℕ → Bool) (k : ℕ) (s : ℕ × ℕ) (lo m : ℕ) : Bool :=
  Nat.rec true (fun j rest => Bool.rec rest
    (Bool.rec false rest ((fun u : ℕ × ℕ => fph J I M w t e k u.1 u.2 (Nat.mod (Nat.add u.1 u.2) w)) (go d J I M s (lo+j))))
    (Nat.testBit s.1 (d*(lo+j)))) m

/-- No further point for A. -/
noncomputable def last (M w : ℕ) (e : ℕ → ℕ → ℕ → Bool) (k Y : ℕ) : Bool :=
  (fun Y => e k Y (Nat.mod Y w)) (Nat.land Y (Nat.div M w))

/-- In the state s there is no solution with k points whose points in A are all at least lo. -/
def Dead (d N : ℕ) (J I : Finset ℕ) (Bs : Finset ℕ → Prop) (k : ℕ) (s : ℕ × ℕ) (lo : ℕ) : Prop :=
  ∀ A B : Finset ℕ, Cl N J A → (∀ a ∈ A, ∀ b ∈ B, b ∈ spin N a I) → Bs B →
    (∀ a ∈ A, a < N ∧ lo ≤ a ∧ s.1.testBit (d*a) = true) → (∀ b ∈ B, b < N ∧ s.2.testBit (d*b) = true) → A.card + B.card < k

theorem part_ok {s : ℕ × ℕ} {k lo : ℕ} {J I : ℕ} : ∀ m, part d J I M w t e k s lo m = true → ∀ x, lo ≤ x → x < lo+m →
    s.1.testBit (d*x) = true → fph J I M w t e k (go d J I M s x).1 (go d J I M s x).2
      (Nat.mod (Nat.add (go d J I M s x).1 (go d J I M s x).2) w) = true := by
  intro m
  induction m with
  | zero => intro _ x a b; omega
  | succ m ih =>
    intro h x a b hx
    have step : (Bool.rec (part d J I M w t e k s lo m) (Bool.rec false (part d J I M w t e k s lo m)
      (fph J I M w t e k (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2
        (Nat.mod (Nat.add (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2) w)) : Bool) (Nat.testBit s.1 (d*(lo+m))) : Bool) = true := h
    by_cases l : x = lo+m
    · subst l
      rw [hx] at step
      revert step
      cases fph J I M w t e k (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2
        (Nat.mod (Nat.add (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2) w)
      · intro step; cases step
      · intro _; rfl
    · refine ih ?_ x a (by omega) hx
      revert step
      cases Nat.testBit s.1 (d*(lo+m))
      · exact fun step => step
      · cases fph J I M w t e k (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2
          (Nat.mod (Nat.add (go d J I M s (lo+m)).1 (go d J I M s (lo+m)).2) w)
        · intro step; cases step
        · exact fun step => step

theorem go_fst (c : Ctx d N J) (hM : M = 2^(d*N)-1) (i : ℕ) (s : ℕ × ℕ) (x : ℕ) : ∃ S ⊆ range N, (go d (word d J) i M s x).1 = word d S ∧
    ∀ a, x < a → s.1.testBit (d*a) = true → a ∈ spin N x J → a ∈ S := by
  refine ⟨(spin N x J).filter fun i => (cut (d*(x+1)) s.1).testBit (d*i) = true,(filter_subset _ _).trans (spin_sub c.pos x J),?_,?_⟩
  · change Nat.land (cut (d*(x+1)) s.1) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M) = _
    rw [c.turn hM c.sub,land_word c.hd]
  · intro a lt ha m
    refine mem_filter.mpr ⟨m,?_⟩
    rw [cut_bit,ha,Bool.and_true]
    exact decide_eq_true (Nat.mul_le_mul_left d lt)

theorem go_snd (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hI : I ⊆ range N) (j : ℕ) (s : ℕ × ℕ) (x : ℕ) :
    ∃ T ⊆ range N, (go d j (word d I) M s x).2 = word d T ∧ ∀ b, s.2.testBit (d*b) = true → b ∈ spin N x I → b ∈ T := by
  refine ⟨(spin N x I).filter fun i => s.2.testBit (d*i) = true,(filter_subset _ _).trans (spin_sub c.pos x I),?_,?_⟩
  · change Nat.land s.2 (Nat.mod (Nat.mul (word d I) (2^(d*x))) M) = _
    rw [c.turn hM hI,land_word c.hd]
  · exact fun b hb m => mem_filter.mpr ⟨m,hb⟩

/-- A range of first points. -/
theorem Dead.part (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) (E : End d N Bs e) {k lo m : ℕ} {s : ℕ × ℕ}
    (h : Wheel.part d (word d J) (word d I) M w t e k s lo m = true) (r : Dead d N J I Bs (k+1) s (lo+m)) : Dead d N J I Bs (k+1) s lo := by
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
    have no := fph_ok (t := t) c hM hw hI E k S T (A.erase (A.min' ne)) B _ sN tN
      (fun i hi => s1 i (lt_of_le_of_ne (least i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm) (hA i (mem_of_mem_erase hi)).2.2
        (cl _ hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm))
      (fun b hb => t1 b (hB b hb).2 (far _ hx b hb)) (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
      (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) bs le_rfl
      (by
        rw [card_erase_of_mem hx]
        have := card_pos.mpr ne
        omega)
    rw [no] at yes
    cases yes
  · push Not at ex
    exact r A B cl far bs (fun a ha => ⟨(hA a ha).1,ex a ha,(hA a ha).2.2⟩) hB

/-- One first point, from its own state. -/
theorem Dead.point (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hI : I ⊆ range N) {k x : ℕ} {s : ℕ × ℕ}
    (h : Dead d N J I Bs k (go d (word d J) (word d I) M s x) 0) (r : Dead d N J I Bs (k+1) s (x+1)) : Dead d N J I Bs (k+1) s x := by
  intro A B cl far bs hA hB
  by_cases hx : x ∈ A
  · obtain ⟨S,_,e1,s1⟩ := go_fst c hM (word d I) s x
    obtain ⟨T,_,e2,t1⟩ := go_snd c hM hI (word d J) s x
    have := h (A.erase x) B (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
      (fun a ha b hb => far a (mem_of_mem_erase ha) b hb) bs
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

theorem full_word (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) : Nat.div M w = word d (range N) := by
  have two : 2 ≤ 2^d := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) c.hd
  have := Nat.geomSum_eq two N
  change M / w = _
  rw [hM,hw,pow_mul,← this]
  exact sum_congr rfl fun i _ => (pow_mul 2 d i).symm

/-- No first point is left. -/
theorem Dead.last (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (E : End d N Bs e) {k : ℕ} {s : ℕ × ℕ}
    (h : Wheel.last M w e (k+1) s.2 = true) : Dead d N J I Bs (k+1) s N := by
  intro A B _ _ bs hA hB
  have none : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
    have := hA a ha
    omega
  rw [none,card_empty]
  by_contra big
  have f : Wheel.last M w e (k+1) s.2 = e (k+1) (Nat.land s.2 (Nat.div M w)) (Nat.mod (Nat.land s.2 (Nat.div M w)) w) := rfl
  rw [f,full_word c hM hw,land_word c.hd] at h
  have sN : ((range N).filter fun i => s.2.testBit (d*i) = true) ⊆ range N := filter_subset _ _
  rw [E (k+1) _ B _ (by omega) sN (fun b hb => mem_filter.mpr ⟨mem_range.mpr (hB b hb).1,(hB b hb).2⟩) bs ?_ (by omega)] at h
  · cases h
  · rw [hw]
    exact (count1 _ (by have := c.count sN (empty_subset _); simpa using this)).ge

/-! ### The points of B as a second first clique -/

theorem mem_spin (hJ : J ⊆ range N) {a b : ℕ} (ha : a < N) (hb : b < N) : b ∈ spin N a J ↔ (b+(N-a)) % N ∈ J := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have iN := mem_range.mp (hJ hi)
    have : (b+(N-a)) % N = i := by
      have e : (i+a) % N = b := e
      rw [← e,Nat.mod_add_mod,show i+a+(N-a) = i+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt iN]
    rwa [this]
  · intro h
    refine mem_image.mpr ⟨_,h,?_⟩
    rw [Nat.mod_add_mod,show b+(N-a)+a = b+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]

/-- When A is complete, the clique of 0 in B takes its place. -/
theorem Dead.open (c : Ctx d N J) {k : ℕ} {s : ℕ × ℕ}
    (h : Dead d N J (range N \ J) (Clu N J) k (Nat.land s.2 (word d J),Nat.xor s.2 (Nat.land s.2 (word d J))) 0) :
    Dead d N J I (fun B => 0 ∉ B ∧ Clu N J (insert 0 B)) k s N := by
  classical
  intro A B _ _ ⟨h0,cl⟩ hA hB
  have none : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
    have := hA a ha
    omega
  rw [none,card_empty,zero_add]
  have z := spin_zero c.sub
  have m0 := mem_insert_self 0 B
  have mB : ∀ {b}, b ∈ B → b ∈ insert 0 B := fun h => mem_insert_of_mem h
  have ne : ∀ {b}, b ∈ B → 0 ≠ b := fun h e => h0 (e ▸ h)
  have bit : ∀ b, (Nat.land s.2 (word d J)).testBit (d*b) = (s.2.testBit (d*b) && decide (b ∈ J)) := fun b => by
    change (s.2 &&& word d J).testBit (d*b) = _
    rw [Nat.testBit_and,word_digit c.hd]
  have := h (B.filter (· ∈ J)) (B.filter (· ∉ J))
    (fun a ha b hb nn => by
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      refine cl a (mB a1) 0 m0 b (mB b1) nn (c.sym 0 c.pos a (hB a a1).1 ?_) ?_ <;> rwa [z])
    (fun a ha b hb => by
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      have no : b ∉ spin N a J := fun m => by
        have := cl 0 m0 a (mB a1) b (mB b1) (ne b1) (by rwa [z]) m
        rw [z] at this
        exact b2 this
      rw [mem_spin c.sub (hB a a1).1 (hB b b1).1] at no
      rw [mem_spin sdiff_subset (hB a a1).1 (hB b b1).1]
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ c.pos),no⟩)
    (cl.sub ((filter_subset _ _).trans (subset_insert _ _)))
    (fun a ha => by
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      refine ⟨(hB a a1).1,Nat.zero_le _,?_⟩
      change (Nat.land s.2 (word d J)).testBit (d*a) = true
      rw [bit,(hB a a1).2,decide_eq_true a2]
      rfl)
    (fun b hb => by
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      refine ⟨(hB b b1).1,?_⟩
      change (s.2 ^^^ Nat.land s.2 (word d J)).testBit (d*b) = true
      rw [Nat.testBit_xor,bit,(hB b b1).2,decide_eq_false b2]
      rfl)
  rwa [card_filter_add_card_filter_not] at this

/-! ### Ranges for the lowest point of a disjoint union of cliques -/

/-- All choices of x in R with lo ≤ x < lo+m as the lowest point. -/
noncomputable def partR (d J M w t k R lo m : ℕ) : Bool :=
  Nat.rec true (fun j rest => Bool.rec rest
    (Bool.rec false rest ((fun X : ℕ => (fun z => gph J M w t k z (Nat.xor X z) (Nat.mod X w)) (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+j)))) M)))
      (cut (d*(lo+j+1)) (Nat.land R (Nat.div M w)))))
    (Nat.testBit R (d*(lo+j)))) m

/-- R contains no disjoint union of cliques with k points that are all at least lo. -/
def DeadR (d N : ℕ) (J : Finset ℕ) (k R lo : ℕ) : Prop :=
  ∀ B : Finset ℕ, Clu N J B → (∀ b ∈ B, b < N ∧ lo ≤ b ∧ R.testBit (d*b) = true) → B.card < k

theorem partR_ok {J k R lo : ℕ} : ∀ m, partR d J M w t k R lo m = true → ∀ x, lo ≤ x → x < lo+m → R.testBit (d*x) = true →
    (fun X : ℕ => (fun z => gph J M w t k z (Nat.xor X z) (Nat.mod X w)) (Nat.land X (Nat.mod (Nat.mul J (2^(d*x))) M)))
      (cut (d*(x+1)) (Nat.land R (Nat.div M w))) = true := by
  intro m
  induction m with
  | zero => intro _ x a b; omega
  | succ m ih =>
    intro h x a b hx
    have step : (Bool.rec (partR d J M w t k R lo m) (Bool.rec false (partR d J M w t k R lo m)
      ((fun X : ℕ => (fun z => gph J M w t k z (Nat.xor X z) (Nat.mod X w)) (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+m)))) M)))
        (cut (d*(lo+m+1)) (Nat.land R (Nat.div M w)))) : Bool) (Nat.testBit R (d*(lo+m))) : Bool) = true := h
    generalize v : (fun X : ℕ => (fun z => gph J M w t k z (Nat.xor X z) (Nat.mod X w)) (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+m)))) M)))
        (cut (d*(lo+m+1)) (Nat.land R (Nat.div M w))) = u at step
    by_cases l : x = lo+m
    · subst l
      rw [hx] at step
      rw [v]
      cases u
      · cases step
      · rfl
    · refine ih ?_ x a (by omega) hx
      revert step
      cases Nat.testBit R (d*(lo+m))
      · exact fun step => step
      · cases u
        · intro step; cases step
        · exact fun step => step

theorem cut_word (hd : 0 < d) (a : ℕ) (S : Finset ℕ) : cut (d*a) (word d S) = word d (S.filter (a ≤ ·)) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [cut_bit,word_bit hd,word_bit hd]
  by_cases c : d ∣ n
  · obtain ⟨m,rfl⟩ := c
    rw [Nat.mul_div_cancel_left _ hd]
    by_cases e : a ≤ m
    · have : d*a ≤ d*m := Nat.mul_le_mul_left d e
      simp [e,this]
    · have : ¬d*a ≤ d*m := fun f => e (Nat.le_of_mul_le_mul_left f hd)
      simp [e,this]
  · simp [c]

theorem DeadR.part (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) {k R lo m : ℕ}
    (h : partR d (word d J) M w t k R lo m = true) (r : DeadR d N J (k+1) R (lo+m)) : DeadR d N J (k+1) R lo := by
  intro B cl hB
  by_cases ex : ∃ b ∈ B, b < lo+m
  · obtain ⟨b,hb,lt⟩ := ex
    have ne : B.Nonempty := ⟨b,hb⟩
    have hx := B.min'_mem ne
    have least : ∀ i ∈ B, B.min' ne ≤ i := fun i hi => B.min'_le i hi
    obtain ⟨_,x1,x2⟩ := hB _ hx
    have yes := partR_ok m h (B.min' ne) x1 (lt_of_le_of_lt (least b hb) lt) x2
    have BN : B ⊆ range N := fun i hi => mem_range.mpr (hB i hi).1
    rw [full_word c hM hw,land_word c.hd,cut_word c.hd] at yes
    generalize hX : (((range N).filter fun i => R.testBit (d*i) = true).filter fun i => B.min' ne + 1 ≤ i) = X at yes
    have XN : X ⊆ range N := by
      rw [← hX]
      exact (filter_subset _ _).trans (filter_subset _ _)
    have BX : B.erase (B.min' ne) ⊆ X := by
      intro i hi
      obtain ⟨n,hi⟩ := mem_erase.mp hi
      rw [← hX]
      have := least i hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨BN hi,(hB i hi).2.2⟩,by omega⟩
    have q : Nat.mod (word d X) w = X.card := by
      rw [hw]
      exact count1 _ (by have := c.count XN (empty_subset _); simpa using this)
    by_contra big
    have no := step_r c hM (next := gph (word d J) M w t k) BN cl
      (fun Z' R' C' B' n'' a1 a2 a3 a4 a5 a6 a7 _ a8 a9 => gph_ok c hM hw k Z' R' C' B' n'' a1 a2 a3 a4 a6 a7 (cl.sub a5) a9 (by omega))
      _ hx X XN BX (X.card+1) (by omega)
    have same : (fun X : ℕ => (fun z => gph (word d J) M w t k z (Nat.xor X z) (Nat.mod X w))
        (Nat.land X (Nat.mod (Nat.mul (word d J) (2^(d*B.min' ne))) M))) (word d X) = false := by
      change gph (word d J) M w t k (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*B.min' ne))) M))
        (Nat.xor (word d X) (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*B.min' ne))) M))) (Nat.mod (word d X) w) = false
      rw [q]
      exact no
    rw [same] at yes
    cases yes
  · push Not at ex
    exact r B cl fun b hb => ⟨(hB b hb).1,ex b hb,(hB b hb).2.2⟩

theorem DeadR.none {k R : ℕ} : DeadR d N J (k+1) R N := by
  intro B _ hB
  have : B = ∅ := eq_empty_of_forall_notMem fun b hb => by
    have := hB b hb
    omega
  rw [this,card_empty]
  omega

/-- When the first clique is complete, only the second set is left. -/
theorem Dead.openR {k : ℕ} {s : ℕ × ℕ} (h : DeadR d N J k s.2 0) : Dead d N J I (Clu N J) k s N := by
  intro A B _ _ cl hA hB
  have : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
    have := hA a ha
    omega
  rw [this,card_empty,zero_add]
  exact h B cl fun b hb => ⟨(hB b hb).1,Nat.zero_le _,(hB b hb).2⟩

/-! ### Points and pairs -/

/-- Every point of B is joined to at most one other. -/
def Mat (N : ℕ) (J B : Finset ℕ) : Prop := ∀ a ∈ B, ∀ b ∈ B, ∀ x ∈ B, b ∈ spin N a J → x ∈ spin N a J → b = x

/-- One step from the lowest point x of B: the partner of x, if there is one, and the other points. -/
theorem step_p (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) {k : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (ih : ∀ Z R C B n, Z ⊆ range N → R ⊆ range N → C ⊆ Z → B ⊆ R → C.card ≤ 1 → Off N J C B → Mat N J B →
      (∀ a ∈ B, ∀ b ∈ B, b ∈ spin N a J → b ∈ spin N a I) → R.card ≤ n → k ≤ C.card + B.card → next (word d Z) (word d R) n = false)
    {B : Finset ℕ} (hB : B ⊆ range N) (mat : Mat N J B) (near : ∀ a ∈ B, ∀ b ∈ B, b ∈ spin N a J → b ∈ spin N a I) (big : k+1 ≤ B.card) :
    ∀ x ∈ B, ∀ X ⊆ range N, B.erase x ⊆ X →
      (fun r => next (Nat.land (word d X) (Nat.mod (Nat.mul (word d I) (2^(d*x))) M)) r (Nat.mod r w))
        (Nat.xor (word d X) (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))) = false := by
  classical
  intro x hx X hX hB'
  change next (Nat.land (word d X) (Nat.mod (Nat.mul (word d I) (2^(d*x))) M))
    (Nat.xor (word d X) (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M)))
    (Nat.mod (Nat.xor (word d X) (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))) w) = false
  have s2 : X \ (X ∩ spin N x J) ⊆ range N := sdiff_subset.trans hX
  have xN := mem_range.mp (hB hx)
  have one : Nat.mod (word d (X \ (X ∩ spin N x J))) w = (X \ (X ∩ spin N x J)).card := by
    rw [hw]
    exact count1 _ (by have := c.count s2 (empty_subset _); simpa using this)
  rw [c.turn hM c.sub,c.turn hM hI,word_land c.hd,word_land c.hd,word_xor c.hd inter_subset_left,one]
  refine ih _ _ ((B.erase x).filter (· ∈ spin N x J)) ((B.erase x).filter (· ∉ spin N x J)) _ (inter_subset_left.trans hX) s2
    ?_ ?_ ?_ ?_ ?_ ?_ le_rfl ?_
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hB' a,near x hx i (mem_of_mem_erase a) b⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hB' a,fun m => b (mem_inter.mp m).2⟩
  · refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    exact mat x hx a (mem_of_mem_erase a1) b (mem_of_mem_erase b1) a2 b2
  · intro a ha b hb m
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    have aB := mem_of_mem_erase a1
    exact ne_of_mem_erase b1 (mat a aB b (mem_of_mem_erase b1) x hx m (c.sym x xN a (mem_range.mp (hB aB)) a2))
  · exact fun a ha b hb e he => mat a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1) e
      (mem_of_mem_erase (mem_filter.mp he).1)
  · exact fun a ha b hb => near a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1)
  · rw [card_filter_add_card_filter_not,card_erase_of_mem hx]
    omega

theorem prs_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) : ∀ k Z R C B n, Z ⊆ range N → R ⊆ range N →
    C ⊆ Z → B ⊆ R → C.card ≤ 1 → Off N J C B → Mat N J B → (∀ a ∈ B, ∀ b ∈ B, b ∈ spin N a J → b ∈ spin N a I) → R.card ≤ n →
    k ≤ C.card + B.card → prs (word d J) (word d I) M w t k (word d Z) (word d R) n = false := by
  classical
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro Z R C B n hZ hR hC hB small off mat near hn hk
    have cb := card_le_card hB
    have b1 : Nat.ble (Nat.succ n) k = false := by
      rw [← Bool.not_eq_true,Nat.ble_eq]
      omega
    have one : ∀ {S : Finset ℕ}, S ⊆ range N → Nat.mod (word d S) w = S.card := fun h => by
      rw [hw]
      exact count1 _ (by have := c.count h (empty_subset _); simpa using this)
    rw [prs_succ,b1]
    by_contra yes
    obtain ⟨f,g⟩ := each_ok c.hd t Z (by simpa using yes)
    rcases C.eq_empty_or_nonempty with z|⟨z,hz⟩
    · rw [z,card_empty] at hk
      refine absurd f (Bool.not_eq_true _ ▸ ?_)
      refine loop_ok (k := k) c.hd (range N) B 0 0 le_rfl (by omega) ?_ ?_ t R n hR hB (by omega)
      · exact fun x hx X hX hB' _ _ => step_p c hM hw hI (next := prs (word d J) (word d I) M w t k) ih (hB.trans hR) mat near (by omega) x hx X hX hB'
      · intro e'
        rw [e'] at hk
        simp at hk
    · have := g z (hC hz)
      have s2 : R \ (R ∩ spin N z J) ⊆ range N := sdiff_subset.trans hR
      have h0 : (0:ℕ) = word d ∅ := by simp [word]
      change prs (word d J) (word d I) M w t k 0 (Nat.xor (word d R) (Nat.land (word d R) (Nat.mod (Nat.mul (word d J) (2^(d*z))) M)))
        (Nat.mod (Nat.xor (word d R) (Nat.land (word d R) (Nat.mod (Nat.mul (word d J) (2^(d*z))) M))) w) = true at this
      rw [c.turn hM c.sub,word_land c.hd,word_xor c.hd inter_subset_left,one s2,h0,
        ih ∅ _ ∅ B _ (empty_subset _) s2 le_rfl (not_near (fun a ha b hb => (mem_singleton.mp ha) ▸ off z hz b hb) hB) (by simp)
          (by intro a ha; simp at ha) mat near le_rfl (by simp; omega)] at this
      cases this

/-- All choices of x in R with lo ≤ x < lo+m as the lowest point. -/
noncomputable def partP (d J I M w t k R lo m : ℕ) : Bool :=
  Nat.rec true (fun j rest => Bool.rec rest
    (Bool.rec false rest ((fun X : ℕ => (fun r => prs J I M w t k (Nat.land X (Nat.mod (Nat.mul I (2^(d*(lo+j)))) M)) r (Nat.mod r w))
      (Nat.xor X (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+j)))) M)))) (cut (d*(lo+j+1)) R)))
    (Nat.testBit R (d*(lo+j)))) m

/-- R contains no k points and pairs, joined by elements of I, that are all at least lo. -/
def DeadP (d N : ℕ) (J I : Finset ℕ) (k R lo : ℕ) : Prop :=
  ∀ B : Finset ℕ, Mat N J B → (∀ a ∈ B, ∀ b ∈ B, b ∈ spin N a J → b ∈ spin N a I) → (∀ b ∈ B, b < N ∧ lo ≤ b ∧ R.testBit (d*b) = true) →
    B.card < k

theorem partP_ok {J I k R lo : ℕ} : ∀ m, partP d J I M w t k R lo m = true → ∀ x, lo ≤ x → x < lo+m → R.testBit (d*x) = true →
    (fun X : ℕ => (fun r => prs J I M w t k (Nat.land X (Nat.mod (Nat.mul I (2^(d*x))) M)) r (Nat.mod r w))
      (Nat.xor X (Nat.land X (Nat.mod (Nat.mul J (2^(d*x))) M)))) (cut (d*(x+1)) R) = true := by
  intro m
  induction m with
  | zero => intro _ x a b; omega
  | succ m ih =>
    intro h x a b hx
    have step : (Bool.rec (partP d J I M w t k R lo m) (Bool.rec false (partP d J I M w t k R lo m)
      ((fun X : ℕ => (fun r => prs J I M w t k (Nat.land X (Nat.mod (Nat.mul I (2^(d*(lo+m)))) M)) r (Nat.mod r w))
        (Nat.xor X (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+m)))) M)))) (cut (d*(lo+m+1)) R)) : Bool)
      (Nat.testBit R (d*(lo+m))) : Bool) = true := h
    generalize v : (fun X : ℕ => (fun r => prs J I M w t k (Nat.land X (Nat.mod (Nat.mul I (2^(d*(lo+m)))) M)) r (Nat.mod r w))
        (Nat.xor X (Nat.land X (Nat.mod (Nat.mul J (2^(d*(lo+m)))) M)))) (cut (d*(lo+m+1)) R) = u at step
    by_cases l : x = lo+m
    · subst l
      rw [hx] at step
      rw [v]
      cases u
      · cases step
      · rfl
    · refine ih ?_ x a (by omega) hx
      revert step
      cases Nat.testBit R (d*(lo+m))
      · exact fun step => step
      · cases u
        · intro step; cases step
        · exact fun step => step

theorem DeadP.part (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (hI : I ⊆ range N) {S : Finset ℕ} (hS : S ⊆ range N) {k lo m : ℕ}
    (h : partP d (word d J) (word d I) M w t k (word d S) lo m = true) (r : DeadP d N J I (k+1) (word d S) (lo+m)) :
    DeadP d N J I (k+1) (word d S) lo := by
  intro B mat near hB
  by_cases ex : ∃ b ∈ B, b < lo+m
  · obtain ⟨b,hb,lt⟩ := ex
    have ne : B.Nonempty := ⟨b,hb⟩
    have hx := B.min'_mem ne
    have least : ∀ i ∈ B, B.min' ne ≤ i := fun i hi => B.min'_le i hi
    obtain ⟨_,x1,x2⟩ := hB _ hx
    have yes := partP_ok m h (B.min' ne) x1 (lt_of_le_of_lt (least b hb) lt) x2
    rw [cut_word c.hd] at yes
    by_contra big
    have no := step_p c hM hw hI (next := prs (word d J) (word d I) M w t k) (fun Z R C B n => prs_ok c hM hw hI k Z R C B n)
      (fun i hi => mem_range.mpr (hB i hi).1) mat near (by omega) _ hx (S.filter fun i => B.min' ne + 1 ≤ i) ((filter_subset _ _).trans hS)
      (fun i hi => by
        obtain ⟨n,hi⟩ := mem_erase.mp hi
        have := least i hi
        have m := (hB i hi).2.2
        rw [word_digit c.hd] at m
        exact mem_filter.mpr ⟨of_decide_eq_true m,by omega⟩)
    rw [no] at yes
    cases yes
  · push Not at ex
    exact r B mat near fun b hb => ⟨(hB b hb).1,ex b hb,(hB b hb).2.2⟩

theorem DeadP.none {k R : ℕ} : DeadP d N J I (k+1) R N := by
  intro B _ _ hB
  have : B = ∅ := eq_empty_of_forall_notMem fun b hb => by
    have := hB b hb
    omega
  rw [this,card_empty]
  omega

end Copies.Wheel
