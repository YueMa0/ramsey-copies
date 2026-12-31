/- Searches in a circulant graph on {0,…,N-1}: i and i' are joined when i - i' lies in J modulo N.  All sets are words (Words.lean).
   A state consists of the points P that can still join the clique A and the points Y for a second set B; every point of B differs
   from every point of A by an element of I.  `fph` chooses the points of A in increasing order and leaves B to a second search `e`.
   The functions are written with the recursors because this is what the kernel evaluates. -/
import RamseyCopies.Words

namespace Copies.Wheel
open Finset Search

/-! ### The searches; the answer true means that there is no solution with k points -/

/-- Go through the digits of X from below: `body b X' n` for the lowest digit b, where X' is the rest, and `fin n` when X is used up.
n bounds the number of points that are left, and the answer is true when fewer than k+1 are left. -/
noncomputable def loop (k : ℕ) (body : ℕ → ℕ → ℕ → Bool) (fin : ℕ → Bool) (t : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ next X n =>
    Bool.rec
      (Bool.rec ((fun X' => (Bool.rec false (next X' (Nat.pred n)) (body (Nat.xor X X') X' n) : Bool)) (clr X)) (fin n) (Nat.beq X 0))
      true (Nat.ble n k)) t

/-- Cliques in X. -/
noncomputable def clq (J M w t : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) fun k next =>
    loop k (fun b X _ => (fun Y => next Y (Nat.mod Y w)) (Nat.land X (Nat.mod (Nat.mul J b) M))) (fun _ => true) t

/-- A clique in Z and a disjoint union of cliques in R, not joined to each other. -/
noncomputable def gph (J M w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) fun k next Z R =>
    loop k (fun b Z _ => (fun r => (fun z s => next z s (Nat.mod (Nat.add z s) w)) (Nat.land Z r) (Nat.xor R (Nat.land R r)))
        (Nat.mod (Nat.mul J b) M))
      (loop k (fun b R n => (fun z => next z (Nat.xor R z) (Nat.pred n)) (Nat.land R (Nat.mod (Nat.mul J b) M))) (fun _ => true) t R)
      t Z

/-- The lowest point x of a set in R; the rest is divided into the points joined to x and the others, and searched by `next`. -/
noncomputable def first (J M t : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun k _ =>
    loop k (fun b R n => (fun z => next k z (Nat.xor R z) (Nat.pred n)) (Nat.land R (Nat.mod (Nat.mul J b) M))) (fun _ => true) t) k

/-- A clique in Z and at most s cliques in R, no two of them joined to each other. -/
noncomputable def mph (J M w t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun k Z _ _ => clq J M w t k Z (Nat.mod Z w)) fun _ more =>
    Nat.rec (fun _ _ _ => false) fun k next Z R =>
      loop k (fun b Z _ => (fun r => (fun z s => next z s (Nat.mod (Nat.add z s) w)) (Nat.land Z r) (Nat.xor R (Nat.land R r)))
          (Nat.mod (Nat.mul J b) M))
        (first J M t more (Nat.succ k) R) t Z

/-- The points of A in P; then the search e for B in Y. -/
noncomputable def fph (J I M w t : ℕ) (e : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) fun k next P Y =>
    loop k (fun b P _ => (fun p y => next p y (Nat.mod (Nat.add p y) w)) (Nat.land P (Nat.mod (Nat.mul J b) M))
        (Nat.land Y (Nat.mod (Nat.mul I b) M)))
      (e (Nat.succ k) Y) t P

/-- All digits of X. -/
noncomputable def each (body : ℕ → Bool) (fin : Bool) (t : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ next X =>
    Bool.rec ((fun X' => (Bool.rec false (next X') (body (Nat.xor X X')) : Bool)) (clr X)) fin (Nat.beq X 0)) t

/-- Points and pairs of joined points: Z contains the possible partners of the last point, R the other points, n of them.
The points of a pair differ by an element of I. -/
noncomputable def prs (J I M w t : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => false) fun k next Z R n =>
    Bool.rec
      (each (fun b => (fun r => next 0 r (Nat.mod r w)) (Nat.xor R (Nat.land R (Nat.mod (Nat.mul J b) M))))
        (loop k (fun b R _ => (fun r => next (Nat.land R (Nat.mod (Nat.mul I b) M)) r (Nat.mod r w))
            (Nat.xor R (Nat.land R (Nat.mod (Nat.mul J b) M)))) (fun _ => true) t R n)
        t Z)
      true (Nat.ble (Nat.succ n) k)

/-! ### The recursion equations -/

theorem clq_succ (J M w t k X n : ℕ) : clq J M w t (k+1) X n =
    loop k (fun b X _ => (fun Y => clq J M w t k Y (Nat.mod Y w)) (Nat.land X (Nat.mod (Nat.mul J b) M))) (fun _ => true) t X n := rfl

theorem gph_succ (J M w t k Z R n : ℕ) : gph J M w t (k+1) Z R n =
    loop k (fun b Z _ => (fun r => (fun z s => gph J M w t k z s (Nat.mod (Nat.add z s) w)) (Nat.land Z r) (Nat.xor R (Nat.land R r)))
        (Nat.mod (Nat.mul J b) M))
      (loop k (fun b R n => (fun z => gph J M w t k z (Nat.xor R z) (Nat.pred n)) (Nat.land R (Nat.mod (Nat.mul J b) M))) (fun _ => true) t R)
      t Z n := rfl

theorem first_succ (J M t : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) (k R n : ℕ) : first J M t next (k+1) R n =
    loop k (fun b R n => (fun z => next k z (Nat.xor R z) (Nat.pred n)) (Nat.land R (Nat.mod (Nat.mul J b) M))) (fun _ => true) t R n := rfl

theorem mph_zero (J M w t k Z R n : ℕ) : mph J M w t 0 k Z R n = clq J M w t k Z (Nat.mod Z w) := rfl

theorem mph_succ (J M w t s k Z R n : ℕ) : mph J M w t (s+1) (k+1) Z R n =
    loop k (fun b Z _ => (fun r => (fun z s' => mph J M w t (s+1) k z s' (Nat.mod (Nat.add z s') w)) (Nat.land Z r) (Nat.xor R (Nat.land R r)))
        (Nat.mod (Nat.mul J b) M))
      (first J M t (mph J M w t s) (k+1) R) t Z n := rfl

theorem fph_succ (J I M w t : ℕ) (e : ℕ → ℕ → ℕ → Bool) (k P Y n : ℕ) : fph J I M w t e (k+1) P Y n =
    loop k (fun b P _ => (fun p y => fph J I M w t e k p y (Nat.mod (Nat.add p y) w)) (Nat.land P (Nat.mod (Nat.mul J b) M))
        (Nat.land Y (Nat.mod (Nat.mul I b) M))) (e (k+1) Y) t P n := rfl

theorem prs_succ (J I M w t k Z R n : ℕ) : prs J I M w t (k+1) Z R n =
    Bool.rec
      (each (fun b => (fun r => prs J I M w t k 0 r (Nat.mod r w)) (Nat.xor R (Nat.land R (Nat.mod (Nat.mul J b) M))))
        (loop k (fun b R _ => (fun r => prs J I M w t k (Nat.land R (Nat.mod (Nat.mul I b) M)) r (Nat.mod r w))
            (Nat.xor R (Nat.land R (Nat.mod (Nat.mul J b) M)))) (fun _ => true) t R n)
        t Z)
      true (Nat.ble (Nat.succ n) k) := rfl

/-! ### The loops -/

variable {d N : ℕ}

/-- If S, a part of X, belongs to a solution with m other points for which there are r places, the loop answers false. -/
theorem loop_ok (hd : 0 < d) {k : ℕ} {body : ℕ → ℕ → ℕ → Bool} {fin : ℕ → Bool} (U S : Finset ℕ) (m r : ℕ) (mr : m ≤ r)
    (big : k < S.card + m)
    (hb : ∀ x ∈ S, ∀ X ⊆ U, S.erase x ⊆ X → ∀ n, X.card + r < n → body (2^(d*x)) (word d X) n = false)
    (hf : S = ∅ → ∀ n, r ≤ n → fin n = false) :
    ∀ t X n, X ⊆ U → S ⊆ X → X.card + r ≤ n → loop k body fin t (word d X) n = false := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro X n sub hS hn
    have c := card_le_card hS
    have b1 : Nat.ble n k = false := by
      rw [← Bool.not_eq_true,Nat.ble_eq]
      omega
    change (Bool.rec (Bool.rec (Bool.rec false (loop k body fin t (clr (word d X)) (Nat.pred n))
      (body (Nat.xor (word d X) (clr (word d X))) (clr (word d X)) n) : Bool) (fin n) (Nat.beq (word d X) 0) : Bool)
      true (Nat.ble n k) : Bool) = false
    rw [b1,word_zero hd]
    by_cases z : X = ∅
    · have s0 : S = ∅ := subset_empty.mp (z ▸ hS)
      rw [decide_eq_true z]
      exact hf s0 n (by omega)
    · rw [decide_eq_false z]
      have ne := nonempty_iff_ne_empty.mpr z
      have hx := X.min'_mem ne
      obtain ⟨e1,e2⟩ := word_clr hd hx fun i hi => X.min'_le i hi
      have cc := card_erase_of_mem hx
      have pos := card_pos.mpr ne
      change (Bool.rec false (loop k body fin t (clr (word d X)) (Nat.pred n))
        (body (Nat.xor (word d X) (clr (word d X))) (clr (word d X)) n) : Bool) = false
      rw [e2,e1]
      by_cases s : X.min' ne ∈ S
      · rw [hb _ s (X.erase (X.min' ne)) ((erase_subset _ _).trans sub) (erase_subset_erase _ hS) n (by omega)]
      · have := ih (X.erase (X.min' ne)) (Nat.pred n) ((erase_subset _ _).trans sub)
          (fun i hi => mem_erase.mpr ⟨fun e => s (e ▸ hi),hS hi⟩) (by rw [Nat.pred_eq_sub_one]; omega)
        rw [this]
        cases body (2^(d*X.min' ne)) (word d (X.erase (X.min' ne))) n <;> rfl

theorem each_ok (hd : 0 < d) {body : ℕ → Bool} {fin : Bool} : ∀ t X, each body fin t (word d X) = true →
    fin = true ∧ ∀ x ∈ X, body (2^(d*x)) = true := by
  intro t
  induction t with
  | zero => intro X h; cases h
  | succ t ih =>
    intro X h
    change (Bool.rec (Bool.rec false (each body fin t (clr (word d X))) (body (Nat.xor (word d X) (clr (word d X)))) : Bool)
      fin (Nat.beq (word d X) 0) : Bool) = true at h
    rw [word_zero hd] at h
    by_cases z : X = ∅
    · rw [decide_eq_true z] at h
      exact ⟨h,by simp [z]⟩
    · rw [decide_eq_false z] at h
      have ne := nonempty_iff_ne_empty.mpr z
      have hx := X.min'_mem ne
      obtain ⟨e1,e2⟩ := word_clr hd hx fun i hi => X.min'_le i hi
      change (Bool.rec false (each body fin t (clr (word d X))) (body (Nat.xor (word d X) (clr (word d X)))) : Bool) = true at h
      rw [e2,e1] at h
      cases b : body (2^(d*X.min' ne))
      · rw [b] at h
        cases h
      · rw [b] at h
        obtain ⟨f,g⟩ := ih _ h
        refine ⟨f,fun x m => ?_⟩
        by_cases c : x = X.min' ne
        · rw [c]
          exact b
        · exact g x (mem_erase.mpr ⟨c,m⟩)

/-! ### The graph -/

/-- What the searches need: the digits are large enough, and J is a symmetric set of differences without 0. -/
structure Ctx (d N : ℕ) (J : Finset ℕ) : Prop where
  two : 2 ≤ d
  pos : 0 < N
  room : 2*N < 2^d-1
  sub : J ⊆ range N
  sym : ∀ a < N, ∀ b < N, b ∈ spin N a J → a ∈ spin N b J

/-- A is a clique. -/
def Cl (N : ℕ) (J A : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → b ∈ spin N a J
/-- B is a disjoint union of cliques. -/
def Clu (N : ℕ) (J B : Finset ℕ) : Prop := ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ c → b ∈ spin N a J → c ∈ spin N b J → c ∈ spin N a J
/-- No point of A is joined to a point of B. -/
def Off (N : ℕ) (J A B : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ B, b ∉ spin N a J
/-- At most s points of B are pairwise not joined. -/
def Few (N : ℕ) (J : Finset ℕ) (s : ℕ) (B : Finset ℕ) : Prop := ∀ I ⊆ B, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → b ∉ spin N a J) → I.card ≤ s

variable {J : Finset ℕ} {M w t : ℕ}

theorem card_range {S : Finset ℕ} (h : S ⊆ range N) : S.card ≤ N := by
  simpa using card_le_card h

theorem Ctx.count (c : Ctx d N J) {S T : Finset ℕ} (hS : S ⊆ range N) (hT : T ⊆ range N) : S.card + T.card < 2^d-1 := by
  have := card_range hS
  have := card_range hT
  have := c.room
  omega

theorem Ctx.turn (c : Ctx d N J) (hM : M = 2^(d*N)-1) {S : Finset ℕ} (hS : S ⊆ range N) (x : ℕ) :
    Nat.mod (Nat.mul (word d S) (2^(d*x))) M = word d (spin N x S) := by
  rw [hM]
  exact word_spin c.two c.pos hS x

theorem Ctx.hd (c : Ctx d N J) : 0 < d := by have := c.two; omega

theorem clq_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) : ∀ k X S n, X ⊆ range N → S ⊆ X → Cl N J S → X.card ≤ n →
    k ≤ S.card → clq (word d J) M w t k (word d X) n = false := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro X S n sub hS cl hn hk
    rw [clq_succ]
    refine loop_ok (k := k) c.hd (range N) S 0 0 le_rfl (by omega) ?_ ?_ t X n sub hS (by omega)
    · intro x hx Y hY hS' n' _
      change clq (word d J) M w t k (Nat.land (word d Y) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
        (Nat.mod (Nat.land (word d Y) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M)) w) = false
      have s1 : Y ∩ spin N x J ⊆ range N := inter_subset_left.trans hY
      have e : Nat.mod (word d (Y ∩ spin N x J)) w = (Y ∩ spin N x J).card := by
        rw [hw]
        exact count1 _ (by have := c.count s1 (empty_subset _); simpa using this)
      rw [c.turn hM c.sub,word_land c.hd,e]
      refine ih _ (S.erase x) _ s1 ?_ (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne) le_rfl
        (by rw [card_erase_of_mem hx]; omega)
      intro i hi
      exact mem_inter.mpr ⟨hS' hi,cl x hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm⟩
    · intro e
      rw [e] at hk
      simp at hk

theorem not_near (h : Off N J ({x} : Finset ℕ) B) {R : Finset ℕ} (hB : B ⊆ R) : B ⊆ R \ (R ∩ spin N x J) := by
  intro b hb
  exact mem_sdiff.mpr ⟨hB hb,fun m => h x (mem_singleton_self x) b hb (mem_inter.mp m).2⟩

/-- One step in the clique of Z, for both searches with a clique and a second set. -/
theorem step_z (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) {next : ℕ → ℕ → ℕ → Bool} {C B R : Finset ℕ}
    (hR : R ⊆ range N) (hB : B ⊆ R) (cl : Cl N J C) (off : Off N J C B)
    (ih : ∀ Z R C' n, Z ⊆ range N → R ⊆ range N → C' ⊆ Z → B ⊆ R → Cl N J C' → Off N J C' B → C'.card + 1 = C.card → Z.card + R.card ≤ n →
      next (word d Z) (word d R) n = false) :
    ∀ x ∈ C, ∀ X ⊆ range N, C.erase x ⊆ X → ∀ n : ℕ, X.card + R.card < n →
      (fun b Z (_ : ℕ) => (fun r => (fun z s => next z s (Nat.mod (Nat.add z s) w)) (Nat.land Z r) (Nat.xor (word d R) (Nat.land (word d R) r)))
        (Nat.mod (Nat.mul (word d J) b) M)) (2^(d*x)) (word d X) n = false := by
  intro x hx X hX hC n _
  change next (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
    (Nat.xor (word d R) (Nat.land (word d R) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M)))
    (Nat.mod (Nat.add (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
      (Nat.xor (word d R) (Nat.land (word d R) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M)))) w) = false
  have s1 : X ∩ spin N x J ⊆ range N := inter_subset_left.trans hX
  have s2 : R \ (R ∩ spin N x J) ⊆ range N := sdiff_subset.trans hR
  rw [c.turn hM c.sub,word_land c.hd,word_land c.hd,word_xor c.hd inter_subset_left,hw,count2 _ _ (c.count s1 s2)]
  refine ih _ _ (C.erase x) _ s1 s2 ?_ ?_ (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne)
    (fun a ha b hb => off a (mem_of_mem_erase ha) b hb) ?_ le_rfl
  · intro i hi
    exact mem_inter.mpr ⟨hC hi,cl x hx i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm⟩
  · exact not_near (fun a ha b hb => (mem_singleton.mp ha) ▸ off x hx b hb) hB
  · rw [card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega

/-- One step from the lowest point x of a set B in R: the points joined to x and the others. -/
theorem step_r (c : Ctx d N J) (hM : M = 2^(d*N)-1) {next : ℕ → ℕ → ℕ → Bool} {B : Finset ℕ} (hB : B ⊆ range N)
    (cl : Clu N J B)
    (ih : ∀ Z R C B' n, Z ⊆ range N → R ⊆ range N → C ⊆ Z → B' ⊆ R → B' ⊆ B → Cl N J C → Off N J C B' → (∃ x ∈ B, x ∉ B' ∧ Off N J {x} B') →
      C.card + B'.card + 1 = B.card → Z.card + R.card ≤ n → next (word d Z) (word d R) n = false) :
    ∀ x ∈ B, ∀ X ⊆ range N, B.erase x ⊆ X → ∀ n : ℕ, X.card + 0 < n →
      (fun b R n => (fun z => next z (Nat.xor R z) (Nat.pred n)) (Nat.land R (Nat.mod (Nat.mul (word d J) b) M)))
        (2^(d*x)) (word d X) n = false := by
  classical
  intro x hx X hX hB' n hn
  change next (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))
    (Nat.xor (word d X) (Nat.land (word d X) (Nat.mod (Nat.mul (word d J) (2^(d*x))) M))) (Nat.pred n) = false
  have xN := mem_range.mp (hB hx)
  rw [c.turn hM c.sub,word_land c.hd,word_xor c.hd inter_subset_left]
  refine ih _ _ ((B.erase x).filter (· ∈ spin N x J)) ((B.erase x).filter (· ∉ spin N x J)) _ (inter_subset_left.trans hX)
    (sdiff_subset.trans hX) ?_ ?_ ((filter_subset _ _).trans (erase_subset _ _)) ?_ ?_
    ⟨x,hx,fun m => (mem_erase.mp (mem_filter.mp m).1).1 rfl,?_⟩ ?_ ?_
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hB' a,b⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hB' a,fun m => b (mem_inter.mp m).2⟩
  · intro a ha b hb ne
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    have aB := mem_of_mem_erase a1
    exact cl a aB x hx b (mem_of_mem_erase b1) ne (c.sym x xN a (mem_range.mp (hB aB)) a2) b2
  · intro a ha b hb m
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    exact b2 (cl x hx a (mem_of_mem_erase a1) b (mem_of_mem_erase b1) (ne_of_mem_erase b1).symm a2 m)
  · intro a ha b hb
    rw [mem_singleton.mp ha]
    exact (mem_filter.mp hb).2
  · have e1 := card_filter_add_card_filter_not (s := B.erase x) (· ∈ spin N x J)
    rw [e1,card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  · have e2 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := X) (s₂ := spin N x J))
    rw [Nat.pred_eq_sub_one]
    omega

theorem Clu.sub {A B : Finset ℕ} (h : Clu N J B) (s : A ⊆ B) : Clu N J A :=
  fun a ha b hb e he ne x y => h a (s ha) b (s hb) e (s he) ne x y

theorem gph_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) : ∀ k Z R C B n, Z ⊆ range N → R ⊆ range N → C ⊆ Z → B ⊆ R →
    Cl N J C → Off N J C B → Clu N J B → Z.card + R.card ≤ n → k ≤ C.card + B.card →
    gph (word d J) M w t k (word d Z) (word d R) n = false := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro Z R C B n hZ hR hC hB cl off clu hn hk
    rw [gph_succ]
    refine loop_ok (k := k) c.hd (range N) C B.card R.card (card_le_card hB) (by omega) ?_ ?_ t Z n hZ hC hn
    · exact step_z c hM hw hR hB cl off fun Z' R' C' n' a1 a2 a3 a4 a5 a6 a7 a8 =>
        ih Z' R' C' B n' a1 a2 a3 a4 a5 a6 clu a8 (by omega)
    · intro e n' hn'
      rw [e,card_empty] at hk
      refine loop_ok (k := k) c.hd (range N) B 0 0 le_rfl (by omega) ?_ ?_ t R n' hR hB (by omega)
      · exact step_r c hM (hB.trans hR) clu fun Z' R' C' B' n'' a1 a2 a3 a4 a5 a6 a7 _ a8 a9 =>
          ih Z' R' C' B' n'' a1 a2 a3 a4 a6 a7 (clu.sub a5) a9 (by omega)
      · intro e'
        rw [e'] at hk
        simp at hk

/-! ### The second searches -/

/-- The search e finds every set B with the property `Bs`. -/
def End (d N : ℕ) (Bs : Finset ℕ → Prop) (e : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ k T B n, 1 ≤ k → T ⊆ range N → B ⊆ T → Bs B → T.card ≤ n → k ≤ B.card → e k (word d T) n = false

/-- A disjoint union of cliques. -/
theorem end_r (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) :
    End d N (Clu N J) (first (word d J) M t (gph (word d J) M w t)) := by
  intro k T B n hk hT hB cl hn big
  obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  rw [first_succ]
  refine loop_ok (k := k) c.hd (range N) B 0 0 le_rfl (by omega) ?_ ?_ t T n hT hB (by omega)
  · exact step_r c hM (hB.trans hT) cl fun Z' R' C' B' n'' a1 a2 a3 a4 a5 a6 a7 _ a8 a9 =>
      gph_ok c hM hw k Z' R' C' B' n'' a1 a2 a3 a4 a6 a7 (cl.sub a5) a9 (by omega)
  · intro e
    rw [e] at big
    simp at big

theorem spin_zero (hJ : J ⊆ range N) : spin N 0 J = J := by
  unfold spin
  calc J.image (fun i => (i+0) % N) = J.image id :=
        image_congr fun i hi => by simpa using Nat.mod_eq_of_lt (mem_range.mp (hJ hi))
    _ = J := image_id

/-- B and the point 0 together are a disjoint union of cliques. -/
theorem end_t (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) : End d N (fun B => 0 ∉ B ∧ Clu N J (insert 0 B))
    fun k Y n => gph (word d J) M w t k (Nat.land Y (word d J)) (Nat.xor Y (Nat.land Y (word d J))) n := by
  classical
  intro k T B n hk hT hB ⟨h0,cl⟩ hn big
  change gph (word d J) M w t k (Nat.land (word d T) (word d J)) (Nat.xor (word d T) (Nat.land (word d T) (word d J))) n = false
  rw [word_land c.hd,word_xor c.hd inter_subset_left]
  have z := spin_zero c.sub
  have m0 := mem_insert_self 0 B
  have mB : ∀ {b}, b ∈ B → b ∈ insert 0 B := fun h => mem_insert_of_mem h
  have ne : ∀ {b}, b ∈ B → 0 ≠ b := fun h e => h0 (e ▸ h)
  refine gph_ok c hM hw k _ _ (B.filter (· ∈ J)) (B.filter (· ∉ J)) n (inter_subset_left.trans hT) (sdiff_subset.trans hT) ?_ ?_ ?_ ?_
    (cl.sub ((filter_subset _ _).trans (subset_insert _ _))) ?_ ?_
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨hB a,b⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hB a,fun m => b (mem_inter.mp m).2⟩
  · intro a ha b hb nn
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    refine cl a (mB a1) 0 m0 b (mB b1) nn (c.sym 0 c.pos a (mem_range.mp (hT (hB a1))) ?_) ?_ <;> rwa [z]
  · intro a ha b hb m
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    refine b2 ?_
    have := cl 0 m0 a (mB a1) b (mB b1) (ne b1) (by rwa [z]) m
    rwa [z] at this
  · have := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := T) (s₂ := J))
    omega
  · rw [card_filter_add_card_filter_not]
    exact big

/-- The lowest point of B, its clique and the rest with one clique less. -/
theorem first_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) {s : ℕ} {next : ℕ → ℕ → ℕ → ℕ → Bool}
    (ok : ∀ k Z R C B n, Z ⊆ range N → R ⊆ range N → C ⊆ Z → B ⊆ R → Cl N J C → Off N J C B → Clu N J B → Few N J s B →
      Z.card + R.card ≤ n → k ≤ C.card + B.card → next k (word d Z) (word d R) n = false) :
    End d N (fun B => Clu N J B ∧ Few N J (s+1) B) (first (word d J) M t next) := by
  intro k T B n hk hT hB ⟨cl,few⟩ hn big
  obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  rw [first_succ]
  refine loop_ok (k := k) c.hd (range N) B 0 0 le_rfl (by omega) ?_ ?_ t T n hT hB (by omega)
  · refine step_r c hM (hB.trans hT) cl fun Z' R' C' B' n'' a1 a2 a3 a4 a5 a6 a7 ⟨x,hx,nx,ox⟩ a8 a9 =>
      ok k Z' R' C' B' n'' a1 a2 a3 a4 a6 a7 (cl.sub a5) ?_ a9 (by omega)
    intro I hI no
    have lt : ∀ {a}, a ∈ B → a < N := fun h => mem_range.mp (hT (hB h))
    have := few (insert x I) (insert_subset hx (hI.trans a5)) (by
      intro a ha b hb ne
      rcases mem_insert.mp ha with e|ha' <;> rcases mem_insert.mp hb with f|hb'
      · exact (ne (e.trans f.symm)).elim
      · rw [e]
        exact ox x (mem_singleton_self x) b (hI hb')
      · rw [f]
        exact fun m => ox x (mem_singleton_self x) a (hI ha') (c.sym a (lt (a5 (hI ha'))) x (lt hx) m)
      · exact no a ha' b hb' ne)
    rw [card_insert_of_notMem fun m => nx (hI m)] at this
    omega
  · intro e
    rw [e] at big
    simp at big

theorem mph_ok (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) : ∀ s k Z R C B n, Z ⊆ range N → R ⊆ range N → C ⊆ Z → B ⊆ R →
    Cl N J C → Off N J C B → Clu N J B → Few N J s B → Z.card + R.card ≤ n → k ≤ C.card + B.card →
    mph (word d J) M w t s k (word d Z) (word d R) n = false := by
  intro s
  induction s with
  | zero =>
    intro k Z R C B n hZ hR hC hB cl _ _ few hn hk
    have none : B = ∅ := eq_empty_of_forall_notMem fun b hb => by
      have := few {b} (by simpa using hb) (by simp)
      simp at this
    rw [none,card_empty] at hk
    rw [mph_zero]
    have q : Nat.mod (word d Z) w = Z.card := by
      rw [hw]
      exact count1 _ (by have := c.count hZ (empty_subset _); simpa using this)
    rw [q]
    exact clq_ok c hM hw k Z C _ hZ hC cl le_rfl hk
  | succ s more =>
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro Z R C B n hZ hR hC hB cl off clu few hn hk
      rw [mph_succ]
      refine loop_ok (k := k) c.hd (range N) C B.card R.card (card_le_card hB) (by omega) ?_ ?_ t Z n hZ hC hn
      · exact step_z c hM hw hR hB cl off fun Z' R' C' n' a1 a2 a3 a4 a5 a6 a7 a8 =>
          ih Z' R' C' B n' a1 a2 a3 a4 a5 a6 clu few a8 (by omega)
      · intro e n' hn'
        rw [e,card_empty] at hk
        exact first_ok c hM more (k+1) R B n' (by omega) hR hB ⟨clu,few⟩ hn' (by omega)

/-- A disjoint union of at most s+1 cliques, with at most m points. -/
theorem end_few (c : Ctx d N J) (hM : M = 2^(d*N)-1) (hw : w = 2^d-1) (s m : ℕ) :
    End d N (fun B => (Clu N J B ∧ Few N J (s+1) B) ∧ B.card ≤ m)
      fun k Y n => Bool.rec true (first (word d J) M t (mph (word d J) M w t s) k Y n) (Nat.ble k m) := by
  intro k T B n hk hT hB ⟨b,le⟩ hn big
  have : Nat.ble k m = true := Nat.ble_eq.mpr (big.trans le)
  change (Bool.rec true (first (word d J) M t (mph (word d J) M w t s) k (word d T) n) (Nat.ble k m) : Bool) = false
  rw [this]
  exact first_ok c hM (mph_ok c hM hw s) k T B n hk hT hB b hn big

/-- Nothing at all. -/
theorem end_none : End d N (fun B => B = ∅) fun _ _ _ => true := by
  intro k T B n hk _ _ e _ big
  rw [e,card_empty] at big
  omega

end Copies.Wheel
