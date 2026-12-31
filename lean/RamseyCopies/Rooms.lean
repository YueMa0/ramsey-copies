/- The second search with a bound for the size of the cliques.  A state consists of the points Z that can still join the present clique,
   at most r of them, and the points R of at most s further cliques with at most p+1 points each; two joined points of R differ by an
   element of I.  Before a point is chosen the sieve removes the points that have too many neighbours in R:  when K points are needed,
   a point x of the clique leaves only |R| - |R ∩ J(x)| points of R, and a point of another clique at most p more than that.
   `Stage` describes a state for the pieces of a large search. -/
import RamseyCopies.Sieve

namespace Copies.Wheel
open Finset Search

/-! ### The search; the answer true means that there is no solution with K points -/

/-- Arguments: the needed points K, the bounds s and r, the words of Z and R, and the numbers of their points. -/
abbrev Srch := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

noncomputable def kid (w : ℕ) (f : Srch) (k s r z q : ℕ) : Bool := f k s r z q (Nat.mod z w) (Nat.mod q w)

/-- A new clique with the point x, b = 2^(dx); X contains the higher points. -/
noncomputable def takeR (JJ II w dN p : ℕ) (f : Srch) (k s X b : ℕ) : Bool :=
  kid w f k s p (Nat.land (Nat.shiftRight (Nat.mul II b) dN) X)
    (Nat.rec 0 (fun _ _ => Nat.xor X (Nat.land (Nat.shiftRight (Nat.mul JJ b) dN) X)) s)

/-- The lowest point of R begins a clique, or it is left out. -/
noncomputable def nextR (JJ II w dN p : ℕ) (f : Srch) (K k s R m : ℕ) : Bool :=
  Nat.rec true (fun s' _ => (fun X => Bool.rec false (f K s 0 0 X 0 (Nat.pred m)) (takeR JJ II w dN p f k s' X (Nat.xor R X))) (clr R)) s

noncomputable def sameR (JJ II w dN p : ℕ) (f : Srch) (K k s n R m : ℕ) : Bool :=
  Bool.rec (f K s 0 0 R 0 m) (nextR JJ II w dN p f K k s R m) (Nat.beq m n)

/-- The sieve when there is no clique at present. -/
noncomputable def sieveR (JJ II E w sh dN Hp p : ℕ) (f : Srch) (K k s R n : ℕ) : Bool :=
  Bool.rec ((fun R' => sameR JJ II w dN p f K k s n R' (Nat.mod R' w))
    (Nat.land (Nat.shiftRight (Nat.sub (Nat.mul (Nat.sub (Nat.add Hp n) k) E) (Nat.mul R JJ)) sh) R)) true (Nat.ble n k)

noncomputable def takeZ (w : ℕ) (f : Srch) (k s r R X T : ℕ) : Bool := kid w f k s r (Nat.land T X) (Nat.xor R (Nat.land T R))

/-- The points of Z from below; at the end only R is left. -/
noncomputable def loopZ (JJ w dN : ℕ) (f : Srch) (K k s r R m : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ => f K s 0 0 R 0 m) (fun _ more X => (fun X' =>
    Bool.rec false (more X') (takeZ w f k s r R X' (Nat.shiftRight (Nat.mul JJ (Nat.xor X X')) dN))) (clr X))

noncomputable def sameZ (JJ w dN : ℕ) (f : Srch) (K k s r r' n Z R l m : ℕ) : Bool :=
  Bool.rec (f K s r Z R l m) (loopZ JJ w dN f K k s r' R m (Nat.sub l (Nat.sub k m)) Z) (Nat.beq m n)

noncomputable def sieveZ (JJ w sh dN C : ℕ) (f : Srch) (K k s r r' n Z R D : ℕ) : Bool :=
  (fun Z R => sameZ JJ w dN f K k s r r' n Z R (Nat.mod Z w) (Nat.mod R w)) (Nat.land (Nat.shiftRight D sh) Z)
    (Nat.land (Nat.shiftRight (Nat.add D C) sh) R)

/-- The sieve with a clique; S is the largest possible number of points. -/
noncomputable def testZ (JJ E w sh dN H C : ℕ) (f : Srch) (K k s r r' Z R n S : ℕ) : Bool :=
  Bool.rec (sieveZ JJ w sh dN C f K k s r r' n Z R (Nat.sub (Nat.mul (Nat.sub (Nat.add H S) k) E) (Nat.mul R JJ))) true (Nat.ble S k)

noncomputable def srch (JJ II E w sh dN H Hp p C t : ℕ) : Srch :=
  Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ f K s r Z R l n =>
    Nat.rec false (fun k _ => Nat.rec (sieveR JJ II E w sh dN Hp p f K k s R n)
      (fun r' _ => testZ JJ E w sh dN H C f K k s r r' Z R n (Nat.add n (Bool.rec r l (Nat.ble l r)))) r) K) t

/-! ### What it finds -/

variable {d N : ℕ} {J I : Finset ℕ} {p s : ℕ}

/-- A disjoint union of at most s cliques with at most p+1 points each, in which joined points differ by an element of I. -/
structure Rest (N : ℕ) (J I : Finset ℕ) (p s : ℕ) (B : Finset ℕ) : Prop where
  clu : Clu N J B
  near : ∀ a ∈ B, ∀ b ∈ B, b ∈ spin N a J → b ∈ spin N a I
  deg : ∀ a ∈ B, (B.filter (· ∈ spin N a J)).card ≤ p
  few : Few N J s B

theorem Rest.sub {A B : Finset ℕ} (h : Rest N J I p s B) (a : A ⊆ B) : Rest N J I p s A where
  clu := h.clu.sub a
  near x hx y hy := h.near x (a hx) y (a hy)
  deg x hx := (card_le_card (filter_subset_filter _ a)).trans (h.deg x (a hx))
  few T hT := h.few T (hT.trans a)

theorem Rest.none {B : Finset ℕ} (h : Rest N J I p 0 B) : B = ∅ := eq_empty_of_forall_notMem fun b hb => by
  have := h.few {b} (by simpa using hb) (by simp)
  simp at this

/-- A point x of B, its clique, and the other points. -/
theorem Rest.split (c : Ctx d N J) {B : Finset ℕ} (h : Rest N J I p (s+1) B) (hB : B ⊆ range N) {x : ℕ} (hx : x ∈ B) : ∃ C B',
    C ⊆ B.erase x ∧ B' ⊆ B.erase x ∧ Cl N J C ∧ Off N J C B' ∧ Rest N J I p s B' ∧ C.card ≤ p ∧ C.card + B'.card + 1 = B.card ∧
      (∀ a ∈ C, a ∈ spin N x I) ∧ ∀ b ∈ B', b ∉ spin N x J := by
  classical
  have xN := mem_range.mp (hB hx)
  have s2 : (B.erase x).filter (· ∉ spin N x J) ⊆ B := (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨(B.erase x).filter (· ∈ spin N x J),(B.erase x).filter (· ∉ spin N x J),filter_subset _ _,filter_subset _ _,?_,?_,
    ⟨h.clu.sub s2,fun a ha b hb => h.near a (s2 ha) b (s2 hb),(h.sub s2).deg,?_⟩,?_,?_,?_,fun b hb => (mem_filter.mp hb).2⟩
  · intro a ha b hb ne
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    have aB := mem_of_mem_erase a1
    exact h.clu a aB x hx b (mem_of_mem_erase b1) ne (c.sym x xN a (mem_range.mp (hB aB)) a2) b2
  · intro a ha b hb m
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    exact b2 (h.clu x hx a (mem_of_mem_erase a1) b (mem_of_mem_erase b1) (ne_of_mem_erase b1).symm a2 m)
  · intro T hT no
    have far : ∀ {a}, a ∈ T → a ∉ spin N x J := fun ha => (mem_filter.mp (hT ha)).2
    have := h.few (insert x T) (insert_subset hx (hT.trans s2)) (by
      intro a ha b hb ne
      rcases mem_insert.mp ha with e|ha' <;> rcases mem_insert.mp hb with f|hb'
      · exact (ne (e.trans f.symm)).elim
      · rw [e]
        exact far hb'
      · rw [f]
        exact fun m => far ha' (c.sym a (mem_range.mp (hB (s2 (hT ha')))) x xN m)
      · exact no a ha' b hb' ne)
    rw [card_insert_of_notMem fun m => (mem_erase.mp (mem_filter.mp (hT m)).1).1 rfl] at this
    omega
  · refine (card_le_card ?_).trans (h.deg x hx)
    exact filter_subset_filter _ (erase_subset _ _)
  · rw [card_filter_add_card_filter_not,card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  · intro a ha
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    exact h.near x hx a (mem_of_mem_erase a1) a2

/-- The function f answers false whenever there is a solution. -/
def Finds (d N : ℕ) (J I : Finset ℕ) (p : ℕ) (f : Srch) : Prop :=
  ∀ K s r Z R C B, r ≤ p → Z ⊆ range N → R ⊆ range N → C ⊆ Z → B ⊆ R → Cl N J C → Off N J C B → Rest N J I p s B → C.card ≤ r →
    K ≤ C.card + B.card → f K s r (word d Z) (word d R) Z.card R.card = false

variable {f : Srch} {w k r : ℕ}

theorem Ctx.count1 (c : Ctx d N J) (hw : w = 2^d-1) {S : Finset ℕ} (h : S ⊆ range N) : Nat.mod (word d S) w = S.card := by
  rw [hw]
  exact Wheel.count1 _ (by have := c.count h (empty_subset _); simpa using this)

theorem word_empty : word d ∅ = 0 := by simp [word]

/-- Without a clique. -/
theorem Finds.zero (F : Finds d N J I p f) {K : ℕ} {R B : Finset ℕ} (hR : R ⊆ range N) (hB : B ⊆ R) (b : Rest N J I p s B) (big : K ≤ B.card) :
    f K s 0 0 (word d R) 0 R.card = false := by
  have := F K s 0 ∅ R ∅ B (Nat.zero_le _) (empty_subset _) hR le_rfl hB (by intro a ha; simp at ha) (by intro a ha; simp at ha) b (by simp) (by simpa using big)
  rwa [word_empty,card_empty] at this

theorem kid_ok (c : Ctx d N J) (hw : w = 2^d-1) (F : Finds d N J I p f) {Z R C B : Finset ℕ} (rp : r ≤ p) (hZ : Z ⊆ range N) (hR : R ⊆ range N)
    (hC : C ⊆ Z) (hB : B ⊆ R) (cl : Cl N J C) (off : Off N J C B) (b : Rest N J I p s B) (cr : C.card ≤ r) (big : k ≤ C.card + B.card) :
    kid w f k s r (word d Z) (word d R) = false := by
  unfold kid
  rw [c.count1 hw hZ,c.count1 hw hR]
  exact F k s r Z R C B rp hZ hR hC hB cl off b cr big

theorem takeR_ok (c : Ctx d N J) (hw : w = 2^d-1) (hI : I ⊆ range N) (F : Finds d N J I p f) {X B : Finset ℕ} (hX : X ⊆ range N)
    (hB : B ⊆ range N) {x : ℕ} (hx : x ∈ B) (hB' : B.erase x ⊆ X) (b : Rest N J I p (s+1) B) (big : k+1 ≤ B.card) :
    takeR (word d (twice N J)) (word d (twice N I)) w (d*N) p f k s (word d X) (2^(d*x)) = false := by
  have xN := mem_range.mp (hB hx)
  obtain ⟨C,B',hC,hB'',cl,off,b',cp,size,near,far⟩ := b.split c hB hx
  unfold takeR
  rw [turn2 c.hd hI hX xN,turn2 c.hd c.sub hX xN,word_xor c.hd inter_subset_left]
  have s1 : X ∩ spin N x I ⊆ range N := inter_subset_left.trans hX
  have hC' : C ⊆ X ∩ spin N x I := fun a ha => mem_inter.mpr ⟨hB' (hC ha),near a ha⟩
  cases s with
  | zero =>
    have e := b'.none
    change kid w f k 0 p (word d (X ∩ spin N x I)) 0 = false
    rw [← word_empty (d := d)]
    exact kid_ok c hw F le_rfl s1 (empty_subset _) hC' e.subset cl off b' cp (by omega)
  | succ s =>
    change kid w f k (s+1) p (word d (X ∩ spin N x I)) (word d (X \ (X ∩ spin N x J))) = false
    exact kid_ok c hw F le_rfl s1 (sdiff_subset.trans hX) hC'
      (fun a ha => mem_sdiff.mpr ⟨hB' (hB'' ha),fun m => far a ha (mem_inter.mp m).2⟩) cl off b' cp (by omega)

theorem nextR_ok (c : Ctx d N J) (hw : w = 2^d-1) (hI : I ⊆ range N) (F : Finds d N J I p f) {R B : Finset ℕ} (hR : R ⊆ range N)
    (hB : B ⊆ R) (b : Rest N J I p s B) (big : k+1 ≤ B.card) :
    nextR (word d (twice N J)) (word d (twice N I)) w (d*N) p f (k+1) k s (word d R) R.card = false := by
  cases s with
  | zero =>
    rw [b.none] at big
    simp at big
  | succ s =>
    have ne : R.Nonempty := by
      have := card_le_card hB
      exact card_pos.mp (by omega)
    have hx := R.min'_mem ne
    obtain ⟨e1,e2⟩ := word_clr c.hd hx fun i hi => R.min'_le i hi
    change (Bool.rec false (f (k+1) (s+1) 0 0 (clr (word d R)) 0 (Nat.pred R.card))
      (takeR (word d (twice N J)) (word d (twice N I)) w (d*N) p f k s (clr (word d R)) (Nat.xor (word d R) (clr (word d R)))) : Bool) = false
    rw [e2,e1]
    by_cases m : R.min' ne ∈ B
    · rw [takeR_ok c hw hI F ((erase_subset _ _).trans hR) (hB.trans hR) m (erase_subset_erase _ hB) b big]
    · have := F.zero (K := k+1) (B := B) ((erase_subset (R.min' ne) _).trans hR) (fun a ha => mem_erase.mpr ⟨fun e => m (e ▸ ha),hB ha⟩) b big
      rw [card_erase_of_mem hx] at this
      rw [Nat.pred_eq_sub_one,this]
      cases takeR (word d (twice N J)) (word d (twice N I)) w (d*N) p f k s (word d (R.erase (R.min' ne))) (2^(d*R.min' ne)) <;> rfl

/-- The points of B have few neighbours in R. -/
theorem few_near {R B : Finset ℕ} (hB : B ⊆ R) (b : Rest N J I p s B) {v : ℕ} (hv : v ∈ B) : (R ∩ spin N v J).card + B.card ≤ R.card + p := by
  have a1 := card_filter_add_card_filter_not (s := B) (· ∈ spin N v J)
  have a2 := b.deg v hv
  have a3 : (B.filter (· ∉ spin N v J)).card ≤ (R \ (R ∩ spin N v J)).card := card_le_card fun a ha => by
    obtain ⟨m,n⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨hB m,fun h => n (mem_inter.mp h).2⟩
  have a4 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := R) (s₂ := spin N v J))
  omega

theorem sieveR_ok (c : Ctx d N J) (hw : w = 2^d-1) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) (F : Finds d N J I p f) {R B : Finset ℕ}
    (hR : R ⊆ range N) (hB : B ⊆ R) (b : Rest N J I p s B) (big : k+1 ≤ B.card) :
    sieveR (word d (twice N J)) (word d (twice N I)) (word d (range (3*N))) w (d*N+(d-1)) (d*N) (2^(d-1)-1+p) p f (k+1) k s (word d R) R.card
      = false := by
  have h1 := card_le_card hB
  have h2 := card_range hR
  have h3 := c.pos
  have b1 : Nat.ble R.card k = false := by
    rw [← Bool.not_eq_true,Nat.ble_eq]
    omega
  obtain ⟨g,g1,g2,g3⟩ := count_all c hR
  unfold sieveR
  have u : Nat.sub (Nat.add (2^(d-1)-1+p) R.card) k = 2^(d-1) + (R.card + p - (k+1)) := by
    change 2^(d-1)-1+p+R.card-k = _
    omega
  rw [b1,u,g3,less_all fun j => by have := g1 j; omega,pick c.hd (by omega) hR]
  change sameR (word d (twice N J)) (word d (twice N I)) w (d*N) p f (k+1) k s R.card
    (word d (R.filter fun v => g (N+v) ≤ R.card + p - (k+1))) (Nat.mod (word d (R.filter fun v => g (N+v) ≤ R.card + p - (k+1))) w) = false
  have s1 : (R.filter fun v => g (N+v) ≤ R.card + p - (k+1)) ⊆ range N := (filter_subset _ _).trans hR
  have hB' : B ⊆ R.filter fun v => g (N+v) ≤ R.card + p - (k+1) := fun v hv => by
    refine mem_filter.mpr ⟨hB hv,?_⟩
    rw [g2 v (mem_range.mp (hR (hB hv)))]
    have := few_near hB b hv
    omega
  rw [c.count1 hw s1]
  unfold sameR
  cases Nat.beq (R.filter fun v => g (N+v) ≤ R.card + p - (k+1)).card R.card
  · exact F.zero s1 hB' b big
  · exact nextR_ok c hw hI F s1 hB' b big

theorem loopZ_ok (c : Ctx d N J) (hw : w = 2^d-1) (F : Finds d N J I p f) (rp : r ≤ p) {R B : Finset ℕ} (hR : R ⊆ range N) (hB : B ⊆ R)
    (b : Rest N J I p s B) : ∀ l X C, X ⊆ range N → C ⊆ X → Cl N J C → Off N J C B → C.card ≤ r+1 → k+1 ≤ C.card + B.card →
    l = X.card - (k - R.card) → loopZ (word d (twice N J)) w (d*N) f (k+1) k s r (word d R) R.card l (word d X) = false := by
  intro l
  have h1 := card_le_card hB
  induction l with
  | zero =>
    intro X C hX hC cl off cr big e
    have h2 := card_le_card hC
    have : C = ∅ := card_eq_zero.mp (by omega)
    rw [this,card_empty,zero_add] at big
    exact F.zero hR hB b big
  | succ l ih =>
    intro X C hX hC cl off cr big e
    have ne : X.Nonempty := card_pos.mp (by omega)
    have hx := X.min'_mem ne
    have xN := mem_range.mp (hX hx)
    obtain ⟨e1,e2⟩ := word_clr c.hd hx fun i hi => X.min'_le i hi
    have s1 := (erase_subset (X.min' ne) X).trans hX
    have cc := card_erase_of_mem hx
    change (Bool.rec false (loopZ (word d (twice N J)) w (d*N) f (k+1) k s r (word d R) R.card l (clr (word d X)))
      (takeZ w f k s r (word d R) (clr (word d X)) (Nat.shiftRight (Nat.mul (word d (twice N J)) (Nat.xor (word d X) (clr (word d X)))) (d*N))) : Bool) = false
    rw [e2,e1]
    by_cases m : X.min' ne ∈ C
    · have : takeZ w f k s r (word d R) (word d (X.erase (X.min' ne))) (Nat.shiftRight (Nat.mul (word d (twice N J)) (2^(d*X.min' ne))) (d*N)) = false := by
        unfold takeZ
        rw [turn2 c.hd c.sub s1 xN,turn2 c.hd c.sub hR xN,word_xor c.hd inter_subset_left]
        refine kid_ok (C := C.erase (X.min' ne)) c hw F rp (inter_subset_left.trans s1) (sdiff_subset.trans hR) ?_ ?_
          (fun a ha b hb ne => cl a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ne) (fun a ha b hb => off a (mem_of_mem_erase ha) b hb) b ?_ ?_
        · intro i hi
          exact mem_inter.mpr ⟨erase_subset_erase _ hC hi,cl _ m i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm⟩
        · exact fun a ha => mem_sdiff.mpr ⟨hB ha,fun h => off _ m a ha (mem_inter.mp h).2⟩
        · rw [card_erase_of_mem m]
          omega
        · rw [card_erase_of_mem m]
          omega
      rw [this]
    · rw [ih (X.erase (X.min' ne)) C s1 (fun a ha => mem_erase.mpr ⟨fun e => m (e ▸ ha),hC ha⟩) cl off cr big (by omega)]
      cases takeZ w f k s r (word d R) (word d (X.erase (X.min' ne))) (Nat.shiftRight (Nat.mul (word d (twice N J)) (2^(d*X.min' ne))) (d*N)) <;> rfl

theorem testZ_ok (c : Ctx d N J) (hw : w = 2^d-1) (half : N + 2*p ≤ 2^(d-1)) (F : Finds d N J I p f) (rp : r+1 ≤ p) {Z R C B : Finset ℕ}
    (hZ : Z ⊆ range N) (hR : R ⊆ range N) (hC : C ⊆ Z) (hB : B ⊆ R) (cl : Cl N J C) (off : Off N J C B) (b : Rest N J I p s B)
    (cr : C.card ≤ r+1) (big : k+1 ≤ C.card + B.card) :
    testZ (word d (twice N J)) (word d (range (3*N))) w (d*N+(d-1)) (d*N) (2^(d-1)-1) (Nat.mul p (word d (range (3*N)))) f (k+1) k s (r+1) r
      (word d Z) (word d R) R.card (Nat.add R.card (Bool.rec (r+1) Z.card (Nat.ble Z.card (r+1)))) = false := by
  have h1 := card_le_card hB
  have h2 := card_range hR
  have h3 := c.pos
  have h4 := card_le_card hC
  obtain ⟨S,hS,s1,s2⟩ : ∃ S, Nat.add R.card (Bool.rec (r+1) Z.card (Nat.ble Z.card (r+1))) = S ∧ R.card + C.card ≤ S ∧ S ≤ R.card + (r+1) := by
    refine ⟨_,rfl,?_⟩
    change R.card + C.card ≤ R.card + (Bool.rec (r+1) Z.card (Nat.ble Z.card (r+1)) : ℕ) ∧ R.card + (Bool.rec (r+1) Z.card (Nat.ble Z.card (r+1)) : ℕ) ≤ _
    cases e : Nat.ble Z.card (r+1)
    · change R.card + C.card ≤ R.card + (r+1) ∧ R.card + (r+1) ≤ _
      omega
    · have := Nat.ble_eq.mp e
      change R.card + C.card ≤ R.card + Z.card ∧ R.card + Z.card ≤ _
      omega
  rw [hS]
  have b1 : Nat.ble S k = false := by
    rw [← Bool.not_eq_true,Nat.ble_eq]
    omega
  obtain ⟨g,g1,g2,g3⟩ := count_all c hR
  have u : Nat.sub (Nat.add (2^(d-1)-1) S) k = 2^(d-1) + (S - (k+1)) := by
    change 2^(d-1)-1+S-k = _
    omega
  have g4 : ∀ j, g j ≤ 2^(d-1) + (S - (k+1)) := fun j => by have := g1 j; omega
  unfold testZ
  rw [b1,u,g3,less_all g4]
  change sieveZ (word d (twice N J)) w (d*N+(d-1)) (d*N) (Nat.mul p (word d (range (3*N)))) f (k+1) k s (r+1) r R.card (word d Z) (word d R)
    (∑ j ∈ range (3*N), (2^(d-1) + (S - (k+1)) - g j) * 2^(d*j)) = false
  unfold sieveZ
  rw [more_all g4,Nat.add_assoc,pick c.hd (by omega) hZ,pick c.hd (by omega) hR]
  change sameZ (word d (twice N J)) w (d*N) f (k+1) k s (r+1) r R.card (word d (Z.filter fun v => g (N+v) ≤ S - (k+1)))
    (word d (R.filter fun v => g (N+v) ≤ S - (k+1) + p)) (Nat.mod (word d (Z.filter fun v => g (N+v) ≤ S - (k+1))) w)
    (Nat.mod (word d (R.filter fun v => g (N+v) ≤ S - (k+1) + p)) w) = false
  have t1 : (Z.filter fun v => g (N+v) ≤ S - (k+1)) ⊆ range N := (filter_subset _ _).trans hZ
  have t2 : (R.filter fun v => g (N+v) ≤ S - (k+1) + p) ⊆ range N := (filter_subset _ _).trans hR
  have hC' : C ⊆ Z.filter fun v => g (N+v) ≤ S - (k+1) := fun v hv => by
    refine mem_filter.mpr ⟨hC hv,?_⟩
    rw [g2 v (mem_range.mp (hZ (hC hv)))]
    have a3 : B.card ≤ (R \ (R ∩ spin N v J)).card := card_le_card fun a ha => mem_sdiff.mpr ⟨hB ha,fun h => off v hv a ha (mem_inter.mp h).2⟩
    have a4 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := R) (s₂ := spin N v J))
    omega
  have hB' : B ⊆ R.filter fun v => g (N+v) ≤ S - (k+1) + p := fun v hv => by
    refine mem_filter.mpr ⟨hB hv,?_⟩
    rw [g2 v (mem_range.mp (hR (hB hv)))]
    have := few_near hB b hv
    omega
  rw [c.count1 hw t1,c.count1 hw t2]
  unfold sameZ
  cases Nat.beq (R.filter fun v => g (N+v) ≤ S - (k+1) + p).card R.card
  · exact F (k+1) s (r+1) _ _ C B rp t1 t2 hC' hB' cl off b cr big
  · exact loopZ_ok c hw F (by omega) t2 hB' b _ _ C t1 hC' cl off cr big rfl

/-- The search finds every solution. -/
theorem srch_ok (c : Ctx d N J) (hw : w = 2^d-1) (half : N + 2*p ≤ 2^(d-1)) (hI : I ⊆ range N) : ∀ t, Finds d N J I p
    (srch (word d (twice N J)) (word d (twice N I)) (word d (range (3*N))) w (d*N+(d-1)) (d*N) (2^(d-1)-1) (2^(d-1)-1+p) p
      (Nat.mul p (word d (range (3*N)))) t) := by
  intro t
  induction t with
  | zero => intro K s r Z R C B _ _ _ _ _ _ _ _ _ _; rfl
  | succ t ih =>
    intro K s r Z R C B rp hZ hR hC hB cl off b cr big
    cases K with
    | zero => rfl
    | succ k =>
      cases r with
      | zero =>
        have e : C = ∅ := card_eq_zero.mp (by omega)
        rw [e,card_empty,zero_add] at big
        exact sieveR_ok c hw half hI ih hR hB b big
      | succ r => exact testZ_ok c hw half ih rp hZ hR hC hB cl off b cr big

end Copies.Wheel
