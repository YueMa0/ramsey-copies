/- Soundness of the search in Search.lean. -/
import RamseyCopies.Search

namespace Copies.Search
open Finset

/-! ### The lowest bit -/

theorem testBit_clr {x i : ℕ} (h : x.testBit i = true) :
    (clr x).testBit i = true ↔ ∃ j < i, x.testBit j = true := by
  have pos : 0 < 2^i := Nat.two_pow_pos i
  have split := Nat.div_add_mod x (2^i)
  have zero : x % 2^i = 0 ↔ ¬∃ j < i, x.testBit j = true := by
    constructor
    · rintro z ⟨j,lt,hj⟩
      have := Nat.testBit_mod_two_pow x i j
      rw [z,hj] at this
      simp [lt] at this
    · intro no
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases lt : j < i
      · have : x.testBit j = false := by
          by_contra c
          exact no ⟨j,lt,by simpa using c⟩
        simp [this]
      · simp [lt]
  have odd : x / 2^i % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
  have both : (clr x).testBit i = (x.testBit i && (x-1).testBit i) := Nat.testBit_and x (x-1) i
  rw [both,h,Bool.true_and,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  by_cases r : x % 2^i = 0
  · have e : x - 1 = (2^i - 1) + 2^i * (x / 2^i - 1) := by
      have a : 1 ≤ x / 2^i := Nat.one_le_iff_ne_zero.mpr fun z => by rw [z] at odd; simp at odd
      have b : 2^i * (x / 2^i) = 2^i * (x / 2^i - 1) + 2^i := by
        conv_lhs => rw [← Nat.sub_add_cancel a,Nat.mul_add,Nat.mul_one]
      omega
    rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
    constructor
    · intro c
      omega
    · exact fun c => ((zero.mp r) c).elim
  · have e : x - 1 = (x % 2^i - 1) + 2^i * (x / 2^i) := by omega
    have small := Nat.mod_lt x pos
    rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega),Nat.zero_add]
    constructor
    · intro _
      by_contra c
      exact r (zero.mpr c)
    · exact fun _ => odd

theorem clr_sub {x i : ℕ} (h : (clr x).testBit i = true) : x.testBit i = true := by
  have both : (clr x).testBit i = (x.testBit i && (x-1).testBit i) := Nat.testBit_and x (x-1) i
  rw [both,Bool.and_eq_true] at h
  exact h.1

/-- The lowest bit of a nonzero number. -/
theorem lowest {x : ℕ} (h : x ≠ 0) : ∃ l, x.testBit l = true ∧ ∀ j, x.testBit j = true → l ≤ j := by
  have ex : ∃ i, x.testBit i = true := by
    by_contra! no
    exact h (Nat.eq_of_testBit_eq fun i => by simpa using no i)
  exact ⟨Nat.find ex,Nat.find_spec ex,fun j hj => Nat.find_min' ex hj⟩

theorem clr_above {x l i : ℕ} (low : x.testBit l = true) (h : x.testBit i = true) (lt : l < i) :
    (clr x).testBit i = true := (testBit_clr h).mpr ⟨l,lt,low⟩

theorem clr_xor {x l : ℕ} (low : x.testBit l = true) (least : ∀ j, x.testBit j = true → l ≤ j) :
    x ^^^ clr x = 2^l := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : x.testBit i = true
  · rcases Nat.lt_or_eq_of_le (least i h) with lt|e
    · rw [h,clr_above low h lt]
      simp [Nat.ne_of_lt lt]
    · subst e
      have : (clr x).testBit l = false := by
        by_contra c
        obtain ⟨j,lt,hj⟩ := (testBit_clr h).mp (by simpa using c)
        have := least j hj
        omega
      simp [h,this]
  · have a : (clr x).testBit i = false := by
      by_contra c
      exact h (clr_sub (by simpa using c))
    have b : l ≠ i := fun e => h (e ▸ low)
    simp only [Bool.not_eq_true] at h
    simp [h,a,b]

theorem clrs_clr (k x : ℕ) : clr (clrs k x) = clrs k (clr x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (clr x)

/-- More than k points do not disappear when k bits are cleared. -/
theorem clrs_ne {k x : ℕ} {Q : Finset ℕ} (sub : ∀ i ∈ Q, x.testBit i = true) (big : k < Q.card) :
    clrs k x ≠ 0 := by
  have nz : ∀ {x : ℕ} {Q : Finset ℕ}, (∀ i ∈ Q, x.testBit i = true) → 0 < Q.card → x ≠ 0 := by
    intro x Q sub pos e
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have := sub i hi
    rw [e] at this
    simp at this
  induction k generalizing x Q with
  | zero => exact nz sub big
  | succ k ih =>
    obtain ⟨l,low,least⟩ := lowest (nz sub (by omega))
    refine ih (x := clr x) (Q := Q.erase l) (fun i hi => ?_) ?_
    · obtain ⟨ne,hi⟩ := mem_erase.mp hi
      exact clr_above low (sub i hi) (lt_of_le_of_ne (least i (sub i hi)) (Ne.symm ne))
    · have := pred_card_le_card_erase (s := Q) (a := l)
      omega

/-! ### The loop -/

theorem loop_succ (p : ℕ) (g : ℕ → ℕ → Bool) (t X Y : ℕ) (h : loop p g (t+1) X Y = true) :
    Y = 0 ∨ g ((X ^^^ clr X) % p) (clr X) = true ∧ loop p g t (clr X) (clr Y) = true := by
  have e : ∀ r, (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) r : Bool) = g r (clr X) :=
    fun r => by cases r <;> rfl
  change (Bool.rec (Bool.rec false (loop p g t (clr X) (clr Y))
    (Nat.rec (g 0 (clr X)) (fun r _ => g (Nat.succ r) (clr X)) (Nat.mod (Nat.xor X (clr X)) p) : Bool))
    true (Nat.beq Y 0) : Bool) = true at h
  rw [e] at h
  cases b : Nat.beq Y 0
  · right
    rw [b] at h
    change (Bool.rec false (loop p g t (clr X) (clr Y)) (g ((X ^^^ clr X) % p) (clr X)) : Bool) = true at h
    cases c : g ((X ^^^ clr X) % p) (clr X)
    · rw [c] at h
      cases h
    · rw [c] at h
      exact ⟨rfl,h⟩
  · left
    exact Nat.eq_of_beq_eq_true b

/-- If the loop succeeds, `g` was true at the least element i of every set Q of more than k bits, with a number that
still has all bits above i. -/
theorem loop_ok {p : ℕ} {g : ℕ → ℕ → Bool} {k : ℕ} (t : ℕ) : ∀ X, loop p g t X (clrs k X) = true →
    ∀ (Q : Finset ℕ) (i : ℕ), (∀ j ∈ Q, X.testBit j = true) → k < Q.card → i ∈ Q → (∀ j ∈ Q, i ≤ j) →
    ∃ X', g (2^i % p) X' = true ∧ ∀ j, i < j → X.testBit j = true → X'.testBit j = true := by
  induction t with
  | zero =>
    intro X h
    cases h
  | succ t ih =>
    intro X h Q i sub big hi min
    rcases loop_succ p g t X _ h with z|⟨a,b⟩
    · exact (clrs_ne sub big z).elim
    have nz : X ≠ 0 := by
      intro e
      have := sub i hi
      rw [e] at this
      simp at this
    obtain ⟨l,low,least⟩ := lowest nz
    rcases Nat.lt_or_eq_of_le (least i (sub i hi)) with lt|e
    · rw [clrs_clr] at b
      obtain ⟨X',c,d⟩ := ih (clr X) b Q i (fun j hj => clr_above low (sub j hj)
        (lt_of_lt_of_le lt (min j hj))) big hi min
      exact ⟨X',c,fun j hj w => d j hj (clr_above low w (lt_trans lt hj))⟩
    · subst e
      rw [clr_xor low least] at a
      exact ⟨clr X,a,fun j hj w => clr_above low w hj⟩

/-! ### The search -/

/-- What the search needs to know about the masks: vertices have numbers below n, and a chosen bit i = num u,
n + num u or 2n + num u selects the neighbours of u for its own cluster and the other vertices for later ones. -/
structure Setup {U : Type*} (G : SimpleGraph U) (n p : ℕ) (num : U → ℕ) (shift mask : ℕ → ℕ) : Prop where
  inj : Function.Injective num
  lt : ∀ u, num u < n
  shift2 : ∀ u, shift (2^(2*n + num u) % p) = n
  m0a : ∀ u v, G.Adj u v → (mask (2^(num u) % p)).testBit (num v) = true
  m0b : ∀ u v, ¬G.Adj u v → (mask (2^(num u) % p)).testBit (n + num v) = true
  m0c : ∀ u v, ¬G.Adj u v → (mask (2^(num u) % p)).testBit (2*n + num v) = true
  m1a : ∀ u v, G.Adj u v → (mask (2^(n + num u) % p)).testBit (n + num v) = true
  m1b : ∀ u v, ¬G.Adj u v → (mask (2^(n + num u) % p)).testBit (2*n + num v) = true
  m2a : ∀ u v, G.Adj u v → (mask (2^(2*n + num u) % p)).testBit (n + num v) = true
  m2b : ∀ u v, ¬G.Adj u v → (mask (2^(2*n + num u) % p)).testBit (2*n + num v) = true

variable {U : Type*} {G : SimpleGraph U} {n p : ℕ} {num : U → ℕ} {shift mask : ℕ → ℕ}

/-- A clique, a clique and a disjoint union of cliques, with no edge between any two of the three sets. -/
structure Split (G : SimpleGraph U) (A Z B : Finset U) : Prop where
  first : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v
  second : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v
  later : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, u ≠ w → G.Adj u v → G.Adj v w → G.Adj u w
  az : ∀ u ∈ A, ∀ v ∈ Z, ¬G.Adj u v
  ab : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v
  zb : ∀ u ∈ Z, ∀ v ∈ B, ¬G.Adj u v

theorem srch_ok (s : Setup G n p num shift mask) (k : ℕ) : ∀ X, srch p shift mask k X = true →
    ∀ A Z B : Finset U, (∀ u ∈ A, X.testBit (num u) = true) → (∀ u ∈ Z, X.testBit (n + num u) = true) →
      (∀ u ∈ B, X.testBit (2*n + num u) = true) → Split G A Z B → A.card + Z.card + B.card < k := by
  classical
  induction k with
  | zero =>
    intro X h
    cases h
  | succ k ih =>
    intro X h A Z B ha hz hb sp
    by_contra! big
    change loop p (fun r X' => srch p shift mask k ((X' ||| X' >>> shift r) &&& mask r)) p X (clrs k X) = true at h
    have i0 : Function.Injective fun u => num u := s.inj
    have i1 : Function.Injective fun u => n + num u := fun u v e => s.inj (Nat.add_left_cancel e)
    have i2 : Function.Injective fun u => 2*n + num u := fun u v e => s.inj (Nat.add_left_cancel e)
    let Q := A.image (fun u => num u) ∪ Z.image (fun u => n + num u) ∪ B.image (fun u => 2*n + num u)
    have d1 : Disjoint (A.image fun u => num u) (Z.image fun u => n + num u) := by
      rw [disjoint_left]
      rintro i hi hj
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,e⟩ := mem_image.mp hj
      have := s.lt u
      omega
    have d2 : Disjoint (A.image (fun u => num u) ∪ Z.image fun u => n + num u) (B.image fun u => 2*n + num u) := by
      rw [disjoint_left]
      rintro i hi hj
      obtain ⟨v,_,e⟩ := mem_image.mp hj
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨u,_,rfl⟩ := mem_image.mp hi
        have := s.lt u
        omega
      · obtain ⟨u,_,rfl⟩ := mem_image.mp hi
        have := s.lt u
        omega
    have size : Q.card = A.card + Z.card + B.card := by
      rw [card_union_of_disjoint d2,card_union_of_disjoint d1,card_image_of_injective _ i0,
        card_image_of_injective _ i1,card_image_of_injective _ i2]
    have sub : ∀ j ∈ Q, X.testBit j = true := by
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · rcases mem_union.mp hj with hj|hj
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
          exact ha u hu
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
          exact hz u hu
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
        exact hb u hu
    have inA : ∀ u ∈ A, num u ∈ Q := fun u hu =>
      mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hu))
    have inZ : ∀ u ∈ Z, n + num u ∈ Q := fun u hu =>
      mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun u => n + num u) hu))
    have inB : ∀ u ∈ B, 2*n + num u ∈ Q := fun u hu =>
      mem_union_right _ (mem_image_of_mem (fun u => 2*n + num u) hu)
    have all : ∀ (P : ℕ → Prop), (∀ u ∈ A, P (num u)) → (∀ u ∈ Z, P (n + num u)) →
        (∀ u ∈ B, P (2*n + num u)) → ∀ j ∈ Q, P j := by
      intro P pa pz pb j hj
      rcases mem_union.mp hj with hj|hj
      · rcases mem_union.mp hj with hj|hj
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
          exact pa u hu
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
          exact pz u hu
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
        exact pb u hu
    have keep : ∀ {X' M t j : ℕ}, X'.testBit j = true → M.testBit j = true →
        ((X' ||| X' >>> t) &&& M).testBit j = true := by
      intro X' M t j a b
      simp [Nat.testBit_and,Nat.testBit_or,a,b]
    rcases A.eq_empty_or_nonempty with rfl|na
    · rcases Z.eq_empty_or_nonempty with rfl|nz
      · rcases B.eq_empty_or_nonempty with rfl|nb
        · simp at big
        · -- start a new cluster with the least point v of B
          obtain ⟨v,hv,least⟩ := exists_min_image B num nb
          obtain ⟨X',good,above⟩ := loop_ok p X h Q (2*n + num v) sub (by omega) (inB v hv)
            (all _ (by simp) (by simp) fun u hu => by have := least u hu; omega)
          have lt : ∀ u ∈ B, u ≠ v → 2*n + num v < 2*n + num u := by
            intro u hu ne
            have := least u hu
            have : num u ≠ num v := fun e => ne (s.inj e)
            omega
          have bits : ∀ u ∈ B, u ≠ v → X'.testBit (2*n + num u) = true :=
            fun u hu ne => above _ (lt u hu ne) (hb u hu)
          have := ih _ good ∅ (B.filter fun u => G.Adj v u) ((B.erase v).filter fun u => ¬G.Adj v u)
            (by simp) (fun u hu => ?_) (fun u hu => ?_) ⟨by simp,?_,?_,by simp,by simp,?_⟩
          · have e : (B.filter fun u => G.Adj v u) = (B.erase v).filter fun u => G.Adj v u := by
              ext u
              simp only [mem_filter,mem_erase]
              constructor
              · exact fun ⟨a,b⟩ => ⟨⟨b.ne',a⟩,b⟩
              · exact fun ⟨a,b⟩ => ⟨a.2,b⟩
            have c := card_filter_add_card_filter_not (s := B.erase v) fun u => G.Adj v u
            rw [card_erase_of_mem hv] at c
            rw [e,card_empty] at this
            simp only [card_empty] at big
            omega
          · obtain ⟨hu,a⟩ := mem_filter.mp hu
            rw [s.shift2 v,Nat.testBit_and,s.m2a v u a,Nat.testBit_or,Nat.testBit_shiftRight,
              show n + (n + num u) = 2*n + num u by omega,bits u hu a.ne']
            simp
          · obtain ⟨hu,a⟩ := mem_filter.mp hu
            obtain ⟨ne,hu⟩ := mem_erase.mp hu
            exact keep (bits u hu ne) (s.m2b v u a)
          · intro u hu w hw ne
            obtain ⟨hu,a⟩ := mem_filter.mp hu
            obtain ⟨hw,b⟩ := mem_filter.mp hw
            exact sp.later u hu v hv w hw ne a.symm b
          · intro u hu w hw x hx
            exact sp.later u (mem_of_mem_erase (mem_filter.mp hu).1) w (mem_of_mem_erase (mem_filter.mp hw).1)
              x (mem_of_mem_erase (mem_filter.mp hx).1)
          · intro u hu w hw a
            obtain ⟨hu,b⟩ := mem_filter.mp hu
            obtain ⟨hw,c⟩ := mem_filter.mp hw
            obtain ⟨ne,hw⟩ := mem_erase.mp hw
            exact c (sp.later v hv u hu w hw (Ne.symm ne) b a)
      · -- the least point v of Z
        obtain ⟨v,hv,least⟩ := exists_min_image Z num nz
        obtain ⟨X',good,above⟩ := loop_ok p X h Q (n + num v) sub (by omega) (inZ v hv)
          (all _ (by simp) (fun u hu => by have := least u hu; omega) fun u hu => by have := s.lt v; omega)
        have := ih _ good ∅ (Z.erase v) B (by simp) (fun u hu => ?_) (fun u hu => ?_)
          ⟨by simp,fun u hu w hw => sp.second u (mem_of_mem_erase hu) w (mem_of_mem_erase hw),sp.later,
            by simp,by simp,fun u hu => sp.zb u (mem_of_mem_erase hu)⟩
        · rw [card_erase_of_mem hv] at this
          omega
        · obtain ⟨ne,hu⟩ := mem_erase.mp hu
          have := least u hu
          have : num u ≠ num v := fun e => ne (s.inj e)
          exact keep (above _ (by omega) (hz u hu)) (s.m1a v u (sp.second v hv u hu (Ne.symm ne)))
        · have := s.lt v
          exact keep (above _ (by omega) (hb u hu)) (s.m1b v u (sp.zb v hv u hu))
    · -- the least point v of A
      obtain ⟨v,hv,least⟩ := exists_min_image A num na
      have := s.lt v
      obtain ⟨X',good,above⟩ := loop_ok p X h Q (num v) sub (by omega) (inA v hv)
        (all _ least (fun u _ => by omega) fun u _ => by omega)
      have := ih _ good (A.erase v) Z B (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
        ⟨fun u hu w hw => sp.first u (mem_of_mem_erase hu) w (mem_of_mem_erase hw),sp.second,sp.later,
          fun u hu => sp.az u (mem_of_mem_erase hu),fun u hu => sp.ab u (mem_of_mem_erase hu),sp.zb⟩
      · rw [card_erase_of_mem hv] at this
        have := card_pos.mpr na
        omega
      · obtain ⟨ne,hu⟩ := mem_erase.mp hu
        have := least u hu
        have : num u ≠ num v := fun e => ne (s.inj e)
        exact keep (above _ (by omega) (ha u hu)) (s.m0a v u (sp.first v hv u hu (Ne.symm ne)))
      · exact keep (above _ (by omega) (hz u hu)) (s.m0b v u (sp.az v hv u hu))
      · exact keep (above _ (by omega) (hb u hu)) (s.m0c v u (sp.ab v hv u hu))

end Copies.Search
