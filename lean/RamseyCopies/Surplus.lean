/- Two additions to the search in Circle.lean.
   1. The first point of a later clique does not count (`exc`).  This is the search behind the excess e(G): of a complete
      multipartite set all points count but one from every part.
   2. The first clique has at least i points (`forced`).
   At the end: how to cut a search at its second choice. -/
import RamseyCopies.Circle

namespace Copies.Circle
open Finset Spaced

variable {s h b nb : ℕ}

/-- The points of B that are related to a smaller point of B: all points but the first one of every clique. -/
def late (r : ℕ → ℕ → Bool) (B : Finset ℕ) : Finset ℕ := B.filter fun u => ∃ v ∈ B, v < u ∧ r v u = true

theorem late_sub (r : ℕ → ℕ → Bool) (B : Finset ℕ) : late r B ⊆ B := filter_subset _ _

theorem Fits.late {S A C B : Finset ℕ} (f : Fits h S A C B) (r : ℕ → ℕ → Bool) : Fits h S A C (late r B) :=
  ⟨f.fa,f.fc,fun i hi => f.fb i (late_sub r B hi)⟩

/-- No configuration in the state S with k points that count. -/
def Slack (s h b : ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ A C B, Fits h S A C B → Shape (rel s h b) A C B → A.card + C.card + (late (rel s h b) B).card < k

/-- One choice.  A slot n < rb belongs to the first or to the current clique and counts.  Otherwise a new clique starts, and a
second point of it is chosen at once; this one counts. -/
noncomputable def pick (big dd d rb hb : ℕ) (nx : ℕ → ℕ → ℕ) (f : ℕ → ℕ → Bool) (k n X : ℕ) : Bool :=
  Bool.rec (test d f k (nx n X))
    ((fun Y => each big dd (fun m Z => test d f k (nx m Z))
      ((fun a => Nat.sub a (Nat.sub a (Nat.mod (Nat.mod Y hb) d))) (Nat.sub (Nat.mod Y d) k)) Y) (nx n X))
    (Nat.ble rb n)

/-- true means: no k more points that count, the first choice among the j lowest slots. -/
noncomputable def exc (big dd d rb hb : ℕ) (nx : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun k f => each big dd (pick big dd d rb hb nx f k)) k

theorem low_card (p : Par s h b nb) {S : Finset ℕ} (sub : ∀ u ∈ S, u < 3*h) (m : ℕ) :
    Nat.mod (Nat.mod (enc s S) (2^(s*m))) (2^s-1) = (S.filter (· < m)).card := by
  rw [low_enc p.room.pos,enc_mod (card_room p.room fun u hu => sub u (mem_filter.mp hu).1)]

theorem split_card (S : Finset ℕ) (m : ℕ) : S.card = (S.filter (· < m)).card + (S.filter (m ≤ ·)).card := by
  have := card_filter_add_card_filter_not (s := S) (p := (· < m))
  simp only [not_lt] at this
  omega

theorem level_exc (p : Par s h b nb) {k j : ℕ} {S : Finset ℕ} {f : ℕ → ℕ → Bool} (sub : ∀ u ∈ S, u < 3*h)
    (ih : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → ∀ j, S.card + 1 ≤ j+k → f j (enc s S) = true → Slack s h b S k)
    (card : S.card + 1 ≤ j+(k+1))
    (ok : each (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (pick (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (Nat.mul (Nat.mul 2 h) (2^s-1))
      (2^(s*(2*h))) (next s h (2^s-1) b nb) f k) j (enc s S) = true) : Slack s h b S (k+1) := by
  intro A C B fit sh
  by_contra! big
  -- the state after a choice that counts
  have use : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → ∀ t,
      test (2^s-1) f k (next s h (2^s-1) b nb (t*(2^s-1)) (enc s (S.filter (t < ·)))) = true →
      Slack s h b (child s h b nb t S) k := by
    intro S sub t a A C B fit sh
    rw [next_enc p] at a
    have sub' := child_lt (s := s) (b := b) (nb := nb) (t := t) sub
    rcases test_split (card_room p.room sub') a with c|⟨j',e,c⟩
    · exact lt_of_le_of_lt (fit.late _).card c
    · exact ih _ sub' j' (by omega) c A C B fit sh
  have go : ∀ t ∈ S, t < 2*h → k < (S.filter (t ≤ ·)).card → Slack s h b (child s h b nb t S) k := by
    intro t ht lt big
    have a := each_ok p.room j S sub k (by omega) ok t ht big
    have e : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) (t*(2^s-1)) = false := by
      cases d : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) (t*(2^s-1))
      · rfl
      · have := Nat.le_of_mul_le_mul_right (Nat.le_of_ble_eq_true d) p.d_pos
        change 2*h ≤ t at this
        omega
    unfold pick at a
    rw [e] at a
    exact use S sub t a
  rcases A.eq_empty_or_nonempty with rfl|hA
  · rcases C.eq_empty_or_nonempty with rfl|hC
    · rw [card_empty] at big
      -- the first point i of a clique with at least two points
      obtain ⟨u,hu⟩ : (late (rel s h b) B).Nonempty := card_pos.mp (by omega)
      obtain ⟨hu,v,hv,vu,ru⟩ := mem_filter.mp hu
      obtain ⟨i,hi,min⟩ := (B.filter fun v => ∃ u ∈ B, v < u ∧ rel s h b v u = true).exists_min_image id
        ⟨v,mem_filter.mpr ⟨hv,u,hu,vu,ru⟩⟩
      simp only [id] at min
      obtain ⟨hi,w,hw,iw,rw'⟩ := mem_filter.mp hi
      have first : ∀ u ∈ late (rel s h b) B, ∃ v ∈ B, i ≤ v ∧ v < u ∧ rel s h b v u = true := by
        intro u hu
        obtain ⟨hu,v,hv,vu,ru⟩ := mem_filter.mp hu
        exact ⟨v,hv,min v (mem_filter.mpr ⟨hv,u,hu,vu,ru⟩),vu,ru⟩
      have li := (fit.fb i hi).1
      have a := each_ok p.room j S sub k (by omega) ok (2*h+i) (fit.fb i hi).2 (lt_of_lt_of_le (by omega)
        ((fit.late (rel s h b)).above (t := 2*h+i) (by simp) (by simp) (fun u hu => by
          obtain ⟨v,_,a,b,_⟩ := first u hu
          omega)).card)
      have e : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) ((2*h+i)*(2^s-1)) = true :=
        Nat.ble_eq_true_of_le (Nat.mul_le_mul_right _ (show 2*h ≤ 2*h+i by omega))
      unfold pick at a
      rw [e] at a
      simp only [next_enc p] at a
      have sub1 := child_lt (s := s) (b := b) (nb := nb) (t := 2*h+i) sub
      rw [low_card p sub1,enc_mod (card_room p.room sub1)] at a
      -- its other points and the other cliques
      have fit1 := child_new p fit hi (C' := B.filter fun j => i < j ∧ rel s h b i j = true)
        (B' := B.filter fun j => i < j ∧ rel s h b i j = false) (fun j hj => mem_filter.mp hj) (fun j hj => mem_filter.mp hj)
      have sh1 := sh.split p (fun j hj => (fit.fb j hj).1) hi
      have total : (late (rel s h b) B).card ≤ (B.filter fun j => i < j ∧ rel s h b i j = true).card +
          (late (rel s h b) (B.filter fun j => i < j ∧ rel s h b i j = false)).card := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        obtain ⟨v,hv,iv,vu,r⟩ := first u hu
        have hu := late_sub _ _ hu
        cases c : rel s h b i u
        · have ne : i ≠ v := by
            rintro rfl
            rw [c] at r
            cases r
          have no : rel s h b i v = false := by
            by_contra d
            have := sh.bb i hi v hv u hu (by omega) (by simpa using d) r
            rw [c] at this
            cases this
          exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,by omega,c⟩,v,mem_filter.mpr ⟨hv,by omega,no⟩,vu,r⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hu,by omega,c⟩)
      generalize (B.filter fun j => i < j ∧ rel s h b i j = false) = B' at fit1 sh1 total
      have hC : (B.filter fun j => i < j ∧ rel s h b i j = true).Nonempty := ⟨w,mem_filter.mpr ⟨hw,iw,rw'⟩⟩
      generalize (B.filter fun j => i < j ∧ rel s h b i j = true) = C' at fit1 sh1 total hC
      generalize child s h b nb (2*h+i) S = S' at fit1 a sub1
      obtain ⟨z,hz,least⟩ := C'.exists_min_image id hC
      simp only [id] at least
      obtain ⟨lz,mz⟩ := fit1.fc z hz
      have c1 : k < (S'.filter (h+z ≤ ·)).card := lt_of_lt_of_le (by omega)
        ((fit1.late (rel s h b)).above (t := h+z) (by simp) (fun j hj => by have := least j hj; omega) (fun j hj => by omega)).card
      have c2 : (S'.filter (2*h ≤ ·)).card < (S'.filter (h+z ≤ ·)).card := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_,fun e => ?_⟩)
        · obtain ⟨a,b⟩ := mem_filter.mp hu
          exact mem_filter.mpr ⟨a,by omega⟩
        · have : h+z ∈ S'.filter (2*h ≤ ·) := e ▸ mem_filter.mpr ⟨mz,le_rfl⟩
          have := (mem_filter.mp this).2
          omega
      have c3 := split_card S' (2*h)
      have final := use S' sub1 (h+z) (by
        by_cases c : S'.card - k ≤ (S'.filter (· < 2*h)).card
        · refine each_ok p.room _ S' sub1 k ?_ a (h+z) mz c1
          change S'.card ≤ (S'.card - k) - ((S'.card - k) - (S'.filter (· < 2*h)).card) + k
          omega
        · refine each_ok p.room _ S' sub1 (S'.filter (2*h ≤ ·)).card ?_ a (h+z) mz c2
          change S'.card ≤ (S'.card - k) - ((S'.card - k) - (S'.filter (· < 2*h)).card) + _
          omega) ∅ _ _ (child_current p fit1 sh1 hz least) (sh1.current z)
      rw [card_erase_of_mem hz,card_empty] at final
      have := card_pos.mpr hC
      omega
    · -- the current clique
      obtain ⟨i,hi,min⟩ := C.exists_min_image id hC
      simp only [id] at min
      have li := (fit.fc i hi).1
      have := go (h+i) (fit.fc i hi).2 (by omega) (lt_of_lt_of_le (by omega)
        ((fit.late (rel s h b)).above (t := h+i) (by simp) (fun j hj => by have := min j hj; omega)
          (fun j hj => by omega)).card) ∅ _ _ (child_current p fit sh hi min) (sh.current i)
      rw [card_erase_of_mem hi] at this
      have := card_pos.mpr hC
      omega
  · -- the first clique
    obtain ⟨i,hi,min⟩ := A.exists_min_image id hA
    simp only [id] at min
    have li := (fit.fa i hi).1
    have := go i (fit.fa i hi).2 (by omega) (lt_of_lt_of_le (by omega)
      ((fit.late (rel s h b)).above (t := i) min (fun j hj => by omega) (fun j hj => by omega)).card) _ _ _
      (child_first p fit sh hi min) (sh.first i)
    rw [card_erase_of_mem hi] at this
    have := card_pos.mpr hA
    omega

theorem exc_ok (p : Par s h b nb) (k : ℕ) : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → ∀ j, S.card + 1 ≤ j+k →
    exc (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (Nat.mul (Nat.mul 2 h) (2^s-1)) (2^(s*(2*h))) (next s h (2^s-1) b nb) k j
      (enc s S) = true → Slack s h b S k := by
  induction k with
  | zero =>
    intro S _ j _ ok
    cases ok
  | succ k ih => exact fun S sub j card ok => level_exc p sub ih card ok

/-! ### A first clique with at least i points -/

/-- i points of the first clique are chosen before `f` is asked. -/
noncomputable def forced (big dd d lb : ℕ) (nx : ℕ → ℕ → ℕ) (f : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  Nat.rec f (fun _ g X => each big dd (fun n Y => g (nx n Y)) (Nat.mod (Nat.mod X lb) d) X) i

/-- No configuration without current clique whose first clique has at least i points and which has i+k points that count. -/
def Long (s h b : ℕ) (S : Finset ℕ) (i k : ℕ) : Prop :=
  ∀ A B, Fits h S A ∅ B → Shape (rel s h b) A ∅ B → i ≤ A.card → A.card + (late (rel s h b) B).card < i + k

theorem level_forced (p : Par s h b nb) {i k n : ℕ} {S : Finset ℕ} {g : ℕ → Bool} (sub : ∀ u ∈ S, u < 3*h)
    (ih : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → g (enc s S) = true → Long s h b S i k)
    (enough : (S.filter (· < h)).card ≤ n)
    (ok : each (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (fun m Y => g (next s h (2^s-1) b nb m Y)) n (enc s S) = true) :
    Long s h b S (i+1) k := by
  intro A B fit sh big
  obtain ⟨a,ha,min⟩ := A.exists_min_image id (card_pos.mp (by omega))
  simp only [id] at min
  obtain ⟨la,ma⟩ := fit.fa a ha
  have c1 := split_card S h
  have c2 : (S.filter (h ≤ ·)).card < (S.filter (a ≤ ·)).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_,fun e => ?_⟩)
    · obtain ⟨a,b⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨a,by omega⟩
    · have : a ∈ S.filter (h ≤ ·) := e ▸ mem_filter.mpr ⟨ma,le_rfl⟩
      have := (mem_filter.mp this).2
      omega
  have x := each_ok p.room n S sub _ (by omega) ok a ma c2
  rw [next_enc p] at x
  have := ih _ (child_lt sub) x _ _ (child_first p fit sh ha min) (sh.first a) (by rw [card_erase_of_mem ha]; omega)
  rw [card_erase_of_mem ha] at this
  omega

/-- What is asked after the forced points. -/
noncomputable def rest (s h b nb k X : ℕ) : Bool :=
  test (2^s-1) (exc (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (Nat.mul (Nat.mul 2 h) (2^s-1)) (2^(s*(2*h)))
    (next s h (2^s-1) b nb) k) k X

theorem rest_ok (p : Par s h b nb) {k : ℕ} (S : Finset ℕ) (sub : ∀ u ∈ S, u < 3*h) (ok : rest s h b nb k (enc s S) = true) :
    Long s h b S 0 k := by
  intro A B fit sh _
  rcases test_split (card_room p.room sub) ok with c|⟨j,e,c⟩
  · have := (fit.late (rel s h b)).card
    rw [card_empty] at this
    omega
  · have := exc_ok p k S sub j (by omega) c A ∅ B fit sh
    rw [card_empty] at this
    omega

theorem forced_ok (p : Par s h b nb) {k : ℕ} (i : ℕ) : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) →
    forced (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (2^(s*h)) (next s h (2^s-1) b nb) (rest s h b nb k) i (enc s S) = true →
    Long s h b S i k := by
  induction i with
  | zero => exact fun S sub ok => rest_ok p S sub ok
  | succ i ih =>
    intro S sub ok
    refine level_forced p sub ih ?_ ok
    rw [low_card p sub]

/-- The search with i+1 forced points and k further points that count: the choices number a, ..., a+n-1 for the first point. -/
noncomputable def xpiece (s h b nb i k a n X : ℕ) : Bool :=
  each (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (fun m Y => forced (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (2^(s*h))
    (next s h (2^s-1) b nb) (rest s h b nb k) i (next s h (2^s-1) b nb m Y)) n (skip (2^(s*(3*h))) a X)

theorem long_of (p : Par s h b nb) {m i k n : ℕ}
    (enough : Nat.mod (Nat.mod (clean s (3*h) m) (2^(s*h))) (2^s-1) ≤ n)
    (ok : xpiece s h b nb i k 0 n (clean s (3*h) m) = true) :
    Long s h b ((range (3*h)).filter fun t => m.testBit (s*t) = true) (i+1) k := by
  have sub : ∀ u ∈ (range (3*h)).filter (fun t => m.testBit (s*t) = true), u < 3*h :=
    fun u hu => mem_range.mp (mem_filter.mp hu).1
  rw [clean_eq p.room.pos] at enough ok
  rw [low_card p sub] at enough
  exact level_forced p sub (forced_ok p i) enough ok

theorem xpiece_add {i k a m n X : ℕ} (h1 : xpiece s h b nb i k a m X = true) (h2 : xpiece s h b nb i k (a+m) n X = true) :
    xpiece s h b nb i k a (m+n) X = true := each_skip h1 h2

/-! ### Cutting at the second choice -/

/-- The state after the choice number a from the state X. -/
noncomputable def into (s h b nb a X : ℕ) : ℕ :=
  (fun X => next s h (2^s-1) b nb (Nat.pred (Nat.mod (Nat.gcd X (2^(s*(3*h)))) ((2^s-1)*(2^s-1))))
    (Nat.sub X (Nat.gcd X (2^(s*(3*h)))))) (skip (2^(s*(3*h))) a X)

theorem each_one {big dd X : ℕ} {g : ℕ → ℕ → Bool} (pos : Nat.beq (Nat.mod (Nat.gcd X big) dd) 0 = false)
    (ok : g (Nat.pred (Nat.mod (Nat.gcd X big) dd)) (Nat.sub X (Nat.gcd X big)) = true) : each big dd g 1 X = true := by
  change (Nat.rec false (fun n _ => Bool.rec false true (g n (Nat.sub X (Nat.gcd X big)))) (Nat.mod (Nat.gcd X big) dd) : Bool) = true
  generalize Nat.mod (Nat.gcd X big) dd = r at pos ok ⊢
  cases r with
  | zero => cases pos
  | succ n =>
    change (Bool.rec false true (g n (Nat.sub X (Nat.gcd X big))) : Bool) = true
    change g n (Nat.sub X (Nat.gcd X big)) = true at ok
    rw [ok]

/-- The choice number a is not void. -/
noncomputable def full (s h a X : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.gcd (skip (2^(s*(3*h))) a X) (2^(s*(3*h)))) ((2^s-1)*(2^s-1))) 0

/-- One first choice, from the parts of the search below it. -/
theorem piece_cut {k a n X : ℕ} (pos : full s h a X = false)
    (enough : Nat.sub (Nat.succ (Nat.mod (into s h b nb a X) (2^s-1))) (k+1) = n)
    (ok : piece s h b nb k 0 n (into s h b nb a X) = true) : piece s h b nb (k+1) a 1 X = true := by
  refine each_one pos ?_
  change test (2^s-1) (srch (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (next s h (2^s-1) b nb) (k+1)) (k+1) (into s h b nb a X) = true
  unfold test
  rw [enough]
  cases n with
  | zero => rfl
  | succ n => exact ok

theorem xpiece_cut {i k a n X : ℕ} (pos : full s h a X = false)
    (enough : Nat.mod (Nat.mod (into s h b nb a X) (2^(s*h))) (2^s-1) = n)
    (ok : xpiece s h b nb i k 0 n (into s h b nb a X) = true) : xpiece s h b nb (i+1) k a 1 X = true := by
  refine each_one pos ?_
  subst enough
  exact ok

end Copies.Circle

#print axioms Copies.Circle.long_of
#print axioms Copies.Circle.piece_cut
#print axioms Copies.Circle.xpiece_cut
