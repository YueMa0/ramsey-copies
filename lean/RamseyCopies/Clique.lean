/- Graphs on a few points given by the bits of one number, a kernel search for cliques in them, and the finite conditions of
   lemma A (`Good`).  The search is `srch` of Search.lean with one segment; it can be cut into parts as in Pieces.lean. -/
import RamseyCopies.Pieces
import RamseyCopies.Boost

namespace Copies.Bits
open Finset SimpleGraph Search RamseyIncrement

universe u

/-- The graph on n points in which i < j are joined when bit n*i+j of R is 1. -/
def graphOf (n R : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u < v ∧ R.testBit (n*u.val+v.val) = true) ∨ (v < u ∧ R.testBit (n*v.val+u.val) = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h|h <;> exact lt_irrefl _ h.1⟩

/-- Row i of R: bit j is 1 when i and j are joined (used for j > i). -/
def row (n R i : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul n i)) (Nat.pow 2 n)
/-- Bit j is 1 when i and j are not joined. -/
def corow (n R i : ℕ) : ℕ := Nat.xor (Nat.sub (Nat.pow 2 n) 1) (row n R i)

/-- true means: X contains no clique with k points.  Row i has bit j when i < j are joined; p is an odd number such that the powers
2^i are different modulo p. -/
def noClique (p : ℕ) (rows : ℕ → ℕ) (k X : ℕ) : Bool := srch p (fun _ => 0) (fun r => rows (dlog p r p 0 1)) k X

/-! ### Soundness -/

theorem noClique_ok {p n : ℕ} {rows : ℕ → ℕ} (log : ∀ i < n, dlog p (2^i % p) p 0 1 = i) (k : ℕ) :
    ∀ X, noClique p rows k X = true → ∀ A : Finset ℕ, (∀ i ∈ A, i < n) → (∀ i ∈ A, X.testBit i = true) →
      (∀ i ∈ A, ∀ j ∈ A, i < j → (rows i).testBit j = true) → A.card < k := by
  induction k with
  | zero =>
    intro X h
    cases h
  | succ k ih =>
    intro X h A lt inX pair
    by_contra! big
    change loop p (fun r X' => noClique p rows k ((X' ||| X' >>> 0) &&& rows (dlog p r p 0 1))) p X (clrs k X) = true at h
    have ne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,least⟩ := exists_min_image A (fun i => i) ne
    obtain ⟨X',good,above⟩ := loop_ok p X h A i inX (by omega) hi least
    rw [log i (lt i hi)] at good
    have := ih _ good (A.erase i) (fun j hj => lt j (mem_of_mem_erase hj)) (fun j hj => ?_)
      (fun j hj l hl => pair j (mem_of_mem_erase hj) l (mem_of_mem_erase hl))
    · rw [card_erase_of_mem hi] at this
      omega
    · obtain ⟨d,hj⟩ := mem_erase.mp hj
      have ij : i < j := lt_of_le_of_ne (least j hj) (Ne.symm d)
      rw [Nat.testBit_and,Nat.testBit_or,above j ij (inX j hj),pair i hi j hj ij]
      rfl

theorem noClique_fin {p n k X : ℕ} {rows : ℕ → ℕ} (log : ∀ i < n, dlog p (2^i % p) p 0 1 = i)
    (h : noClique p rows k X = true) (A : Finset (Fin n)) (inX : ∀ u ∈ A, X.testBit u.val = true)
    (pair : ∀ u ∈ A, ∀ v ∈ A, u < v → (rows u.val).testBit v.val = true) : A.card < k := by
  have := noClique_ok log k X h (A.image Fin.val) (fun i hi => ?_) (fun i hi => ?_) (fun i hi j hj lt => ?_)
  · rwa [card_image_of_injective _ Fin.val_injective] at this
  · obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact u.isLt
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact inX u hu
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact pair u hu v hv lt

theorem row_bit {n R i j : ℕ} (hj : j < n) : (row n R i).testBit j = R.testBit (n*i+j) := by
  change ((R >>> (n*i)) % 2^n).testBit j = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hj]

theorem corow_bit {n R i j : ℕ} (hj : j < n) : (corow n R i).testBit j = !R.testBit (n*i+j) := by
  change ((2^n-1) ^^^ row n R i).testBit j = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,row_bit hj]
  simp [hj]

theorem all_bits {n j : ℕ} (hj : j < n) : (2^n-1).testBit j = true := by
  rw [Nat.testBit_two_pow_sub_one]
  simpa using hj

/-- Cliques of `graphOf n R` inside X. -/
theorem joined_lt {p n k X R : ℕ} (log : ∀ i < n, dlog p (2^i % p) p 0 1 = i) (h : noClique p (row n R) k X = true)
    (A : Finset (Fin n)) (inX : ∀ u ∈ A, X.testBit u.val = true) (cl : Joined (graphOf n R) A) : A.card < k := by
  refine noClique_fin log h A inX fun u hu v hv lt => ?_
  rw [row_bit v.isLt]
  rcases cl u hu v hv lt.ne with a|a
  · exact a.2
  · exact (lt_asymm lt a.1).elim

/-- Independent sets of `graphOf n R` inside X. -/
theorem apart_lt {p n k X R : ℕ} (log : ∀ i < n, dlog p (2^i % p) p 0 1 = i) (h : noClique p (corow n R) k X = true)
    (A : Finset (Fin n)) (inX : ∀ u ∈ A, X.testBit u.val = true) (ap : Apart (graphOf n R) A) : A.card < k := by
  refine noClique_fin log h A inX fun u hu v hv lt => ?_
  rw [corow_bit v.isLt]
  cases c : R.testBit (n*u.val+v.val)
  · rfl
  · exact (ap u hu v hv (Or.inl ⟨lt,c⟩)).elim

/-! ### Cutting the search into parts -/

/-- One step of the search: the point i with 2^i = r is chosen and X' holds the points above i. -/
def step (p : ℕ) (rows : ℕ → ℕ) (k r X' : ℕ) : Bool :=
  srch p (fun _ => 0) (fun r => rows (dlog p r p 0 1)) k
    (Nat.land (Nat.lor X' (Nat.shiftRight X' 0)) (rows (dlog p r p 0 1)))

/-- The part of the search `noClique p rows (k+1) X` whose first point lies in [a,b), for at most t-1 first points. -/
def chunk (p : ℕ) (rows : ℕ → ℕ) (k X a b t : ℕ) : Bool :=
  loopTo p (2^b-1) (step p rows k) t (cut a X) (clrs k (cut a X))

/-- The part of the search whose first point is at least a. -/
def Left (p : ℕ) (rows : ℕ → ℕ) (k X a t : ℕ) : Prop := loop p (step p rows k) t (cut a X) (clrs k (cut a X)) = true

variable {p k X a b s t : ℕ} {rows : ℕ → ℕ}

theorem Left.glue (h : chunk p rows k X a b t = true) (r : Left p rows k X b s) (ab : a ≤ b) : Left p rows k X a (t+s) :=
  loopTo_loop t (cut a X) h (by rw [cut_cut ab]; exact r)

theorem Left.last (h : cut a X = 0) : Left p rows k X a 1 := by
  have z : ∀ k, clrs k 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  unfold Left
  rw [h,z]
  exact (loop_iff ..).mpr (Or.inl rfl)

theorem Left.all (r : Left p rows k X 0 s) (le : s ≤ p) : noClique p rows (k+1) X = true := by
  have := loop_more (p-s) s _ _ r
  rw [Nat.add_sub_cancel' le] at this
  exact this

/-! ### The conditions of lemma A -/

/-- The labels of the point v: bit v of the a-th entry of `st` is 1 when v has the label a. -/
def labels (m : ℕ) {n : ℕ} (st : List ℕ) (v : Fin n) : Finset (Fin m) :=
  univ.filter fun a => (st.getD a.val 0).testBit v.val = true

/-- The points that have a label a' < m different from a and b. -/
def outside (st : List ℕ) (a b m : ℕ) : ℕ :=
  Nat.rec 0 (fun j x => if j = a ∨ j = b then x else x ||| st.getD j 0) m
/-- The points whose labels all belong to {a,b}. -/
def inside (n m : ℕ) (st : List ℕ) (a b : ℕ) : ℕ := (2^n-1) ^^^ outside st a b m

theorem outside_bit {st : List ℕ} {a b v : ℕ} (m : ℕ) (h : ∀ j < m, (st.getD j 0).testBit v = true → j = a ∨ j = b) :
    (outside st a b m).testBit v = false := by
  induction m with
  | zero => exact Nat.zero_testBit v
  | succ m ih =>
    have := ih fun j lt => h j (by omega)
    change (if m = a ∨ m = b then outside st a b m else outside st a b m ||| st.getD m 0).testBit v = false
    split_ifs with c
    · exact this
    · rw [Nat.testBit_or,this,Bool.false_or]
      cases d : (st.getD m 0).testBit v
      · rfl
      · exact (c (h m (by omega) d)).elim

/-- The finite conditions of lemma A for n new points: R holds the red graph, `st` the points of every label.
Every point has one or two of the m labels; the points of one label contain no red clique with d+1 points; there is no red clique with
c+1 points and no blue one with f+1 points; points with labels in {a} contain no blue clique with 2 points, points with labels in {a,b}
none with 3 points. -/
structure Good (m n c d f p R : ℕ) (st : List ℕ) : Prop where
  log : ∀ i < n, dlog p (2^i % p) p 0 1 = i
  size : ∀ v : Fin n, (labels m st v).card ≤ 2 ∧ 0 < (labels m st v).card
  star : ∀ a < m, noClique p (row n R) (d+1) (st.getD a 0) = true
  red : noClique p (row n R) (c+1) (2^n-1) = true
  blue : noClique p (corow n R) (f+1) (2^n-1) = true
  one : ∀ a < m, noClique p (corow n R) 2 (inside n m st a a) = true
  two : ∀ a < m, ∀ b < m, noClique p (corow n R) 3 (inside n m st a b) = true

variable {m n c d f R : ℕ} {st : List ℕ}

theorem Good.star_le (g : Good m n c d f p R st) (a : Fin m) (A : Finset (Fin n)) (cl : Joined (graphOf n R) A)
    (ha : ∀ v ∈ A, a ∈ labels m st v) : A.card ≤ d :=
  Nat.lt_succ_iff.mp (joined_lt g.log (g.star a.val a.isLt) A (fun u hu => (mem_filter.mp (ha u hu)).2) cl)

theorem Good.red_le (g : Good m n c d f p R st) (A : Finset (Fin n)) (cl : Joined (graphOf n R) A) : A.card ≤ c :=
  Nat.lt_succ_iff.mp (joined_lt g.log g.red A (fun u _ => all_bits u.isLt) cl)

theorem Good.blue_le (g : Good m n c d f p R st) (f3 : f ≤ 3) (B : Finset (Fin n)) (ap : Apart (graphOf n R) B) :
    B.card ≤ f ∧ B.card ≤ (B.biUnion (labels m st)).card := by
  have top : B.card ≤ f := Nat.lt_succ_iff.mp (apart_lt g.log g.blue B (fun u _ => all_bits u.isLt) ap)
  refine ⟨top,?_⟩
  by_contra! small
  obtain ⟨v,hv⟩ : B.Nonempty := card_pos.mp (by omega)
  have sub : ∀ u ∈ B, labels m st u ⊆ B.biUnion (labels m st) := fun u hu => subset_biUnion_of_mem _ hu
  -- if all labels lie in {a,b}, all points lie in `inside`
  have ins : ∀ a b : Fin m, B.biUnion (labels m st) ⊆ {a,b} → ∀ u ∈ B, (inside n m st a b).testBit u.val = true := by
    intro a b h u hu
    unfold inside
    rw [Nat.testBit_xor,all_bits u.isLt,outside_bit m fun j lt e => ?_]
    · rfl
    · have := h (sub u hu (mem_filter.mpr ⟨mem_univ (⟨j,lt⟩ : Fin m),e⟩))
      simp only [mem_insert,mem_singleton] at this
      exact this.imp (congrArg Fin.val) (congrArg Fin.val)
  have pos := (g.size v).2.trans_le (card_le_card (sub v hv))
  obtain e|e : (B.biUnion (labels m st)).card = 1 ∨ (B.biUnion (labels m st)).card = 2 := by omega
  · obtain ⟨a,ha⟩ := card_eq_one.mp e
    have := apart_lt g.log (g.one a.val a.isLt) B (ins a a (by rw [ha]; simp)) ap
    omega
  · obtain ⟨a,b,_,hab⟩ := card_eq_two.mp e
    have := apart_lt g.log (g.two a.val a.isLt b.val b.isLt) B (ins a b hab.subset) ap
    omega

variable {V : Type u} {G : SimpleGraph V} {bar : V → V}

/-- Lemma A with the new points of `Good`: the graph. -/
theorem Good.free (g : Good m n c d f p R st) (A : Antipodal G bar) {w F e : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) (dw : d + w ≤ c) (f3 : f ≤ 3) :
    IsRamseyFree (added G (labels m st) (graphOf n R)) (c+1) (max (F+f) (m+e) + 1) :=
  added_free A hw hc hF he _ _ (fun v => (g.size v).1)
    (fun a R cl ha => by have := g.star_le a R cl ha; omega) g.red_le (g.blue_le f3)

/-- Lemma A with the new points of `Good`: the bound. -/
theorem Good.ramsey [Fintype V] (g : Good m n c d f p R st) (A : Antipodal G bar) {w F e : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) (dw : d + w ≤ c) (f3 : f ≤ 3) :
    m * Fintype.card V + n + 1 ≤ ramseyNumber (c+1) (max (F+f) (m+e) + 1) := by
  have := ramsey_added A hw hc hF he (labels m st) (graphOf n R) (fun v => (g.size v).1)
    (fun a R cl ha => by have := g.star_le a R cl ha; omega) g.red_le (g.blue_le f3)
  rwa [Fintype.card_fin] at this

end Copies.Bits

#print axioms Copies.Bits.Good.free
#print axioms Copies.Bits.Good.ramsey
#print axioms Copies.Bits.Left.all
