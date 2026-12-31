/- Search for cliques in a graph on slots, with greedy independent sets as a bound.  If k independent sets are taken away from the
   set X and U is what remains, every clique with k+1 points in X has a point in U; so only the points of U have to be tried. -/
import RamseyCopies.Spaced

namespace Copies.Colour
open Finset Spaced

/-- Take a greedy independent set away from U: in turn the lowest slot of Y, after which only slots of `cb n` stay in Y. -/
noncomputable def peel (big dd : ℕ) (cb : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ U => U)
    (fun _ go Y U => Bool.rec
      (Nat.rec U (fun n _ => go (Nat.land (Nat.sub Y (Nat.gcd Y big)) (cb n)) (Nat.sub U (Nat.gcd Y big)))
        (Nat.mod (Nat.gcd Y big) dd)) U (Nat.beq Y 0)) a

/-- What remains of U after j greedy independent sets. -/
noncomputable def strip (big dd : ℕ) (cb : ℕ → ℕ) (a j : ℕ) : ℕ → ℕ :=
  Nat.rec (fun U => U) (fun _ go U => go (peel big dd cb a U U)) j

/-- For at most j slots u of U in turn: u is removed from U and X, and `g u X` is asked. -/
noncomputable def branch (big dd : ℕ) (g : ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ go U X => Bool.rec
      (Nat.rec false
        (fun n _ => Bool.rec false (go (Nat.sub U (Nat.gcd U big)) (Nat.sub X (Nat.gcd U big))) (g n (Nat.sub X (Nat.gcd U big))))
        (Nat.mod (Nat.gcd U big) dd)) true (Nat.beq U 0)) j

/-- true means: no clique with k points in X, a set of slots below T. -/
noncomputable def col (big dd d T : ℕ) (nb cb : ℕ → ℕ) (a k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false)
    (fun k child X => Nat.rec true
      (fun _ _ => branch big dd (fun n X => child (Nat.land X (nb n))) T (strip big dd cb a k X) X)
      (Nat.sub (Nat.mod X d) k)) k

/-- The masks of a graph: `nb` contains the neighbours, `cb` none of them. -/
structure Net (s T : ℕ) (nb cb : ℕ → ℕ) (r : ℕ → ℕ → Prop) : Prop where
  room : Room s T
  near : ∀ t < T, ∀ u < T, t ≠ u → r t u → (nb (t*(2^s-1))).testBit (s*u) = true
  free : ∀ t < T, ∀ u < T, t ≠ u → r t u → (cb (t*(2^s-1))).testBit (s*u) = false

/-- All pairs of K are joined. -/
def Clique (r : ℕ → ℕ → Prop) (K : Finset ℕ) : Prop := ∀ t ∈ K, ∀ u ∈ K, t ≠ u → r t u

variable {s T : ℕ} {nb cb : ℕ → ℕ} {r : ℕ → ℕ → Prop}

theorem Clique.mono {K L : Finset ℕ} (h : Clique r K) (sub : L ⊆ K) : Clique r L :=
  fun t ht u hu => h t (sub ht) u (sub hu)

/-- The first slot of a nonempty set in the kernel. -/
theorem first_slot (rm : Room s T) {S : Finset ℕ} (sub : ∀ u ∈ S, u < T) (ne : S.Nonempty) : ∃ t ∈ S, (∀ u ∈ S, t ≤ u) ∧
    Nat.gcd (enc s S) (2^(s*T)) = 2^(s*t) ∧ Nat.mod (2^(s*t)) ((2^s-1)*(2^s-1)) = t*(2^s-1) + 1 := by
  obtain ⟨t,ht,min⟩ := S.exists_min_image id ne
  exact ⟨t,ht,min,gcd_enc rm.pos ht min (sub t ht),key_enc (by have := sub t ht; have := rm.lt; omega)⟩

theorem sub_slot {S : Finset ℕ} {t : ℕ} (ht : t ∈ S) : Nat.sub (enc s S) (2^(s*t)) = enc s (S.erase t) := by
  have a : enc s S = 2^(s*t) + enc s (S.erase t) := by
    rw [← enc_insert (notMem_erase t S),insert_erase ht]
  change enc s S - 2^(s*t) = _
  omega

theorem peel_ok (w : Net s T nb cb r) (a : ℕ) : ∀ Y U : Finset ℕ, (∀ u ∈ U, u < T) → Y ⊆ U →
    ∃ I ⊆ Y, peel (2^(s*T)) ((2^s-1)*(2^s-1)) cb a (enc s Y) (enc s U) = enc s (U \ I) ∧
      ∀ K, Clique r K → (K ∩ I).card ≤ 1 := by
  induction a with
  | zero =>
    intro Y U _ _
    exact ⟨∅,by simp,by simp [peel],by simp⟩
  | succ a ih =>
    intro Y U sub YU
    rcases Y.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simp [peel,enc],by simp⟩
    obtain ⟨t,ht,min,e1,e2⟩ := first_slot w.room (fun u hu => sub u (YU hu)) ne
    have nz : Nat.beq (enc s Y) 0 = false := by
      cases c : Nat.beq (enc s Y) 0
      · rfl
      · have := Nat.eq_of_beq_eq_true c
        have b := enc_bit w.room.pos Y t
        rw [this] at b
        simp [ht] at b
    have e3 := land_enc w.room.pos (Y.erase t) (cb (t*(2^s-1)))
    obtain ⟨I,hI,e4,one⟩ := ih ((Y.erase t).filter fun u => (cb (t*(2^s-1))).testBit (s*u) = true) (U.erase t)
      (fun u hu => sub u (mem_of_mem_erase hu)) (fun u hu => by
        obtain ⟨a,b⟩ := mem_erase.mp (mem_filter.mp hu).1
        exact mem_erase.mpr ⟨a,YU b⟩)
    refine ⟨insert t I,?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ht
      · exact mem_of_mem_erase (mem_filter.mp (hI hu)).1
    · change (Bool.rec (Nat.rec (enc s U) (fun n _ => peel (2^(s*T)) ((2^s-1)*(2^s-1)) cb a
        (Nat.land (Nat.sub (enc s Y) (Nat.gcd (enc s Y) (2^(s*T)))) (cb n)) (Nat.sub (enc s U) (Nat.gcd (enc s Y) (2^(s*T)))))
        (Nat.mod (Nat.gcd (enc s Y) (2^(s*T))) ((2^s-1)*(2^s-1)))) (enc s U) (Nat.beq (enc s Y) 0) : ℕ) = _
      rw [nz,e1,e2,sub_slot ht,sub_slot (YU ht)]
      change peel (2^(s*T)) ((2^s-1)*(2^s-1)) cb a (Nat.land (enc s (Y.erase t)) (cb (t*(2^s-1)))) (enc s (U.erase t)) = _
      rw [e3,e4]
      congr 1
      ext u
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto
    · intro K cl
      by_cases tK : t ∈ K
      · -- no other point of K is left in I
        have : K ∩ insert t I ⊆ {t} := by
          intro u hu
          obtain ⟨uK,hu⟩ := mem_inter.mp hu
          rcases mem_insert.mp hu with rfl|hu
          · exact mem_singleton_self _
          · obtain ⟨m,b⟩ := mem_filter.mp (hI hu)
            obtain ⟨d,m⟩ := mem_erase.mp m
            rw [w.free t (sub t (YU ht)) u (sub u (YU m)) (Ne.symm d) (cl t tK u uK (Ne.symm d))] at b
            cases b
        simpa using card_le_card this
      · have : K ∩ insert t I = K ∩ I := by
          ext u
          simp only [mem_inter,mem_insert]
          constructor
          · rintro ⟨a,rfl|b⟩
            · exact (tK a).elim
            · exact ⟨a,b⟩
          · exact fun ⟨a,b⟩ => ⟨a,Or.inr b⟩
        rw [this]
        exact one K cl

theorem strip_ok (w : Net s T nb cb r) (a j : ℕ) : ∀ U : Finset ℕ, (∀ u ∈ U, u < T) →
    ∃ U' ⊆ U, strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a j (enc s U) = enc s U' ∧
      ∀ K ⊆ U, Clique r K → K.card ≤ (K ∩ U').card + j := by
  induction j with
  | zero =>
    intro U _
    refine ⟨U,Subset.rfl,rfl,fun K hK _ => ?_⟩
    rw [inter_eq_left.mpr hK]
    omega
  | succ j ih =>
    intro U sub
    obtain ⟨I,_,e1,one⟩ := peel_ok w a U U sub Subset.rfl
    obtain ⟨U',h1,e2,all⟩ := ih (U \ I) fun u hu => sub u (mem_sdiff.mp hu).1
    refine ⟨U',h1.trans sdiff_subset,?_,fun K hK cl => ?_⟩
    · change strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a j (peel (2^(s*T)) ((2^s-1)*(2^s-1)) cb a (enc s U) (enc s U)) = _
      rw [e1,e2]
    · have c1 := one K cl
      have c2 := all (K \ I) (sdiff_subset_sdiff hK Subset.rfl) (cl.mono sdiff_subset)
      have c3 := card_sdiff_add_card_inter K I
      have c4 : (K \ I ∩ U').card ≤ (K ∩ U').card := card_le_card (inter_subset_inter sdiff_subset Subset.rfl)
      omega

theorem enc_inj {S I : Finset ℕ} (hs : 0 < s) (e : enc s S = enc s I) : S = I := by
  ext t
  have := (enc_bit hs S t).symm.trans ((congrArg (Nat.testBit · (s*t)) e).trans (enc_bit hs I t))
  simpa using this

theorem sub_enc {S I : Finset ℕ} (h : I ⊆ S) : Nat.sub (enc s S) (enc s I) = enc s (S \ I) := by
  have : enc s S = enc s (S \ I) + enc s I := (sum_sdiff h).symm
  change enc s S - enc s I = _
  omega

theorem beq_enc (hs : 0 < s) {S : Finset ℕ} (ne : S.Nonempty) : Nat.beq (enc s S) 0 = false := by
  obtain ⟨t,ht⟩ := ne
  cases c : Nat.beq (enc s S) 0
  · rfl
  · have := Nat.eq_of_beq_eq_true c
    have b := enc_bit hs S t
    rw [this] at b
    simp [ht] at b

theorem skip_zero (big n : ℕ) : skip big n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change skip big n (0 - Nat.gcd 0 big) = 0
    rw [Nat.zero_sub]
    exact ih

theorem skip_skip (big a b : ℕ) : ∀ X, skip big b (skip big a X) = skip big (a+b) X := by
  induction a with
  | zero => intro X; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro X
    rw [Nat.succ_add]
    exact ih _

theorem skip_enc (rm : Room s T) (n : ℕ) : ∀ V : Finset ℕ, (∀ u ∈ V, u < T) →
    ∃ J ⊆ V, skip (2^(s*T)) n (enc s V) = enc s (V \ J) := by
  induction n with
  | zero => exact fun V _ => ⟨∅,by simp,by simp [skip]⟩
  | succ n ih =>
    intro V sub
    rcases V.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simpa [enc] using skip_zero (2^(s*T)) (n+1)⟩
    · obtain ⟨t,ht,_,e1,_⟩ := first_slot rm sub ne
      obtain ⟨J,hJ,e⟩ := ih (V.erase t) fun u hu => sub u (mem_of_mem_erase hu)
      refine ⟨insert t J,insert_subset ht (hJ.trans (erase_subset _ _)),?_⟩
      change skip (2^(s*T)) n (Nat.sub (enc s V) (Nat.gcd (enc s V) (2^(s*T)))) = _
      rw [e1,sub_slot ht,e]
      congr 1
      ext u
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto

/-- A successful loop: a set K in X is disjoint from the first n slots of V, or the question was answered for one of its points. -/
theorem branch_split (rm : Room s T) {g : ℕ → ℕ → Bool} (n : ℕ) : ∀ V X : Finset ℕ, (∀ u ∈ X, u < T) → V ⊆ X →
    branch (2^(s*T)) ((2^s-1)*(2^s-1)) g n (enc s V) (enc s X) = true →
    ∃ J ⊆ V, skip (2^(s*T)) n (enc s V) = enc s (V \ J) ∧ (V.card ≤ n → J = V) ∧
      ∀ K ⊆ X, Disjoint K J ∨ ∃ u ∈ K, ∃ X' ⊆ X, K.erase u ⊆ X' ∧ g (u*(2^s-1)) (enc s X') = true := by
  induction n with
  | zero =>
    intro V X _ _ _
    refine ⟨∅,by simp,by simp [skip],fun c => (card_eq_zero.mp (by omega)).symm,fun K _ => Or.inl (disjoint_empty_right K)⟩
  | succ n ih =>
    intro V X sub VX ok
    rcases V.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,by simp,by simpa [enc] using skip_zero (2^(s*T)) (n+1),fun _ => rfl,fun K _ => Or.inl (disjoint_empty_right K)⟩
    obtain ⟨t,ht,_,e1,e2⟩ := first_slot rm (fun u hu => sub u (VX hu)) ne
    change (Bool.rec (Nat.rec false (fun m _ => Bool.rec false (branch (2^(s*T)) ((2^s-1)*(2^s-1)) g n
      (Nat.sub (enc s V) (Nat.gcd (enc s V) (2^(s*T)))) (Nat.sub (enc s X) (Nat.gcd (enc s V) (2^(s*T)))))
      (g m (Nat.sub (enc s X) (Nat.gcd (enc s V) (2^(s*T)))))) (Nat.mod (Nat.gcd (enc s V) (2^(s*T))) ((2^s-1)*(2^s-1))))
      true (Nat.beq (enc s V) 0) : Bool) = true at ok
    rw [beq_enc rm.pos ne,e1,e2,sub_slot ht,sub_slot (VX ht)] at ok
    change (Bool.rec false (branch (2^(s*T)) ((2^s-1)*(2^s-1)) g n (enc s (V.erase t)) (enc s (X.erase t)))
      (g (t*(2^s-1)) (enc s (X.erase t))) : Bool) = true at ok
    cases c : g (t*(2^s-1)) (enc s (X.erase t))
    · rw [c] at ok
      cases ok
    rw [c] at ok
    obtain ⟨J,hJ,e,full,all⟩ := ih (V.erase t) (X.erase t) (fun u hu => sub u (mem_of_mem_erase hu)) (erase_subset_erase _ VX) ok
    refine ⟨insert t J,insert_subset ht (hJ.trans (erase_subset _ _)),?_,fun le => ?_,fun K KX => ?_⟩
    · change skip (2^(s*T)) n (Nat.sub (enc s V) (Nat.gcd (enc s V) (2^(s*T)))) = _
      rw [e1,sub_slot ht,e]
      congr 1
      ext u
      simp only [mem_sdiff,mem_erase,mem_insert]
      tauto
    · rw [full (by rw [card_erase_of_mem ht]; omega),insert_erase ht]
    · by_cases tK : t ∈ K
      · exact Or.inr ⟨t,tK,X.erase t,erase_subset _ _,erase_subset_erase _ KX,c⟩
      · rcases all K fun u hu => mem_erase.mpr ⟨fun e => tK (e ▸ hu),KX hu⟩ with d|⟨u,hu,X',h1,h2,h3⟩
        · left
          rw [disjoint_insert_right]
          exact ⟨tK,d⟩
        · exact Or.inr ⟨u,hu,X',h1.trans (erase_subset _ _),h2,h3⟩

/-- No clique with k points in the set with the number X. -/
def Free (s T : ℕ) (r : ℕ → ℕ → Prop) (X k : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ u ∈ S, u < T) → X = enc s S → ∀ K ⊆ S, Clique r K → K.card < k

/-- One point u of a clique K, when the neighbours of u contain no clique with k points. -/
theorem less (w : Net s T nb cb r) {X' K : Finset ℕ} {u k : ℕ} (sub : ∀ v ∈ X', v < T) (lu : u < T) (hu : u ∈ K)
    (cl : Clique r K) (KX : K.erase u ⊆ X') (free : Free s T r (Nat.land (enc s X') (nb (u*(2^s-1)))) k) : K.card < k+1 := by
  have := free _ (fun v hv => sub v (mem_filter.mp hv).1) (land_enc w.room.pos _ _) (K.erase u) (fun v hv => by
    obtain ⟨ne,hv'⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨KX hv,w.near u lu v (sub v (KX hv)) (Ne.symm ne) (cl u hu v hv' (Ne.symm ne))⟩)
    (cl.mono (erase_subset _ _))
  rw [card_erase_of_mem hu] at this
  omega

theorem col_ok (w : Net s T nb cb r) (a k : ℕ) : ∀ X,
    col (2^(s*T)) ((2^s-1)*(2^s-1)) (2^s-1) T nb cb a k X = true → Free s T r X k := by
  induction k with
  | zero =>
    intro X ok
    cases ok
  | succ k ih =>
    intro X ok S sub e K KX cl
    subst e
    by_contra! big
    change (Nat.rec true (fun _ _ => branch (2^(s*T)) ((2^s-1)*(2^s-1))
      (fun n X => col (2^(s*T)) ((2^s-1)*(2^s-1)) (2^s-1) T nb cb a k (Nat.land X (nb n))) T
      (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k (enc s S)) (enc s S)) (Nat.sub (Nat.mod (enc s S) (2^s-1)) k) : Bool) = true at ok
    rw [enc_mod (card_room w.room sub)] at ok
    have := card_le_card KX
    obtain ⟨n,hn⟩ : ∃ n, Nat.sub S.card k = n+1 := ⟨S.card-k-1,by change S.card-k = _; omega⟩
    rw [hn] at ok
    obtain ⟨U,US,e,all⟩ := strip_ok w a k S sub
    change branch (2^(s*T)) ((2^s-1)*(2^s-1)) (fun n X => col (2^(s*T)) ((2^s-1)*(2^s-1)) (2^s-1) T nb cb a k (Nat.land X (nb n)))
      T (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k (enc s S)) (enc s S) = true at ok
    rw [e] at ok
    obtain ⟨J,_,_,full,each⟩ := branch_split w.room T U S sub US ok
    have le : U.card ≤ T := by
      have := card_le_card (show U ⊆ range T from fun u hu => mem_range.mpr (sub u (US hu)))
      rwa [card_range] at this
    rw [full le] at each
    rcases each K KX with d|⟨u,hu,X',h1,h2,h3⟩
    · have := all K KX cl
      rw [disjoint_iff_inter_eq_empty.mp d,card_empty] at this
      omega
    · have := less w (fun v hv => sub v (h1 hv)) (sub u (KX hu)) hu cl h2 (ih _ h3)
      omega

/-! ### Cutting a search -/

/-- A part of the search for k+1 points in X: the points number i, ..., i+n-1 that have to be tried. -/
noncomputable def part (big dd d T : ℕ) (nb cb : ℕ → ℕ) (a k i n X : ℕ) : Bool :=
  (fun U => branch big dd (fun n X => col big dd d T nb cb a k (Nat.land X (nb n))) n (skip big i U)
    (Nat.sub X (Nat.sub U (skip big i U)))) (strip big dd cb a k X)

/-- The state below the point number i. -/
noncomputable def down (big dd : ℕ) (nb cb : ℕ → ℕ) (a k i X : ℕ) : ℕ :=
  (fun U => (fun V => Nat.land (Nat.sub (Nat.sub X (Nat.sub U V)) (Nat.gcd V big)) (nb (Nat.sub (Nat.mod (Nat.gcd V big) dd) 1)))
    (skip big i U)) (strip big dd cb a k X)

/-- No clique with k+1 points in X without the first i points that have to be tried. -/
def Rest (s T : ℕ) (cb : ℕ → ℕ) (r : ℕ → ℕ → Prop) (a k i X : ℕ) : Prop :=
  ∀ S I : Finset ℕ, (∀ u ∈ S, u < T) → X = enc s S → I ⊆ S →
    Nat.sub (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k X) (skip (2^(s*T)) i (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k X)) = enc s I →
    ∀ K ⊆ S, Disjoint K I → Clique r K → K.card < k+1

theorem Rest.all {a k X : ℕ} (h : Rest s T cb r a k 0 X) : Free s T r X (k+1) := by
  intro S sub e K KS cl
  refine h S ∅ sub e (by simp) ?_ K KS (disjoint_empty_right K) cl
  exact (Nat.sub_self _).trans (by simp [enc])

/-- The sets behind the numbers of `Rest`. -/
theorem Rest.sets (w : Net s T nb cb r) {a k i : ℕ} {S I : Finset ℕ} (sub : ∀ u ∈ S, u < T)
    (e : Nat.sub (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k (enc s S))
      (skip (2^(s*T)) i (strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k (enc s S))) = enc s I) :
    ∃ U ⊆ S, I ⊆ U ∧ strip (2^(s*T)) ((2^s-1)*(2^s-1)) cb a k (enc s S) = enc s U ∧ skip (2^(s*T)) i (enc s U) = enc s (U \ I) ∧
      ∀ K ⊆ S, Clique r K → K.card ≤ (K ∩ U).card + k := by
  obtain ⟨U,US,e1,all⟩ := strip_ok w a k S sub
  obtain ⟨J,JU,e2⟩ := skip_enc w.room i U fun u hu => sub u (US hu)
  rw [e1,e2,sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self JU] at e
  have := enc_inj w.room.pos e
  subst this
  exact ⟨U,US,JU,e1,e2,all⟩

theorem Rest.last (w : Net s T nb cb r) {a k i n X : ℕ} (le : T ≤ n)
    (ok : part (2^(s*T)) ((2^s-1)*(2^s-1)) (2^s-1) T nb cb a k i n X = true) : Rest s T cb r a k i X := by
  intro S I sub e _ e' K KS KI cl
  subst e
  obtain ⟨U,US,IU,e1,e2,all⟩ := Rest.sets w sub e'
  unfold part at ok
  rw [e1] at ok
  simp only [e2] at ok
  rw [sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self IU,sub_enc (IU.trans US)] at ok
  obtain ⟨J,_,_,full,each⟩ := branch_split w.room n (U \ I) (S \ I) (fun u hu => sub u (mem_sdiff.mp hu).1)
    (sdiff_subset_sdiff US Subset.rfl) ok
  have small : (U \ I).card ≤ n := by
    have := card_le_card (show U \ I ⊆ range T from fun u hu => mem_range.mpr (sub u (US (mem_sdiff.mp hu).1)))
    rw [card_range] at this
    omega
  rw [full small] at each
  have KSI : K ⊆ S \ I := fun u hu => mem_sdiff.mpr ⟨KS hu,disjoint_left.mp KI hu⟩
  rcases each K KSI with d|⟨u,hu,X',h1,h2,h3⟩
  · have c := all K KS cl
    have : K ∩ U = ∅ := by
      ext u
      simp only [mem_inter,notMem_empty,iff_false,not_and]
      exact fun a b => disjoint_left.mp d a (mem_sdiff.mpr ⟨b,disjoint_left.mp KI a⟩)
    rw [this,card_empty] at c
    omega
  · exact less w (fun v hv => sub v (mem_sdiff.mp (h1 hv)).1) (sub u (KS hu)) hu cl h2 (col_ok w a k _ h3)

theorem Rest.part (w : Net s T nb cb r) {a k i n X : ℕ}
    (ok : Colour.part (2^(s*T)) ((2^s-1)*(2^s-1)) (2^s-1) T nb cb a k i n X = true) (rest : Rest s T cb r a k (i+n) X) :
    Rest s T cb r a k i X := by
  intro S I sub e _ e' K KS KI cl
  subst e
  obtain ⟨U,US,IU,e1,e2,all⟩ := Rest.sets w sub e'
  unfold Colour.part at ok
  rw [e1] at ok
  simp only [e2] at ok
  rw [sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self IU,sub_enc (IU.trans US)] at ok
  obtain ⟨J,JU,e3,_,each⟩ := branch_split w.room n (U \ I) (S \ I) (fun u hu => sub u (mem_sdiff.mp hu).1)
    (sdiff_subset_sdiff US Subset.rfl) ok
  have KSI : K ⊆ S \ I := fun u hu => mem_sdiff.mpr ⟨KS hu,disjoint_left.mp KI hu⟩
  rcases each K KSI with d|⟨u,hu,X',h1,h2,h3⟩
  · refine rest S (I ∪ J) sub rfl (union_subset (IU.trans US) (JU.trans (sdiff_subset.trans US))) ?_ K KS
      (disjoint_union_right.mpr ⟨KI,d⟩) cl
    rw [e1,← skip_skip,e2,e3,_root_.sdiff_sdiff_left]
    have : I ∪ J ⊆ U := union_subset IU (JU.trans sdiff_subset)
    change Nat.sub _ (enc s (U \ (I ∪ J))) = _
    rw [sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self this]
  · exact less w (fun v hv => sub v (mem_sdiff.mp (h1 hv)).1) (sub u (KS hu)) hu cl h2 (col_ok w a k _ h3)

/-- One point that has to be tried, from the search below it. -/
theorem Rest.down (w : Net s T nb cb r) {a k i X : ℕ} (free : Free s T r (Colour.down (2^(s*T)) ((2^s-1)*(2^s-1)) nb cb a k i X) k)
    (rest : Rest s T cb r a k (i+1) X) : Rest s T cb r a k i X := by
  intro S I sub e _ e' K KS KI cl
  subst e
  obtain ⟨U,US,IU,e1,e2,all⟩ := Rest.sets w sub e'
  rcases (U \ I).eq_empty_or_nonempty with z|ne
  · have c := all K KS cl
    have : K ∩ U = ∅ := by
      ext u
      simp only [mem_inter,notMem_empty,iff_false,not_and]
      intro a b
      have : u ∈ U \ I := mem_sdiff.mpr ⟨b,disjoint_left.mp KI a⟩
      rw [z] at this
      exact notMem_empty u this
    rw [this,card_empty] at c
    omega
  obtain ⟨t,ht,_,g1,g2⟩ := first_slot w.room (fun u hu => sub u (US (mem_sdiff.mp hu).1)) ne
  obtain ⟨tU,tI⟩ := mem_sdiff.mp ht
  by_cases tK : t ∈ K
  · unfold Colour.down at free
    rw [e1] at free
    simp only [e2] at free
    rw [g1,g2,sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self IU,sub_enc (IU.trans US),sub_slot (mem_sdiff.mpr ⟨US tU,tI⟩)] at free
    exact less w (X' := (S \ I).erase t) (fun v hv => sub v (mem_sdiff.mp (mem_of_mem_erase hv)).1) (sub t (KS tK)) tK cl
      (erase_subset_erase _ fun u hu => mem_sdiff.mpr ⟨KS hu,disjoint_left.mp KI hu⟩) free
  · refine rest S (insert t I) sub rfl (insert_subset (US tU) (IU.trans US)) ?_ K KS
      (disjoint_insert_right.mpr ⟨tK,KI⟩) cl
    have e3 : skip (2^(s*T)) (i+1) (enc s U) = enc s (U \ insert t I) := by
      rw [← skip_skip,e2]
      change Nat.sub (enc s (U \ I)) (Nat.gcd (enc s (U \ I)) (2^(s*T))) = _
      rw [g1,sub_slot ht]
      congr 1
      ext u
      simp only [mem_erase,mem_sdiff,mem_insert]
      tauto
    rw [e1,e3,sub_enc sdiff_subset,Finset.sdiff_sdiff_eq_self (insert_subset tU IU)]

end Copies.Colour

#print axioms Copies.Colour.Rest.all
#print axioms Copies.Colour.Rest.last
#print axioms Copies.Colour.Rest.part
#print axioms Copies.Colour.Rest.down
