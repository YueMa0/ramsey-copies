/- Labels on the points of a graph with a cyclic symmetry, and Hall's condition: a set of pairwise unjoined points has at least as many
   labels as points.  If B is a smallest set for which this fails, then B has exactly |B| - 1 labels, every label of B occurs at two
   points of B, and every proper part of B shares a label with the rest.  So the search always knows a label that must occur again. -/
import RamseyCopies.Rings

namespace Copies.Rings
open Finset Spaced Colour

/-! ### Unions and differences of sets of slots -/

theorem inter_enc {s : ℕ} (hs : 0 < s) (S U : Finset ℕ) : Nat.land (enc s S) (enc s U) = enc s (S ∩ U) := by
  rw [land_enc hs]
  congr 1
  ext t
  simp [enc_bit hs]

theorem union_enc {s : ℕ} (hs : 0 < s) (S U : Finset ℕ) : Nat.lor (enc s S) (enc s U) = enc s (S ∪ U) := by
  refine eq_enc hs (fun i h => ?_) fun t => ?_
  · have h : (enc s S ||| enc s U).testBit i = true := h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨t,_,e⟩ := bit_enc hs S h
      exact ⟨t,e⟩
    · obtain ⟨t,_,e⟩ := bit_enc hs U h
      exact ⟨t,e⟩
  · change (enc s S ||| enc s U).testBit (s*t) = _
    rw [Nat.testBit_or,enc_bit hs,enc_bit hs]
    simp

theorem minus_enc {s : ℕ} {S U : Finset ℕ} (sub : U ⊆ S) : Nat.sub (enc s S) (enc s U) = enc s (S \ U) := by
  have : enc s (S \ U) + enc s U = enc s S := sum_sdiff sub
  change enc s S - enc s U = _
  omega

/-! ### Labels -/

/-- The shift by i places moves the labels below r in a circle and fixes the others. -/
def move1 (r i a : ℕ) : ℕ := cond (Nat.blt a r) ((a+i) % r) a

/-- Is a a label of the slot t?  The number P o has the bits of the labels of the slot o < k. -/
def has (k r : ℕ) (P : ℕ → ℕ) (a t : ℕ) : Bool := (P (t % k)).testBit (cond (Nat.blt a r) ((a + r - t/k) % r) a)

/-- The labels of the slot t. -/
def labs (m k r : ℕ) (P : ℕ → ℕ) (t : ℕ) : Finset ℕ := (range m).filter fun a => has k r P a t = true

variable {s k r m : ℕ} {B P : ℕ → ℕ}

theorem has_sh (hk : 0 < k) (hr : 0 < r) {t : ℕ} (ht : t < k*r) (i a : ℕ) :
    has k r P (move1 r i a) (sh k r i t) = has k r P a t := by
  unfold has move1
  rw [sh_mod hk,sh_div hk]
  by_cases l : a < r
  · have e : Nat.blt a r = true := Nat.ble_eq_true_of_le l
    have e' : Nat.blt ((a+i) % r) r = true := Nat.ble_eq_true_of_le (Nat.mod_lt _ hr)
    rw [e]
    simp only [Bool.cond_true]
    rw [e']
    simp only [Bool.cond_true]
    rw [mod_diff hr (place_lt ht)]
  · have e : Nat.blt a r = false := by
      cases c : Nat.blt a r
      · rfl
      · exact (l (Nat.le_of_ble_eq_true c)).elim
    rw [e]
    simp only [Bool.cond_false]
    rw [e]
    simp only [Bool.cond_false]

theorem move1_inj (hr : 0 < r) (i : ℕ) {a b : ℕ} (e : move1 r i a = move1 r i b) : a = b := by
  unfold move1 at e
  by_cases l : a < r <;> by_cases l' : b < r
  · have h : Nat.blt a r = true := Nat.ble_eq_true_of_le l
    have h' : Nat.blt b r = true := Nat.ble_eq_true_of_le l'
    rw [h,h'] at e
    have d : a ≡ b [MOD r] := Nat.ModEq.add_right_cancel' i e
    unfold Nat.ModEq at d
    rwa [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt l'] at d
  · have h : Nat.blt a r = true := Nat.ble_eq_true_of_le l
    have h' : Nat.blt b r = false := by
      cases c : Nat.blt b r
      · rfl
      · exact (l' (Nat.le_of_ble_eq_true c)).elim
    rw [h,h'] at e
    have := Nat.mod_lt (a+i) hr
    simp only [Bool.cond_true,Bool.cond_false] at e
    omega
  · have h : Nat.blt a r = false := by
      cases c : Nat.blt a r
      · rfl
      · exact (l (Nat.le_of_ble_eq_true c)).elim
    have h' : Nat.blt b r = true := Nat.ble_eq_true_of_le l'
    rw [h,h'] at e
    have := Nat.mod_lt (b+i) hr
    simp only [Bool.cond_true,Bool.cond_false] at e
    omega
  · have h : Nat.blt a r = false := by
      cases c : Nat.blt a r
      · rfl
      · exact (l (Nat.le_of_ble_eq_true c)).elim
    have h' : Nat.blt b r = false := by
      cases c : Nat.blt b r
      · rfl
      · exact (l' (Nat.le_of_ble_eq_true c)).elim
    rw [h,h'] at e
    exact e

theorem move1_lt (hr : 0 < r) (rm : r ≤ m) (i : ℕ) {a : ℕ} (l : a < m) : move1 r i a < m := by
  unfold move1
  cases Nat.blt a r
  · exact l
  · exact lt_of_lt_of_le (Nat.mod_lt _ hr) rm

/-- Moving a set of slots does not give it more labels. -/
theorem labs_sh (hk : 0 < k) (hr : 0 < r) (rm : r ≤ m) {K : Finset ℕ} (sub : ∀ t ∈ K, t < k*r) {i : ℕ} (hi : i ≤ r) :
    ((K.image (sh k r i)).biUnion (labs m k r P)).card ≤ (K.biUnion (labs m k r P)).card := by
  refine card_le_card_of_injOn (move1 r (r-i)) (fun a ha => ?_) fun a _ b _ e => move1_inj hr _ e
  obtain ⟨t',ht',ha⟩ := mem_biUnion.mp (mem_coe.mp ha)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ht'
  obtain ⟨a1,a2⟩ := mem_filter.mp ha
  have back : sh k r (r-i) (sh k r i t) = t := by
    have := sh_undo (i := r-i) hk (sub t ht) (Nat.sub_le r i)
    rwa [show r - (r-i) = i by omega] at this
  have h := has_sh (P := P) hk hr (sh_lt hk hr i t) (r-i) a
  rw [back,a2] at h
  exact mem_coe.mpr (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨mem_range.mpr (move1_lt hr rm _ (mem_range.mp a1)),h⟩⟩)

/-! ### A smallest set with too few labels -/

/-- B has fewer labels than points, its proper parts have not. -/
structure Least (lab : ℕ → Finset ℕ) (B : Finset ℕ) : Prop where
  few : (B.biUnion lab).card < B.card
  part : ∀ C ⊂ B, C.card ≤ (C.biUnion lab).card

theorem Least.twice {lab : ℕ → Finset ℕ} {B : Finset ℕ} (v : Least lab B) {a t : ℕ} (ha : a ∈ B.biUnion lab) (ht : t ∈ B) :
    ∃ u ∈ B, u ≠ t ∧ a ∈ lab u := by
  have h := v.part _ (erase_ssubset ht)
  rw [card_erase_of_mem ht] at h
  have e : (B.erase t).biUnion lab = B.biUnion lab :=
    eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left lab (erase_subset t B)) (by have := v.few; omega)
  rw [← e] at ha
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp ha
  exact ⟨u,(mem_erase.mp hu).2,(mem_erase.mp hu).1,h⟩

theorem Least.joint {lab : ℕ → Finset ℕ} {B T : Finset ℕ} (v : Least lab B) (sub : T ⊂ B) (ne : T.Nonempty) :
    ∃ u ∈ B \ T, ∃ a ∈ T.biUnion lab, a ∈ lab u := by
  by_contra! no
  have dis : Disjoint (T.biUnion lab) ((B \ T).biUnion lab) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp h2
    exact no u hu a h1 h
  have h1 := v.part T sub
  have h2 := v.part (B \ T) (sdiff_ssubset sub.1 ne)
  have h3 := card_union_of_disjoint dis
  have h4 : T.biUnion lab ∪ (B \ T).biUnion lab = B.biUnion lab := by
    rw [← union_biUnion,union_sdiff_of_subset sub.1]
  rw [h4] at h3
  have h5 := card_sdiff_add_card_eq_card sub.1
  have := v.few
  omega

/-! ### The search -/

/-- true means: no smallest bad set B with at most n+j points contains the n points chosen so far.  X = the slots that may be added,
L = the labels found, O = labels that were found once (they must occur again), `pick` = the slots for the next point. -/
noncomputable def hunt (big dd T f : ℕ) (cb lm : ℕ → ℕ) (pick : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun n _ L _ => Nat.ble n (Nat.mod L 31))
    (fun _ go n X L O => Bool.rec false (Bool.rec
      (branch big dd (fun u Y => go (Nat.succ n) (Nat.land Y (cb u)) (Nat.lor L (lm u))
        (Nat.lor (Nat.sub O (Nat.land O (lm u))) (Nat.sub (lm u) (Nat.land (lm u) L)))) T (Nat.land X (pick L O)) X)
      true (Nat.ble f (Nat.mod L 31))) (Nat.ble n (Nat.mod L 31))) j

/-- What is used about the masks: `cb` has the slots unjoined to t, `lm` the labels of t, `pick` slots with one of the labels. -/
structure Hunter (s T m : ℕ) (cb lm : ℕ → ℕ) (pick : ℕ → ℕ → ℕ) (b : ℕ → ℕ → Prop) (lab : ℕ → Finset ℕ) : Prop where
  room : Room s T
  few : m < 31
  near : ∀ t < T, ∀ u < T, t ≠ u → b t u → (cb (t*(2^s-1))).testBit (s*u) = true
  lab_lt : ∀ t, ∀ a ∈ lab t, a < m
  lm : ∀ t < T, lm (t*(2^s-1)) = enc 5 (lab t)
  all : ∀ L O : Finset ℕ, (∀ a ∈ L, a < m) → O = ∅ → ∀ a ∈ L, ∀ t < T, a ∈ lab t → (pick (enc 5 L) (enc 5 O)).testBit (s*t) = true
  one : ∀ L O : Finset ℕ, (∀ a ∈ O, a < m) → O.Nonempty → ∃ a ∈ O, ∀ t < T, a ∈ lab t → (pick (enc 5 L) (enc 5 O)).testBit (s*t) = true

theorem hunt_ok {s T m f : ℕ} {cb lm : ℕ → ℕ} {pick : ℕ → ℕ → ℕ} {b : ℕ → ℕ → Prop} {lab : ℕ → Finset ℕ}
    (H : Hunter s T m cb lm pick b lab) {B : Finset ℕ} (hB : ∀ t ∈ B, t < T) (cq : Clique b B) (v : Least lab B) (Bf : B.card ≤ f) (j : ℕ) :
    ∀ n X L O, hunt (2^(s*T)) ((2^s-1)*(2^s-1)) T f cb lm pick j n X L O = true → ∀ C S Q : Finset ℕ, C ⊆ B → C.Nonempty → C.card = n →
      X = enc s S → (∀ u ∈ S, u < T) → B \ C ⊆ S → L = enc 5 (C.biUnion lab) → O = enc 5 Q →
      (∀ a ∈ Q, a ∈ C.biUnion lab ∧ ∀ t ∈ C, ∀ u ∈ C, a ∈ lab t → a ∈ lab u → t = u) → B.card ≤ n + j → False := by
  have lt : ∀ D : Finset ℕ, ∀ a ∈ D.biUnion lab, a < m := fun D a ha => by
    obtain ⟨t,_,h⟩ := mem_biUnion.mp ha
    exact H.lab_lt t a h
  have size : ∀ D : Finset ℕ, Nat.mod (enc 5 (D.biUnion lab)) 31 = (D.biUnion lab).card := fun D => by
    have h := card_le_card (show D.biUnion lab ⊆ range m from fun a ha => mem_range.mpr (lt D a ha))
    rw [card_range] at h
    exact enc_mod (s := 5) (lt_of_le_of_lt h H.few)
  induction j with
  | zero =>
    intro n X L O ok C S Q CB _ hn _ _ _ hL _ _ le
    have e : C = B := eq_of_subset_of_card_le CB (by omega)
    have h : Nat.ble n (Nat.mod L 31) = true := ok
    rw [hL,size] at h
    have := Nat.le_of_ble_eq_true h
    have := v.few
    rw [e] at *
    omega
  | succ j ih =>
    intro n X L O ok C S Q CB ne hn hX sub BS hL hO hQ le
    subst hX hL hO
    have h : (Bool.rec false (Bool.rec
        (branch (2^(s*T)) ((2^s-1)*(2^s-1)) (fun u Y => hunt (2^(s*T)) ((2^s-1)*(2^s-1)) T f cb lm pick j (Nat.succ n) (Nat.land Y (cb u))
          (Nat.lor (enc 5 (C.biUnion lab)) (lm u)) (Nat.lor (Nat.sub (enc 5 Q) (Nat.land (enc 5 Q) (lm u)))
          (Nat.sub (lm u) (Nat.land (lm u) (enc 5 (C.biUnion lab)))))) T
          (Nat.land (enc s S) (pick (enc 5 (C.biUnion lab)) (enc 5 Q))) (enc s S))
        true (Nat.ble f (Nat.mod (enc 5 (C.biUnion lab)) 31))) (Nat.ble n (Nat.mod (enc 5 (C.biUnion lab)) 31)) : Bool) = true := ok
    rw [size] at h
    cases c1 : Nat.ble n (C.biUnion lab).card with
    | false =>
      rw [c1] at h
      exact Bool.noConfusion h
    | true =>
      rw [c1] at h
      have l1 := Nat.le_of_ble_eq_true c1
      have CB' : C ⊂ B := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨CB,fun e => ?_⟩
        have := v.few
        rw [e] at l1 hn
        omega
      cases c2 : Nat.ble f (C.biUnion lab).card with
      | true =>
        have l2 := Nat.le_of_ble_eq_true c2
        have := card_le_card (biUnion_subset_biUnion_of_subset_left lab CB)
        have := v.few
        omega
      | false =>
        rw [c2] at h
        -- a point of B outside C among the slots of `pick`
        obtain ⟨w,hw,bit⟩ : ∃ w ∈ B \ C, (pick (enc 5 (C.biUnion lab)) (enc 5 Q)).testBit (s*w) = true := by
          rcases Q.eq_empty_or_nonempty with e|neQ
          · obtain ⟨u,hu,a,ha,hau⟩ := v.joint CB' ne
            exact ⟨u,hu,H.all _ Q (lt C) e a ha u (hB u (mem_sdiff.mp hu).1) hau⟩
          · obtain ⟨a,ha,all⟩ := H.one (C.biUnion lab) Q (fun a ha => lt C a (hQ a ha).1) neQ
            obtain ⟨cov,uniq⟩ := hQ a ha
            obtain ⟨t,ht,hat⟩ := mem_biUnion.mp cov
            obtain ⟨u,hu,ut,hau⟩ := v.twice (biUnion_subset_biUnion_of_subset_left lab CB cov) (CB ht)
            have uC : u ∉ C := fun uC => ut (uniq u uC t ht hau hat)
            exact ⟨u,mem_sdiff.mpr ⟨hu,uC⟩,all u (hB u hu) hau⟩
        have h := h
        simp only at h
        rw [land_enc H.room.pos] at h
        obtain ⟨J,_,_,full,split⟩ := branch_split H.room T _ S sub (filter_subset _ S) h
        have eJ := full ((card_le_card (filter_subset _ S)).trans
          ((card_le_card (show S ⊆ range T from fun u hu => mem_range.mpr (sub u hu))).trans (card_range T).le))
        rcases split (B \ C) BS with dis|⟨u,hu,X',X'S,KX,ok'⟩
        · rw [eJ] at dis
          exact Finset.disjoint_left.mp dis hw (mem_filter.mpr ⟨BS hw,bit⟩)
        · obtain ⟨uB,uC⟩ := mem_sdiff.mp hu
          have lu := hB u uB
          rw [H.lm u lu,land_enc H.room.pos] at ok'
          refine ih _ _ _ _ ok' (insert u C) _ ((Q \ lab u) ∪ (lab u \ C.biUnion lab)) (insert_subset uB CB) (insert_nonempty u C)
            (by rw [card_insert_of_notMem uC,hn]) rfl (fun x hx => sub x (X'S (mem_filter.mp hx).1)) (fun x hx => ?_) ?_ ?_ ?_ (by omega)
          · obtain ⟨xB,xC⟩ := mem_sdiff.mp hx
            have xu : x ≠ u := fun e => xC (by rw [e]; exact mem_insert_self u C)
            have xC' : x ∉ C := fun h => xC (mem_insert_of_mem h)
            exact mem_filter.mpr ⟨KX (mem_erase.mpr ⟨xu,mem_sdiff.mpr ⟨xB,xC'⟩⟩),H.near u lu x (hB x xB) (Ne.symm xu) (cq u uB x xB (Ne.symm xu))⟩
          · rw [union_enc (by decide),biUnion_insert,union_comm]
          · rw [inter_enc (by decide),inter_enc (by decide),minus_enc inter_subset_left,minus_enc inter_subset_left,union_enc (by decide),
              sdiff_inter_self_left,sdiff_inter_self_left]
          · intro a ha
            rcases mem_union.mp ha with ha|ha
            · obtain ⟨aQ,au⟩ := mem_sdiff.mp ha
              obtain ⟨cov,uniq⟩ := hQ a aQ
              refine ⟨by rw [biUnion_insert]; exact mem_union_right _ cov,fun t ht x hx h1 h2 => ?_⟩
              rcases mem_insert.mp ht with rfl|ht
              · exact (au h1).elim
              rcases mem_insert.mp hx with rfl|hx
              · exact (au h2).elim
              exact uniq t ht x hx h1 h2
            · obtain ⟨au,aC⟩ := mem_sdiff.mp ha
              refine ⟨by rw [biUnion_insert]; exact mem_union_left _ au,fun t ht x hx h1 h2 => ?_⟩
              rcases mem_insert.mp ht with rfl|ht
              · rcases mem_insert.mp hx with rfl|hx
                · rfl
                · exact (aC (mem_biUnion.mpr ⟨x,hx,h2⟩)).elim
              · exact (aC (mem_biUnion.mpr ⟨t,ht,h1⟩)).elim

end Copies.Rings

#print axioms Copies.Rings.hunt_ok
#print axioms Copies.Rings.labs_sh
