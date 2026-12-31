/- New points for the copies: how the kernel checks the conditions, and the bound.
   The new points are the slots of a graph with a cyclic symmetry; the labels are given by the numbers P o, o < k. -/
import RamseyCopies.Labels
import RamseyCopies.Boost

namespace Copies.Rings
open Finset Spaced Colour SimpleGraph RamseyIncrement

/-- The labels of the slot t as a number, n = t*d. -/
def names (m k r d : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := gather 5 (fun a => has k r P a (Nat.div n d)) m

/-- The slots with the label a, n = a*31. -/
def owners (s k r N : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := gather s (fun t => has k r P (Nat.div n 31) t) N

/-- The slots with a label a < j of the set L. -/
def anyof (s k r N : ℕ) (P : ℕ → ℕ) (L j : ℕ) : ℕ :=
  Nat.rec 0 (fun a x => cond (Nat.testBit L (Nat.mul 5 a)) (Nat.lor x (owners s k r N P (Nat.mul a 31))) x) j

/-- The slots with the first label of O, or, if O is empty, with any label of L. -/
def pick (s m k r N : ℕ) (P : ℕ → ℕ) (L O : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.rec 0 (fun n _ => owners s k r N P n) (Nat.mod (Nat.gcd O (2^(5*m))) 961)) (anyof s k r N P L m) (Nat.beq O 0)

variable {s k r m : ℕ} {B P : ℕ → ℕ}

theorem owners_bit (hs : 0 < s) {N a t : ℕ} (ht : t < N) (h : has k r P a t = true) : (owners s k r N P (a*31)).testBit (s*t) = true := by
  unfold owners
  rw [gather_enc,enc_bit hs,decide_eq_true_eq]
  refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
  have : Nat.div (a*31) 31 = a := Nat.mul_div_cancel a (by decide)
  rwa [this]

theorem anyof_bit (hs : 0 < s) {N a t L : ℕ} (ht : t < N) (h : has k r P a t = true) (ha : L.testBit (5*a) = true) (j : ℕ) (l : a < j) :
    (anyof s k r N P L j).testBit (s*t) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : anyof s k r N P L (j+1) = cond (L.testBit (5*j)) (anyof s k r N P L j ||| owners s k r N P (j*31)) (anyof s k r N P L j) := rfl
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · cases L.testBit (5*j)
      · exact ih l
      · rw [Bool.cond_true,Nat.testBit_or,ih l]
        rfl
    · rw [ha,Bool.cond_true,Nat.testBit_or,owners_bit hs ht h,Bool.or_true]

theorem hunter (R : Rows s k r B) (few : m < 31) : Hunter s (k*r) m (corow s k (k*r) (2^s-1) B) (names m k r (2^s-1) P)
    (pick s m k r (k*r) P) (fun t u => hit s k r B t u = false) (labs m k r P) where
  room := R.room
  few := few
  near := (blue_net R).near
  lab_lt t a h := mem_range.mp (mem_filter.mp h).1
  lm t _ := by
    have dpos : 0 < 2^s-1 := by have := R.room.lt; omega
    have e : Nat.div (t*(2^s-1)) (2^s-1) = t := Nat.mul_div_cancel _ dpos
    unfold names
    rw [gather_enc,e]
    rfl
  all L O hL hO a ha t ht h := by
    subst hO
    change (anyof s k r (k*r) P (enc 5 L) m).testBit (s*t) = true
    refine anyof_bit R.room.pos ht (mem_filter.mp h).2 ?_ m (hL a ha)
    rw [enc_bit (by decide)]
    exact decide_eq_true ha
  one L O hO ne := by
    obtain ⟨a,ha,min,e1,e2⟩ := first_slot (s := 5) (T := m) ⟨by decide,few⟩ hO ne
    refine ⟨a,ha,fun t ht h => ?_⟩
    have nz : Nat.beq (enc 5 O) 0 = false := by
      cases c : Nat.beq (enc 5 O) 0
      · rfl
      · have z := Nat.eq_of_beq_eq_true c
        have b := enc_bit (s := 5) (by decide) O a
        rw [z] at b
        simp [ha] at b
    have e : pick s m k r (k*r) P (enc 5 L) (enc 5 O) = owners s k r (k*r) P (a*31) := by
      unfold pick
      rw [nz,e1]
      have e2 : Nat.mod (2^(5*a)) 961 = a*31 + 1 := e2
      rw [e2]
    rw [e]
    exact owners_bit R.room.pos ht (mem_filter.mp h).2

/-- Hall's condition, from the searches that start with the slots o < k. -/
theorem hall (R : Rows s k r B) (few : m < 31) (rm : r ≤ m) {f : ℕ}
    (blue : ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = false) K → K.card ≤ f+1)
    (ok : ∀ o < k, hunt (2^(s*(k*r))) ((2^s-1)*(2^s-1)) (k*r) (f+1) (corow s k (k*r) (2^s-1) B) (names m k r (2^s-1) P)
      (pick s m k r (k*r) P) f 1 (next s k r B false o) (names m k r (2^s-1) P (o*(2^s-1))) (names m k r (2^s-1) P (o*(2^s-1))) = true) (n : ℕ) :
    ∀ K : Finset ℕ, K.card = n → (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = false) K → K.card ≤ (K.biUnion (labs m k r P)).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hn sub cq
    by_contra bad
    have bad : (K.biUnion (labs m k r P)).card < K.card := by omega
    have ne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨t0,h0,min⟩ := K.exists_min_image (· % k) ne
    have l0 := sub t0 h0
    have io : r - t0/k ≤ r := Nat.sub_le _ _
    have lo : t0 % k < k := Nat.mod_lt _ R.kpos
    have inj : Set.InjOn (sh k r (r - t0/k)) K := fun t ht u hu e => sh_inj R.kpos (sub t ht) (sub u hu) e
    have card : (K.image (sh k r (r - t0/k))).card = K.card := card_image_of_injOn inj
    have sub' : ∀ t ∈ K.image (sh k r (r - t0/k)), t < k*r := fun t ht => by
      obtain ⟨u,_,rfl⟩ := mem_image.mp ht
      exact sh_lt R.kpos R.rpos _ _
    have cq' : Clique (fun t u => hit s k r B t u = false) (K.image (sh k r (r - t0/k))) := by
      intro t ht u hu ne
      obtain ⟨t,kt,rfl⟩ := mem_image.mp ht
      obtain ⟨u,ku,rfl⟩ := mem_image.mp hu
      exact (hit_sh R.kpos R.rpos (sub t kt) _ _).trans (cq t kt u ku fun e => ne (by rw [e]))
    have v : Least (labs m k r P) (K.image (sh k r (r - t0/k))) := ⟨by
      rw [card]
      exact lt_of_le_of_lt (labs_sh R.kpos R.rpos rm sub io) bad,fun C sC => by
      have := card_lt_card sC
      exact ih C.card (by omega) C rfl (fun t ht => sub' t (sC.1 ht)) (cq'.mono sC.1)⟩
    have mo : t0 % k ∈ K.image (sh k r (r - t0/k)) := mem_image.mpr ⟨t0,h0,sh_home l0⟩
    have H := hunter (P := P) R few
    have lm := H.lm (t0 % k) (sub' _ mo)
    refine hunt_ok H sub' cq' v (blue _ sub' cq') f 1 _ _ _ (ok _ lo) {t0 % k} _ (labs m k r P (t0 % k)) (singleton_subset_iff.mpr mo)
      (singleton_nonempty _) (card_singleton _) (gather_enc s _ _) (fun u hu => mem_range.mp (mem_filter.mp hu).1) (fun u hu => ?_)
      (by rw [singleton_biUnion]; exact lm) lm (fun a ha => ⟨by rw [singleton_biUnion]; exact ha,fun t ht u hu _ _ => ?_⟩) ?_
    · obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
      have nu : u ≠ t0 % k := fun e => nu (mem_singleton.mpr e)
      have h := cq' _ mo u hu (Ne.symm nu)
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨mem_range.mpr (sub' _ hu),?_⟩
      have a : Nat.ble (t0 % k) (Nat.mod (sh k r (r - t0/k) w) k) = true := Nat.ble_eq_true_of_le (by
        change t0 % k ≤ sh k r (r - t0/k) w % k
        rw [sh_mod R.kpos]
        exact min w hw)
      have c : Nat.beq (sh k r (r - t0/k) w) (t0 % k) = false := by
        cases d : Nat.beq (sh k r (r - t0/k) w) (t0 % k)
        · rfl
        · exact (nu (Nat.eq_of_beq_eq_true d)).elim
      rw [a,c,h]
      rfl
    · rw [mem_singleton.mp ht,mem_singleton.mp hu]
    · have := blue _ sub' cq'
      omega

/-! ### The graph on the new points -/

/-- The graph on the new points. -/
def ring (s k r : ℕ) (B : ℕ → ℕ) : SimpleGraph (Fin (k*r)) where
  Adj u v := u ≠ v ∧ hit s k r B u v = true ∧ hit s k r B v u = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The labels of a new point among the copies 0, …, M-1. -/
def tags (M m k r : ℕ) (P : ℕ → ℕ) (v : Fin (k*r)) : Finset (Fin M) := univ.filter fun a => a.val ∈ labs m k r P v.val

/-- The conditions for the new points: at most two labels, at most d pairwise joined points with a common label, at most c pairwise joined
points, at most f pairwise unjoined points, and Hall's condition. -/
structure New (s k r m d c f : ℕ) (B P : ℕ → ℕ) : Prop where
  rows : Rows s k r B
  two : ∀ t < k*r, (labs m k r P t).card ≤ 2
  star : ∀ a < m, ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r ∧ a ∈ labs m k r P t) → Clique (fun t u => hit s k r B t u = true) K → K.card ≤ d
  red : ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = true) K → K.card ≤ c
  blue : ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = false) K → K.card ≤ f
  hall : ∀ K : Finset ℕ, (∀ t ∈ K, t < k*r) → Clique (fun t u => hit s k r B t u = false) K → K.card ≤ (K.biUnion (labs m k r P)).card

/-- At most two labels, from the numbers `names`. -/
theorem two_ok (hs : 0 < 2^s-1) (few : m < 31) {N : ℕ} (ok : ∀ t < N, Nat.ble (Nat.mod (names m k r (2^s-1) P (t*(2^s-1))) 31) 2 = true) :
    ∀ t < N, (labs m k r P t).card ≤ 2 := by
  intro t ht
  have h := ok t ht
  have e : Nat.div (t*(2^s-1)) (2^s-1) = t := Nat.mul_div_cancel _ hs
  unfold names at h
  rw [gather_enc,e] at h
  have l := card_le_card (filter_subset (fun a => has k r P a t = true) (range m))
  rw [card_range] at l
  have e2 := enc_mod (s := 5) (S := (range m).filter fun a => has k r P a t = true) (lt_of_le_of_lt l few)
  have e2 : Nat.mod (enc 5 ((range m).filter fun a => has k r P a t = true)) 31 = _ := e2
  rw [e2] at h
  exact Nat.le_of_ble_eq_true h

/-- At most d joined points with the label a. -/
theorem star_ok (R : Rows s k r B) {a d u : ℕ}
    (ok : col (2^(s*(k*r))) ((2^s-1)*(2^s-1)) (2^s-1) (k*r) (row s k (k*r) (2^s-1) B) (corow s k (k*r) (2^s-1) B) u (d+1)
      (owners s k r (k*r) P (a*31)) = true) (K : Finset ℕ) (sub : ∀ t ∈ K, t < k*r ∧ a ∈ labs m k r P t)
    (cq : Clique (fun t u => hit s k r B t u = true) K) : K.card ≤ d := by
  have h := col_ok (red_net R) u (d+1) _ ok ((range (k*r)).filter fun t => has k r P a t = true) (fun u hu => mem_range.mp (mem_filter.mp hu).1) (by
    unfold owners
    rw [gather_enc,show Nat.div (a*31) 31 = a from Nat.mul_div_cancel a (by decide)]) K
    (fun t ht => mem_filter.mpr ⟨mem_range.mpr (sub t ht).1,(mem_filter.mp (sub t ht).2).2⟩) cq
  omega

variable {V : Type*} {G : SimpleGraph V} {bar : V → V}

/-- The explicit graph: M copies of G and the new points; there may be more copies than labels. -/
theorem rings_free (A : Antipodal G bar) {w c F e M d cH f : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (h : New s k r m d cH f B P) (dw : d + w ≤ c) (cc : cH ≤ c) (mM : m ≤ M) :
    IsRamseyFree (added G (tags M m k r P) (ring s k r B)) (c+1) (max (F+f) (M+e) + 1) := by
  classical
  have im : ∀ K : Finset (Fin (k*r)), (K.image Fin.val).card = K.card := fun K => card_image_of_injective K Fin.val_injective
  have lt : ∀ K : Finset (Fin (k*r)), ∀ t ∈ K.image Fin.val, t < k*r := fun K t ht => by
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    exact v.isLt
  have red : ∀ K : Finset (Fin (k*r)), Joined (ring s k r B) K → Clique (fun t u => hit s k r B t u = true) (K.image Fin.val) := by
    intro K j t ht u hu ne
    obtain ⟨t,kt,rfl⟩ := mem_image.mp ht
    obtain ⟨u,ku,rfl⟩ := mem_image.mp hu
    exact (j t kt u ku fun e => ne (by rw [e])).2.1
  have blue : ∀ K : Finset (Fin (k*r)), Apart (ring s k r B) K → Clique (fun t u => hit s k r B t u = false) (K.image Fin.val) := by
    intro K j t ht u hu ne
    obtain ⟨t,kt,rfl⟩ := mem_image.mp ht
    obtain ⟨u,ku,rfl⟩ := mem_image.mp hu
    cases c : hit s k r B t u with
    | false => rfl
    | true => exact (j t kt u ku ⟨fun e => ne (by rw [e]),c,by rw [hit_symm h.rows u.isLt t.isLt]; exact c⟩).elim
  exact added_free (f := f) A hw hc hF he (tags M m k r P) (ring s k r B)
    (fun v => by
      refine le_trans ?_ (h.two v.val v.isLt)
      rw [← card_image_of_injective (tags M m k r P v) Fin.val_injective]
      exact card_le_card fun a ha => by
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hb).2)
    (fun a K j all => by
      rcases K.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · rw [card_empty]
        omega
      · have l : a.val < m := mem_range.mp (mem_filter.mp (mem_filter.mp (all v hv)).2).1
        have := h.star a.val l (K.image Fin.val) (fun t ht => by
          obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
          exact ⟨u.isLt,(mem_filter.mp (all u hu)).2⟩) (red K j)
        rw [im] at this
        omega)
    (fun K j => by
      have := h.red _ (lt K) (red K j)
      rw [im] at this
      exact this.trans cc)
    (fun K j => by
      have h1 := h.blue _ (lt K) (blue K j)
      have h2 := h.hall _ (lt K) (blue K j)
      rw [im] at h1 h2
      refine ⟨h1,h2.trans ?_⟩
      rw [← card_image_of_injective (K.biUnion (tags M m k r P)) Fin.val_injective]
      refine card_le_card fun a ha => ?_
      obtain ⟨t,ht,hat⟩ := mem_biUnion.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      have l : a < M := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hat).1) mM
      exact mem_image.mpr ⟨⟨a,l⟩,mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hat⟩⟩,rfl⟩)

/-- The bound with the new points. -/
theorem ramsey_rings [Fintype V] (A : Antipodal G bar) {w c F e M d cH f : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e)
    (h : New s k r m d cH f B P) (dw : d + w ≤ c) (cc : cH ≤ c) (mM : m ≤ M) :
    M * Fintype.card V + k*r + 1 ≤ ramseyNumber (c+1) (max (F+f) (M+e) + 1) := by
  classical
  have size : Fintype.card ((Fin M × V) ⊕ Fin (k*r)) = M * Fintype.card V + k*r := by simp
  exact ramseyNumber_lower_bound ⟨_,(rings_free A hw hc hF he h dw cc mM).overFin size⟩

end Copies.Rings

#print axioms Copies.Rings.hall
#print axioms Copies.Rings.rings_free
#print axioms Copies.Rings.ramsey_rings
