/- Search for disjoint unions of cliques on the points 0,...,h-1, for a relation that depends only on the difference modulo h.
   The relation is given by its pattern b: the slot d of b says whether two points with difference d are related.
   A state has three groups of h slots: i = the point i for the first clique, h+i = the point i for the current later clique,
   2h+i = the point i for a clique that has not been started.  The first clique stands on the other side of the base graph, so its
   points are related to all points of the later cliques, while different later cliques are unrelated. -/
import RamseyCopies.Spaced

namespace Copies.Circle
open Finset Spaced

/-- The pattern b moved round by i slots. -/
def rot (s h b i : ℕ) : ℕ :=
  Nat.mod (Nat.lor (Nat.shiftLeft b (Nat.mul s i)) (Nat.shiftRight b (Nat.mul s (Nat.sub h i)))) (Nat.pow 2 (Nat.mul s h))

/-- The relation with the pattern b. -/
def rel (s h b i j : ℕ) : Bool := b.testBit (s*((j+h-i) % h))

theorem high {s h r v : ℕ} (hr : r < 2^(s*h)) (hv : h ≤ v) : r.testBit (s*v) = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s hv)))

theorem rot_bit {s h b i j : ℕ} (hs : 0 < s) (hb : b < 2^(s*h)) (hi : i < h) (hj : j < h) :
    (rot s h b i).testBit (s*j) = rel s h b i j := by
  change (((b <<< (s*i)) ||| (b >>> (s*(h-i)))) % 2^(s*h)).testBit (s*j) = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,← Nat.mul_add]
  have l : s*j < s*h := Nat.mul_lt_mul_of_pos_left hj hs
  unfold rel
  by_cases c : i ≤ j
  · have e : (j+h-i) % h = j-i := by
      rw [show j+h-i = (j-i)+h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have d : s*i ≤ s*j := Nat.mul_le_mul_left s c
    rw [e,high hb (show h ≤ h-i+j by omega),Nat.mul_sub]
    simp [l,d]
  · have e : (j+h-i) % h = h-i+j := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have d : ¬ s*i ≤ s*j := fun f => c (Nat.le_of_mul_le_mul_left f hs)
    rw [e]
    simp [l,d]

/-- The slots that are compatible with the slot t, where n = t*d. -/
def mask (s h d b nb n : ℕ) : ℕ :=
  (fun i => Bool.rec (motive := fun _ => ℕ)
    (Nat.lor (rot s h b i) (Nat.lor (Nat.shiftLeft (rot s h b i) (Nat.mul s h)) (Nat.shiftLeft (rot s h b i) (Nat.mul s (Nat.mul 2 h)))))
    (Nat.lor (Nat.shiftLeft (rot s h b i) (Nat.mul s h)) (Nat.shiftLeft (rot s h nb i) (Nat.mul s (Nat.mul 2 h))))
    (Nat.ble (Nat.mul h d) n)) (Nat.mod (Nat.div n d) h)

/-- What a pattern has to satisfy; nb has the slots d ≠ 0 that are not in b. -/
structure Par (s h b nb : ℕ) : Prop where
  room : Room s (3*h)
  pos : 0 < h
  b_lt : b < 2^(s*h)
  nb_lt : nb < 2^(s*h)
  non : ∀ d < h, 0 < d → b.testBit (s*d) = false → nb.testBit (s*d) = true
  symm : ∀ d < h, b.testBit (s*d) = b.testBit (s*((h-d) % h))

variable {s h b nb : ℕ}

theorem Par.d_pos (p : Par s h b nb) : 0 < 2^s-1 := by
  have := p.room.lt
  omega

theorem rel_symm (p : Par s h b nb) {i j : ℕ} (hi : i < h) (hj : j < h) : rel s h b i j = rel s h b j i := by
  unfold rel
  rw [p.symm _ (Nat.mod_lt _ p.pos)]
  congr 2
  by_cases c : i ≤ j
  · have e : (j+h-i) % h = j-i := by
      rw [show j+h-i = (j-i)+h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [e]
    congr 1
    omega
  · have e : (j+h-i) % h = j+h-i := Nat.mod_eq_of_lt (by omega)
    rw [e]
    have f : (i+h-j) % h = i-j := by
      rw [show i+h-j = (i-j)+h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [f,Nat.mod_eq_of_lt (by omega)]
    omega

theorem mask_first (p : Par s h b nb) {i v : ℕ} (hi : i < h) (hv : v < h) (r : rel s h b i v = true) :
    (mask s h (2^s-1) b nb (i*(2^s-1))).testBit (s*v) = true ∧
    (mask s h (2^s-1) b nb (i*(2^s-1))).testBit (s*(h+v)) = true ∧
    (mask s h (2^s-1) b nb (i*(2^s-1))).testBit (s*(2*h+v)) = true := by
  have e1 : Nat.mod (Nat.div (i*(2^s-1)) (2^s-1)) h = i := by
    change i*(2^s-1) / (2^s-1) % h = i
    rw [Nat.mul_div_cancel _ p.d_pos,Nat.mod_eq_of_lt hi]
  have e2 : Nat.ble (Nat.mul h (2^s-1)) (i*(2^s-1)) = false := by
    cases c : Nat.ble (Nat.mul h (2^s-1)) (i*(2^s-1))
    · rfl
    · have := Nat.le_of_mul_le_mul_right (Nat.le_of_ble_eq_true c) p.d_pos
      omega
  have rr := (rot_bit p.room.pos p.b_lt hi hv).trans r
  have e3 : mask s h (2^s-1) b nb (i*(2^s-1)) =
      rot s h b i ||| ((rot s h b i <<< (s*h)) ||| (rot s h b i <<< (s*(2*h)))) := by
    unfold mask
    rw [e1,e2]
    rfl
  rw [e3]
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
  refine ⟨?_,?_,?_⟩
  · simp [rr]
  · have a : s*(h+v) - s*h = s*v := by rw [Nat.mul_add]; omega
    have c : s*h ≤ s*(h+v) := Nat.mul_le_mul_left s (by omega)
    rw [a,rr]
    simp [c]
  · have a : s*(2*h+v) - s*(2*h) = s*v := by rw [Nat.mul_add]; omega
    have c : s*(2*h) ≤ s*(2*h+v) := Nat.mul_le_mul_left s (by omega)
    rw [a,rr]
    simp [c]

theorem mask_later (p : Par s h b nb) {t i v : ℕ} (ht : t = h+i ∨ t = 2*h+i) (hi : i < h) (hv : v < h) :
    (rel s h b i v = true → (mask s h (2^s-1) b nb (t*(2^s-1))).testBit (s*(h+v)) = true) ∧
    (i ≠ v → rel s h b i v = false → (mask s h (2^s-1) b nb (t*(2^s-1))).testBit (s*(2*h+v)) = true) := by
  have e1 : Nat.mod (Nat.div (t*(2^s-1)) (2^s-1)) h = i := by
    change t*(2^s-1) / (2^s-1) % h = i
    rw [Nat.mul_div_cancel _ p.d_pos]
    rcases ht with rfl|rfl
    · rw [Nat.add_mod_left,Nat.mod_eq_of_lt hi]
    · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  have e2 : Nat.ble (Nat.mul h (2^s-1)) (t*(2^s-1)) = true :=
    Nat.ble_eq_true_of_le (Nat.mul_le_mul_right _ (by omega))
  have e3 : mask s h (2^s-1) b nb (t*(2^s-1)) = (rot s h b i <<< (s*h)) ||| (rot s h nb i <<< (s*(2*h))) := by
    unfold mask
    rw [e1,e2]
    rfl
  rw [e3]
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
  constructor
  · intro r
    have rr := (rot_bit p.room.pos p.b_lt hi hv).trans r
    have a : s*(h+v) - s*h = s*v := by rw [Nat.mul_add]; omega
    have c : s*h ≤ s*(h+v) := Nat.mul_le_mul_left s (by omega)
    rw [a,rr]
    simp [c]
  · intro ne r
    have small := Nat.mod_lt (v+h-i) p.pos
    have nz : 0 < (v+h-i) % h := by
      by_contra z
      have z : (v+h-i) % h = 0 := by omega
      by_cases c : i ≤ v
      · rw [show v+h-i = (v-i)+h by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at z
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at z
        omega
    have rr : (rot s h nb i).testBit (s*v) = true := (rot_bit p.room.pos p.nb_lt hi hv).trans (p.non _ small nz r)
    have a : s*(2*h+v) - s*(2*h) = s*v := by rw [Nat.mul_add]; omega
    have c : s*(2*h) ≤ s*(2*h+v) := Nat.mul_le_mul_left s (by omega)
    rw [a,rr]
    simp [c]

/-! ### The next state -/

/-- The state after the choice of the slot t from the state with the slots X above t; n = t*d. -/
def next (s h d b nb n X : ℕ) : ℕ :=
  Nat.land (Bool.rec (motive := fun _ => ℕ) X (Nat.lor X (Nat.shiftRight X (Nat.mul s h))) (Nat.ble (Nat.mul (Nat.mul 2 h) d) n))
    (mask s h d b nb n)

/-- The same for sets. -/
def child (s h b nb t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (if t < 2*h then S.filter (t < ·) else doubled h (S.filter (t < ·))).filter
    fun u => (mask s h (2^s-1) b nb (t*(2^s-1))).testBit (s*u) = true

theorem next_enc (p : Par s h b nb) (t : ℕ) (S : Finset ℕ) :
    next s h (2^s-1) b nb (t*(2^s-1)) (enc s (S.filter (t < ·))) = enc s (child s h b nb t S) := by
  unfold next child
  by_cases c : t < 2*h
  · have e : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) (t*(2^s-1)) = false := by
      cases d : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) (t*(2^s-1))
      · rfl
      · have := Nat.le_of_mul_le_mul_right (Nat.le_of_ble_eq_true d) p.d_pos
        change 2*h ≤ t at this
        omega
    rw [e,ite_eq_left c]
    exact land_enc p.room.pos _ _
  · have e : Nat.ble (Nat.mul (Nat.mul 2 h) (2^s-1)) (t*(2^s-1)) = true :=
      Nat.ble_eq_true_of_le (Nat.mul_le_mul_right _ (show 2*h ≤ t by omega))
    rw [e,ite_eq_right c]
    change Nat.land (Nat.lor (enc s (S.filter (t < ·))) (Nat.shiftRight (enc s (S.filter (t < ·))) (s*h))) _ = _
    rw [lor_enc p.room.pos]
    exact land_enc p.room.pos _ _

theorem child_lt {t : ℕ} {S : Finset ℕ} (sub : ∀ u ∈ S, u < 3*h) : ∀ u ∈ child s h b nb t S, u < 3*h := by
  intro u hu
  have hu := (mem_filter.mp hu).1
  split_ifs at hu
  · exact sub u (mem_filter.mp hu).1
  · rcases mem_doubled.mp hu with a|a
    · exact sub u (mem_filter.mp a).1
    · have := sub _ (mem_filter.mp a).1
      omega

/-! ### Configurations -/

/-- A, C, B are taken from the three groups of the state S. -/
structure Fits (h : ℕ) (S A C B : Finset ℕ) : Prop where
  fa : ∀ i ∈ A, i < h ∧ i ∈ S
  fc : ∀ i ∈ C, i < h ∧ h+i ∈ S
  fb : ∀ i ∈ B, i < h ∧ 2*h+i ∈ S

/-- A is the rest of the first clique, C the rest of the current one, B the later ones. -/
structure Shape (r : ℕ → ℕ → Bool) (A C B : Finset ℕ) : Prop where
  aa : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i j = true
  cc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → r i j = true
  ac : ∀ i ∈ A, ∀ j ∈ C, r i j = true
  ab : ∀ i ∈ A, ∀ j ∈ B, r i j = true
  cb : ∀ i ∈ C, ∀ j ∈ B, i ≠ j ∧ r i j = false
  bb : ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, i ≠ l → r i j = true → r j l = true → r i l = true

theorem Fits.card {F A C B : Finset ℕ} (f : Fits h F A C B) : A.card + C.card + B.card ≤ F.card := by
  classical
  have d2 : Disjoint (C.image (h+·)) (B.image (2*h+·)) := by
    rw [disjoint_left]
    intro x a c
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,e⟩ := mem_image.mp c
    have := (f.fc i hi).1
    omega
  have d1 : Disjoint A (C.image (h+·) ∪ B.image (2*h+·)) := by
    rw [disjoint_left]
    intro x a c
    have := (f.fa x a).1
    rcases mem_union.mp c with c|c
    · obtain ⟨i,_,e⟩ := mem_image.mp c
      omega
    · obtain ⟨i,_,e⟩ := mem_image.mp c
      omega
  have e : A ∪ (C.image (h+·) ∪ B.image (2*h+·)) ⊆ F := by
    intro x hx
    rcases mem_union.mp hx with a|c
    · exact (f.fa x a).2
    rcases mem_union.mp c with c|c
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp c
      exact (f.fc i hi).2
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp c
      exact (f.fb i hi).2
  have := card_le_card e
  rw [card_union_of_disjoint d1,card_union_of_disjoint d2,card_image_of_injective _ (fun x y => Nat.add_left_cancel),
    card_image_of_injective _ (fun x y => Nat.add_left_cancel)] at this
  omega

theorem Fits.above {S A C B : Finset ℕ} {t : ℕ} (f : Fits h S A C B) (a : ∀ i ∈ A, t ≤ i) (c : ∀ i ∈ C, t ≤ h+i)
    (e : ∀ i ∈ B, t ≤ 2*h+i) : Fits h (S.filter (t ≤ ·)) A C B :=
  ⟨fun i hi => ⟨(f.fa i hi).1,mem_filter.mpr ⟨(f.fa i hi).2,a i hi⟩⟩,
    fun i hi => ⟨(f.fc i hi).1,mem_filter.mpr ⟨(f.fc i hi).2,c i hi⟩⟩,
    fun i hi => ⟨(f.fb i hi).1,mem_filter.mpr ⟨(f.fb i hi).2,e i hi⟩⟩⟩

theorem Shape.first {r : ℕ → ℕ → Bool} {A C B : Finset ℕ} (sh : Shape r A C B) (i : ℕ) : Shape r (A.erase i) C B :=
  ⟨fun x hx y hy => sh.aa x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),sh.cc,fun x hx => sh.ac x (mem_of_mem_erase hx),
    fun x hx => sh.ab x (mem_of_mem_erase hx),sh.cb,sh.bb⟩

theorem Shape.current {r : ℕ → ℕ → Bool} {A C B : Finset ℕ} (sh : Shape r A C B) (i : ℕ) : Shape r A (C.erase i) B :=
  ⟨sh.aa,fun x hx y hy => sh.cc x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),fun x hx y hy => sh.ac x hx y (mem_of_mem_erase hy),
    sh.ab,fun x hx => sh.cb x (mem_of_mem_erase hx),sh.bb⟩

theorem child_first (p : Par s h b nb) {S A C B : Finset ℕ} {i : ℕ} (f : Fits h S A C B) (sh : Shape (rel s h b) A C B)
    (hi : i ∈ A) (min : ∀ j ∈ A, i ≤ j) : Fits h (child s h b nb i S) (A.erase i) C B := by
  have li := (f.fa i hi).1
  have c : i < 2*h := by omega
  unfold child
  rw [ite_eq_left c]
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨lj,mj⟩ := f.fa j hj
    exact ⟨lj,mem_filter.mpr ⟨mem_filter.mpr ⟨mj,lt_of_le_of_ne (min j hj) (Ne.symm ne)⟩,
      (mask_first p li lj (sh.aa i hi j hj (Ne.symm ne))).1⟩⟩
  · obtain ⟨lj,mj⟩ := f.fc j hj
    exact ⟨lj,mem_filter.mpr ⟨mem_filter.mpr ⟨mj,by omega⟩,(mask_first p li lj (sh.ac i hi j hj)).2.1⟩⟩
  · obtain ⟨lj,mj⟩ := f.fb j hj
    exact ⟨lj,mem_filter.mpr ⟨mem_filter.mpr ⟨mj,by omega⟩,(mask_first p li lj (sh.ab i hi j hj)).2.2⟩⟩

theorem child_current (p : Par s h b nb) {S C B : Finset ℕ} {i : ℕ} (f : Fits h S ∅ C B) (sh : Shape (rel s h b) ∅ C B)
    (hi : i ∈ C) (min : ∀ j ∈ C, i ≤ j) : Fits h (child s h b nb (h+i) S) ∅ (C.erase i) B := by
  have li := (f.fc i hi).1
  have c : h+i < 2*h := by omega
  unfold child
  rw [ite_eq_left c]
  refine ⟨by simp,fun j hj => ?_,fun j hj => ?_⟩
  · obtain ⟨ne,hj⟩ := mem_erase.mp hj
    obtain ⟨lj,mj⟩ := f.fc j hj
    have := lt_of_le_of_ne (min j hj) (Ne.symm ne)
    exact ⟨lj,mem_filter.mpr ⟨mem_filter.mpr ⟨mj,by omega⟩,(mask_later p (Or.inl rfl) li lj).1 (sh.cc i hi j hj (Ne.symm ne))⟩⟩
  · obtain ⟨lj,mj⟩ := f.fb j hj
    have := sh.cb i hi j hj
    exact ⟨lj,mem_filter.mpr ⟨mem_filter.mpr ⟨mj,by omega⟩,(mask_later p (Or.inl rfl) li lj).2 this.1 this.2⟩⟩

theorem child_new (p : Par s h b nb) {S B C' B' : Finset ℕ} {i : ℕ} (f : Fits h S ∅ ∅ B) (hi : i ∈ B)
    (hc : ∀ j ∈ C', j ∈ B ∧ i < j ∧ rel s h b i j = true) (hb : ∀ j ∈ B', j ∈ B ∧ i < j ∧ rel s h b i j = false) :
    Fits h (child s h b nb (2*h+i) S) ∅ C' B' := by
  have li := (f.fb i hi).1
  have c : ¬ 2*h+i < 2*h := by omega
  unfold child
  rw [ite_eq_right c]
  refine ⟨by simp,fun j hj => ?_,fun j hj => ?_⟩
  · obtain ⟨hj,lt,r⟩ := hc j hj
    obtain ⟨lj,mj⟩ := f.fb j hj
    refine ⟨lj,mem_filter.mpr ⟨mem_doubled.mpr (Or.inr (mem_filter.mpr ⟨?_,by omega⟩)),(mask_later p (Or.inr rfl) li lj).1 r⟩⟩
    rwa [show h+(h+j) = 2*h+j by omega]
  · obtain ⟨hj,lt,r⟩ := hb j hj
    obtain ⟨lj,mj⟩ := f.fb j hj
    exact ⟨lj,mem_filter.mpr ⟨mem_doubled.mpr (Or.inl (mem_filter.mpr ⟨mj,by omega⟩)),
      (mask_later p (Or.inr rfl) li lj).2 (by omega) r⟩⟩

/-- The clique of i and the other cliques, among the points after i. -/
theorem Shape.split (p : Par s h b nb) {B : Finset ℕ} (lt : ∀ j ∈ B, j < h) (sh : Shape (rel s h b) ∅ ∅ B) {i : ℕ}
    (hi : i ∈ B) : Shape (rel s h b) ∅ (B.filter fun j => i < j ∧ rel s h b i j = true)
      (B.filter fun j => i < j ∧ rel s h b i j = false) := by
  have li := lt i hi
  refine ⟨by simp,fun x hx y hy ne => ?_,by simp,by simp,fun x hx y hy => ?_,fun x hx y hy z hz => ?_⟩
  · obtain ⟨hx,_,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,_,ry⟩ := mem_filter.mp hy
    rw [rel_symm p li (lt x hx)] at rx
    exact sh.bb x hx i hi y hy ne rx ry
  · obtain ⟨hx,_,rx⟩ := mem_filter.mp hx
    obtain ⟨hy,ly,ry⟩ := mem_filter.mp hy
    constructor
    · rintro rfl
      rw [rx] at ry
      cases ry
    · by_contra c
      have := sh.bb i hi x hx y hy (by omega) rx (by simpa using c)
      rw [ry] at this
      cases this
  · exact sh.bb x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1

/-! ### The search -/

/-- `srch k j X`: true means that no k more points can be chosen, the first of them among the j lowest slots of X. -/
noncomputable def srch (big dd d : ℕ) (nx : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun k f => each big dd fun n X => test d f k (nx n X)) k

/-- No configuration with k points in the state S. -/
def Tight (s h b : ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ A C B, Fits h S A C B → Shape (rel s h b) A C B → A.card + C.card + B.card < k

/-- The search for the pattern b, with k+1 points to be chosen: the choices number a, a+1, ..., a+n-1 for the first one. -/
noncomputable def piece (s h b nb k a n X : ℕ) : Bool :=
  each (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (fun m Y => test (2^s-1) (srch (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1)
    (next s h (2^s-1) b nb) k) k (next s h (2^s-1) b nb m Y)) n (skip (2^(s*(3*h))) a X)

/-- One level of the search. -/
theorem level_ok (p : Par s h b nb) {k j : ℕ} {S : Finset ℕ} {f : ℕ → ℕ → Bool} (sub : ∀ u ∈ S, u < 3*h)
    (ih : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → ∀ j, S.card + 1 ≤ j+k → f j (enc s S) = true → Tight s h b S k)
    (card : S.card + 1 ≤ j+(k+1))
    (ok : each (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (fun m Y => test (2^s-1) f k (next s h (2^s-1) b nb m Y)) j (enc s S) = true) :
    Tight s h b S (k+1) := by
  intro A C B fit sh
  by_contra! big
  have go : ∀ t ∈ S, k < (S.filter (t ≤ ·)).card → Tight s h b (child s h b nb t S) k := by
    intro t ht big A C B fit sh
    have a := each_ok p.room j S sub k (by omega) ok t ht big
    rw [next_enc p] at a
    have sub' := child_lt (s := s) (b := b) (nb := nb) (t := t) sub
    rcases test_split (card_room p.room sub') a with c|⟨j',e,c⟩
    · exact lt_of_le_of_lt fit.card c
    · exact ih _ sub' j' (by omega) c A C B fit sh
  rcases A.eq_empty_or_nonempty with rfl|hA
  · rcases C.eq_empty_or_nonempty with rfl|hC
    · rcases B.eq_empty_or_nonempty with rfl|hB
      · simp at big
      · -- a new clique
        obtain ⟨i,hi,min⟩ := B.exists_min_image id hB
        simp only [id] at min
        have := go (2*h+i) (fit.fb i hi).2 (lt_of_lt_of_le (by omega)
          (fit.above (t := 2*h+i) (by simp) (by simp) (fun j hj => by have := min j hj; omega)).card) ∅ _ _
          (child_new p fit hi (fun j hj => mem_filter.mp hj) (fun j hj => mem_filter.mp hj))
          (sh.split p (fun j hj => (fit.fb j hj).1) hi)
        have cover : B ⊆ insert i ((B.filter fun j => i < j ∧ rel s h b i j = true) ∪
            B.filter fun j => i < j ∧ rel s h b i j = false) := by
          intro j hj
          by_cases e : j = i
          · rw [e]
            exact mem_insert_self _ _
          · have l := lt_of_le_of_ne (min j hj) (Ne.symm e)
            refine mem_insert_of_mem (mem_union.mpr ?_)
            cases r : rel s h b i j
            · exact Or.inr (mem_filter.mpr ⟨hj,l,r⟩)
            · exact Or.inl (mem_filter.mpr ⟨hj,l,r⟩)
        have c1 := card_le_card cover
        have c2 := card_insert_le i ((B.filter fun j => i < j ∧ rel s h b i j = true) ∪
            B.filter fun j => i < j ∧ rel s h b i j = false)
        have c3 := card_union_le (B.filter fun j => i < j ∧ rel s h b i j = true)
            (B.filter fun j => i < j ∧ rel s h b i j = false)
        rw [card_empty] at this big
        omega
    · -- the current clique
      obtain ⟨i,hi,min⟩ := C.exists_min_image id hC
      simp only [id] at min
      have := go (h+i) (fit.fc i hi).2 (lt_of_lt_of_le (by omega)
        (fit.above (t := h+i) (by simp) (fun j hj => by have := min j hj; omega)
          (fun j hj => by have := (fit.fc i hi).1; omega)).card) ∅ _ _ (child_current p fit sh hi min) (sh.current i)
      rw [card_erase_of_mem hi] at this
      have := card_pos.mpr hC
      omega
  · -- the first clique
    obtain ⟨i,hi,min⟩ := A.exists_min_image id hA
    simp only [id] at min
    have := go i (fit.fa i hi).2 (lt_of_lt_of_le (by omega)
      (fit.above (t := i) min (fun j hj => by have := (fit.fa i hi).1; omega)
        (fun j hj => by have := (fit.fa i hi).1; omega)).card) _ _ _ (child_first p fit sh hi min) (sh.first i)
    rw [card_erase_of_mem hi] at this
    have := card_pos.mpr hA
    omega

theorem srch_ok (p : Par s h b nb) (k : ℕ) : ∀ S : Finset ℕ, (∀ u ∈ S, u < 3*h) → ∀ j, S.card + 1 ≤ j+k →
    srch (2^(s*(3*h))) ((2^s-1)*(2^s-1)) (2^s-1) (next s h (2^s-1) b nb) k j (enc s S) = true → Tight s h b S k := by
  induction k with
  | zero =>
    intro S _ j _ ok
    cases ok
  | succ k ih => exact fun S sub j card ok => level_ok p sub ih card ok

/-- The result of the search over all first choices of a start number. -/
theorem tight_of (p : Par s h b nb) {m k n : ℕ}
    (enough : Nat.mod (clean s (3*h) m) (2^s-1) ≤ n+k) (ok : piece s h b nb k 0 n (clean s (3*h) m) = true) :
    Tight s h b ((range (3*h)).filter fun t => m.testBit (s*t) = true) (k+1) := by
  have sub : ∀ u ∈ (range (3*h)).filter (fun t => m.testBit (s*t) = true), u < 3*h :=
    fun u hu => mem_range.mp (mem_filter.mp hu).1
  rw [clean_eq p.room.pos] at enough ok
  rw [enc_mod (card_room p.room sub)] at enough
  exact level_ok p sub (srch_ok p k) (by omega) ok

/-- Two consecutive parts of a search. -/
theorem piece_add {k a m n X : ℕ} (h1 : piece s h b nb k a m X = true) (h2 : piece s h b nb k (a+m) n X = true) :
    piece s h b nb k a (m+n) X = true := each_skip h1 h2

end Copies.Circle

#print axioms Copies.Circle.tight_of
