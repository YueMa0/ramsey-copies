/- Graphs with a cyclic symmetry.  The points are the slots t = o + k*i, where o < k is the orbit and i < r the place in it; the
   symmetry moves i to i+1.  The graph is given by the rows of the k points with i = 0.
   A clique can be moved so that its first orbit o has its point at the place 0.  Another symmetry φ, which permutes the orbits,
   is used to bring o to the first orbit of its class. -/
import RamseyCopies.Circle
import RamseyCopies.Colour

namespace Copies.Rings
open Finset Spaced Colour

/-- The colour of the pair t, u: true = joined.  B o is the row of the slot o < k. -/
def hit (s k r : ℕ) (B : ℕ → ℕ) (t u : ℕ) : Bool := (B (t % k)).testBit (s*(u % k + k*((u/k + r - t/k) % r)))

/-- The move of all points by i places. -/
def sh (k r i t : ℕ) : ℕ := t % k + k*((t/k + i) % r)

variable {s k r : ℕ} {B : ℕ → ℕ}

theorem place_lt {k r t : ℕ} (h : t < k*r) : t/k < r := Nat.div_lt_of_lt_mul h

theorem slot_lt {k r o i : ℕ} (ho : o < k) (hi : i < r) : o + k*i < k*r := by
  have := Nat.mul_le_mul_left k (show i+1 ≤ r from hi)
  rw [Nat.mul_add] at this
  omega

theorem slot_mod {k o i : ℕ} (ho : o < k) : (o + k*i) % k = o := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]

theorem slot_div {k o i : ℕ} (ho : o < k) : (o + k*i) / k = i := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ho,Nat.zero_add]

theorem sh_lt (hk : 0 < k) (hr : 0 < r) (i t : ℕ) : sh k r i t < k*r := slot_lt (Nat.mod_lt _ hk) (Nat.mod_lt _ hr)
theorem sh_mod (hk : 0 < k) (i t : ℕ) : sh k r i t % k = t % k := slot_mod (Nat.mod_lt _ hk)
theorem sh_div (hk : 0 < k) (i t : ℕ) : sh k r i t / k = (t/k + i) % r := slot_div (Nat.mod_lt _ hk)

theorem mod_diff {r a c i : ℕ} (hr : 0 < r) (ha : a < r) : ((c+i) % r + r - (a+i) % r) % r = (c + r - a) % r := by
  have y := Nat.mod_lt (a+i) hr
  have h : ((c+i) % r + r - (a+i) % r) + ((a+i) % r + a) ≡ (c + r - a) + ((a+i) % r + a) [MOD r] := by
    rw [show ((c+i) % r + r - (a+i) % r) + ((a+i) % r + a) = (c+i) % r + (r + a) by omega,
      show (c + r - a) + ((a+i) % r + a) = (a+i) % r + (c + r) by omega]
    refine ((Nat.mod_modEq (c+i) r).add_right _).trans ?_
    rw [show c+i+(r+a) = a+i+(c+r) by omega]
    exact ((Nat.mod_modEq (a+i) r).add_right _).symm
  exact Nat.ModEq.add_right_cancel' _ h

theorem hit_sh (hk : 0 < k) (hr : 0 < r) {t : ℕ} (ht : t < k*r) (i u : ℕ) :
    hit s k r B (sh k r i t) (sh k r i u) = hit s k r B t u := by
  unfold hit
  rw [sh_mod hk,sh_mod hk,sh_div hk,sh_div hk,mod_diff hr (place_lt ht)]

theorem sh_inj (hk : 0 < k) {i t u : ℕ} (ht : t < k*r) (hu : u < k*r) (e : sh k r i t = sh k r i u) : t = u := by
  have a := congrArg (· % k) e
  have c := congrArg (· / k) e
  simp only [sh_mod hk,sh_div hk] at a c
  have d : t/k ≡ u/k [MOD r] := Nat.ModEq.add_right_cancel' i c
  have : t/k = u/k := by
    have := d
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (place_lt ht),Nat.mod_eq_of_lt (place_lt hu)] at this
  rw [← Nat.mod_add_div t k,← Nat.mod_add_div u k,a,this]

/-- The point t can be moved to the place 0. -/
theorem sh_home {t : ℕ} (ht : t < k*r) : sh k r (r - t/k) t = t % k := by
  have := place_lt ht
  unfold sh
  rw [show t/k + (r - t/k) = r by omega,Nat.mod_self]
  rfl

/-- The point t is the image of the point of its orbit at the place 0. -/
theorem sh_back {t : ℕ} (ht : t < k*r) : sh k r (t/k) (t % k) = t := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · simp at ht
    · exact h
  unfold sh
  rw [Nat.mod_mod,Nat.div_eq_of_lt (Nat.mod_lt _ hk),Nat.zero_add,Nat.mod_eq_of_lt (place_lt ht)]
  exact Nat.mod_add_div t k

theorem sh_undo (hk : 0 < k) {i u : ℕ} (hu : u < k*r) (hi : i ≤ r) : sh k r i (sh k r (r-i) u) = u := by
  have := place_lt hu
  unfold sh
  rw [slot_mod (Nat.mod_lt _ hk),slot_div (Nat.mod_lt _ hk),Nat.mod_add_mod,show u/k + (r-i) + i = u/k + r by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt this]
  exact Nat.mod_add_div u k

/-- What is checked for the rows. -/
structure Rows (s k r : ℕ) (B : ℕ → ℕ) : Prop where
  room : Room s (k*r)
  kpos : 0 < k
  rpos : 0 < r
  small : ∀ o < k, B o < 2^(s*(k*r))
  sym : ∀ o < k, ∀ u < k*r, hit s k r B o u = hit s k r B u o

theorem hit_symm (R : Rows s k r B) {t u : ℕ} (ht : t < k*r) (hu : u < k*r) : hit s k r B t u = hit s k r B u t := by
  have e1 := sh_back ht
  have e2 := sh_undo R.kpos hu (place_lt ht).le
  have lt := sh_lt R.kpos R.rpos (r - t/k) u
  have lo : t % k < k := Nat.mod_lt _ R.kpos
  have lo' : t % k < k*r := lt_of_le_of_lt (Nat.mod_le t k) ht
  rw [← e1]
  conv_lhs => rw [← e2]
  conv_rhs => rw [← e2]
  rw [hit_sh R.kpos R.rpos lo',hit_sh R.kpos R.rpos lt]
  exact R.sym _ lo _ lt

/-! ### Masks -/

/-- The row of the slot t, n = t*d. -/
def row (s k N d : ℕ) (B : ℕ → ℕ) (n : ℕ) : ℕ :=
  (fun t => Circle.rot s N (B (Nat.mod t k)) (Nat.sub t (Nat.mod t k))) (Nat.div n d)

/-- The other slots. -/
def corow (s k N d : ℕ) (B : ℕ → ℕ) (n : ℕ) : ℕ := Nat.xor (Nat.div (Nat.sub (2^(s*N)) 1) (Nat.sub (2^s) 1)) (row s k N d B n)

theorem row_bit (R : Rows s k r B) {t u : ℕ} (ht : t < k*r) (hu : u < k*r) :
    (row s k (k*r) (2^s-1) B (t*(2^s-1))).testBit (s*u) = hit s k r B t u := by
  have dpos : 0 < 2^s-1 := by have := R.room.lt; omega
  have e : Nat.div (t*(2^s-1)) (2^s-1) = t := Nat.mul_div_cancel _ dpos
  have lt := place_lt ht
  have low : Nat.sub t (Nat.mod t k) = k*(t/k) := by
    have := Nat.mod_add_div t k
    change t - t % k = _
    omega
  unfold row
  rw [e]
  change (Circle.rot s (k*r) (B (t % k)) (Nat.sub t (Nat.mod t k))).testBit (s*u) = _
  rw [low]
  rw [Circle.rot_bit R.room.pos (R.small _ (Nat.mod_lt _ R.kpos)) (Nat.mul_lt_mul_of_pos_left lt R.kpos) hu]
  unfold Circle.rel hit
  have : u + k*r - k*(t/k) = u + k*(r - t/k) := by
    have := Nat.mul_le_mul_left k lt.le
    rw [Nat.mul_sub]
    omega
  rw [this,Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ R.kpos,
    (Nat.add_sub_assoc lt.le (u/k)).symm]

theorem corow_bit (R : Rows s k r B) {t u : ℕ} (ht : t < k*r) (hu : u < k*r) :
    (corow s k (k*r) (2^s-1) B (t*(2^s-1))).testBit (s*u) = !hit s k r B t u := by
  have two : 2 ≤ 2^s := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^s := Nat.pow_le_pow_right (by decide) R.room.pos
  have full : (2^(s*(k*r))-1) / (2^s-1) = enc s (range (k*r)) := by
    rw [pow_mul,← Nat.geomSum_eq two]
    simp only [enc,pow_mul]
  change (((2^(s*(k*r))-1) / (2^s-1)) ^^^ row s k (k*r) (2^s-1) B (t*(2^s-1))).testBit (s*u) = _
  rw [Nat.testBit_xor,full,enc_bit R.room.pos,row_bit R ht hu]
  simp [hu]

theorem red_net (R : Rows s k r B) : Net s (k*r) (row s k (k*r) (2^s-1) B) (corow s k (k*r) (2^s-1) B)
    (fun t u => hit s k r B t u = true) where
  room := R.room
  near t ht u hu _ h := (row_bit R ht hu).trans h
  free t ht u hu _ h := by rw [corow_bit R ht hu,h]; rfl

theorem blue_net (R : Rows s k r B) : Net s (k*r) (corow s k (k*r) (2^s-1) B) (row s k (k*r) (2^s-1) B)
    (fun t u => hit s k r B t u = false) where
  room := R.room
  near t ht u hu _ h := by rw [corow_bit R ht hu,h]; rfl
  free t ht u hu _ h := (row_bit R ht hu).trans h

/-! ### Numbers of sets given by a condition -/

/-- The number of the slots t < n with p t. -/
def gather (s : ℕ) (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun t x => Bool.rec (motive := fun _ => ℕ) x (Nat.add x (Nat.pow 2 (Nat.mul s t))) (p t)) n

theorem gather_enc (s : ℕ) (p : ℕ → Bool) (n : ℕ) : gather s p n = enc s ((range n).filter fun t => p t = true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Bool.rec (motive := fun _ => ℕ) (gather s p n) (gather s p n + 2^(s*n)) (p n) : ℕ) = _
    rw [range_add_one,filter_insert,ih]
    cases c : p n
    · simp
    · rw [ite_eq_left rfl,enc_insert (by simp)]
      exact Nat.add_comm _ _

/-! ### Moving a clique -/

/-- A second symmetry φ of the graph, which permutes the orbits; `cl o` is the first orbit of the class of o. -/
structure Turn (s k r : ℕ) (B : ℕ → ℕ) (φ cl : ℕ → ℕ) : Prop where
  lt : ∀ t < k*r, φ t < k*r
  inj : ∀ t < k*r, ∀ u < k*r, φ t = φ u → t = u
  hit : ∀ t < k*r, ∀ u < k*r, hit s k r B (φ t) (φ u) = hit s k r B t u
  cls : ∀ t < k*r, cl (φ t % k) = cl (t % k)
  low : ∀ o < k, cl o ≤ o
  reach : ∀ t < k*r, t % k = cl (t % k) ∨ φ t % k = cl (t % k) ∨ φ (φ t) % k = cl (t % k)

theorem Turn.id (s k r : ℕ) (B : ℕ → ℕ) : Turn s k r B (fun t => t) (fun o => o) :=
  ⟨fun _ h => h,fun _ _ _ _ h => h,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => le_rfl,fun _ _ => Or.inl rfl⟩

/-- The slots next to the slot o in the colour b, in the orbits from o on. -/
def next (s k r : ℕ) (B : ℕ → ℕ) (b : Bool) (o : ℕ) : ℕ :=
  gather s (fun t => Nat.ble o (Nat.mod t k) && !Nat.beq t o && (hit s k r B o t == b)) (k*r)

/-- A set K, moved so that it contains the slot o < k and only points of orbits from o on. -/
theorem move (R : Rows s k r B) {φ cl : ℕ → ℕ} (T : Turn s k r B φ cl) {K : Finset ℕ} (sub : ∀ t ∈ K, t < k*r) (ne : K.Nonempty) :
    ∃ o < k, cl o = o ∧ ∃ g : ℕ → ℕ, (∀ t < k*r, g t < k*r) ∧ (∀ t < k*r, ∀ u < k*r, g t = g u → t = u) ∧
      (∀ t < k*r, ∀ u < k*r, hit s k r B (g t) (g u) = hit s k r B t u) ∧ (∀ t ∈ K, o ≤ g t % k) ∧ ∃ t ∈ K, g t = o := by
  obtain ⟨t0,h0,min⟩ := K.exists_min_image (fun t => cl (t % k)) ne
  have l0 := sub t0 h0
  -- a power ψ of φ that brings t0 into the first orbit of its class
  obtain ⟨ψ,p1,p2,p3,p4,p5⟩ : ∃ ψ : ℕ → ℕ, (∀ t < k*r, ψ t < k*r) ∧ (∀ t < k*r, ∀ u < k*r, ψ t = ψ u → t = u) ∧
      (∀ t < k*r, ∀ u < k*r, hit s k r B (ψ t) (ψ u) = hit s k r B t u) ∧ (∀ t < k*r, cl (ψ t % k) = cl (t % k)) ∧
      ψ t0 % k = cl (t0 % k) := by
    rcases T.reach t0 l0 with e|e|e
    · exact ⟨fun t => t,fun _ h => h,fun _ _ _ _ h => h,fun _ _ _ _ => rfl,fun _ _ => rfl,e⟩
    · exact ⟨φ,T.lt,T.inj,T.hit,T.cls,e⟩
    · exact ⟨fun t => φ (φ t),fun t h => T.lt _ (T.lt t h),fun t ht u hu h => T.inj t ht u hu (T.inj _ (T.lt t ht) _ (T.lt u hu) h),
        fun t ht u hu => (T.hit _ (T.lt t ht) _ (T.lt u hu)).trans (T.hit t ht u hu),
        fun t ht => (T.cls _ (T.lt t ht)).trans (T.cls t ht),e⟩
  have lo : cl (t0 % k) < k := lt_of_le_of_lt (T.low _ (Nat.mod_lt _ R.kpos)) (Nat.mod_lt _ R.kpos)
  refine ⟨cl (t0 % k),lo,?_,fun t => sh k r (r - ψ t0/k) (ψ t),fun t _ => sh_lt R.kpos R.rpos _ _,
    fun t ht u hu e => p2 t ht u hu (sh_inj R.kpos (p1 t ht) (p1 u hu) e),fun t ht u hu => ?_,fun t ht => ?_,t0,h0,?_⟩
  · have := p4 t0 l0
    rwa [p5] at this
  · exact (hit_sh R.kpos R.rpos (p1 t ht) _ _).trans (p3 t ht u hu)
  · rw [sh_mod R.kpos]
    refine (min t ht).trans ?_
    rw [← p4 t (sub t ht)]
    exact T.low _ (Nat.mod_lt _ R.kpos)
  · exact (sh_home (p1 t0 l0)).trans p5

/-- The cliques of one colour have at most c points, if no class has c further points next to its first slot. -/
theorem clique_card (R : Rows s k r B) {φ cl : ℕ → ℕ} (T : Turn s k r B φ cl) {b : Bool} {c : ℕ}
    (free : ∀ o < k, cl o = o → Free s (k*r) (fun t u => hit s k r B t u = b) (next s k r B b o) c)
    {K : Finset ℕ} (sub : ∀ t ∈ K, t < k*r) (cq : Clique (fun t u => hit s k r B t u = b) K) : K.card ≤ c := by
  rcases K.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨o,lo,co,g,g1,g2,g3,g4,t0,h0,e0⟩ := move R T sub ne
  have inj : Set.InjOn g K := fun t ht u hu e => g2 t (sub t ht) u (sub u hu) e
  have cq' : Clique (fun t u => hit s k r B t u = b) (K.image g) := by
    intro t ht u hu ne
    obtain ⟨t,kt,rfl⟩ := mem_image.mp ht
    obtain ⟨u,ku,rfl⟩ := mem_image.mp hu
    exact (g3 t (sub t kt) u (sub u ku)).trans (cq t kt u ku fun e => ne (by rw [e]))
  have mo : o ∈ K.image g := mem_image.mpr ⟨t0,h0,e0⟩
  have few := free o lo co _ (fun u hu => mem_range.mp (mem_filter.mp hu).1) (gather_enc s _ _) ((K.image g).erase o)
    (fun u hu => by
      obtain ⟨ne,hu⟩ := mem_erase.mp hu
      have h := cq' o mo u hu (Ne.symm ne)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨mem_range.mpr (g1 v (sub v hv)),?_⟩
      have a : Nat.ble o (Nat.mod (g v) k) = true := Nat.ble_eq_true_of_le (g4 v hv)
      have c : Nat.beq (g v) o = false := by
        cases d : Nat.beq (g v) o
        · rfl
        · exact (ne (Nat.eq_of_beq_eq_true d)).elim
      rw [a,c,h]
      simp)
    (cq'.mono (erase_subset _ _))
  rw [card_erase_of_mem mo,card_image_of_injOn inj] at few
  omega

end Copies.Rings

#print axioms Copies.Rings.clique_card
