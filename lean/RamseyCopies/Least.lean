/- The reduction of the searches by symmetry.  Among all points x that occur in the clique A of a pair of a given size, take one with
   the least key.  The maps of Moves.lean show that x is one of a few representatives, and that all other points, also after the maps,
   have at least the same key; this gives the start words. -/
import RamseyCopies.Moves

namespace Copies.Wheel
open Finset Search Copies.Double
open scoped Fin.CommRing

variable {q : ℕ} [NeZero q] {sq p h N d : ℕ} {nu : Fin q}

/-- The key of x: the digit x of T in base 256. -/
def key (T : ℕ) (x : Fin q) : ℕ := (T >>> (8*x.val)) % 256

/-- For every x = h^j such that x - 1 is a square, j belongs to the list or 1/x or x/(x-1) has a smaller key. -/
def Reps (q sq h N T : ℕ) [NeZero q] (reps : List ℕ) : Prop :=
  ∀ j < N, qr sq (pt q h j - 1) = true → j ∈ reps ∨ key T (rcp (pt q h j)) < key T (pt q h j) ∨
    key T (rcp (1 - pt q h j) * (0 - pt q h j)) < key T (pt q h j)

instance (T : ℕ) (reps : List ℕ) : Decidable (Reps q sq h N T reps) := by unfold Reps; infer_instance

theorem ne_zero (F : Facts q sq p nu) {x : Fin q} (hx : qr sq x = true) : x ≠ 0 := fun e => by
  rw [e,F.zero] at hx
  cases hx

theorem Circle.rcp' (c : Circle q sq h N) (F : Facts q sq p nu) {x : Fin q} (hx : qr sq x = true) : Wheel.rcp x * x = 1 :=
  c.rcp x (ne_zero F hx)

theorem Circle.rcp1 (c : Circle q sq h N) (F : Facts q sq p nu) {x : Fin q} (hx : qr sq (x-1) = true) : Wheel.rcp (1-x) * (1-x) = 1 :=
  c.rcp' F (by rwa [sym_sq F])

variable {Bp : Finset (Fin q) → Prop} {n T : ℕ} {reps : List ℕ}

/-- A pair whose first clique contains a representative with the least key. -/
theorem find_rep (F : Facts q sq p nu) (c : Circle q sq h N) (K : Keep sq Bp) (R : Reps q sq h N T reps) {A B : Finset (Fin q)}
    (P : Pair sq A B) (b : Bp B) (le : n ≤ A.card + B.card) (ne : A.Nonempty) : ∃ r ∈ reps, ∃ A B, Pair sq A B ∧ Bp B ∧
      n ≤ A.card + B.card ∧ pt q h r ∈ A ∧ ∀ y, Hit sq Bp n y → key T (pt q h r) ≤ key T y := by
  classical
  obtain ⟨x,hx⟩ := ne
  have ex : ∃ m, ∃ x, Hit sq Bp n x ∧ key T x = m := ⟨_,x,⟨A,B,P,b,le,hx⟩,rfl⟩
  obtain ⟨a,Ha,ka⟩ := Nat.find_spec ex
  have least : ∀ y, Hit sq Bp n y → key T a ≤ key T y := fun y Hy => by
    rw [ka]
    exact Nat.find_min' ex ⟨y,Hy,rfl⟩
  obtain ⟨A,B,P,b,le,ha⟩ := id Ha
  have a1 := P.ab a ha 1 P.one
  obtain ⟨j,jN,e⟩ := c.all a (P.a1 a ha)
  subst e
  rcases R j jN a1 with m|m|m
  · exact ⟨j,m,A,B,P,b,le,ha,least⟩
  · exact absurd (least _ (Ha.turn F K (c.rcp' F (P.a1 _ ha)))) (by omega)
  · exact absurd (least _ (Ha.shift F K (c.rcp1 F a1))) (by omega)

/-- Sets of squares as sets of exponents. -/
theorem Circle.index (c : Circle q sq h N) : ∃ f : Finset (Fin q) → Finset ℕ, ∀ S : Finset (Fin q), (∀ x ∈ S, qr sq x = true) →
    (f S).card = S.card ∧ (∀ i ∈ f S, i < N ∧ pt q h i ∈ S) ∧ ∀ i ∈ f S, ∀ j ∈ f S, pt q h i = pt q h j → i = j := by
  classical
  have ex : ∀ x : Fin q, ∃ j, qr sq x = true → j < N ∧ pt q h j = x := by
    intro x
    by_cases y : qr sq x = true
    · obtain ⟨j,a,b⟩ := c.all x y
      exact ⟨j,fun _ => ⟨a,b⟩⟩
    · exact ⟨0,fun a => (y a).elim⟩
  choose ix hix using ex
  refine ⟨fun S => S.image ix,fun S hS => ⟨card_image_of_injOn fun x hx y hy e => ?_,?_,?_⟩⟩
  · rw [← (hix x (hS x hx)).2,← (hix y (hS y hy)).2]
    exact congrArg _ e
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b⟩ := hix x (hS x hx)
    exact ⟨a,by rwa [b]⟩
  · intro i hi j hj e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [(hix x (hS x hx)).2,(hix y (hS y hy)).2] at e
    rw [e]

/-! ### The start words -/

/-- J as a word. -/
noncomputable def wJ (q sq h N d : ℕ) [NeZero q] : ℕ := mk d (fun i => qr sq (pt q h i - 1)) N

/-- The differences whose key is at least that of a = h^r. -/
noncomputable def wI (q sq h N d T r : ℕ) [NeZero q] : ℕ :=
  mk d (fun i => qr sq (pt q h i - 1) && Nat.ble (key T (pt q h r)) (key T (pt q h i))) N

/-- The further points of the first clique when it contains a = h^r. -/
noncomputable def wA (q sq h N d T r : ℕ) [NeZero q] : ℕ :=
  (fun a : Fin q => (fun (ka : ℕ) (a' s s' : Fin q) => mk d (fun i => (fun x : Fin q => qr sq (x-1) && (qr sq (x-a) &&
    (Nat.ble ka (key T x) && (Nat.ble ka (key T (s*(x-a))) && Nat.ble ka (key T (s'*(rcp x - a'))))))) (pt q h i)) N)
    (key T a) (rcp a) (rcp (1-a)) (rcp (1 - rcp a))) (pt q h r)

/-- The points of B when a = h^r belongs to A. -/
noncomputable def wB (q sq h N d T r : ℕ) [NeZero q] : ℕ :=
  (fun a : Fin q => (fun ka : ℕ => mk d (fun i => (fun y : Fin q => !(Nat.beq i 0) && (qr sq (a-y) && Nat.ble ka (key T (rcp y * a))))
    (pt q h i)) N) (key T a)) (pt q h r)

/-- The same when 1 is a clique of its own in B. -/
noncomputable def wE (q sq h N d r : ℕ) [NeZero q] : ℕ :=
  (fun a : Fin q => mk d (fun i => (fun y : Fin q => !(Nat.beq i 0) && (qr sq (a-y) && !(qr sq (y-1)))) (pt q h i)) N) (pt q h r)

/-- The points that are joined neither to 1 nor to e = h^r. -/
noncomputable def wR (q sq h N d r : ℕ) [NeZero q] : ℕ :=
  (fun e : Fin q => mk d (fun i => (fun y : Fin q => !(Nat.beq i 0) && (!(Nat.beq i r) && (!(qr sq (y-1)) && !(qr sq (y-e))))) (pt q h i)) N)
    (pt q h r)

/-- The set of the word wI. -/
def Is (q sq h N T r : ℕ) [NeZero q] : Finset ℕ :=
  (range N).filter fun i => (qr sq (pt q h i - 1) && Nat.ble (key T (pt q h r)) (key T (pt q h i))) = true

theorem wJ_word : wJ q sq h N d = word d (Js q sq h N) := mk_word _ _ _
theorem wI_word (r : ℕ) : wI q sq h N d T r = word d (Is q sq h N T r) := mk_word _ _ _
theorem Is_sub (r : ℕ) : Is q sq h N T r ⊆ range N := filter_subset _ _

theorem mk_bit (hd : 0 < d) {f : ℕ → Bool} {i : ℕ} (hi : i < N) (hf : f i = true) : (mk d f N).testBit (d*i) = true := by
  rw [mk_word,word_digit hd]
  exact decide_eq_true (mem_filter.mpr ⟨mem_range.mpr hi,hf⟩)

theorem pt_ne {i : ℕ} (hi : pt q h i ≠ 1) : Nat.beq i 0 = false := by
  rw [← Bool.not_eq_true]
  intro e
  exact hi (by rw [Nat.eq_of_beq_eq_true e]; exact pt_zero)

/-- The points of A apart from the representative. -/
theorem start_a (F : Facts q sq p nu) (c : Circle q sq h N) (hd : 0 < d) (K : Keep sq Bp) {A B : Finset (Fin q)} (P : Pair sq A B) (b : Bp B)
    (le : n ≤ A.card + B.card) {r : ℕ} (hr : pt q h r ∈ A) (least : ∀ y, Hit sq Bp n y → key T (pt q h r) ≤ key T y) {i : ℕ} (hi : i < N)
    (hx : pt q h i ∈ A) (ne : pt q h i ≠ pt q h r) : (wA q sq h N d T r).testBit (d*i) = true := by
  refine mk_bit hd hi ?_
  have k1 := least _ ⟨A,B,P,b,le,hx⟩
  have k2 := least _ (hit_two F K P b le hr hx ne (c.rcp1 F (P.ab _ hr 1 P.one)))
  have a' := c.rcp' F (P.a1 _ hr)
  have x' := c.rcp' F (P.a1 _ hx)
  have k3 := least _ (hit_three F K P b le hr hx ne a' x' (s := rcp (1 - rcp (pt q h r))) (by
    refine c.rcp1 F ?_
    have : rcp (pt q h r) - 1 = rcp (pt q h r) * (1 - pt q h r) := by rw [mul_sub,a',mul_one]
    rw [this,(F.scale _ _ (inv_sq F (P.a1 _ hr) a')).1,sym_sq F]
    exact P.ab _ hr 1 P.one))
  change (qr sq (pt q h i - 1) && (qr sq (pt q h i - pt q h r) && (Nat.ble (key T (pt q h r)) (key T (pt q h i)) &&
    (Nat.ble (key T (pt q h r)) (key T (rcp (1 - pt q h r) * (pt q h i - pt q h r))) &&
      Nat.ble (key T (pt q h r)) (key T (rcp (1 - rcp (pt q h r)) * (rcp (pt q h i) - rcp (pt q h r)))))))) = true
  rw [P.ab _ hx 1 P.one,P.aa _ hx _ hr ne,Nat.ble_eq.mpr k1,Nat.ble_eq.mpr k2,Nat.ble_eq.mpr k3]
  rfl

/-- The exponents of a clique are a clique. -/
theorem cl_index (F : Facts q sq p nu) (c : Circle q sq h N) {S : Finset (Fin q)} (aa : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → qr sq (x-y) = true)
    {X : Finset ℕ} (hX : ∀ i ∈ X, i < N ∧ pt q h i ∈ S) (inj : ∀ i ∈ X, ∀ j ∈ X, pt q h i = pt q h j → i = j) : Cl N (Js q sq h N) X := by
  intro a ha b hb ne
  rw [c.near F (hX a ha).1 (hX b hb).1]
  exact aa _ (hX b hb).2 _ (hX a ha).2 fun e => ne (inj a ha b hb e.symm)

theorem clu_index (F : Facts q sq p nu) (c : Circle q sq h N) {S : Finset (Fin q)}
    (cl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true)
    {X : Finset ℕ} (hX : ∀ i ∈ X, i < N ∧ pt q h i ∈ S) (inj : ∀ i ∈ X, ∀ j ∈ X, pt q h i = pt q h j → i = j) : Clu N (Js q sq h N) X := by
  intro x hx y hy z hz ne a b
  rw [c.near F (hX x hx).1 (hX y hy).1,sym_sq F] at a
  rw [c.near F (hX y hy).1 (hX z hz).1,sym_sq F] at b
  rw [c.near F (hX x hx).1 (hX z hz).1,sym_sq F]
  exact cl _ (hX x hx).2 _ (hX y hy).2 _ (hX z hz).2 (fun e => ne (inj x hx z hz e)) a b

/-! ### The bounds -/

/-- The pairs with a point in A, where B is a disjoint union of cliques. -/
theorem tri_bound (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) (R : Reps q sq h N T reps) {k : ℕ}
    (dead : ∀ r ∈ reps, Dead d N (Js q sq h N) (Is q sq h N T r) (fun B => 0 ∉ B ∧ Clu N (Js q sq h N) (insert 0 B)) k
      (wA q sq h N d T r,wB q sq h N d T r) 0) {A B : Finset (Fin q)} (P : Pair sq A B)
    (cl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true) (ne : A.Nonempty) :
    A.card + B.card < k+2 := by
  classical
  by_contra! big
  let Bp : Finset (Fin q) → Prop := fun B =>
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ z → qr sq (x-y) = true → qr sq (y-z) = true → qr sq (x-z) = true
  have K : ∀ (φ : Fin q → Fin q) (B : Finset (Fin q)), Same sq φ B → Bp B → Bp (B.image φ) := by
    intro φ B s cl x hx y hy z hz ne a b
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    rw [s.1 x hx' y hy'] at a
    rw [s.1 y hy' z hz'] at b
    rw [s.1 x hx' z hz']
    exact cl x hx' y hy' z hz' (fun e => ne (by rw [e])) a b
  have K1 : Keep sq Bp := fun φ B s _ _ => K φ B s
  obtain ⟨r,mr,A,B,P,b,le,ha,least⟩ := find_rep (n := k+2) F c K1 R P cl big ne
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨ca,ia,ja⟩ := hf (A.erase (pt q h r)) fun x hx => P.a1 x (mem_of_mem_erase hx)
  obtain ⟨cb,ib,jb⟩ := hf (B.erase 1) fun x hx => P.b1 x (mem_of_mem_erase hx)
  have hd : 0 < d := by omega
  have ia' : ∀ i ∈ f (A.erase (pt q h r)), i < N ∧ pt q h i ∈ A := fun i hi => ⟨(ia i hi).1,mem_of_mem_erase (ia i hi).2⟩
  have ib' : ∀ i ∈ f (B.erase 1), i < N ∧ pt q h i ∈ B := fun i hi => ⟨(ib i hi).1,mem_of_mem_erase (ib i hi).2⟩
  have := dead r mr (f (A.erase (pt q h r))) (f (B.erase 1)) (cl_index F c P.aa ia' ja)
    (fun i hi j hj => by
      obtain ⟨iN,hx⟩ := ia' i hi
      obtain ⟨jN,hy⟩ := ib' j hj
      have m := (c.near F iN jN).mpr ((sym_sq F _ _).trans (P.ab _ hx _ hy))
      rw [mem_spin (J := Js q sq h N) (filter_subset _ _) iN jN] at m
      rw [mem_spin (Is_sub r) iN jN]
      obtain ⟨m1,m2⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨m1,?_⟩
      have e : pt q h ((j+(N-i)) % N) * pt q h i = pt q h j := by
        rw [c.mod,pt_mul,show j+(N-i)+i = j+N*1 by omega,← c.mod,Nat.add_mul_mod_self_left,c.mod]
      have H := (hit_div F K P b le hx hy (c.rcp' F (P.b1 _ hy))).turn F K1 (y := pt q h ((j+(N-i)) % N)) (by
        calc pt q h ((j+(N-i)) % N) * (rcp (pt q h j) * pt q h i) = rcp (pt q h j) * (pt q h ((j+(N-i)) % N) * pt q h i) := by ring
          _ = 1 := by rw [e]; exact c.rcp' F (P.b1 _ hy))
      rw [m2,Nat.ble_eq.mpr (least _ H)]
      rfl)
    (by
      constructor
      · intro m
        exact (ne_of_mem_erase (ib 0 m).2) pt_zero
      · refine clu_index F c b (X := insert 0 (f (B.erase 1))) ?_ ?_
        · intro i hi
          rcases mem_insert.mp hi with e|hi
          · rw [e,pt_zero]
            exact ⟨c.pos,P.one⟩
          · exact ib' i hi
        · intro i hi j hj e
          rcases mem_insert.mp hi with e1|hi <;> rcases mem_insert.mp hj with e2|hj
          · rw [e1,e2]
          · rw [e1,pt_zero] at e
            exact (ne_of_mem_erase (ib j hj).2 e.symm).elim
          · rw [e2,pt_zero] at e
            exact (ne_of_mem_erase (ib i hi).2 e).elim
          · exact jb i hi j hj e)
    (fun i hi => ⟨(ia i hi).1,Nat.zero_le _,start_a F c hd K1 P b le ha least (ia i hi).1 (ia' i hi).2 (ne_of_mem_erase (ia i hi).2)⟩)
    (fun j hj => by
      obtain ⟨jN,hy⟩ := ib' j hj
      refine ⟨jN,mk_bit hd jN ?_⟩
      change (!(Nat.beq j 0) && (qr sq (pt q h r - pt q h j) && Nat.ble (key T (pt q h r)) (key T (rcp (pt q h j) * pt q h r)))) = true
      rw [pt_ne (ne_of_mem_erase (ib j hj).2),P.ab _ ha _ hy,Nat.ble_eq.mpr (least _ (hit_div F K P b le ha hy (c.rcp' F (P.b1 _ hy))))]
      rfl)
  rw [ca,cb,card_erase_of_mem ha,card_erase_of_mem P.one] at this
  omega

/-- The pairs with a point in A, where 1 is a clique of its own in B and the rest of B has a property found by the second search. -/
theorem iso_bound (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) (R : Reps q sq h N T reps) {k : ℕ} {Bs : Finset ℕ → Prop}
    (K : Keep sq Bp) (iso : ∀ B, Bp B → ∀ y ∈ B, y ≠ 1 → qr sq (y-1) = false)
    (conv : ∀ B, Bp B → ∀ X : Finset ℕ, (∀ i ∈ X, i < N ∧ pt q h i ∈ B.erase 1) → (∀ i ∈ X, ∀ j ∈ X, pt q h i = pt q h j → i = j) →
      X.card = (B.erase 1).card → Bs X)
    (dead : ∀ r ∈ reps, Dead d N (Js q sq h N) (Js q sq h N) Bs k (wA q sq h N d T r,wE q sq h N d r) 0) {A B : Finset (Fin q)}
    (P : Pair sq A B) (b : Bp B) (ne : A.Nonempty) : A.card + B.card < k+2 := by
  classical
  by_contra! big
  obtain ⟨r,mr,A,B,P,b,le,ha,least⟩ := find_rep (n := k+2) F c K R P b big ne
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨ca,ia,ja⟩ := hf (A.erase (pt q h r)) fun x hx => P.a1 x (mem_of_mem_erase hx)
  obtain ⟨cb,ib,jb⟩ := hf (B.erase 1) fun x hx => P.b1 x (mem_of_mem_erase hx)
  have hd : 0 < d := by omega
  have ia' : ∀ i ∈ f (A.erase (pt q h r)), i < N ∧ pt q h i ∈ A := fun i hi => ⟨(ia i hi).1,mem_of_mem_erase (ia i hi).2⟩
  have := dead r mr (f (A.erase (pt q h r))) (f (B.erase 1)) (cl_index F c P.aa ia' ja)
    (fun i hi j hj => (c.near F (ia i hi).1 (ib j hj).1).mpr
      ((sym_sq F _ _).trans (P.ab _ (ia' i hi).2 _ (mem_of_mem_erase (ib j hj).2))))
    (conv B b _ ib jb cb)
    (fun i hi => ⟨(ia i hi).1,Nat.zero_le _,start_a F c hd K P b le ha least (ia i hi).1 (ia' i hi).2 (ne_of_mem_erase (ia i hi).2)⟩)
    (fun j hj => by
      obtain ⟨jN,m⟩ := ib j hj
      refine ⟨jN,mk_bit hd jN ?_⟩
      change (!(Nat.beq j 0) && (qr sq (pt q h r - pt q h j) && !(qr sq (pt q h j - 1)))) = true
      rw [pt_ne (ne_of_mem_erase m),P.ab _ ha _ (mem_of_mem_erase m),iso B b _ (mem_of_mem_erase m) (ne_of_mem_erase m)]
      rfl)
  rw [ca,cb,card_erase_of_mem ha,card_erase_of_mem P.one] at this
  omega

/-- For every x = h^j such that x - 1 is a square, j belongs to the list or 1/x has a smaller key. -/
def Reps2 (q sq h N T : ℕ) [NeZero q] (reps : List ℕ) : Prop :=
  ∀ j < N, qr sq (pt q h j - 1) = true → j ∈ reps ∨ key T (rcp (pt q h j)) < key T (pt q h j)

instance (T : ℕ) (reps : List ℕ) : Decidable (Reps2 q sq h N T reps) := by unfold Reps2; infer_instance

/-- The sets B in which every point is joined to at most one other, and 1 to one. -/
theorem pair_bound (F : Facts q sq p nu) (c : Circle q sq h N) (hd : 0 < d) (R : Reps2 q sq h N T reps) {k : ℕ}
    (none : ∀ r ∈ reps, DeadP d N (Js q sq h N) (Is q sq h N T r) k (wR q sq h N d r) 0)
    {B : Finset (Fin q)} (P : Pair sq ∅ B) (mat : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, qr sq (y-x) = true → qr sq (z-x) = true → y = z)
    {x : Fin q} (hx : x ∈ B) (x1 : qr sq (x-1) = true) : B.card < k+2 := by
  classical
  by_contra! big
  let H : Fin q → Prop := fun x => ∃ B, Pair sq ∅ B ∧ (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, qr sq (y-x) = true → qr sq (z-x) = true → y = z) ∧
    k+2 ≤ B.card ∧ x ∈ B ∧ qr sq (x-1) = true
  -- two joined points of B
  have move : ∀ {B : Finset (Fin q)}, Pair sq ∅ B → (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, qr sq (y-x) = true → qr sq (z-x) = true → y = z) →
      k+2 ≤ B.card → ∀ x ∈ B, ∀ y ∈ B, qr sq (x-y) = true → ∀ s, s*y = 1 → H (s*x) := by
    intro B P mat le x hx y hy xy s e
    obtain ⟨P',s',_,c2⟩ := P.scale F hy e
    refine ⟨B.image (s * ·),by simpa using P',?_,le.trans c2.ge,mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
    · intro x hx y hy z hz a b
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      rw [s'.1 y hy' x hx'] at a
      rw [s'.1 z hz' x hx'] at b
      rw [mat x hx' y hy' z hz' a b]
    · have := s'.1 x hx y hy
      simp only [e] at this
      rw [this,xy]
  have ex : ∃ m, ∃ x, H x ∧ key T x = m := ⟨_,x,⟨B,P,mat,big,hx,x1⟩,rfl⟩
  obtain ⟨a,Ha,ka⟩ := Nat.find_spec ex
  have least : ∀ y, H y → key T a ≤ key T y := fun y Hy => by
    rw [ka]
    exact Nat.find_min' ex ⟨y,Hy,rfl⟩
  obtain ⟨B,P,mat,le,ha,a1⟩ := Ha
  obtain ⟨r,rN,e⟩ := c.all a (P.b1 a ha)
  subst e
  have mr : r ∈ reps := by
    rcases R r rN a1 with m|m
    · exact m
    · have := least _ (by simpa using move P mat le 1 P.one _ ha (by rwa [sym_sq F]) _ (c.rcp' F (P.b1 _ ha)))
      omega
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨cb,ib,jb⟩ := hf ((B.erase 1).erase (pt q h r)) fun x hx => P.b1 x (mem_of_mem_erase (mem_of_mem_erase hx))
  have ib' : ∀ i ∈ f ((B.erase 1).erase (pt q h r)), i < N ∧ pt q h i ∈ B := fun i hi =>
    ⟨(ib i hi).1,mem_of_mem_erase (mem_of_mem_erase (ib i hi).2)⟩
  have ne1 : pt q h r ≠ 1 := fun e => by
    rw [e,sub_self,F.zero] at a1
    cases a1
  have run := none r mr (f ((B.erase 1).erase (pt q h r))) ?_ ?_ ?_
  · rw [cb,card_erase_of_mem (mem_erase.mpr ⟨ne1,ha⟩),card_erase_of_mem P.one] at run
    omega
  · intro x hx y hy z hz a b
    rw [c.near F (ib' x hx).1 (ib' y hy).1] at a
    rw [c.near F (ib' x hx).1 (ib' z hz).1] at b
    exact jb y hy z hz (mat _ (ib' x hx).2 _ (ib' y hy).2 _ (ib' z hz).2 a b)
  · intro i hi j hj m
    obtain ⟨iN,hx⟩ := ib' i hi
    obtain ⟨jN,hy⟩ := ib' j hj
    have xy := (c.near F iN jN).mp m
    rw [mem_spin (J := Js q sq h N) (filter_subset _ _) iN jN] at m
    rw [mem_spin (Is_sub r) iN jN]
    obtain ⟨m1,m2⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨m1,?_⟩
    have e : pt q h ((j+(N-i)) % N) * pt q h i = pt q h j := by
      rw [c.mod,pt_mul,show j+(N-i)+i = j+N*1 by omega,← c.mod,Nat.add_mul_mod_self_left,c.mod]
    have e' := c.rcp' F (P.b1 _ hx)
    have H' := move P mat le _ hy _ hx xy _ e'
    have : rcp (pt q h i) * pt q h j = pt q h ((j+(N-i)) % N) := by
      calc rcp (pt q h i) * pt q h j = pt q h ((j+(N-i)) % N) * (rcp (pt q h i) * pt q h i) := by rw [← e]; ring
        _ = _ := by rw [e',mul_one]
    rw [this] at H'
    rw [m2,Nat.ble_eq.mpr (least _ H')]
    rfl
  · intro i hi
    obtain ⟨iN,m⟩ := ib i hi
    have m1 := ne_of_mem_erase m
    have m2 := ne_of_mem_erase (mem_of_mem_erase m)
    have m3 := mem_of_mem_erase (mem_of_mem_erase m)
    refine ⟨iN,Nat.zero_le _,mk_bit hd iN ?_⟩
    have b1 : qr sq (pt q h i - 1) = false := by
      rw [← Bool.not_eq_true]
      exact fun a => m1 (mat 1 P.one _ m3 _ ha a a1)
    have b2 : qr sq (pt q h i - pt q h r) = false := by
      rw [← Bool.not_eq_true]
      exact fun a => m2 (mat _ ha _ m3 1 P.one a (by rwa [sym_sq F]))
    have b3 : Nat.beq i r = false := by
      rw [← Bool.not_eq_true]
      exact fun e => m1 (by rw [Nat.eq_of_beq_eq_true e])
    change (!(Nat.beq i 0) && (!(Nat.beq i r) && (!(qr sq (pt q h i - 1)) && !(qr sq (pt q h i - pt q h r))))) = true
    rw [pt_ne m2,b1,b2,b3]
    rfl

/-- Cliques of squares. -/
theorem clique_bound (F : Facts q sq p nu) (c : Circle q sq h N) (two : 2 ≤ d) {k : ℕ}
    (dead : Dead d N (Js q sq h N) (Js q sq h N) (fun B => B = ∅) k (wJ q sq h N d,0) 0) {A : Finset (Fin q)}
    (a1 : ∀ x ∈ A, qr sq x = true) (aa : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) : A.card ≤ k := by
  classical
  rcases A.eq_empty_or_nonempty with z|⟨y,hy⟩
  · simp [z]
  have e := c.rcp' F (a1 y hy)
  have hs := inv_sq F (a1 y hy) e
  have hd : 0 < d := by omega
  obtain ⟨f,hf⟩ := c.index
  obtain ⟨ca,ia,ja⟩ := hf ((A.erase y).image (rcp y * ·)) fun x hx => by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact ((F.scale _ x hs).1).trans (a1 x (mem_of_mem_erase hx'))
  have := dead (f ((A.erase y).image (rcp y * ·))) ∅
    (cl_index F c (fun x hx z hz ne => by
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      rw [← mul_sub,(F.scale _ _ hs).1]
      exact aa x (mem_of_mem_erase hx') z (mem_of_mem_erase hz') fun e => ne (by rw [e])) ia ja)
    (by intro a _ b hb; simp at hb) rfl
    (fun i hi => by
      refine ⟨(ia i hi).1,Nat.zero_le _,mk_bit hd (ia i hi).1 ?_⟩
      obtain ⟨x,hx,ex⟩ := mem_image.mp (ia i hi).2
      rw [← ex,← e]
      rw [← mul_sub,(F.scale _ _ hs).1]
      exact aa x (mem_of_mem_erase hx) y hy (ne_of_mem_erase hx))
    (by intro b hb; simp at hb)
  rw [ca,card_image_of_injective _ fun x z f => scale_inj e f,card_erase_of_mem hy,card_empty] at this
  omega

end Copies.Wheel
