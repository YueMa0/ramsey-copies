/- The base graph in the coordinates of Circle.lean.
   After two joined points have been moved to ∞ and 0, only points (x,i) with x a square are left, and the squares are the
   powers r^0, ..., r^(m-1) of one of them, m = (q-1)/2.  Two powers are related when their difference is a square; this
   depends only on the difference of the exponents modulo m, since -1 is a square.
   The bounds for the clique number and for the disjoint unions of cliques follow from the search in Circle.lean. -/
import RamseyCopies.Surplus
import RamseyCopies.Excess

namespace Copies.Double
open Finset SimpleGraph Spaced Circle

variable {q : ℕ} [NeZero q] {sq p r s m b nb : ℕ} {nu : Fin q}

/-- What is computed for a given q: the nonzero squares are the powers of r, and b is the pattern of the differences that are
squares, with distance s between its slots; nb is the pattern of the other differences. -/
structure Powers (q sq r s m b nb : ℕ) [NeZero q] : Prop where
  par : Par s m b nb
  onto : ∀ x : Fin q, qr sq x = true → ∃ i < m, Fin.ofNat q (r^i) = x
  unit : ∀ i < m, qr sq (Fin.ofNat q (r^i)) = true
  turn : Fin.ofNat q (r^m) = Fin.ofNat q 1
  ord : ∀ d < m, 0 < d → Fin.ofNat q (r^d) ≠ Fin.ofNat q 1
  pat : ∀ d < m, b.testBit (s*d) = qr sq (Fin.ofNat q (r^d) - Fin.ofNat q 1)

/-- The point (r^i,c). -/
def pt (q r : ℕ) [NeZero q] (c : Bool) (i : ℕ) : W q := (some (Fin.ofNat q (r^i)),c)

theorem pt_one : pt q r true 0 = one q := by simp only [pt,pow_zero]

open scoped Fin.CommRing in
theorem pow_rel (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {i j : ℕ} (hi : i < m) (hj : j < m) (ne : i ≠ j) :
    Fin.ofNat q (r^i) ≠ Fin.ofNat q (r^j) ∧ qr sq (Fin.ofNat q (r^i) - Fin.ofNat q (r^j)) = rel s m b i j := by
  obtain ⟨d,small,pos,hd,sum⟩ : ∃ d < m, 0 < d ∧ (j+m-i) % m = d ∧ (i+d = j ∨ i+d = j+m) := by
    by_cases c : i ≤ j
    · refine ⟨j-i,by omega,by omega,?_,Or.inl (by omega)⟩
      rw [show j+m-i = (j-i)+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · exact ⟨j+m-i,by omega,by omega,Nat.mod_eq_of_lt (by omega),Or.inr (by omega)⟩
  have mul : ∀ a b : ℕ, Fin.ofNat q (a*b) = Fin.ofNat q a * Fin.ofNat q b := fun a b => by
    apply Fin.ext
    rw [Fin.val_mul,Fin.val_ofNat,Fin.val_ofNat,Fin.val_ofNat,Nat.mul_mod]
  have key : Fin.ofNat q (r^i) * Fin.ofNat q (r^d) = Fin.ofNat q (r^j) := by
    rw [← mul,← pow_add]
    rcases sum with e|e
    · rw [e]
    · rw [e,pow_add,mul,w.turn,← mul,mul_one]
  have e : Fin.ofNat q (r^j) - Fin.ofNat q (r^i) = Fin.ofNat q (r^i) * (Fin.ofNat q (r^d) - Fin.ofNat q 1) := by
    have o : Fin.ofNat q 1 = (1 : Fin q) := rfl
    rw [← key,o]
    ring
  obtain ⟨a,z⟩ := h.scale _ (Fin.ofNat q (r^d) - Fin.ofNat q 1) (w.unit i hi)
  constructor
  · intro c
    exact w.ord d small pos (sub_eq_zero.mp (z (by rw [← e,c,sub_self])))
  · rw [← h.neg,neg_sub,e,a,← w.pat d small,← hd]
    rfl

theorem pt_mat (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {i j : ℕ} (hi : i < m) (hj : j < m) (ne : i ≠ j)
    (c c' : Bool) : mat sq (pt q r c i) (pt q r c' j) = (rel s m b i j == (c == c')) := by
  obtain ⟨a,e⟩ := pow_rel h w hi hj ne
  simp only [mat,pt,link,a,ite_false,e]

theorem pt_inj (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {i j : ℕ} (hi : i < m) (hj : j < m) {c c' : Bool}
    (e : pt q r c i = pt q r c' j) : i = j := by
  by_contra ne
  refine (pow_rel h w hi hj ne).1 ?_
  exact Option.some.inj (congrArg Prod.fst e)

/-- The points joined to ∞ and 0. -/
theorem near (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {u : W q} (a : mat sq (inf q) u = true)
    (c : mat sq (zero q) u = true) : ∃ i < m, pt q r false i = u := by
  obtain ⟨(_|x),i⟩ := u
  · cases i <;> simp [mat,link] at a c
  · have i0 : i = false := by cases i <;> simp [mat,link] at a ⊢
    subst i0
    have x0 : (0 : Fin q) ≠ x := by
      rintro rfl
      simp [mat,link] at c
    have e : qr sq x = true := by
      simp only [mat,link,x0,ite_false] at c
      rw [zero_sub,h.neg] at c
      simpa using c
    obtain ⟨i,hi,e⟩ := w.onto x e
    exact ⟨i,hi,by simp only [pt,e]⟩

/-- The points joined to none of ∞ and 0. -/
theorem away (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {u : W q} (a : mat sq (inf q) u = false)
    (c : mat sq (zero q) u = false) (ne : u ≠ inf q) : ∃ i < m, pt q r true i = u := by
  obtain ⟨(_|x),i⟩ := u
  · cases i
    · exact (ne rfl).elim
    · simp [mat,link] at a
  · have i1 : i = true := by cases i <;> simp [mat,link] at a ⊢
    subst i1
    have x0 : (0 : Fin q) ≠ x := by
      rintro rfl
      simp [mat,link] at c
    have e : qr sq x = true := by
      simp only [mat,link,x0,ite_false] at c
      rw [zero_sub,h.neg] at c
      simpa using c
    obtain ⟨i,hi,e⟩ := w.onto x e
    exact ⟨i,hi,by simp only [pt,e]⟩

/-- The exponents of the points of S with sign c. -/
def idx (q r m : ℕ) [NeZero q] (c : Bool) (S : Finset (W q)) : Finset ℕ := (range m).filter fun i => pt q r c i ∈ S

theorem mem_idx {c : Bool} {S : Finset (W q)} {i : ℕ} : i ∈ idx q r m c S ↔ i < m ∧ pt q r c i ∈ S := by
  simp [idx]

theorem card_idx {c : Bool} {S : Finset (W q)} (cov : ∀ u ∈ S, ∃ i < m, pt q r c i = u) : S.card ≤ (idx q r m c S).card := by
  refine (card_le_card (show S ⊆ (idx q r m c S).image (pt q r c) from fun u hu => ?_)).trans card_image_le
  obtain ⟨i,hi,e⟩ := cov u hu
  exact mem_image.mpr ⟨i,mem_idx.mpr ⟨hi,by rw [e]; exact hu⟩,e⟩

/-- A union of cliques next to ∞, 0 and (1,true), in exponents. -/
theorem transfer (h : Facts q sq p nu) (w : Powers q sq r s m b nb) {A Z B : Finset (W q)} (sp : Search.Split (base q sq) A Z B)
    (ha : ∀ u ∈ A, mat sq (one q) u = false) (hz : ∀ u ∈ Z, mat sq (one q) u = true)
    (hb : ∀ u ∈ B, mat sq (one q) u = false ∧ u ≠ one q) :
    Shape (rel s m b) (idx q r m false A) (idx q r m true Z) (idx q r m true B) ∧
    (∀ i ∈ idx q r m false A, i < m ∧ b.testBit (s*i) = true) ∧ (∀ i ∈ idx q r m true Z, i < m ∧ b.testBit (s*i) = true) ∧
    (∀ i ∈ idx q r m true B, i < m ∧ nb.testBit (s*i) = true) := by
  have zero : ∀ {i}, i < m → rel s m b 0 i = b.testBit (s*i) := fun {i} hi => by
    unfold rel
    rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  have pos := w.par.pos
  have line : ∀ i, mat sq (pt q r false i) (pt q r true i) = true :=
    fun i => same_line (by simp [pt]) rfl
  have irr : ∀ {i}, i < m → rel s m b i i = false := fun {i} hi => by
    unfold rel
    rw [Nat.add_sub_cancel_left,Nat.mod_self,w.pat 0 pos]
    have e : Fin.ofNat q (r^0) - Fin.ofNat q 1 = 0 := by rw [pow_zero,sub_self]
    rw [e]
    exact h.zero
  -- the relation between two points
  have same : ∀ {c i j}, i < m → j < m → i ≠ j → ((base q sq).Adj (pt q r c i) (pt q r c j) ↔ rel s m b i j = true) := by
    intro c i j hi hj ne
    rw [adj_iff h,pt_mat h w hi hj ne]
    simp
  have cross : ∀ {i j}, i < m → j < m → ¬(base q sq).Adj (pt q r false i) (pt q r true j) → rel s m b i j = true := by
    intro i j hi hj no
    have ne : i ≠ j := by
      rintro rfl
      exact no ((adj_iff h).mpr (line i))
    rw [adj_iff h,pt_mat h w hi hj ne] at no
    simpa using no
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    exact (same li lj ne).mp (sp.first _ hi _ hj fun e => ne (pt_inj h w li lj e))
  · intro i hi j hj ne
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    exact (same li lj ne).mp (sp.second _ hi _ hj fun e => ne (pt_inj h w li lj e))
  · intro i hi j hj
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    exact cross li lj (sp.az _ hi _ hj)
  · intro i hi j hj
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    exact cross li lj (sp.ab _ hi _ hj)
  · intro i hi j hj
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    have ne : i ≠ j := by
      rintro rfl
      have a := hz _ hi
      rw [(hb _ hj).1] at a
      cases a
    refine ⟨ne,?_⟩
    by_contra c
    exact sp.zb _ hi _ hj ((same li lj ne).mpr (by simpa using c))
  · intro i hi j hj l hl ne a c
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    obtain ⟨ll,hl⟩ := mem_idx.mp hl
    have n1 : i ≠ j := by
      rintro rfl
      rw [irr li] at a
      cases a
    have n2 : j ≠ l := by
      rintro rfl
      rw [irr lj] at c
      cases c
    exact (same li ll ne).mp (sp.later _ hi _ hj _ hl (fun e => ne (pt_inj h w li ll e)) ((same li lj n1).mpr a)
      ((same lj ll n2).mpr c))
  · intro i hi
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    refine ⟨li,?_⟩
    have a := ha _ hi
    rw [← pt_one (r := r)] at a
    have ne : 0 ≠ i := by
      rintro rfl
      have := line 0
      rw [mat_symm h,a] at this
      cases this
    rw [pt_mat h w pos li ne,zero li] at a
    simpa using a
  · intro i hi
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    refine ⟨li,?_⟩
    have a := hz _ hi
    rw [← pt_one (r := r)] at a
    have ne : 0 ≠ i := by
      rintro rfl
      simp [mat,link,pt] at a
    rw [pt_mat h w pos li ne,zero li] at a
    simpa using a
  · intro i hi
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    refine ⟨li,?_⟩
    obtain ⟨a,d⟩ := hb _ hi
    rw [← pt_one (r := r)] at a d
    have ne : 0 ≠ i := by
      rintro rfl
      exact d rfl
    rw [pt_mat h w pos li ne,zero li] at a
    exact w.par.non i li (by omega) (by simpa using a)

/-! ### The start numbers -/

/-- The slots of a number. -/
def cells (s m M : ℕ) : Finset ℕ := (range (3*m)).filter fun t => M.testBit (s*t) = true

/-- All three groups: the first clique, the clique of (1,true), and the later ones. -/
def startC (s m b nb : ℕ) : ℕ :=
  Nat.lor b (Nat.lor (Nat.shiftLeft b (Nat.mul s m)) (Nat.shiftLeft nb (Nat.mul s (Nat.mul 2 m))))

/-- The first clique and the later ones; (1,true) is alone. -/
def startX (s m b nb : ℕ) : ℕ := Nat.lor b (Nat.shiftLeft nb (Nat.mul s (Nat.mul 2 m)))

theorem shl_bit {x k i : ℕ} (h : x.testBit i = true) : (Nat.shiftLeft x k).testBit (k+i) = true := by
  change (x <<< k).testBit (k+i) = true
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,h]
  simp

theorem lor_left {x y i : ℕ} (h : x.testBit i = true) : (Nat.lor x y).testBit i = true := by
  change (x ||| y).testBit i = true
  rw [Nat.testBit_or,h,Bool.true_or]

theorem lor_right {x y i : ℕ} (h : y.testBit i = true) : (Nat.lor x y).testBit i = true := by
  change (x ||| y).testBit i = true
  rw [Nat.testBit_or,h,Bool.or_true]

theorem fits_C {A C B : Finset ℕ} (a : ∀ i ∈ A, i < m ∧ b.testBit (s*i) = true) (c : ∀ i ∈ C, i < m ∧ b.testBit (s*i) = true)
    (e : ∀ i ∈ B, i < m ∧ nb.testBit (s*i) = true) : Fits m (cells s m (startC s m b nb)) A C B := by
  refine ⟨fun i hi => ⟨(a i hi).1,?_⟩,fun i hi => ⟨(c i hi).1,?_⟩,fun i hi => ⟨(e i hi).1,?_⟩⟩
  · obtain ⟨l,t⟩ := a i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),lor_left t⟩
  · obtain ⟨l,t⟩ := c i hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.mul_add]
    exact lor_right (lor_left (shl_bit t))
  · obtain ⟨l,t⟩ := e i hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.mul_add]
    exact lor_right (lor_right (shl_bit t))

theorem fits_X {A B : Finset ℕ} (a : ∀ i ∈ A, i < m ∧ b.testBit (s*i) = true)
    (e : ∀ i ∈ B, i < m ∧ nb.testBit (s*i) = true) : Fits m (cells s m (startX s m b nb)) A ∅ B := by
  refine ⟨fun i hi => ⟨(a i hi).1,?_⟩,by simp,fun i hi => ⟨(e i hi).1,?_⟩⟩
  · obtain ⟨l,t⟩ := a i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),lor_left t⟩
  · obtain ⟨l,t⟩ := e i hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.mul_add]
    exact lor_right (shl_bit t)

/-! ### The clique number and the disjoint unions of cliques -/

/-- Three points of a clique can be moved to ∞, 0 and (1,false). -/
theorem to_three (h : Facts q sq p nu) {u v w : W q} (uv : mat sq u v = true) (l : u.1 ≠ v.1) (uw : mat sq u w = true)
    (vw : mat sq v w = true) : ∃ g, Auto sq g ∧ g u = inf q ∧ g v = zero q ∧ g w = pt q r false 0 := by
  obtain ⟨g,ag,e1,e2⟩ := to_pair h uv l
  have b' := ag.mat u w
  have c' := ag.mat v w
  rw [e1,uw] at b'
  rw [e2,vw] at c'
  rcases hw : g w with ⟨x,i⟩
  rw [hw] at b' c'
  obtain _|x := x
  · cases i <;> simp [mat,link] at b' c'
  have i0 : i = false := by cases i <;> simp [mat,link] at b' ⊢
  subst i0
  have x0 : (0 : Fin q) ≠ x := by
    rintro rfl
    simp [mat,link] at c'
  have t : qr sq x = true := by
    simp only [mat,link,x0,ite_false] at c'
    rw [zero_sub,h.neg] at c'
    simpa using c'
  obtain ⟨s,hs,e⟩ := h.inv x t
  refine ⟨_,(auto_scale h hs).comp ag,?_,?_,?_⟩
  · change ((g u).1.map (s * ·),(g u).2) = _
    rw [e1]
    rfl
  · change ((g v).1.map (s * ·),(g v).2) = _
    rw [e2]
    simp
  · change ((g w).1.map (s * ·),(g w).2) = _
    rw [hw]
    simp [pt,e]

/-- The clique number: no w-2 further points next to ∞, 0 and (1,false). -/
theorem clique_fast (h : Facts q sq p nu) (pw : Powers q sq r s m b nb) {w : ℕ} (three : 2 ≤ w)
    (tight : Tight s m b (cells s m b) (w-2)) : CliqueLe q sq w := by
  intro K cl
  by_contra! big
  have thin := cluster_thin h (S := K) (fun x hx y _ z hz ne _ _ => cl x hx z hz ne) (by omega)
  obtain ⟨u,hu,v,hv,x,hx,uv,ux,vx⟩ := two_lt_card.mp (show 2 < K.card by omega)
  have ad : ∀ y ∈ K, ∀ z ∈ K, y ≠ z → mat sq y z = true := fun y hy z hz ne => (adj_iff h).mp (cl y hy z hz ne)
  obtain ⟨g,ag,e1,e2,e3⟩ := to_three (r := r) h (ad u hu v hv uv) (thin u hu v hv uv) (ad u hu x hx ux) (ad v hv x hx vx)
  let A := (((K.erase u).erase v).erase x).image g
  have im : ∀ y ∈ A, ∃ z ∈ K, z ≠ u ∧ z ≠ v ∧ z ≠ x ∧ g z = y := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,hz⟩ := mem_erase.mp hz
    obtain ⟨c,hz⟩ := mem_erase.mp hz
    obtain ⟨d,hz⟩ := mem_erase.mp hz
    exact ⟨z,hz,d,c,a,rfl⟩
  have cov : ∀ y ∈ A, ∃ i < m, pt q r false i = y := by
    intro y hy
    obtain ⟨z,hz,a,c,_,rfl⟩ := im y hy
    refine near h pw ?_ ?_
    · rw [← e1,ag.mat]
      exact ad u hu z hz (Ne.symm a)
    · rw [← e2,ag.mat]
      exact ad v hv z hz (Ne.symm c)
  have sh : Shape (rel s m b) (idx q r m false A) ∅ ∅ := by
    refine ⟨?_,by simp,by simp,by simp,by simp,by simp⟩
    intro i hi j hj ne
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨lj,hj⟩ := mem_idx.mp hj
    obtain ⟨y,hy,_,_,_,e⟩ := im _ hi
    obtain ⟨z,hz,_,_,_,f⟩ := im _ hj
    have a := ad y hy z hz (by
      rintro rfl
      exact ne (pt_inj h pw li lj (e.symm.trans f)))
    rw [← ag.mat,e,f,pt_mat h pw li lj ne] at a
    simpa using a
  have fit : Fits m (cells s m b) (idx q r m false A) ∅ ∅ := by
    refine ⟨fun i hi => ?_,by simp,by simp⟩
    obtain ⟨li,hi⟩ := mem_idx.mp hi
    obtain ⟨y,hy,_,_,c,e⟩ := im _ hi
    have a := ad x hx y hy (Ne.symm c)
    have ne : 0 ≠ i := by
      rintro rfl
      exact c (ag.inj (e.trans e3.symm))
    rw [← ag.mat,e3,e,pt_mat h pw pw.par.pos li ne] at a
    refine ⟨li,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    have z : rel s m b 0 i = b.testBit (s*i) := by
      unfold rel
      rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt li]
    rw [← z]
    simpa using a
  have few := tight _ _ _ fit sh
  have c1 := card_idx cov
  have c2 : A.card = K.card - 1 - 1 - 1 := by
    rw [card_image_of_injective _ ag.inj,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm vx,mem_erase.mpr ⟨Ne.symm ux,hx⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm uv,hv⟩),card_erase_of_mem hu]
  rw [card_empty] at few
  omega

/-- The disjoint unions of cliques: no c-2 further points next to ∞, 0 and (1,true). -/
theorem cluster_fast (h : Facts q sq p nu) (pw : Powers q sq r s m b nb) {w c : ℕ} (two : 2 ≤ w) (cw : CliqueLe q sq w)
    (wc : w ≤ c) (tight : Tight s m b (cells s m (startC s m b nb)) (c-2)) : ClusterLe q sq c := by
  classical
  intro S cl
  by_contra! big
  have thin := cluster_thin h cl (by omega)
  -- an edge u v
  obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ S, ∃ v ∈ S, (base q sq).Adj u v := by
    by_contra! no
    have := indep_le h cw no
    omega
  -- a point z in another component
  obtain ⟨z,hz,uz,no⟩ : ∃ z ∈ S, u ≠ z ∧ ¬(base q sq).Adj u z := by
    by_contra! all
    have := cw S fun x hx y hy ne => by
      by_cases a : u = x
      · exact a ▸ all y hy (by rwa [a])
      · by_cases b : u = y
        · exact b ▸ (all x hx a).symm
        · exact cl x hx u hu y hy ne (all x hx a).symm (all y hy b)
    omega
  have vz : v ≠ z := fun e => no (e ▸ uv)
  have no' : ¬(base q sq).Adj v z := fun a => no (cl u hu v hv z hz uz uv a)
  obtain ⟨g,ag,e1,e2,e3⟩ := to_triple h ((adj_iff h).mp uv) (thin u hu v hv uv.ne) uz vz
    ((not_adj h).mp no) ((not_adj h).mp no')
  have ga : ∀ x y, (base q sq).Adj (g x) (g y) ↔ (base q sq).Adj x y := fun x y => by
    rw [adj_iff h,adj_iff h,ag.mat]
  let A := S.filter fun x => (base q sq).Adj u x ∧ x ≠ v
  let Z := S.filter fun x => (base q sq).Adj z x
  let B := S.filter fun x => ¬(base q sq).Adj u x ∧ ¬(base q sq).Adj z x ∧ x ≠ u ∧ x ≠ z
  have inA : ∀ x ∈ A, x ∈ S ∧ (base q sq).Adj u x ∧ x ≠ v := fun x hx => mem_filter.mp hx
  have inZ : ∀ x ∈ Z, x ∈ S ∧ (base q sq).Adj z x := fun x hx => mem_filter.mp hx
  have inB : ∀ x ∈ B, x ∈ S ∧ ¬(base q sq).Adj u x ∧ ¬(base q sq).Adj z x ∧ x ≠ u ∧ x ≠ z :=
    fun x hx => mem_filter.mp hx
  have cover : S ⊆ {u,v,z} ∪ A ∪ Z ∪ B := by
    intro x hx
    by_cases a : (base q sq).Adj u x <;> by_cases b : (base q sq).Adj z x <;>
      by_cases c : x = u <;> by_cases d : x = v <;> by_cases e : x = z <;>
      simp [A,Z,B,hx,a,b,c,d,e]
  have count : S.card ≤ 3 + A.card + Z.card + B.card := by
    refine (card_le_card cover).trans ?_
    have a1 := card_union_le ({u,v,z} ∪ A ∪ Z) B
    have a2 := card_union_le ({u,v,z} ∪ A) Z
    have a3 := card_union_le {u,v,z} A
    have a4 := card_le_three (a := u) (b := v) (c := z)
    omega
  have vu : (base q sq).Adj v u := uv.symm
  have zu : ¬(base q sq).Adj z u := fun a => no a.symm
  have sp : Search.Split (base q sq) (A.image g) (Z.image g) (B.image g) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x hx y hy ne
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨hx,a,_⟩ := inA x hx'
      obtain ⟨hy,b,_⟩ := inA y hy'
      exact (ga x y).mpr (cl x hx u hu y hy (fun e => ne (by rw [e])) a.symm b)
    · intro x hx y hy ne
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨hx,a⟩ := inZ x hx'
      obtain ⟨hy,b⟩ := inZ y hy'
      exact (ga x y).mpr (cl x hx z hz y hy (fun e => ne (by rw [e])) a.symm b)
    · intro x hx y hy w hw ne a b
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
      exact (ga x w).mpr (cl x (inB x hx').1 y (inB y hy').1 w (inB w hw').1 (fun e => ne (by rw [e]))
        ((ga x y).mp a) ((ga y w).mp b))
    · intro x hx y hy a
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      have a := (ga x y).mp a
      obtain ⟨hx,b,_⟩ := inA x hx'
      obtain ⟨hy,c⟩ := inZ y hy'
      have d : u ≠ y := fun e => zu (e ▸ c)
      exact no (cl u hu y hy z hz uz (cl u hu x hx y hy d b a) c.symm)
    · intro x hx y hy a
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      have a := (ga x y).mp a
      obtain ⟨hx,b,_⟩ := inA x hx'
      obtain ⟨hy,c,_,d,_⟩ := inB y hy'
      exact c (cl u hu x hx y hy (Ne.symm d) b a)
    · intro x hx y hy a
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      have a := (ga x y).mp a
      obtain ⟨hx,b⟩ := inZ x hx'
      obtain ⟨hy,_,c,_,d⟩ := inB y hy'
      exact c (cl z hz x hx y hy (Ne.symm d) b a)
  obtain ⟨sh,ta,tz,tb⟩ := transfer h pw sp
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,a,b⟩ := inA y hy
      rw [← e3,ag.mat]
      exact (not_adj h).mp fun d => no (cl u hu y hy z hz uz a d.symm))
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [← e3,ag.mat]
      exact (adj_iff h).mp (inZ y hy).2)
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,_,b,_,d⟩ := inB y hy
      rw [← e3,ag.mat]
      exact ⟨(not_adj h).mp b,fun e => d (ag.inj e)⟩)
  have few := tight _ _ _ (fits_C ta tz tb) sh
  have c1 := card_idx (q := q) (r := r) (m := m) (c := false) (S := A.image g) (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,a,b⟩ := inA y hy
    refine near h pw ?_ ?_
    · rw [← e1,ag.mat]
      exact (adj_iff h).mp a
    · rw [← e2,ag.mat]
      exact (adj_iff h).mp (cl v hv u hu y hy (Ne.symm b) vu a))
  have c2 := card_idx (q := q) (r := r) (m := m) (c := true) (S := Z.image g) (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,a⟩ := inZ y hy
    refine away h pw ?_ ?_ ?_
    · rw [← e1,ag.mat]
      exact (not_adj h).mp fun d => no (cl u hu y hy z hz uz d a.symm)
    · rw [← e2,ag.mat]
      exact (not_adj h).mp fun d => no' (cl v hv y hy z hz vz d a.symm)
    · rw [← e1]
      exact fun e => zu (ag.inj e ▸ a))
  have c3 := card_idx (q := q) (r := r) (m := m) (c := true) (S := B.image g) (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,a,b,c,d⟩ := inB y hy
    refine away h pw ?_ ?_ ?_
    · rw [← e1,ag.mat]
      exact (not_adj h).mp a
    · rw [← e2,ag.mat]
      exact (not_adj h).mp fun f => a (cl u hu v hv y hy (Ne.symm c) uv f)
    · rw [← e1]
      exact fun e => c (ag.inj e))
  rw [card_image_of_injective _ ag.inj] at c1 c2 c3
  omega

end Copies.Double

#print axioms Copies.Double.clique_fast
#print axioms Copies.Double.cluster_fast
