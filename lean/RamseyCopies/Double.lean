/- The base graph G(q) on 2(q+1) points: the Mathon-Shearer double of the Paley graph, with every antipodal pair joined.
   Points are (x,i) with x in {∞} ∪ F_q and i a sign.  (x,i) stands for the vector (x,1) or (1,0), times a non-square when i
   is true; two points on different lines are joined when their determinant is a square, and the two points of one line are joined.
   What is needed about the squares modulo q is collected in `Facts`; here it is a hypothesis, and Root.lean derives it from
   a short computation for the given q. -/
import RamseyCopies.Copies
import RamseyCopies.SearchOk
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace Copies.Double
open Finset SimpleGraph Search

abbrev W (q : ℕ) := Option (Fin q) × Bool

variable {q : ℕ}

/-- `sq` is the bit mask of the nonzero squares modulo q. -/
def qr (sq : ℕ) (i : Fin q) : Bool := sq.testBit i.val

/-- The colour of two points on the lines x, y whose signs are equal (s = true) or different. -/
def link (sq : ℕ) (x y : Option (Fin q)) (s : Bool) : Bool :=
  match x, y with
  | none, none => !s
  | none, some _ => s
  | some _, none => s
  | some a, some b => if a = b then !s else (qr sq (a-b) == s)

def mat (sq : ℕ) (u v : W q) : Bool := link sq u.1 v.1 (u.2 == v.2)

/-- The base graph. -/
def base (q sq : ℕ) : SimpleGraph (W q) where
  Adj u v := mat sq u v = true ∧ mat sq v u = true
  symm := ⟨fun _ _ h => ⟨h.2,h.1⟩⟩
  loopless := ⟨fun u h => by
    obtain ⟨(_|x),i⟩ := u <;> simp [mat,link] at h⟩

/-- The number of a point. -/
def num (u : W q) : ℕ := (match u.1 with | none => q | some x => x.val) + (if u.2 then q+1 else 0)

/-- x ↦ -1/x. -/
def turn [NeZero q] (x : Fin q) : Fin q := Fin.ofNat q ((q-1) * x.val^(q-2))

abbrev inf (q : ℕ) : W q := (none,false)
abbrev zero (q : ℕ) [NeZero q] : W q := (some 0,false)
abbrev one (q : ℕ) [NeZero q] : W q := (some (Fin.ofNat q 1),true)

/-- What the proofs use for a given prime q = 1 mod 4: `sq` is the mask of the squares, `nu` a non-square,
`p` a prime such that the powers 2^i, i < 6(q+1), are different modulo p. -/
structure Facts (q sq p : ℕ) [NeZero q] (nu : Fin q) : Prop where
  neg : ∀ d : Fin q, qr sq (-d) = qr sq d
  scale : ∀ s d : Fin q, qr sq s = true → qr sq (s*d) = qr sq d ∧ (s*d = 0 → d = 0)
  inv : ∀ t : Fin q, qr sq t = true → ∃ s : Fin q, qr sq s = true ∧ s*t = Fin.ofNat q 1
  twist : ∀ d : Fin q, d ≠ 0 → qr sq (nu*d) = !qr sq d ∧ nu*d ≠ 0
  zero : qr sq (0 : Fin q) = false
  turn1 : ∀ x : Fin q, x ≠ 0 → turn x ≠ 0 ∧ turn (turn x) = x ∧ qr sq (turn x) = qr sq x
  turn2 : ∀ x y : Fin q, x ≠ 0 → y ≠ 0 → x ≠ y →
    qr sq (turn x - turn y) = (qr sq (x-y) ^^ (qr sq x ^^ qr sq y))
  rff : ∀ i j : Bool, ∀ x y : Fin q, (nbr q sq (num (some x,i))).testBit (num (some y,j)) = mat sq (some x,i) (some y,j)
  rfn : ∀ i j : Bool, ∀ x : Fin q, (nbr q sq (num (some x,i))).testBit (num ((none,j) : W q)) = (i == j)
  rnf : ∀ i j : Bool, ∀ y : Fin q, (nbr q sq (num ((none,i) : W q))).testBit (num (some y,j)) = (i == j)
  rnn : ∀ i j : Bool, (nbr q sq (num ((none,i) : W q))).testBit (num ((none,j) : W q)) = !(i == j)
  log : ∀ i < 3*(2*(q+1)), dlog p (2^i % p) p 0 1 = i
  st0 : ∀ u : W q, mat sq (inf q) u = true → mat sq (Double.zero q) u = true → mat sq (one q) u = false →
    (start q sq).testBit (num u) = true
  st1 : ∀ u : W q, mat sq (inf q) u = false → mat sq (Double.zero q) u = false → mat sq (one q) u = true →
    (start q sq).testBit (2*(q+1) + num u) = true
  st2 : ∀ u : W q, mat sq (inf q) u = false → mat sq (Double.zero q) u = false → mat sq (one q) u = false →
    u ≠ inf q → u ≠ Double.zero q → u ≠ one q → (start q sq).testBit (2*(2*(q+1)) + num u) = true
  stK : ∀ u : W q, mat sq (inf q) u = true → mat sq (Double.zero q) u = true → (startK q sq).testBit (num u) = true

variable [NeZero q] {sq p : ℕ} {nu : Fin q}

/-! ### Adjacency -/

theorem mat_symm (h : Facts q sq p nu) (u v : W q) : mat sq u v = mat sq v u := by
  obtain ⟨(_|x),i⟩ := u <;> obtain ⟨(_|y),j⟩ := v
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> rfl
  · have e : (i == j) = (j == i) := by cases i <;> cases j <;> rfl
    have r : qr sq (x-y) = qr sq (y-x) := by rw [← h.neg (x-y),neg_sub]
    simp only [mat,link,e,r,eq_comm (a := x)]

theorem adj_iff (h : Facts q sq p nu) {u v : W q} : (base q sq).Adj u v ↔ mat sq u v = true :=
  ⟨fun a => a.1,fun a => ⟨a,mat_symm h u v ▸ a⟩⟩

theorem not_adj (h : Facts q sq p nu) {u v : W q} : ¬(base q sq).Adj u v ↔ mat sq u v = false := by
  rw [adj_iff h,Bool.not_eq_true]

omit [NeZero q] in
theorem link_not {x y : Option (Fin q)} (ne : x ≠ y) (s : Bool) : link sq x y (!s) = !link sq x y s := by
  obtain _|x := x <;> obtain _|y := y
  · exact (ne rfl).elim
  · rfl
  · rfl
  · have : x ≠ y := fun e => ne (by rw [e])
    simp only [link,this,ite_false]
    cases qr sq (x-y) <;> cases s <;> rfl

omit [NeZero q] in
/-- Two points of one line are joined. -/
theorem same_line {u v : W q} (ne : u ≠ v) (e : u.1 = v.1) : mat sq u v = true := by
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  change x = y at e
  subst e
  have : i ≠ j := fun e => ne (by rw [e])
  obtain _|x := x <;> cases i <;> cases j <;> simp_all [mat,link]

omit [NeZero q] in
/-- A point of another line is joined to exactly one of two points of a line. -/
theorem other_line {x u v : W q} (ne : u ≠ v) (e : u.1 = v.1) (d : x.1 ≠ u.1) :
    mat sq x v = !mat sq x u := by
  obtain ⟨y,i⟩ := u
  obtain ⟨z,j⟩ := v
  obtain ⟨x,k⟩ := x
  change y = z at e
  subst e
  change x ≠ y at d
  have : i ≠ j := fun e => ne (by rw [e])
  have s : (k == j) = !(k == i) := by cases i <;> cases j <;> cases k <;> simp_all
  change link sq x y (k == j) = !link sq x y (k == i)
  rw [s,link_not d]

omit [NeZero q] in
/-- Three points on one line do not exist. -/
theorem third {u v w : W q} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (e : u.1 = v.1) : w.1 ≠ u.1 := by
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  obtain ⟨z,k⟩ := w
  change x = y at e
  subst e
  rintro (f : z = x)
  subst f
  cases i <;> cases j <;> cases k <;> simp_all

/-- All points on different lines. -/
def Thin (S : Finset (W q)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.1 ≠ v.1

/-- A disjoint union of cliques with at least three points contains no antipodal pair. -/
theorem cluster_thin (h : Facts q sq p nu) {S : Finset (W q)} (cl : Cluster (base q sq) S) (big : 2 < S.card) :
    Thin S := by
  intro u hu v hv ne e
  obtain ⟨w,hw,no⟩ : ∃ w ∈ S, w ∉ ({u,v} : Finset (W q)) := by
    by_contra! all
    have := card_le_card (show S ⊆ {u,v} from all)
    have := card_le_two (a := u) (b := v)
    omega
  simp only [mem_insert,mem_singleton,not_or] at no
  have d := third (Ne.symm no.1 |> fun _ => ne) (Ne.symm no.1) (Ne.symm no.2) e
  have uv : (base q sq).Adj u v := (adj_iff h).mpr (same_line ne e)
  have opp := other_line (sq := sq) ne e d
  cases c : mat sq w u
  · rw [c] at opp
    have a := cl w hw v hv u hu no.1 ((adj_iff h).mpr opp) uv.symm
    rw [adj_iff h,c] at a
    cases a
  · rw [c] at opp
    have a := cl w hw u hu v hv no.2 ((adj_iff h).mpr c) uv
    rw [adj_iff h,opp] at a
    cases a

/-! ### The map that exchanges the colours -/

def swapMap (nu : Fin q) (u : W q) : W q :=
  match u.1 with
  | none => (none,!u.2)
  | some x => (some (nu*x),u.2)

theorem swap_mat (h : Facts q sq p nu) {u v : W q} (ne : u.1 ≠ v.1) :
    mat sq (swapMap nu u) (swapMap nu v) = !mat sq u v := by
  obtain ⟨(_|x),i⟩ := u <;> obtain ⟨(_|y),j⟩ := v
  · exact (ne rfl).elim
  · cases i <;> cases j <;> rfl
  · cases i <;> cases j <;> rfl
  · have d : x ≠ y := fun e => ne (by change some x = some y; rw [e])
    have t := h.twist (x-y) (sub_ne_zero.mpr d)
    rw [mul_sub] at t
    have d' : nu*x ≠ nu*y := sub_ne_zero.mp t.2
    simp only [mat,swapMap,link,d,d',ite_false,t.1]
    cases qr sq (x-y) <;> cases (i == j) <;> rfl

theorem swap_inj (h : Facts q sq p nu) : Function.Injective (swapMap nu) := by
  rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ e
  · simpa [swapMap] using e
  · simp [swapMap] at e
  · simp [swapMap] at e
  · simp only [swapMap,Prod.mk.injEq,Option.some.injEq] at e
    have : x = y := by
      by_contra d
      have t := (h.twist (x-y) (sub_ne_zero.mpr d)).2
      rw [mul_sub] at t
      exact sub_ne_zero.mp t e.1
    rw [this,e.2]

omit [NeZero q] in
theorem swap_line {u v : W q} (e : (swapMap nu u).1 ≠ (swapMap nu v).1) : u.1 ≠ v.1 := by
  intro f
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  change x = y at f
  subst f
  obtain _|x := x <;> exact e rfl

/-- The image of a complete multipartite set without antipodal pairs is a disjoint union of cliques. -/
theorem multi_swap (h : Facts q sq p nu) {S : Finset (W q)} (thin : Thin S) (mu : Multi (base q sq) S) :
    Cluster (base q sq) (S.image (swapMap nu)) := by
  intro x hx y hy z hz ne a b
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have uv := thin u hu v hv fun e => a.ne (by rw [e])
  have vw := thin v hv w hw fun e => b.ne (by rw [e])
  have uw := thin u hu w hw fun e => ne (by rw [e])
  rw [adj_iff h,swap_mat h uv,Bool.not_eq_true',← not_adj h] at a
  rw [adj_iff h,swap_mat h vw,Bool.not_eq_true',← not_adj h] at b
  rw [adj_iff h,swap_mat h uw,Bool.not_eq_true',← not_adj h]
  exact mu u hu v hv w hw a b

/-- The image of an independent set is a clique. -/
theorem indep_swap (h : Facts q sq p nu) {S : Finset (W q)}
    (ind : ∀ u ∈ S, ∀ v ∈ S, ¬(base q sq).Adj u v) :
    ∀ x ∈ S.image (swapMap nu), ∀ y ∈ S.image (swapMap nu), x ≠ y → (base q sq).Adj x y := by
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have d : u ≠ v := fun e => ne (by rw [e])
  have l : u.1 ≠ v.1 := fun e => ind u hu v hv ((adj_iff h).mpr (same_line d e))
  rw [adj_iff h,swap_mat h l,Bool.not_eq_true',← not_adj h]
  exact ind u hu v hv

/-! ### Automorphisms -/

structure Auto (sq : ℕ) (g : W q → W q) : Prop where
  inj : Function.Injective g
  mat : ∀ u v, mat sq (g u) (g v) = mat sq u v
  line : ∀ u v, (g u).1 = (g v).1 → u.1 = v.1

omit [NeZero q] in
theorem Auto.id : Auto sq (fun u : W q => u) := ⟨fun _ _ e => e,fun _ _ => rfl,fun _ _ e => e⟩

omit [NeZero q] in
theorem Auto.comp {f g : W q → W q} (a : Auto sq f) (b : Auto sq g) : Auto sq (fun u => f (g u)) :=
  ⟨fun _ _ e => b.inj (a.inj e),fun u v => (a.mat _ _).trans (b.mat u v),fun _ _ e => b.line _ _ (a.line _ _ e)⟩

omit [NeZero q] in
theorem auto_sign : Auto sq (fun u : W q => (u.1,!u.2)) := by
  refine ⟨?_,?_,fun _ _ e => e⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    simpa using e
  · rintro ⟨x,i⟩ ⟨y,j⟩
    have : ((!i) == (!j)) = (i == j) := by cases i <;> cases j <;> rfl
    simp only [mat,this]

theorem auto_shift (b : Fin q) : Auto sq (fun u : W q => (u.1.map (· - b),u.2)) := by
  refine ⟨?_,?_,fun _ _ e => Option.map_injective sub_left_injective e⟩
  · rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ e <;> simp at e ⊢
    · exact e
    · exact e
  · rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩
    · rfl
    · rfl
    · rfl
    · simp only [mat,link,Option.map_some,sub_sub_sub_cancel_right,sub_left_inj]

theorem auto_scale (h : Facts q sq p nu) {s : Fin q} (hs : qr sq s = true) :
    Auto sq (fun u : W q => (u.1.map (s * ·),u.2)) := by
  have inj : ∀ x y : Fin q, s*x = s*y ↔ x = y := by
    intro x y
    constructor
    · intro e
      have := (h.scale s (x-y) hs).2 (by rw [mul_sub,e,sub_self])
      exact sub_eq_zero.mp this
    · exact fun e => by rw [e]
  refine ⟨?_,?_,fun _ _ e => Option.map_injective (fun x y f => (inj x y).mp f) e⟩
  · rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ e <;> simp [inj] at e ⊢
    · exact e
    · exact e
  · rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩
    · rfl
    · rfl
    · rfl
    · simp only [mat,link,Option.map_some,← mul_sub,(h.scale s (x-y) hs).1,inj]

/-- (x,1) ↦ (1,-x): the points ∞ and 0 are exchanged. -/
def turnMap (sq : ℕ) (u : W q) : W q :=
  match u.1 with
  | none => (some 0,u.2)
  | some x => if x = 0 then (none,u.2) else (some (turn x),u.2 ^^ !qr sq x)

theorem auto_turn (h : Facts q sq p nu) : Auto sq (turnMap sq : W q → W q) := by
  have two : ∀ u : W q, turnMap sq (turnMap sq u) = u := by
    rintro ⟨(_|x),i⟩
    · simp [turnMap]
    · by_cases z : x = 0
      · simp [turnMap,z]
      · obtain ⟨a,b,c⟩ := h.turn1 x z
        simp only [turnMap,z,ite_false,a,b,c]
        cases i <;> cases qr sq x <;> rfl
  have only : ∀ a b : W q, a.1 = b.1 → (turnMap sq a).1 = (turnMap sq b).1 := by
    rintro ⟨x,i⟩ ⟨y,j⟩ (e : x = y)
    subst e
    obtain _|x := x
    · rfl
    · by_cases z : x = 0 <;> simp [turnMap,z]
  refine ⟨Function.LeftInverse.injective two,?_,fun u v e => ?_⟩
  rotate_left
  · have := only _ _ e
    rwa [two,two] at this
  · have zz : ∀ (i j k l : Bool), ((i ^^ k) == (j ^^ l)) = ((i == j) ^^ (k ^^ l)) := by decide
    have zs : ∀ y : Fin q, qr sq (0 - y) = qr sq y := fun y => by rw [zero_sub,h.neg]
    rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩
    · simp [turnMap,mat,link]
    · by_cases z : y = 0
      · simp [turnMap,mat,link,z]
      · obtain ⟨a,b,c⟩ := h.turn1 y z
        simp only [turnMap,mat,link,z,ite_false,Ne.symm a,zs,c]
        cases i <;> cases j <;> cases qr sq y <;> rfl
    · by_cases z : x = 0
      · simp [turnMap,mat,link,z]
      · obtain ⟨a,b,c⟩ := h.turn1 x z
        simp only [turnMap,mat,link,z,ite_false,a,sub_zero,c]
        cases i <;> cases j <;> cases qr sq x <;> rfl
    · by_cases z : x = 0
      · by_cases w : y = 0
        · simp [turnMap,mat,link,z,w]
        · subst z
          simp only [turnMap,mat,link,w,ite_true,ite_false,Ne.symm w,zs]
          cases i <;> cases j <;> cases qr sq y <;> rfl
      · by_cases w : y = 0
        · subst w
          simp only [turnMap,mat,link,z,ite_true,ite_false,sub_zero]
          cases i <;> cases j <;> cases qr sq x <;> rfl
        · by_cases e : x = y
          · subst e
            simp only [turnMap,mat,link,z,ite_true,ite_false,zz]
            cases i <;> cases j <;> cases qr sq x <;> rfl
          · have ne : turn x ≠ turn y := by
              intro f
              have := (h.turn1 x z).2.1
              rw [f,(h.turn1 y w).2.1] at this
              exact e this.symm
            simp only [turnMap,mat,link,z,w,e,ne,ite_false,zz,h.turn2 x y z w e]
            cases i <;> cases j <;> cases qr sq x <;> cases qr sq y <;> cases qr sq (x-y) <;> rfl

/-- Any point can be moved to ∞. -/
theorem to_inf (h : Facts q sq p nu) (u : W q) : ∃ g, Auto sq g ∧ g u = inf q := by
  have sign : ∀ i : Bool, ∃ g : W q → W q, Auto sq g ∧ g (none,i) = inf q := by
    intro i
    cases i
    · exact ⟨_,Auto.id,rfl⟩
    · exact ⟨_,auto_sign,rfl⟩
  obtain ⟨(_|x),i⟩ := u
  · exact sign i
  · obtain ⟨g,a,b⟩ := sign i
    refine ⟨_,a.comp ((auto_turn h).comp (auto_shift x)),?_⟩
    simp only [Option.map_some,sub_self,turnMap,ite_true]
    exact b

/-- Two joined points on different lines can be moved to ∞ and 0. -/
theorem to_pair (h : Facts q sq p nu) {u v : W q} (a : mat sq u v = true) (l : u.1 ≠ v.1) :
    ∃ g, Auto sq g ∧ g u = inf q ∧ g v = zero q := by
  obtain ⟨g,ag,e⟩ := to_inf h u
  have b := ag.mat u v
  rw [e,a] at b
  have ne : (g v).1 ≠ none := fun c => l (ag.line u v (by rw [c,e]))
  rcases hv : g v with ⟨x,i⟩
  rw [hv] at b ne
  obtain _|x := x
  · exact (ne rfl).elim
  have i0 : i = false := by cases i <;> simp [mat,link] at b ⊢
  subst i0
  refine ⟨_,(auto_shift x).comp ag,?_,?_⟩
  · change ((g u).1.map (· - x),(g u).2) = _
    rw [e]
    rfl
  · change ((g v).1.map (· - x),(g v).2) = _
    rw [hv]
    simp

/-- A third point, joined to neither of them, can be moved to (1,true) at the same time. -/
theorem to_triple (h : Facts q sq p nu) {u v w : W q} (a : mat sq u v = true) (l : u.1 ≠ v.1)
    (uw : u ≠ w) (vw : v ≠ w) (b : mat sq u w = false) (c : mat sq v w = false) :
    ∃ g, Auto sq g ∧ g u = inf q ∧ g v = zero q ∧ g w = one q := by
  obtain ⟨g,ag,e1,e2⟩ := to_pair h a l
  have b' := ag.mat u w
  have c' := ag.mat v w
  have n1 : g w ≠ g u := fun e => uw (ag.inj e).symm
  have n2 : g w ≠ g v := fun e => vw (ag.inj e).symm
  rw [e1,b] at b'
  rw [e2,c] at c'
  rw [e1] at n1
  rw [e2] at n2
  rcases hw : g w with ⟨x,i⟩
  rw [hw] at b' c' n1 n2
  obtain _|x := x
  · cases i
    · exact (n1 rfl).elim
    · simp [mat,link] at b'
  have i1 : i = true := by cases i <;> simp [mat,link] at b' ⊢
  subst i1
  have x0 : x ≠ 0 := by
    rintro rfl
    simp [mat,link] at c'
  have r : qr sq x = true := by
    simp only [mat,link,Ne.symm x0,ite_false] at c'
    rw [zero_sub,h.neg] at c'
    cases d : qr sq x
    · rw [d] at c'
      cases c'
    · rfl
  obtain ⟨s,hs,e⟩ := h.inv x r
  refine ⟨_,(auto_scale h hs).comp ag,?_,?_,?_⟩
  · change ((g u).1.map (s * ·),(g u).2) = _
    rw [e1]
    rfl
  · change ((g v).1.map (s * ·),(g v).2) = _
    rw [e2]
    simp
  · change ((g w).1.map (s * ·),(g w).2) = _
    rw [hw]
    simp [e]

end Copies.Double
