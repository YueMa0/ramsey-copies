/- The nonzero squares modulo a prime q = 1 mod 4 are the powers h^j, j < N = (q-1)/2, of the square h of a primitive root, and
   h^i - h^j is a square exactly when i - j belongs modulo N to J = {j : h^j - 1 is a square}.
   `Pair`: a clique A and a set B of squares such that all differences x - y with x ∈ A, y ∈ B are squares and 1 ∈ B; together with
   ∞ and 0 these are the disjoint unions of cliques in the base graph (Shape.lean).  Three kinds of maps keep such pairs. -/
import RamseyCopies.Root
import RamseyCopies.Parts

namespace Copies.Wheel
open Finset Search Copies.Double
open scoped Fin.CommRing

variable {q : ℕ} [NeZero q] {sq p g h N d : ℕ} {nu : Fin q}

/-- h^j modulo q. -/
def pt (q h : ℕ) [NeZero q] (j : ℕ) : Fin q := Fin.ofNat q (h^j)

/-- 1/x -/
def rcp (x : Fin q) : Fin q := -turn x

/-- What is used about the powers of h. -/
structure Circle (q sq h N : ℕ) [NeZero q] : Prop where
  pos : 0 < N
  all : ∀ x : Fin q, qr sq x = true → ∃ j < N, pt q h j = x
  sqr : ∀ j, qr sq (pt q h j) = true
  per : pt q h N = 1
  rcp : ∀ x : Fin q, x ≠ 0 → rcp x * x = 1

theorem circle_of_small (s : Small q sq p g nu) : Circle q sq (g*g) ((q-1)/2) where
  pos := by
    have := s.two
    have := s.even
    omega
  all x hx := by
    have ne : x ≠ 0 := fun e => by rw [e,s_zero s] at hx; cases hx
    obtain ⟨k,lt,e⟩ := s.onto x ne
    have b := (powers s k).2
    rw [e] at b
    have c : (k % 2 == 0) = true := by rw [← b]; exact hx
    have c : k % 2 = 0 := by simpa using c
    have := s.even
    refine ⟨k/2,by omega,Fin.ext ?_⟩
    change (g*g)^(k/2) % q = x.val
    rw [← e,← pow_two,← pow_mul,show 2*(k/2) = k by omega]
  sqr j := by
    have := (powers s (2*j)).2
    rw [pow_mul,pow_two] at this
    exact this.trans (by simp)
  per := by
    apply Fin.ext
    change (g*g)^((q-1)/2) % q = 1 % q
    have := s.even
    rw [← pow_two,← pow_mul,show 2*((q-1)/2) = q-1 by omega,s.per,Nat.mod_eq_of_lt (show 1 < q by have := s.two; omega)]
  rcp x hx := by
    have : turn x * x = -1 := s.turn3 x hx
    change -turn x * x = 1
    rw [neg_mul,this,neg_neg]

theorem pt_mul (i j : ℕ) : pt q h i * pt q h j = pt q h (i+j) := by
  apply Fin.ext
  rw [Fin.val_mul]
  change (h^i % q) * (h^j % q) % q = h^(i+j) % q
  rw [pow_add,← Nat.mul_mod]

theorem pt_zero : pt q h 0 = 1 := by
  apply Fin.ext
  change h^0 % q = 1 % q
  rw [pow_zero]

theorem Circle.mod (c : Circle q sq h N) (n : ℕ) : pt q h (n % N) = pt q h n := by
  have pw : ∀ m, pt q h (N*m) = 1 := by
    intro m
    induction m with
    | zero => exact pt_zero
    | succ m ih => rw [Nat.mul_succ,← pt_mul,ih,c.per,one_mul]
  conv_rhs => rw [← Nat.div_add_mod n N,← pt_mul,pw,one_mul]

/-- The differences of the squares that differ from 1 by a square. -/
def Js (q sq h N : ℕ) [NeZero q] : Finset ℕ := (range N).filter fun j => qr sq (pt q h j - 1) = true

theorem Circle.near (c : Circle q sq h N) (F : Facts q sq p nu) {a b : ℕ} (ha : a < N) (hb : b < N) :
    b ∈ spin N a (Js q sq h N) ↔ qr sq (pt q h b - pt q h a) = true := by
  rw [mem_spin (J := Js q sq h N) (filter_subset _ _) ha hb]
  have e : pt q h ((b+(N-a)) % N) * pt q h a = pt q h b := by
    rw [c.mod,pt_mul,show b+(N-a)+a = b+N*1 by omega,← c.mod,Nat.add_mul_mod_self_left,c.mod]
  have f : pt q h b - pt q h a = pt q h a * (pt q h ((b+(N-a)) % N) - 1) := by rw [← e]; ring
  rw [f,(F.scale _ _ (c.sqr a)).1]
  constructor
  · exact fun m => (mem_filter.mp m).2
  · exact fun m => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ c.pos),m⟩

theorem Circle.ctx (c : Circle q sq h N) (F : Facts q sq p nu) (two : 2 ≤ d) (room : 2*N < 2^d-1) : Ctx d N (Js q sq h N) where
  two := two
  pos := c.pos
  room := room
  sub := filter_subset _ _
  sym a ha b hb m := by
    rw [c.near F ha hb] at m
    rw [c.near F hb ha,← F.neg,neg_sub]
    exact m

/-! ### Pairs of sets of squares -/

/-- A clique A and a set B with 1 ∈ B; all differences between A and B are squares. -/
structure Pair (sq : ℕ) (A B : Finset (Fin q)) : Prop where
  a1 : ∀ x ∈ A, qr sq x = true
  b1 : ∀ y ∈ B, qr sq y = true
  one : 1 ∈ B
  aa : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true
  ab : ∀ x ∈ A, ∀ y ∈ B, qr sq (x-y) = true

/-- φ keeps the relation "the difference is a square" on B. -/
def Same (sq : ℕ) (φ : Fin q → Fin q) (B : Finset (Fin q)) : Prop :=
  (∀ x ∈ B, ∀ y ∈ B, qr sq (φ x - φ y) = qr sq (x-y)) ∧ ∀ x ∈ B, ∀ y ∈ B, φ x = φ y → x = y

/-- The property Bp of B is kept by the maps with φ(1) = 1. -/
def Keep (sq : ℕ) (Bp : Finset (Fin q) → Prop) : Prop :=
  ∀ (φ : Fin q → Fin q) (B : Finset (Fin q)), Same sq φ B → 1 ∈ B → φ 1 = 1 → Bp B → Bp (B.image φ)

theorem sym_sq (F : Facts q sq p nu) (x y : Fin q) : qr sq (x-y) = qr sq (y-x) := by rw [← F.neg,neg_sub]

/-- The inverse of a square is a square. -/
theorem inv_sq (F : Facts q sq p nu) {s t : Fin q} (ht : qr sq t = true) (e : s*t = 1) : qr sq s = true := by
  obtain ⟨r,hr,f⟩ := F.inv t ht
  have f : r*t = 1 := f
  have : s = r := by
    calc s = s*(r*t) := by rw [f,mul_one]
      _ = (s*t)*r := by ring
      _ = r := by rw [e,one_mul]
  rwa [this]

theorem scale_inj {s t : Fin q} (e : s*t = 1) {x y : Fin q} (f : s*x = s*y) : x = y := by
  calc x = (s*t)*x := by rw [e,one_mul]
    _ = t*(s*x) := by ring
    _ = t*(s*y) := by rw [f]
    _ = (s*t)*y := by ring
    _ = y := by rw [e,one_mul]

/-- x ↦ s x with s y = 1 for a point y of B. -/
theorem Pair.scale (F : Facts q sq p nu) {A B : Finset (Fin q)} (P : Pair sq A B) {y s : Fin q} (hy : y ∈ B) (e : s*y = 1) :
    Pair sq (A.image (s * ·)) (B.image (s * ·)) ∧ Same sq (s * ·) B ∧ (A.image (s * ·)).card = A.card ∧ (B.image (s * ·)).card = B.card := by
  have hs := inv_sq F (P.b1 y hy) e
  have dif : ∀ x z : Fin q, qr sq (s*x - s*z) = qr sq (x-z) := fun x z => by rw [← mul_sub,(F.scale s (x-z) hs).1]
  have val : ∀ x : Fin q, qr sq (s*x) = qr sq x := fun x => (F.scale s x hs).1
  refine ⟨⟨?_,?_,mem_image.mpr ⟨y,hy,e⟩,?_,?_⟩,⟨fun x _ z _ => dif x z,fun x _ z _ f => scale_inj e f⟩,?_,?_⟩
  · intro x hx
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (val x).trans (P.a1 x hx)
  · intro x hx
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (val x).trans (P.b1 x hx)
  · intro x hx z hz ne
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    replace hz := mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := hz
    exact (dif x z).trans (P.aa x hx z hz fun f => ne (by rw [f]))
  · intro x hx z hz
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    replace hz := mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := hz
    exact (dif x z).trans (P.ab x hx z hz)
  · exact card_image_of_injective _ fun x z f => scale_inj e f
  · exact card_image_of_injective _ fun x z f => scale_inj e f

/-- x ↦ 1/x -/
theorem Pair.turn (F : Facts q sq p nu) {A B : Finset (Fin q)} (P : Pair sq A B) : ∃ v : Fin q → Fin q,
    (∀ x, qr sq x = true → v x * x = 1) ∧ Pair sq (A.image v) (B.image v) ∧ Same sq v B ∧ v 1 = 1 ∧ (A.image v).card = A.card ∧
      (B.image v).card = B.card := by
  have ex : ∀ x : Fin q, ∃ y : Fin q, qr sq x = true → qr sq y = true ∧ y*x = 1 := by
    intro x
    by_cases c : qr sq x = true
    · obtain ⟨y,a,b⟩ := F.inv x c
      exact ⟨y,fun _ => ⟨a,b⟩⟩
    · exact ⟨0,fun a => (c a).elim⟩
  choose v hv using ex
  have dif : ∀ x y : Fin q, qr sq x = true → qr sq y = true → qr sq (v x - v y) = qr sq (x-y) := by
    intro x y hx hy
    obtain ⟨a,b⟩ := hv x hx
    obtain ⟨a',b'⟩ := hv y hy
    have : v x - v y = v x * (v y * (y-x)) := by
      calc v x - v y = v x * (v y * y) - v y * (v x * x) := by rw [b,b',mul_one,mul_one]
        _ = _ := by ring
    rw [this,(F.scale _ _ a).1,(F.scale _ _ a').1,sym_sq F]
  have inj : ∀ x y : Fin q, qr sq x = true → qr sq y = true → v x = v y → x = y := by
    intro x y hx hy e
    calc x = x*(v y*y) := by rw [(hv y hy).2,mul_one]
      _ = (v x*x)*y := by rw [← e]; ring
      _ = y := by rw [(hv x hx).2,one_mul]
  have v1 : v 1 = 1 := by simpa using (hv 1 (P.b1 1 P.one)).2
  refine ⟨v,fun x hx => (hv x hx).2,⟨?_,?_,mem_image.mpr ⟨1,P.one,v1⟩,?_,?_⟩,
    ⟨fun x hx y hy => dif x y (P.b1 x hx) (P.b1 y hy),fun x hx y hy => inj x y (P.b1 x hx) (P.b1 y hy)⟩,v1,?_,?_⟩
  · intro x hx
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (hv x (P.a1 x hx)).1
  · intro x hx
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (hv x (P.b1 x hx)).1
  · intro x hx z hz ne
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    replace hz := mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := hz
    exact (dif x z (P.a1 x hx) (P.a1 z hz)).trans (P.aa x hx z hz fun f => ne (by rw [f]))
  · intro x hx z hz
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    replace hz := mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := hz
    exact (dif x z (P.a1 x hx) (P.b1 z hz)).trans (P.ab x hx z hz)
  · exact card_image_of_injOn fun x hx y hy => inj x y (P.a1 x hx) (P.a1 y hy)
  · exact card_image_of_injOn fun x hx y hy => inj x y (P.b1 x hx) (P.b1 y hy)

/-- x ↦ s (x - a) with s (1 - a) = 1: the point a goes to 0, and the image of 0 takes its place in A. -/
theorem Pair.shift (F : Facts q sq p nu) {A B : Finset (Fin q)} (P : Pair sq A B) {a s : Fin q} (ha : a ∈ A) (e : s*(1-a) = 1) :
    Pair sq (insert (s*(0-a)) ((A.erase a).image fun x => s*(x-a))) (B.image fun x => s*(x-a)) ∧ Same sq (fun x => s*(x-a)) B ∧
      (insert (s*(0-a)) ((A.erase a).image fun x => s*(x-a))).card = A.card ∧ (B.image fun x => s*(x-a)).card = B.card := by
  have hs := inv_sq F (by rw [sym_sq F]; exact P.ab a ha 1 P.one) e
  have dif : ∀ x z : Fin q, qr sq (s*(x-a) - s*(z-a)) = qr sq (x-z) := fun x z => by
    rw [← mul_sub,sub_sub_sub_cancel_right,(F.scale s (x-z) hs).1]
  have val : ∀ x : Fin q, qr sq (s*(x-a)) = qr sq (x-a) := fun x => (F.scale s (x-a) hs).1
  have inj : ∀ x z : Fin q, s*(x-a) = s*(z-a) → x = z := fun x z f => sub_left_injective (scale_inj e f)
  have zero : ∀ x : Fin q, qr sq (0-x) = qr sq x := fun x => by rw [zero_sub,F.neg]
  have no : ∀ x ∈ A, x ≠ 0 := fun x hx z => by
    have := P.a1 x hx
    rw [z,F.zero] at this
    cases this
  refine ⟨⟨?_,?_,mem_image.mpr ⟨1,P.one,e⟩,?_,?_⟩,⟨fun x _ z _ => dif x z,fun x _ z _ => inj x z⟩,?_,?_⟩
  · intro x hx
    replace hx := mem_insert.mp hx
    rcases hx with f|hx
    · rw [f,val,zero]
      exact P.a1 a ha
    · replace hx := mem_image.mp hx
      obtain ⟨x,hx,rfl⟩ := hx
      exact (val x).trans (P.aa x (mem_of_mem_erase hx) a ha (ne_of_mem_erase hx))
  · intro x hx
    replace hx := mem_image.mp hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact (val x).trans ((sym_sq F x a).trans (P.ab a ha x hx))
  · intro x hx z hz ne
    replace hx := mem_insert.mp hx
    replace hz := mem_insert.mp hz
    rcases hx with f|hx <;> rcases hz with f'|hz
    · exact (ne (f.trans f'.symm)).elim
    · replace hz := mem_image.mp hz
      obtain ⟨z,hz,rfl⟩ := hz
      rw [f,dif,zero]
      exact P.a1 z (mem_of_mem_erase hz)
    · replace hx := mem_image.mp hx
      obtain ⟨x,hx,rfl⟩ := hx
      rw [f',dif,sub_zero]
      exact P.a1 x (mem_of_mem_erase hx)
    · replace hx := mem_image.mp hx
      obtain ⟨x,hx,rfl⟩ := hx
      replace hz := mem_image.mp hz
      obtain ⟨z,hz,rfl⟩ := hz
      exact (dif x z).trans (P.aa x (mem_of_mem_erase hx) z (mem_of_mem_erase hz) fun f => ne (by rw [f]))
  · intro x hx z hz
    replace hz := mem_image.mp hz
    obtain ⟨z,hz,rfl⟩ := hz
    replace hx := mem_insert.mp hx
    rcases hx with f|hx
    · rw [f,dif,zero]
      exact P.b1 z hz
    · replace hx := mem_image.mp hx
      obtain ⟨x,hx,rfl⟩ := hx
      exact (dif x z).trans (P.ab x (mem_of_mem_erase hx) z hz)
  · rw [card_insert_of_notMem,card_image_of_injective _ fun x z f => inj x z f,card_erase_of_mem ha]
    · have := card_pos.mpr ⟨a,ha⟩
      omega
    · intro m
      obtain ⟨x,hx,f⟩ := mem_image.mp m
      exact no x (mem_of_mem_erase hx) (inj x 0 f)
  · exact card_image_of_injective _ fun x z f => inj x z f

/-! ### The points that occur in A -/

/-- x belongs to the set A of some pair with at least n points whose second set has the property Bp. -/
def Hit (sq : ℕ) (Bp : Finset (Fin q) → Prop) (n : ℕ) (x : Fin q) : Prop :=
  ∃ A B, Pair sq A B ∧ Bp B ∧ n ≤ A.card + B.card ∧ x ∈ A

variable {Bp : Finset (Fin q) → Prop} {n : ℕ}

theorem Hit.turn (F : Facts q sq p nu) (K : Keep sq Bp) {x y : Fin q} (H : Hit sq Bp n x) (e : y*x = 1) : Hit sq Bp n y := by
  obtain ⟨A,B,P,b,le,hx⟩ := H
  obtain ⟨v,v1,P',s,v2,c1,c2⟩ := P.turn F
  refine ⟨_,_,P',K v B s P.one v2 b,by omega,mem_image.mpr ⟨x,hx,?_⟩⟩
  calc v x = v x*(y*x) := by rw [e,mul_one]
    _ = (v x*x)*y := by ring
    _ = y := by rw [v1 x (P.a1 x hx),one_mul]

theorem Hit.shift (F : Facts q sq p nu) (K : Keep sq Bp) {a s : Fin q} (H : Hit sq Bp n a) (e : s*(1-a) = 1) : Hit sq Bp n (s*(0-a)) := by
  obtain ⟨A,B,P,b,le,ha⟩ := H
  obtain ⟨P',s',c1,c2⟩ := P.shift F ha e
  exact ⟨_,_,P',K _ B s' P.one e b,by omega,mem_insert_self _ _⟩

theorem hit_two (F : Facts q sq p nu) (K : Keep sq Bp) {A B : Finset (Fin q)} (P : Pair sq A B) (b : Bp B) (le : n ≤ A.card + B.card)
    {a x s : Fin q} (ha : a ∈ A) (hx : x ∈ A) (ne : x ≠ a) (e : s*(1-a) = 1) : Hit sq Bp n (s*(x-a)) := by
  obtain ⟨P',s',c1,c2⟩ := P.shift F ha e
  exact ⟨_,_,P',K _ B s' P.one e b,by omega,mem_insert_of_mem (mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,hx⟩,rfl⟩)⟩

theorem hit_three (F : Facts q sq p nu) (K : Keep sq Bp) {A B : Finset (Fin q)} (P : Pair sq A B) (b : Bp B) (le : n ≤ A.card + B.card)
    {a x a' x' s : Fin q} (ha : a ∈ A) (hx : x ∈ A) (ne : x ≠ a) (ea : a'*a = 1) (ex : x'*x = 1) (e : s*(1-a') = 1) :
    Hit sq Bp n (s*(x'-a')) := by
  obtain ⟨v,v1,P',s',v2,c1,c2⟩ := P.turn F
  have eq : ∀ {y y' : Fin q}, y ∈ A → y'*y = 1 → v y = y' := by
    intro y y' hy ey
    calc v y = v y*(y'*y) := by rw [ey,mul_one]
      _ = (v y*y)*y' := by ring
      _ = y' := by rw [v1 y (P.a1 y hy),one_mul]
  refine hit_two F K P' (K v B s' P.one v2 b) (by omega) (mem_image.mpr ⟨a,ha,eq ha ea⟩) (mem_image.mpr ⟨x,hx,eq hx ex⟩) ?_ e
  intro f
  refine ne (?_ : x = a)
  calc x = (a'*a)*x := by rw [ea,one_mul]
    _ = (x'*x)*a := by rw [f]; ring
    _ = a := by rw [ex,one_mul]

theorem hit_div (F : Facts q sq p nu) (K : ∀ (φ : Fin q → Fin q) (B : Finset (Fin q)), Same sq φ B → Bp B → Bp (B.image φ))
    {A B : Finset (Fin q)} (P : Pair sq A B) (b : Bp B) (le : n ≤ A.card + B.card)
    {x y s : Fin q} (hx : x ∈ A) (hy : y ∈ B) (e : s*y = 1) : Hit sq Bp n (s*x) := by
  obtain ⟨P',s',c1,c2⟩ := P.scale F hy e
  exact ⟨_,_,P',K _ B s' b,by omega,mem_image.mpr ⟨x,hx,rfl⟩⟩

end Copies.Wheel
