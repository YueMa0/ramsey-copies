/- The base numbers of G(q) from two kernel searches: w = clique number, c = largest induced disjoint union of cliques.
   F ≤ max(2w,c) and e ≤ max(w-1,c-3) follow by hand.  (Excess.lean has a sharper bound for e.) -/
import RamseyCopies.Double

namespace Copies.Double
open Finset SimpleGraph Search

variable {q : ℕ} [NeZero q] {sq p : ℕ} {nu : Fin q}

/-! ### The masks -/

omit [NeZero q] in
theorem num_lt (u : W q) : num u < 2*(q+1) := by
  obtain ⟨(_|x),i⟩ := u
  · cases i <;> simp [num] <;> omega
  · have := x.isLt
    cases i <;> simp [num] <;> omega

omit [NeZero q] in
theorem num_inj : Function.Injective (num : W q → ℕ) := by
  rintro ⟨(_|x),i⟩ ⟨(_|y),j⟩ e
  · cases i <;> cases j <;> simp [num] at e ⊢
  · have := y.isLt; cases i <;> cases j <;> simp [num] at e ⊢ <;> omega
  · have := x.isLt; cases i <;> cases j <;> simp [num] at e ⊢ <;> omega
  · have := x.isLt; have := y.isLt
    cases i <;> cases j <;> simp [num] at e ⊢ <;> first | (exact Fin.ext (by omega)) | omega

theorem rows (h : Facts q sq p nu) (u v : W q) : (nbr q sq (num u)).testBit (num v) = mat sq u v := by
  obtain ⟨(_|x),i⟩ := u <;> obtain ⟨(_|y),j⟩ := v
  · exact h.rnn i j
  · exact h.rnf i j y
  · exact h.rfn i j x
  · exact h.rff i j x y

theorem co_bit {n a j : ℕ} (lt : j < n) (no : a.testBit j = false) : ((2^n-1) ^^^ a).testBit j = true := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,no]
  simp [lt]

theorem mask0 {n u : ℕ} (nb : ℕ → ℕ) (lt : u < n) :
    maskOf n nb u = nb u ||| (((2^n-1) ^^^ nb u) <<< n) ||| (((2^n-1) ^^^ nb u) <<< (2*n)) := by
  simp [maskOf,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem mask12 {n u t : ℕ} (nb : ℕ → ℕ) (lt : u < n) (ht : 0 < t) :
    maskOf n nb (t*n+u) = (nb u <<< n) ||| (((2^n-1) ^^^ nb u) <<< (2*n)) := by
  have pos : 0 < n := by omega
  have a : (t*n+u) / n = t := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
  have b : (t*n+u) % n = u := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  have c : t ≠ 0 := by omega
  simp [maskOf,a,b,c]

theorem setup (h : Facts q sq p nu) : Setup (base q sq) (2*(q+1)) p num
    (fun r => shiftOf (2*(q+1)) (dlog p r p 0 1))
    (fun r => maskOf (2*(q+1)) (nbr q sq) (dlog p r p 0 1)) := by
  have l0 : ∀ u : W q, dlog p (2^(num u) % p) p 0 1 = 0*(2*(q+1)) + num u := fun u => by
    rw [h.log _ (by have := num_lt u; omega)]; omega
  have l1 : ∀ u : W q, dlog p (2^(2*(q+1) + num u) % p) p 0 1 = 1*(2*(q+1)) + num u := fun u => by
    rw [h.log _ (by have := num_lt u; omega)]; omega
  have l2 : ∀ u : W q, dlog p (2^(2*(2*(q+1)) + num u) % p) p 0 1 = 2*(2*(q+1)) + num u := fun u =>
    h.log _ (by have := num_lt u; omega)
  have yes : ∀ u v : W q, (base q sq).Adj u v → (nbr q sq (num u)).testBit (num v) = true :=
    fun u v a => (rows h u v).trans ((adj_iff h).mp a)
  have no : ∀ u v : W q, ¬(base q sq).Adj u v →
      ((2^(2*(q+1))-1) ^^^ nbr q sq (num u)).testBit (num v) = true :=
    fun u v a => co_bit (num_lt v) ((rows h u v).trans ((not_adj h).mp a))
  constructor
  · exact num_inj
  · exact num_lt
  · intro u
    have lt := num_lt u
    have : (2*(2*(q+1)) + num u) / (2*(q+1)) = 2 := by
      rw [Nat.mul_comm 2 (2*(q+1)),Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt]
    simp [l2 u,shiftOf,this]
  · intro u v a
    have e := l0 u
    rw [Nat.zero_mul,Nat.zero_add] at e
    simp only [e,mask0 _ (num_lt u),Nat.testBit_or,yes u v a,Bool.true_or]
  · intro u v a
    have e := l0 u
    rw [Nat.zero_mul,Nat.zero_add] at e
    simp only [e,mask0 _ (num_lt u),Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,no u v a]
    simp
  · intro u v a
    have e := l0 u
    rw [Nat.zero_mul,Nat.zero_add] at e
    simp only [e,mask0 _ (num_lt u),Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,no u v a]
    simp
  · intro u v a
    simp only [l1 u,mask12 _ (num_lt u) Nat.one_pos,Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,yes u v a]
    simp
  · intro u v a
    simp only [l1 u,mask12 _ (num_lt u) Nat.one_pos,Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,no u v a]
    simp
  · intro u v a
    simp only [l2 u,mask12 _ (num_lt u) Nat.two_pos,Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,yes u v a]
    simp
  · intro u v a
    simp only [l2 u,mask12 _ (num_lt u) Nat.two_pos,Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [Nat.add_sub_cancel_left,no u v a]
    simp

/-! ### Cliques, independent sets, unions of cliques -/

/-- The clique number. -/
def CliqueLe (q sq w : ℕ) : Prop :=
  ∀ K : Finset (W q), (∀ u ∈ K, ∀ v ∈ K, u ≠ v → (base q sq).Adj u v) → K.card ≤ w

theorem clique_le (h : Facts q sq p nu) {w : ℕ} (two : 2 ≤ w)
    (test : run q sq p (w-1) (startK q sq) = true) : CliqueLe q sq w := by
  intro K cl
  by_contra! big
  have thin := cluster_thin h (S := K) (fun x hx y _ z hz ne _ _ => cl x hx z hz ne) (by omega)
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨g,ag,e1,e2⟩ := to_pair h ((adj_iff h).mp (cl u hu v hv ne)) (thin u hu v hv ne)
  have im : ∀ x ∈ ((K.erase u).erase v).image g, ∃ y ∈ K, y ≠ u ∧ y ≠ v ∧ g y = x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,hy⟩ := mem_erase.mp hy
    obtain ⟨b,hy⟩ := mem_erase.mp hy
    exact ⟨y,hy,b,a,rfl⟩
  have ok := srch_ok (setup h) (w-1) _ test (((K.erase u).erase v).image g) ∅ ∅
    (fun x hx => by
      obtain ⟨y,hy,a,b,rfl⟩ := im x hx
      refine h.stK _ ?_ ?_
      · rw [← e1,ag.mat]
        exact (adj_iff h).mp (cl u hu y hy (Ne.symm a))
      · rw [← e2,ag.mat]
        exact (adj_iff h).mp (cl v hv y hy (Ne.symm b)))
    (by simp) (by simp)
    ⟨fun x hx y hy d => by
      obtain ⟨x,hx',_,_,rfl⟩ := im x hx
      obtain ⟨y,hy',_,_,rfl⟩ := im y hy
      rw [adj_iff h,ag.mat]
      exact (adj_iff h).mp (cl x hx' y hy' fun e => d (by rw [e])),
      by simp,by simp,by simp,by simp,by simp⟩
  rw [card_image_of_injective _ ag.inj,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,hv⟩),
    card_erase_of_mem hu,card_empty] at ok
  omega

theorem indep_le (h : Facts q sq p nu) {w : ℕ} (cw : CliqueLe q sq w) {S : Finset (W q)}
    (ind : ∀ u ∈ S, ∀ v ∈ S, ¬(base q sq).Adj u v) : S.card ≤ w := by
  have := cw _ (indep_swap h ind)
  rwa [card_image_of_injective _ (swap_inj h)] at this

def ClusterLe (q sq c : ℕ) : Prop := ∀ S : Finset (W q), Cluster (base q sq) S → S.card ≤ c

theorem cluster_le (h : Facts q sq p nu) {w c : ℕ} (two : 2 ≤ w) (cw : CliqueLe q sq w) (wc : w ≤ c)
    (test : run q sq p (c-2) (start q sq) = true) : ClusterLe q sq c := by
  classical
  intro S cl
  by_contra! big
  have thin := cluster_thin h cl (by omega)
  -- an edge u v
  obtain ⟨u,hu,v,hv,uv⟩ : ∃ u ∈ S, ∃ v ∈ S, (base q sq).Adj u v := by
    by_contra! no
    have := indep_le h cw no
    omega
  -- a point w in another component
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
  have ok := srch_ok (setup h) (c-2) _ test (A.image g) (Z.image g) (B.image g)
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,a,b⟩ := inA y hy
      refine h.st0 _ ?_ ?_ ?_
      · rw [← e1,ag.mat]
        exact (adj_iff h).mp a
      · rw [← e2,ag.mat]
        exact (adj_iff h).mp (cl v hv u hu y hy (Ne.symm b) vu a)
      · rw [← e3,ag.mat]
        exact (not_adj h).mp fun d => no (cl u hu y hy z hz uz a d.symm))
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,a⟩ := inZ y hy
      refine h.st1 _ ?_ ?_ ?_
      · rw [← e1,ag.mat]
        exact (not_adj h).mp fun d => no (cl u hu y hy z hz uz d a.symm)
      · rw [← e2,ag.mat]
        exact (not_adj h).mp fun d => no' (cl v hv y hy z hz vz d a.symm)
      · rw [← e3,ag.mat]
        exact (adj_iff h).mp a)
    (fun x hx => by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨hy,a,b,c,d⟩ := inB y hy
      refine h.st2 _ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← e1,ag.mat]
        exact (not_adj h).mp a
      · rw [← e2,ag.mat]
        exact (not_adj h).mp fun f => a (cl u hu v hv y hy (Ne.symm c) uv f)
      · rw [← e3,ag.mat]
        exact (not_adj h).mp b
      · rw [← e1]
        exact fun e => c (ag.inj e)
      · rw [← e2]
        exact fun e => a (ag.inj e ▸ uv)
      · rw [← e3]
        exact fun e => d (ag.inj e))
    (by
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
        exact c (cl z hz x hx y hy (Ne.symm d) b a))
  rw [card_image_of_injective _ ag.inj,card_image_of_injective _ ag.inj,card_image_of_injective _ ag.inj] at ok
  omega

/-! ### Complete multipartite sets -/

theorem multi_le (h : Facts q sq p nu) {w c : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    {S : Finset (W q)} (mu : Multi (base q sq) S) : S.card ≤ max (2*w) c := by
  classical
  by_cases thin : Thin S
  · have := cc _ (multi_swap h thin mu)
    rw [card_image_of_injective _ (swap_inj h)] at this
    omega
  · unfold Thin at thin
    push Not at thin
    obtain ⟨u,hu,v,hv,ne,e⟩ := thin
    have side : ∀ x ∈ S, (S.filter fun y => ¬(base q sq).Adj x y).card ≤ w := by
      intro x hx
      refine indep_le h cw fun y hy z hz => ?_
      obtain ⟨hy,a⟩ := mem_filter.mp hy
      obtain ⟨hz,b⟩ := mem_filter.mp hz
      exact mu y hy x hx z hz (fun c => a c.symm) b
    have cover : S ⊆ (S.filter fun y => ¬(base q sq).Adj u y) ∪ S.filter fun y => ¬(base q sq).Adj v y := by
      intro y hy
      by_cases a : u = y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,a ▸ (base q sq).loopless.irrefl u⟩)
      by_cases b : v = y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,b ▸ (base q sq).loopless.irrefl v⟩)
      have o := other_line (sq := sq) ne e (third ne a b e)
      rw [mat_symm h y v,mat_symm h y u] at o
      cases d : mat sq u y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,(not_adj h).mpr d⟩)
      · rw [d] at o
        exact mem_union_right _ (mem_filter.mpr ⟨hy,(not_adj h).mpr o⟩)
    have a := card_le_card cover
    have b := card_union_le (S.filter fun y => ¬(base q sq).Adj u y) (S.filter fun y => ¬(base q sq).Adj v y)
    have := side u hu
    have := side v hv
    omega

/-- Inside the neighbourhood of x a complete multipartite set with at least two parts contains no antipodal pair,
also together with x. -/
theorem nbhd_thin (h : Facts q sq p nu) {x : W q} {H : Finset (W q)} (nb : ∀ y ∈ H, (base q sq).Adj x y)
    (mu : Multi (base q sq) H) {a b : W q} (ha : a ∈ H) (hb : b ∈ H) (ab : (base q sq).Adj a b) :
    Thin (insert x H) := by
  -- no point of H is antipodal to x
  have far : ∀ y ∈ H, y.1 ≠ x.1 := by
    intro y hy e
    have xy := (nb y hy).ne
    have alone : ∀ z ∈ H, ¬(base q sq).Adj z y := by
      intro z hz
      by_cases c : z = y
      · exact c ▸ (base q sq).loopless.irrefl z
      have o := other_line (sq := sq) xy e.symm (third xy (nb z hz).ne (Ne.symm c) e.symm)
      rw [mat_symm h z x,(adj_iff h).mp (nb z hz)] at o
      exact (not_adj h).mpr o
    exact mu a ha y hy b hb (alone a ha) (fun c => alone b hb c.symm) ab
  intro u hu v hv ne
  rcases mem_insert.mp hu with a|hu'
  · rcases mem_insert.mp hv with b|hv'
    · exact (ne (a.trans b.symm)).elim
    · rw [a]
      exact (far v hv').symm
  · rcases mem_insert.mp hv with b|hv'
    · rw [b]
      exact far u hu'
    · intro e
      have o := other_line (sq := sq) ne e (Ne.symm (far u hu'))
      rw [(adj_iff h).mp (nb v hv'),(adj_iff h).mp (nb u hu')] at o
      cases o

omit [NeZero q] in
theorem multi_insert {x : W q} {H : Finset (W q)} (nb : ∀ y ∈ H, (base q sq).Adj x y)
    (mu : Multi (base q sq) H) : Multi (base q sq) (insert x H) := by
  intro a ha b hb d hd ab bd
  rcases mem_insert.mp ha with e|ha'
  · rcases mem_insert.mp hb with f|hb'
    · rw [f] at bd
      rwa [e]
    · rw [e] at ab
      exact (ab (nb b hb')).elim
  · rcases mem_insert.mp hb with f|hb'
    · rw [f] at ab
      exact (ab (nb a ha').symm).elim
    · rcases mem_insert.mp hd with f|hd'
      · rw [f] at bd
        exact (bd (nb b hb').symm).elim
      · exact mu a ha' b hb' d hd' ab bd

theorem excess_le (h : Facts q sq p nu) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (e1 : w ≤ e+1) (e2 : c ≤ e+3) (x : W q) (H : Finset (W q)) (nb : ∀ y ∈ H, (base q sq).Adj x y)
    (mu : Multi (base q sq) H) : H.card ≤ parts (base q sq) H + e := by
  classical
  by_cases ind : ∀ u ∈ H, ∀ v ∈ H, ¬(base q sq).Adj u v
  · rcases H.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    · have := indep_le h cw ind
      have := clique_le_parts (G := base q sq) (H := H) (T := {a}) (by simpa using ha) (by simp)
      rw [card_singleton] at this
      omega
  · push Not at ind
    obtain ⟨a,ha,b,hb,ab⟩ := ind
    have thin := nbhd_thin h nb mu ha hb ab
    have := cc _ (multi_swap h thin (multi_insert nb mu))
    rw [card_image_of_injective _ (swap_inj h),
      card_insert_of_notMem (fun m => (base q sq).loopless.irrefl x (nb x m))] at this
    have two := clique_le_parts (G := base q sq) (H := H) (T := {a,b})
      (by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption)
      (by
        intro y hy z hz ne
        simp only [mem_insert,mem_singleton] at hy hz
        rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
        · exact (ne rfl).elim
        · exact ab
        · exact ab.symm
        · exact (ne rfl).elim)
    rw [card_pair ab.ne] at two
    omega

/-! ### The Ramsey bound -/

omit [NeZero q] in
theorem card_W : Fintype.card (W q) = 2*(q+1) := by
  simp [W]
  ring

/-- m copies of G(q), from the clique number w, the cluster number c and any bound e for the excess. -/
theorem ramsey_with (h : Facts q sq p nu) {w c e : ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (ce : ∀ (x : W q) (H : Finset (W q)), (∀ y ∈ H, (base q sq).Adj x y) → Multi (base q sq) H →
      H.card ≤ parts (base q sq) H + e) (m : ℕ) :
    m * (2*(q+1)) + 1 ≤ RamseyIncrement.ramseyNumber (c+1) (max (max (2*w) c) (m+e) + 1) := by
  have := ramsey_of_bounds (G := base q sq) cc (fun S mu => multi_le h cw cc mu) ce m
  rwa [card_W] at this

end Copies.Double
