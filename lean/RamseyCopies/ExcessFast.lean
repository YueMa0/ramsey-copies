/- The excess e(G) of the base graph for c > e+4, when a complete multipartite set in a neighbourhood can have several parts.
   Let H be such a set in the neighbourhood of x with |H| > parts + e.  Then parts ≤ c-e-2, because H and x together have at
   most c points after the colour exchange, so one part has at least j+2 points if j (c-e-2) ≤ e.  Two points of it are moved
   to ∞ and 0 and x to (1,true).  Next to them there are j further points of the first clique and k = e-j more points,
   not counting the first point of every other clique; `long` says that this is impossible. -/
import RamseyCopies.Powers
import RamseyCopies.Far

namespace Copies.Double
open Finset SimpleGraph Spaced Circle

variable {q : ℕ} [NeZero q] {sq p r s m b nb : ℕ} {nu : Fin q}

/-- One part has many points. -/
theorem big_part {V : Type*} {G : SimpleGraph V} {H : Finset V} {j e : ℕ} (room : j * parts G H ≤ e)
    (big : parts G H + e < H.card) : ∃ a ∈ H, j + 2 ≤ (part G H a).card := by
  classical
  by_contra! all
  have := card_le_mul_card_image (f := part G H) H (j+1) (by
    intro P hP
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
    refine le_trans (card_le_card fun y hy => ?_) (Nat.le_of_lt_succ (all a ha))
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    rw [← e]
    exact mem_filter.mpr ⟨hy,G.loopless.irrefl y⟩)
  have e2 : (H.image (part G H)).card = parts G H := by
    unfold parts
    congr
  rw [e2,Nat.add_mul,Nat.one_mul] at this
  omega

/-- The bound for sets with at least two parts. -/
theorem excess_edge (h : Facts q sq p nu) (pw : Powers q sq r s m b nb) {c e j k : ℕ} (cc : ClusterLe q sq c)
    (room : j * (c-e-2) ≤ e) (sum : j + k = e) (long : Long s m b (cells s m (startX s m b nb)) j k)
    (x : W q) (H : Finset (W q)) (nb' : ∀ y ∈ H, (base q sq).Adj x y) (mu : Multi (base q sq) H)
    (edge : ∃ a ∈ H, ∃ b ∈ H, (base q sq).Adj a b) : H.card ≤ parts (base q sq) H + e := by
  classical
  by_contra! big
  obtain ⟨a0,ha0,b0,hb0,ab0⟩ := edge
  have thin := nbhd_thin h nb' mu ha0 hb0 ab0
  have nx : x ∉ H := fun m => (base q sq).loopless.irrefl x (nb' x m)
  have whole := cc _ (multi_swap h thin (multi_insert nb' mu))
  rw [card_image_of_injective _ (swap_inj h),card_insert_of_notMem nx] at whole
  obtain ⟨a,ha,many⟩ := big_part (G := base q sq) (H := H) (j := j) (e := e)
    ((Nat.mul_le_mul_left j (by omega)).trans room) big
  have part_eq : part (base q sq) H a = H.filter fun y => ¬(base q sq).Adj a y := by
    unfold part
    congr
  rw [part_eq] at many
  have own : a ∈ H.filter fun y => ¬(base q sq).Adj a y := mem_filter.mpr ⟨ha,(base q sq).loopless.irrefl a⟩
  obtain ⟨a',ha2,ne'⟩ := exists_mem_ne (show 1 < (H.filter fun y => ¬(base q sq).Adj a y).card by omega) a
  obtain ⟨ha',aa⟩ := mem_filter.mp ha2
  have ne : a ≠ a' := Ne.symm ne'
  have xa : x ≠ a := fun c => nx (c ▸ ha)
  have xa' : x ≠ a' := fun c => nx (c ▸ ha')
  have mx := mem_insert_self x H
  have mH : ∀ {y}, y ∈ H → y ∈ insert x H := fun hy => mem_insert_of_mem hy
  have sw : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v →
      mat sq (swapMap nu u) (swapMap nu v) = !mat sq u v := fun u hu v hv ne => swap_mat h (thin u hu v hv ne)
  have l : (swapMap nu a).1 ≠ (swapMap nu a').1 := by
    intro c
    have d : swapMap nu a ≠ swapMap nu a' := fun f => ne (swap_inj h f)
    have big := cluster_thin h (multi_swap h thin (multi_insert nb' mu)) (by
      rw [card_image_of_injective _ (swap_inj h),card_insert_of_notMem nx]
      have := card_filter_le H fun y => ¬(base q sq).Adj a y
      omega)
    exact big _ (mem_image_of_mem _ (mH ha)) _ (mem_image_of_mem _ (mH ha')) d c
  obtain ⟨g,ag,g1,g2,g3⟩ := to_triple h (u := swapMap nu a) (v := swapMap nu a') (w := swapMap nu x)
    (by rw [sw a (mH ha) a' (mH ha') ne,(not_adj h).mp aa]; rfl) l
    (fun c => xa (swap_inj h c).symm) (fun c => xa' (swap_inj h c).symm)
    (by rw [sw a (mH ha) x mx (Ne.symm xa),(adj_iff h).mp (nb' a ha).symm]; rfl)
    (by rw [sw a' (mH ha') x mx (Ne.symm xa'),(adj_iff h).mp (nb' a' ha').symm]; rfl)
  let f : W q → W q := fun u => g (swapMap nu u)
  have finj : Function.Injective f := fun u v c => swap_inj h (ag.inj c)
  -- the colours are exchanged
  have flip : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v → ((base q sq).Adj (f u) (f v) ↔ ¬(base q sq).Adj u v) := by
    intro u hu v hv d
    rw [adj_iff h,not_adj h]
    change mat sq (g _) (g _) = true ↔ _
    rw [ag.mat,sw u hu v hv d,Bool.not_eq_true']
  let A := H.filter fun y => ¬(base q sq).Adj a y ∧ y ≠ a ∧ y ≠ a'
  let B := H.filter fun y => (base q sq).Adj a y
  have inA : ∀ y ∈ A, y ∈ H ∧ ¬(base q sq).Adj a y ∧ y ≠ a ∧ y ≠ a' := fun y hy => mem_filter.mp hy
  have inB : ∀ y ∈ B, y ∈ H ∧ (base q sq).Adj a y := fun y hy => mem_filter.mp hy
  have cA : (H.filter fun y => ¬(base q sq).Adj a y).card = A.card + 2 := by
    have : A = ((H.filter fun y => ¬(base q sq).Adj a y).erase a).erase a' := by
      ext y
      simp only [A,mem_filter,mem_erase]
      tauto
    have two := card_pos.mpr ⟨a',mem_erase.mpr ⟨ne',ha2⟩⟩
    rw [this,card_erase_of_mem (mem_erase.mpr ⟨ne',ha2⟩),card_erase_of_mem own] at *
    omega
  have cH : H.card = A.card + 2 + B.card := by
    have := card_filter_add_card_filter_not (s := H) (p := fun y => (base q sq).Adj a y)
    have e2 : B.card = (H.filter fun y => (base q sq).Adj a y).card := rfl
    rw [cA] at this
    omega
  -- a point of another part
  have far : ∀ y ∈ B, (base q sq).Adj a' y := by
    intro y hy
    obtain ⟨hy,c1⟩ := inB y hy
    by_contra d
    exact mu a ha a' ha' y hy aa d c1
  have sp : Search.Split (base q sq) (A.image f) ∅ (B.image f) := by
    refine ⟨?_,by simp,?_,by simp,?_,by simp⟩
    · intro y hy z hz d
      obtain ⟨y,my,rfl⟩ := mem_image.mp hy
      obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,c1,_⟩ := inA y my
      obtain ⟨hz,c2,_⟩ := inA z mz
      exact (flip y (mH hy) z (mH hz) fun c => d (by rw [c])).mpr (mu y hy a ha z hz (fun c => c1 c.symm) c2)
    · intro y hy z hz v hv d yz zv
      obtain ⟨y,my,rfl⟩ := mem_image.mp hy
      obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
      obtain ⟨v,mv,rfl⟩ := mem_image.mp hv
      have hy := (inB y my).1
      have hz := (inB z mz).1
      have hv := (inB v mv).1
      exact (flip y (mH hy) v (mH hv) fun c => d (by rw [c])).mpr (mu y hy z hz v hv
        ((flip y (mH hy) z (mH hz) fun c => yz.ne (by rw [c])).mp yz)
        ((flip z (mH hz) v (mH hv) fun c => zv.ne (by rw [c])).mp zv))
    · intro y hy z hz d
      obtain ⟨y,my,rfl⟩ := mem_image.mp hy
      obtain ⟨z,mz,rfl⟩ := mem_image.mp hz
      obtain ⟨hy,c1,_⟩ := inA y my
      obtain ⟨hz,c2⟩ := inB z mz
      exact mu a ha y hy z hz c1 ((flip y (mH hy) z (mH hz) fun c => d.ne (by rw [c])).mp d) c2
  have joined : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v → ¬(base q sq).Adj u v → mat sq (f u) (f v) = true :=
    fun u hu v hv d n => (adj_iff h).mp ((flip u hu v hv d).mpr n)
  have cut : ∀ u ∈ insert x H, ∀ v ∈ insert x H, u ≠ v → (base q sq).Adj u v → mat sq (f u) (f v) = false :=
    fun u hu v hv d n => (not_adj h).mp fun c => (flip u hu v hv d).mp c n
  have fa : f a = inf q := g1
  have fa' : f a' = zero q := g2
  have fx : f x = one q := g3
  obtain ⟨sh,ta,_,tb⟩ := transfer h pw sp
    (fun y hy => by
      obtain ⟨y,my,rfl⟩ := mem_image.mp hy
      have hy := (inA y my).1
      rw [← fx]
      exact cut x mx y (mH hy) (fun c => nx (c ▸ hy)) (nb' y hy))
    (by simp)
    (fun y hy => by
      obtain ⟨y,my,rfl⟩ := mem_image.mp hy
      have hy := (inB y my).1
      rw [← fx]
      exact ⟨cut x mx y (mH hy) (fun c => nx (c ▸ hy)) (nb' y hy),fun c => nx (finj c ▸ hy)⟩)
  have covA := card_idx (q := q) (r := r) (m := m) (c := false) (S := A.image f) (fun y hy => by
    obtain ⟨y,my,rfl⟩ := mem_image.mp hy
    obtain ⟨hy,c1,c2,c3⟩ := inA y my
    refine near h pw ?_ ?_
    · rw [← fa]
      exact joined a (mH ha) y (mH hy) (Ne.symm c2) c1
    · rw [← fa']
      exact joined a' (mH ha') y (mH hy) (Ne.symm c3) (mu a' ha' a ha y hy (fun d => aa d.symm) c1))
  have covB : ∀ y ∈ B.image f, ∃ i < m, pt q r true i = y := by
    intro y hy
    obtain ⟨y,my,rfl⟩ := mem_image.mp hy
    obtain ⟨hy,c1⟩ := inB y my
    refine away h pw ?_ ?_ ?_
    · rw [← fa]
      exact cut a (mH ha) y (mH hy) c1.ne c1
    · rw [← fa']
      exact cut a' (mH ha') y (mH hy) (far y my).ne (far y my)
    · rw [← fa]
      exact fun c => c1.ne (finj c).symm
  have cB := card_idx (q := q) covB
  rw [card_image_of_injective _ finj] at covA cB
  have e0 : idx q r m true (∅ : Finset (W q)) = ∅ := by simp [idx]
  rw [e0] at sh
  have few := long _ _ (fits_X ta tb) sh (by omega)
  -- the first points of the cliques of B, and a, lie in different parts
  let R := idx q r m true (B.image f) \ late (rel s m b) (idx q r m true (B.image f))
  let F := B.filter fun y => ∃ i ∈ R, pt q r true i = f y
  have cR : (idx q r m true (B.image f)).card = R.card + (late (rel s m b) (idx q r m true (B.image f))).card :=
    (card_sdiff_add_card_eq_card (late_sub _ _)).symm
  have cF : R.card ≤ F.card := by
    have e1 : (R.image (pt q r true)).card = R.card := by
      refine card_image_of_injOn fun i hi j hj e => ?_
      exact pt_inj h pw (mem_idx.mp (mem_sdiff.mp hi).1).1 (mem_idx.mp (mem_sdiff.mp hj).1).1 e
    rw [← e1]
    refine (card_le_card (show R.image (pt q r true) ⊆ F.image f from fun y hy => ?_)).trans card_image_le
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨y,my,e⟩ := mem_image.mp (mem_idx.mp (mem_sdiff.mp hi).1).2
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨my,i,hi,e.symm⟩,e⟩
  have apart : ∀ y ∈ F, ∀ z ∈ F, y ≠ z → (base q sq).Adj y z := by
    intro y hy z hz d
    obtain ⟨my,i,hi,ei⟩ := mem_filter.mp hy
    obtain ⟨mz,j,hj,ej⟩ := mem_filter.mp hz
    by_contra no
    have a := (flip y (mH (inB y my).1) z (mH (inB z mz).1) d).mpr no
    obtain ⟨xi,ni⟩ := mem_sdiff.mp hi
    obtain ⟨xj,nj⟩ := mem_sdiff.mp hj
    have li := (mem_idx.mp xi).1
    have lj := (mem_idx.mp xj).1
    have ij : i ≠ j := by
      rintro rfl
      exact d (finj (ei.symm.trans ej))
    rw [adj_iff h,← ei,← ej,pt_mat h pw li lj ij] at a
    have a : rel s m b i j = true := by simpa using a
    rcases Nat.lt_or_gt_of_ne ij with c|c
    · exact nj (mem_filter.mpr ⟨xj,i,xi,c,a⟩)
    · exact ni (mem_filter.mpr ⟨xi,j,xj,c,(rel_symm pw.par lj li).trans a⟩)
  have np := clique_le_parts (G := base q sq) (H := H) (T := insert a F)
    (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ha
      · exact (inB y (mem_filter.mp hy).1).1)
    (by
      intro y hy z hz d
      rcases mem_insert.mp hy with e1|hy' <;> rcases mem_insert.mp hz with e2|hz'
      · exact (d (e1.trans e2.symm)).elim
      · rw [e1]
        exact (inB z (mem_filter.mp hz').1).2
      · rw [e2]
        exact (inB y (mem_filter.mp hy').1).2.symm
      · exact apart y hy' z hz' d)
  rw [card_insert_of_notMem (fun c => (base q sq).loopless.irrefl a (inB a (mem_filter.mp c).1).2)] at np
  have e2 : F.card = (B.filter fun y => ∃ i ∈ R, pt q r true i = f y).card := rfl
  omega

/-- The excess for w ≤ e+1. -/
theorem excess_fast (h : Facts q sq p nu) (pw : Powers q sq r s m b nb) {w c e j k : ℕ} (cw : CliqueLe q sq w)
    (cc : ClusterLe q sq c) (e1 : w ≤ e+1) (room : j * (c-e-2) ≤ e) (sum : j + k = e)
    (long : Long s m b (cells s m (startX s m b nb)) j k)
    (x : W q) (H : Finset (W q)) (nb' : ∀ y ∈ H, (base q sq).Adj x y) (mu : Multi (base q sq) H) :
    H.card ≤ parts (base q sq) H + e := by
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
    exact excess_edge h pw cc room sum long x H nb' mu ⟨a,ha,b,hb,ab⟩

/-- The excess for w ≤ e+2 when the antipode of x does not belong to H. -/
theorem excess_fast_far (h : Facts q sq p nu) (pw : Powers q sq r s m b nb) {w c e j k : ℕ} (cw : CliqueLe q sq w)
    (cc : ClusterLe q sq c) (e1 : w ≤ e+2) (room : j * (c-e-2) ≤ e) (sum : j + k = e)
    (long : Long s m b (cells s m (startX s m b nb)) j k)
    (x : W q) (H : Finset (W q)) (nb' : ∀ y ∈ H, (base q sq).Adj x y) (far : bar x ∉ H) (mu : Multi (base q sq) H) :
    H.card ≤ parts (base q sq) H + e := by
  classical
  by_cases ind : ∀ u ∈ H, ∀ v ∈ H, ¬(base q sq).Adj u v
  · rcases H.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    · -- H and the antipode of x together are independent
      have A := antipodal h
      have no : ∀ y ∈ H, ¬(base q sq).Adj y (bar x) := by
        intro y hy
        have n1 : y ≠ x := (nb' y hy).ne'
        have n2 : y ≠ bar x := fun c => far (c ▸ hy)
        rw [A.other x y n1 n2,not_not]
        exact (nb' y hy).symm
      have more := indep_le h cw (S := insert (bar x) H) (by
        intro u hu v hv
        rcases mem_insert.mp hu with a|hu' <;> rcases mem_insert.mp hv with b|hv'
        · rw [a,b]
          exact (base q sq).loopless.irrefl _
        · rw [a]
          exact fun d => no v hv' d.symm
        · rw [b]
          exact no u hu'
        · exact ind u hu' v hv')
      rw [card_insert_of_notMem far] at more
      have := clique_le_parts (G := base q sq) (H := H) (T := {a}) (by simpa using ha) (by simp)
      rw [card_singleton] at this
      omega
  · push Not at ind
    obtain ⟨a,ha,b,hb,ab⟩ := ind
    exact excess_edge h pw cc room sum long x H nb' mu ⟨a,ha,b,hb,ab⟩

end Copies.Double

#print axioms Copies.Double.excess_fast
#print axioms Copies.Double.excess_fast_far
