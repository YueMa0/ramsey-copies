/- The searches for one prime q as jobs that can be cut into pieces, and the numbers w, c, e of G(q) from their answers.
   A job consists of the words J and I, the second search and the start state; a path is the list of the points of A chosen so far. -/
import RamseyCopies.ExcessWheel

namespace Copies.Wheel
open Finset SimpleGraph Search Copies.Double

structure Job where
  j : ℕ
  i : ℕ
  e : ℕ → ℕ → ℕ → Bool
  p : ℕ
  y : ℕ

/-- The state after the choices of the path. -/
noncomputable def Job.state (d N : ℕ) (b : Job) (path : List ℕ) : ℕ × ℕ := path.foldl (go d b.j b.i (2^(d*N)-1)) (b.p,b.y)

/-- The choices x with lo ≤ x < lo+m after the path. -/
noncomputable def Job.cut (d N : ℕ) (b : Job) (k : ℕ) (path : List ℕ) (lo m : ℕ) : Bool :=
  part d b.j b.i (2^(d*N)-1) (2^d-1) (N+1) b.e k (b.state d N path) lo m

/-- No choice after the path: the second search. -/
noncomputable def Job.stop (d N : ℕ) (b : Job) (k : ℕ) (path : List ℕ) : Bool := last (2^(d*N)-1) (2^d-1) b.e k (b.state d N path).2

/-- After the path there is no solution with k further points whose points in A are all at least lo. -/
def Job.Dead (d N : ℕ) (J I : Finset ℕ) (Bs : Finset ℕ → Prop) (b : Job) (k : ℕ) (path : List ℕ) (lo : ℕ) : Prop :=
  Wheel.Dead d N J I Bs k (b.state d N path) lo

/-- What is known about a job. -/
structure Job.Good (d N : ℕ) (J I : Finset ℕ) (Bs : Finset ℕ → Prop) (b : Job) : Prop where
  ctx : Ctx d N J
  sub : I ⊆ range N
  jw : b.j = word d J
  iw : b.i = word d I
  e : End d N Bs b.e

variable {d N : ℕ} {J I : Finset ℕ} {Bs : Finset ℕ → Prop} {b : Job} {k lo m x : ℕ} {path : List ℕ}

theorem Job.Good.cut (g : b.Good d N J I Bs) (h : b.cut d N k path lo m = true) (r : b.Dead d N J I Bs (k+1) path (lo+m)) :
    b.Dead d N J I Bs (k+1) path lo := by
  unfold Job.cut at h
  rw [g.jw,g.iw] at h
  exact Dead.part g.ctx rfl rfl g.sub g.e h r

theorem Job.Good.point (g : b.Good d N J I Bs) (h : b.Dead d N J I Bs k (path ++ [x]) 0) (r : b.Dead d N J I Bs (k+1) path (x+1)) :
    b.Dead d N J I Bs (k+1) path x := by
  unfold Job.Dead Job.state at h
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at h
  change Wheel.Dead d N J I Bs k (go d b.j b.i (2^(d*N)-1) (b.state d N path) x) 0 at h
  rw [g.jw,g.iw] at h
  exact Dead.point g.ctx rfl g.sub h r

theorem Job.Good.stop (g : b.Good d N J I Bs) (h : b.stop d N (k+1) path = true) : b.Dead d N J I Bs (k+1) path N :=
  Dead.last g.ctx rfl rfl g.e h

/-- The choices x with lo ≤ x < lo+m for the lowest point of the second set, when no further point is chosen for A. -/
noncomputable def Job.rest (d N : ℕ) (b : Job) (k : ℕ) (path : List ℕ) (lo m : ℕ) : Bool :=
  partR d b.j (2^(d*N)-1) (2^d-1) (N+1) k (b.state d N path).2 lo m

theorem Job.Good.rest (g : b.Good d N J I Bs) (h : b.rest d N k path lo m = true) (r : DeadR d N J (k+1) (b.state d N path).2 (lo+m)) :
    DeadR d N J (k+1) (b.state d N path).2 lo := by
  unfold Job.rest at h
  rw [g.jw] at h
  exact DeadR.part g.ctx rfl rfl h r

section jobs
variable (q sq h N d T : ℕ) [NeZero q]

/-- The first clique contains ∞, 0 and h^r; the second set is a disjoint union of cliques with 1. -/
noncomputable def jobT (r : ℕ) : Job where
  j := wJ q sq h N d
  i := wI q sq h N d T r
  e k Y n := gph (wJ q sq h N d) (2^(d*N)-1) (2^d-1) (N+1) k (Nat.land Y (wJ q sq h N d)) (Nat.xor Y (Nat.land Y (wJ q sq h N d))) n
  p := wA q sq h N d T r
  y := wB q sq h N d T r

/-- The second set after the first clique is complete, with the state s. -/
noncomputable def jobG (s : ℕ × ℕ) : Job where
  j := wJ q sq h N d
  i := Nat.xor (Nat.div (2^(d*N)-1) (2^d-1)) (wJ q sq h N d)
  e := first (wJ q sq h N d) (2^(d*N)-1) (N+1) (gph (wJ q sq h N d) (2^(d*N)-1) (2^d-1) (N+1))
  p := Nat.land s.2 (wJ q sq h N d)
  y := Nat.xor s.2 (Nat.land s.2 (wJ q sq h N d))

/-- 1 alone and at most s+1 further cliques with together at most m points. -/
noncomputable def jobA (s m r : ℕ) : Job where
  j := wJ q sq h N d
  i := wJ q sq h N d
  e k Y n := Bool.rec true (first (wJ q sq h N d) (2^(d*N)-1) (N+1) (mph (wJ q sq h N d) (2^(d*N)-1) (2^d-1) (N+1) s) k Y n) (Nat.ble k m)
  p := wA q sq h N d T r
  y := wE q sq h N d r

/-- The cliques with ∞, 0 and 1. -/
noncomputable def jobK : Job where
  j := wJ q sq h N d
  i := wJ q sq h N d
  e _ _ _ := true
  p := wJ q sq h N d
  y := 0

/-- Points and pairs, with 1 and h^r joined: the choices x with lo ≤ x < lo+m for the lowest further point. -/
noncomputable def pairs (k r lo m : ℕ) : Bool :=
  partP d (wJ q sq h N d) (wI q sq h N d T r) (2^(d*N)-1) (2^d-1) (N+1) k (wR q sq h N d r) lo m
end jobs

variable {q : ℕ} [NeZero q] {sq p h T : ℕ} {nu : Fin q}

/-- The conditions for the parameters of the searches. -/
structure Setting (q sq p h N d : ℕ) [NeZero q] (nu : Fin q) : Prop where
  facts : Facts q sq p nu
  circle : Circle q sq h N
  two : 2 ≤ d
  room : 2*N < 2^d-1

theorem Setting.ctx (S : Setting q sq p h N d nu) : Ctx d N (Js q sq h N) := S.circle.ctx S.facts S.two S.room

theorem goodT (S : Setting q sq p h N d nu) (r : ℕ) : (jobT q sq h N d T r).Good d N (Js q sq h N) (Is q sq h N T r)
    (fun B => 0 ∉ B ∧ Clu N (Js q sq h N) (insert 0 B)) where
  ctx := S.ctx
  sub := Is_sub r
  jw := wJ_word
  iw := wI_word r
  e := by
    have := end_t (t := N+1) S.ctx rfl rfl
    rwa [← wJ_word] at this

theorem goodG (S : Setting q sq p h N d nu) (s : ℕ × ℕ) : (jobG q sq h N d s).Good d N (Js q sq h N) (range N \ Js q sq h N)
    (Clu N (Js q sq h N)) where
  ctx := S.ctx
  sub := sdiff_subset
  jw := wJ_word
  iw := by
    change Nat.xor (Nat.div _ _) (wJ q sq h N d) = _
    rw [full_word S.ctx rfl rfl,wJ_word,word_xor S.ctx.hd S.ctx.sub]
  e := by
    have := end_r (t := N+1) S.ctx rfl rfl
    rwa [← wJ_word] at this

theorem goodA (S : Setting q sq p h N d nu) (s m r : ℕ) : (jobA q sq h N d T s m r).Good d N (Js q sq h N) (Js q sq h N)
    (fun B => (Clu N (Js q sq h N) B ∧ Few N (Js q sq h N) (s+1) B) ∧ B.card ≤ m) where
  ctx := S.ctx
  sub := S.ctx.sub
  jw := wJ_word
  iw := wJ_word
  e := by
    have := end_few (t := N+1) S.ctx rfl rfl s m
    rwa [← wJ_word] at this

theorem goodK (S : Setting q sq p h N d nu) : (jobK q sq h N d).Good d N (Js q sq h N) (Js q sq h N) (fun B => B = ∅) where
  ctx := S.ctx
  sub := S.ctx.sub
  jw := wJ_word
  iw := wJ_word
  e := end_none

theorem Setting.pairs_cut (S : Setting q sq p h N d nu) {k r lo m : ℕ} (a : pairs q sq h N d T k r lo m = true)
    (b : DeadP d N (Js q sq h N) (Is q sq h N T r) (k+1) (wR q sq h N d r) (lo+m)) :
    DeadP d N (Js q sq h N) (Is q sq h N T r) (k+1) (wR q sq h N d r) lo := by
  unfold pairs at a
  rw [wJ_word,wI_word] at a
  have e : wR q sq h N d r = word d _ := mk_word d _ N
  rw [e] at a b ⊢
  exact DeadP.part S.ctx rfl rfl (Is_sub r) (filter_subset _ _) a b

/-- The first clique is complete. -/
theorem openT (S : Setting q sq p h N d nu) {r k : ℕ} {path : List ℕ}
    (g : (jobG q sq h N d ((jobT q sq h N d T r).state d N path)).Dead d N (Js q sq h N) (range N \ Js q sq h N) (Clu N (Js q sq h N)) k [] 0) :
    (jobT q sq h N d T r).Dead d N (Js q sq h N) (Is q sq h N T r) (fun B => 0 ∉ B ∧ Clu N (Js q sq h N) (insert 0 B)) k path N := by
  refine Dead.open S.ctx ?_
  rw [← wJ_word]
  exact g

/-- The clique of 1 is complete. -/
theorem openG {s : ℕ × ℕ} {k : ℕ} {path : List ℕ} (g : DeadR d N (Js q sq h N) k ((jobG q sq h N d s).state d N path).2 0) :
    (jobG q sq h N d s).Dead d N (Js q sq h N) (range N \ Js q sq h N) (Clu N (Js q sq h N)) k path N := Dead.openR g

/-! ### The numbers of G(q) -/

theorem clique_jobs (S : Setting q sq p h N d nu) {w : ℕ} (two : 2 ≤ w)
    (dead : (jobK q sq h N d).Dead d N (Js q sq h N) (Js q sq h N) (fun B => B = ∅) (w-2) [] 0) : CliqueLe q sq w :=
  clique_wheel S.facts two fun _ a1 aa => clique_bound S.facts S.circle S.two dead a1 aa

theorem cluster_jobs (S : Setting q sq p h N d nu) {w c T2 : ℕ} {reps reps2 : List ℕ} (cw : CliqueLe q sq w) (wc : w < c) (three : 3 ≤ c)
    (R : Reps q sq h N T reps)
    (dead : ∀ r ∈ reps, (jobT q sq h N d T r).Dead d N (Js q sq h N) (Is q sq h N T r)
      (fun B => 0 ∉ B ∧ Clu N (Js q sq h N) (insert 0 B)) (c-3) [] 0)
    (R2 : Reps2 q sq h N T2 reps2) (none : ∀ r ∈ reps2, DeadP d N (Js q sq h N) (Is q sq h N T2 r) (c-3) (wR q sq h N d r) 0) : ClusterLe q sq c :=
  cluster_wheel S.facts cw wc three (fun _ _ P cl ne => tri_bound S.facts S.circle S.two R dead P cl ne)
    fun _ P mat _ hx x1 => pair_bound S.facts S.circle (Nat.lt_of_lt_of_le Nat.two_pos S.two) R2 none P mat hx x1

/-- The excess from the searches for s+2 parts, s = 0, 1, ..., c-e-4. -/
theorem excess_jobs (S : Setting q sq p h N d nu) {w c e : ℕ} {reps : List ℕ} (cw : CliqueLe q sq w) (cc : ClusterLe q sq c)
    (e2 : c ≤ 2*e+2) (R : Reps q sq h N T reps)
    (dead : ∀ s, s+e+4 ≤ c → ∀ r ∈ reps, (jobA q sq h N d T s ((e+s+3)*(s+1)/(s+2)) r).Dead d N (Js q sq h N) (Js q sq h N)
      (fun B => (Clu N (Js q sq h N) B ∧ Few N (Js q sq h N) (s+1) B) ∧ B.card ≤ (e+s+3)*(s+1)/(s+2)) (e+s) [] 0)
    (x : W q) (H : Finset (W q)) (nb : ∀ y ∈ H, (base q sq).Adj x y) (side : w ≤ e+1 ∨ (w ≤ e+2 ∧ bar x ∉ H))
    (mu : Multi (base q sq) H) : H.card ≤ parts (base q sq) H + e := by
  refine excess_parts S.facts cw cc e2 (fun s one le A B P b ne => ?_) x H nb side mu
  obtain ⟨s,rfl⟩ : ∃ l, s = l+1 := ⟨s-1,by omega⟩
  exact alone_bound S.facts S.circle S.two R (dead s (by omega)) A B P b ne

end Copies.Wheel

#print axioms Copies.Wheel.clique_jobs
#print axioms Copies.Wheel.cluster_jobs
#print axioms Copies.Wheel.excess_jobs
