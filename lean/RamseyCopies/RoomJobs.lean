/- The searches with a largest first clique as jobs that can be cut into pieces, and the numbers c and e of G(q) from their answers.
   The clique number comes from the search `jobK` of Jobs.lean. -/
import RamseyCopies.Largest

namespace Copies.Wheel
open Finset SimpleGraph Search Copies.Double

section jobs
variable (q sq h N d T : ℕ) [NeZero q]

/-- The word of the differences that do not belong to J. -/
noncomputable def wN : ℕ := Nat.xor (Nat.div (2^(d*N)-1) (2^d-1)) (wJ q sq h N d)

/-- The first clique contains ∞, 0 and h^r and is a largest one; the second set is a disjoint union of cliques with 1. -/
noncomputable def jobL (w g r : ℕ) : Job where
  j := wJ q sq h N d
  i := wI q sq h N d T r
  e := endT d N (wJ q sq h N d) (wN q sq h N d) w g
  p := wA q sq h N d T r
  y := wB q sq h N d T r

/-- The same with 1 alone and at most s further cliques. -/
noncomputable def jobS (s w g r : ℕ) : Job where
  j := wJ q sq h N d
  i := wJ q sq h N d
  e := endA d N (wJ q sq h N d) s w g
  p := wA q sq h N d T r
  y := wE q sq h N d r

/-- The second search after the state u of the first one, when k points are needed. -/
noncomputable def huntL (w g k : ℕ) (u : ℕ × ℕ) : Hunt := huntT N (wJ q sq h N d) (wN q sq h N d) w g k u.2
noncomputable def huntS (s w g k : ℕ) (u : ℕ × ℕ) : Hunt := huntA (wJ q sq h N d) (wN q sq h N d) s w g k u.2

/-- Points and pairs, with 1 and h^r joined. -/
noncomputable def huntQ (r : ℕ) : Hunt := huntP N (wJ q sq h N d) (wI q sq h N d T r) (wN q sq h N d) (wR q sq h N d r)
end jobs

variable {q : ℕ} [NeZero q] {sq p h N d T : ℕ} {nu : Fin q} {w g k r s : ℕ} {u : ℕ × ℕ} {path : List ℕ}

theorem wN_word (S : Setting q sq p h N d nu) : wN q sq h N d = word d (range N \ Js q sq h N) := by
  unfold wN
  rw [full_word S.ctx rfl rfl,wJ_word,word_xor S.ctx.hd S.ctx.sub]

theorem fitL (S : Setting q sq p h N d nu) (half : N + 2*w ≤ 2^(d-1)) (g r : ℕ) : (jobL q sq h N d T w g r).Fit d N (Js q sq h N)
    (Is q sq h N T r) (With0 N (Js q sq h N) w g) where
  ctx := S.ctx
  sub := Is_sub r
  jw := wJ_word
  iw := wI_word r
  e := by
    have := endT_ok (g := g) S.ctx half
    rwa [← wJ_word,← wN_word S] at this

theorem fitS (S : Setting q sq p h N d nu) (half : N + 2*w ≤ 2^(d-1)) (s g r : ℕ) : (jobS q sq h N d T s w g r).Fit d N (Js q sq h N)
    (Js q sq h N) (Isolated N (Js q sq h N) s w g) where
  ctx := S.ctx
  sub := S.ctx.sub
  jw := wJ_word
  iw := wJ_word
  e := by
    have := endA_ok (g := g) (s := s) S.ctx half
    rwa [← wJ_word] at this

theorem goodL (S : Setting q sq p h N d nu) (half : N + 2*w ≤ 2^(d-1)) (g k : ℕ) (u : ℕ × ℕ) :
    (huntL q sq h N d w g k u).Good d N (Js q sq h N) (Js q sq h N) := by
  unfold huntL
  rw [wJ_word,wN_word S]
  exact huntT_good S.ctx half

theorem goodS (S : Setting q sq p h N d nu) (half : N + 2*w ≤ 2^(d-1)) (s g k : ℕ) (u : ℕ × ℕ) :
    (huntS q sq h N d s w g k u).Good d N (Js q sq h N) (Js q sq h N) := by
  unfold huntS
  rw [wJ_word,wN_word S]
  exact huntA_good S.ctx half

theorem goodQ (S : Setting q sq p h N d nu) (half : N + 2 ≤ 2^(d-1)) (r : ℕ) :
    (huntQ q sq h N d T r).Good d N (Js q sq h N) (Is q sq h N T r) := by
  unfold huntQ
  rw [wJ_word,wN_word S,wI_word]
  exact huntP_good S.ctx half (Is_sub r)

/-- The state has no solution with K points: for the second searches. -/
abbrev Hunt.Cold (d N : ℕ) (J I : Finset ℕ) (v : Hunt) (K : ℕ) (ways : List (Bool × ℕ)) (lo : ℕ) : Prop := Wheel.Cold d N J I v.p K (v.stage d N ways) lo
abbrev Hunt.ColdY (d N : ℕ) (J I : Finset ℕ) (v : Hunt) (K : ℕ) (ways : List (Bool × ℕ)) (lo : ℕ) : Prop := Wheel.ColdY d N J I v.p K (v.stage d N ways) lo

/-- The first clique is complete. -/
theorem openL (S : Setting q sq p h N d nu) {I : Finset ℕ}
    (a : (huntL q sq h N d w g k ((jobL q sq h N d T w g r).state d N path)).Cold d N (Js q sq h N) (Js q sq h N) k [] 0) :
    (jobL q sq h N d T w g r).DeadK d N (Js q sq h N) I (With0 N (Js q sq h N) w g) k path N := by
  unfold huntL Hunt.Cold at a
  rw [wJ_word,wN_word S] at a
  exact with0_open S.ctx a

theorem openS (pos : 0 < k) {I : Finset ℕ}
    (a : (huntS q sq h N d s w g k ((jobS q sq h N d T s w g r).state d N path)).ColdY d N (Js q sq h N) (Js q sq h N) k [] 0) :
    (jobS q sq h N d T s w g r).DeadK d N (Js q sq h N) I (Isolated N (Js q sq h N) s w g) k path N := by
  unfold huntS Hunt.ColdY at a
  rw [wJ_word] at a
  exact isolated_open a pos

/-! ### The numbers of G(q) -/

/-- c, with a largest first clique. -/
theorem cluster_large (S : Setting q sq p h N d nu) {c T2 : ℕ} {reps reps2 : List ℕ} (two : 2 ≤ w) (wc : w < c) (three : 3 ≤ c)
    (deadK : (jobK q sq h N d).Dead d N (Js q sq h N) (Js q sq h N) (fun B => B = ∅) (w-2) [] 0) (R : Reps q sq h N T reps)
    (dead : ∀ r ∈ reps, (jobL q sq h N d T w c r).DeadK d N (Js q sq h N) (Is q sq h N T r) (With0 N (Js q sq h N) w c) (c-3) [] 0)
    (R2 : Reps2 q sq h N T2 reps2)
    (none : ∀ r ∈ reps2, (huntQ q sq h N d T2 r).ColdY d N (Js q sq h N) (Is q sq h N T2 r) (c-3) [] 0) : ClusterLe q sq c := by
  have bd : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2 :=
    fun _ a1 aa => clique_bound S.facts S.circle S.two deadK a1 aa
  refine cluster_rooms S.facts (clique_jobs S two deadK) wc three bd (fun A B P cl rm ne => ?_)
    fun _ P mat _ hx x1 => pair_bound S.facts S.circle (Nat.lt_of_lt_of_le Nat.two_pos S.two) R2 (fun r hr => pairs_cold S.ctx (none r hr)) P mat hx x1
  have small := union_room S.facts bd P (empty_subset B) (by simp)
  rw [card_empty] at small
  exact tri_room S.facts S.circle S.two R (by omega) dead P cl rm ne (by omega)

/-- The excess, from the searches with s = 2, 3, …, c-e-3 further cliques. -/
theorem excess_large (S : Setting q sq p h N d nu) {c e : ℕ} {reps : List ℕ} (two : 2 ≤ w) (cc : ClusterLe q sq c) (e2 : c ≤ 2*e+2)
    (deadK : (jobK q sq h N d).Dead d N (Js q sq h N) (Js q sq h N) (fun B => B = ∅) (w-2) [] 0) (R : Reps q sq h N T reps)
    (dead : ∀ s, 2 ≤ s → s+e+3 ≤ c → ∀ r ∈ reps, (jobS q sq h N d T s w (e+s+2) r).DeadK d N (Js q sq h N) (Js q sq h N)
      (Isolated N (Js q sq h N) s w (e+s+2)) (e+s-1) [] 0)
    (x : W q) (H : Finset (W q)) (nb : ∀ y ∈ H, (base q sq).Adj x y) (side : w ≤ e+1 ∨ (w ≤ e+2 ∧ bar x ∉ H))
    (mu : Multi (base q sq) H) : H.card ≤ parts (base q sq) H + e := by
  have bd : ∀ A : Finset (Fin q), (∀ x ∈ A, qr sq x = true) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → qr sq (x-y) = true) → A.card ≤ w-2 :=
    fun _ a1 aa => clique_bound S.facts S.circle S.two deadK a1 aa
  refine excess_rooms S.facts (clique_jobs S two deadK) cc e2 bd (fun s two le A B P b rm ne => ?_) x H nb side mu
  have small := union_room S.facts bd P (empty_subset B) (by simp)
  rw [card_empty] at small
  exact iso_room S.facts S.circle S.two R (by omega) (dead s two le) P b rm ne (by omega)

end Copies.Wheel

#print axioms Copies.Wheel.cluster_large
#print axioms Copies.Wheel.excess_large
