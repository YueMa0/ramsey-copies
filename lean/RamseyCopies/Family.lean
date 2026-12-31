/- The two lemmas for all larger numbers of copies.  The map s of lemma B for m₀ copies gives one for every m ≥ m₀ (`stretch`), and the
   new points of lemma A for m₀ copies can be kept for every m ≥ m₀.  So R(9, m+5) ≥ 124 m + 1 for m ≥ 10,
   R(12, m+8) ≥ 316 m + 12 for m ≥ 10 and R(13, m+9) ≥ 484 m + 89 for m ≥ 11. -/
import RamseyCopies.Plain
import RamseyCopies.Flip61
import RamseyCopies.Add157
import RamseyCopies.Add241

namespace Copies
open Finset SimpleGraph RamseyIncrement

universe u v
variable {V : Type u} {G : SimpleGraph V} {bar : V → V} {m₀ m : ℕ}

/-- The residues modulo m₀ are read as numbers of absolute value at most m₀/2 and taken modulo m ≥ m₀.  When the residue is m₀/2,
`side` decides between m₀/2 and -m₀/2. -/
theorem stretch [NeZero m₀] [NeZero m] (le : m₀ ≤ m) (side : V → Bool) (hside : ∀ x, side (bar x) = !side x)
    (s : V → Fin m₀) (odd : ∀ x, s (bar x) = -s x) :
    ∃ t : V → Fin m, (∀ x, t (bar x) = -t x) ∧ (∀ x y, t x = t y → s x = s y) ∧ ∀ x, t x = 0 ↔ s x = 0 := by
  have neg : ∀ {n : ℕ} [NeZero n] (a : Fin n), (-a).val = if a.val = 0 then 0 else n - a.val := by
    intro n _ a
    have e : (-a).val = (n - a.val) % n := rfl
    have := a.isLt
    rw [e]
    split_ifs with z
    · rw [z,Nat.sub_zero,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  let f : V → ℕ := fun x => if m₀ < 2*(s x).val ∨ (2*(s x).val = m₀ ∧ side x = true) then (s x).val + (m - m₀) else (s x).val
  have hf : ∀ x, f x = if m₀ < 2*(s x).val ∨ (2*(s x).val = m₀ ∧ side x = true) then (s x).val + (m - m₀) else (s x).val :=
    fun _ => rfl
  have lt : ∀ x, f x < m := by
    intro x
    have := (s x).isLt
    rw [hf]
    split_ifs <;> omega
  have zero : ∀ x, f x = 0 ↔ (s x).val = 0 := by
    intro x
    have := (s x).isLt
    rw [hf]
    split_ifs <;> omega
  have z0 : ∀ {n : ℕ} [NeZero n] (a : Fin n), a = 0 ↔ a.val = 0 := fun a => ⟨fun h => by rw [h]; rfl,fun h => Fin.ext h⟩
  refine ⟨fun x => ⟨f x,lt x⟩,fun x => Fin.ext ?_,fun x y h => Fin.ext ?_,fun x => ?_⟩
  · -- the only computation: a = s x and b = s (bar x) as numbers
    have key : ∀ (a b : ℕ) (r : Bool), a < m₀ → b = (if a = 0 then 0 else m₀ - a) →
        (if m₀ < 2*b ∨ (2*b = m₀ ∧ (!r) = true) then b + (m - m₀) else b) =
          if (if m₀ < 2*a ∨ (2*a = m₀ ∧ r = true) then a + (m - m₀) else a) = 0 then 0
          else m - if m₀ < 2*a ∨ (2*a = m₀ ∧ r = true) then a + (m - m₀) else a := by
      intro a b r lt hb
      rcases Nat.eq_zero_or_pos a with rfl|pos
      · rw [ite_eq_left rfl] at hb
        subst hb
        have h1 : ¬(m₀ < 2*0 ∨ (2*0 = m₀ ∧ (!r) = true)) := by omega
        have h2 : ¬(m₀ < 2*0 ∨ (2*0 = m₀ ∧ r = true)) := by omega
        rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left rfl]
      · rw [ite_eq_right (by omega)] at hb
        subst hb
        cases r <;> simp only [Bool.not_false,Bool.not_true,and_true,Bool.false_eq_true,and_false,or_false] <;>
          split_ifs <;> omega
    rw [neg]
    change f (bar x) = if f x = 0 then 0 else m - f x
    rw [hf,hf,hside]
    exact key _ _ _ (s x).isLt (by rw [odd,neg])
  · have h' : f x = f y := congrArg Fin.val h
    have a := (s x).isLt
    have b := (s y).isLt
    rw [hf,hf] at h'
    split_ifs at h' <;> omega
  · rw [z0,z0]
    exact zero x

/-- Lemma B for every number m ≥ m₀ of copies, from a map s modulo m₀. -/
theorem ramsey_flipped_all [Fintype V] [NeZero m₀] (A : Antipodal G bar) {w c i F e δ : ℕ} (hw : ∀ S, Joined G S → S.card ≤ w)
    (hc : ∀ S, Cluster G S → S.card ≤ c) (hi : ∀ S, Apart G S → S.card ≤ i) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → bar x ∉ H → Multi G H → H.card ≤ parts G H + e)
    (side : V → Bool) (hside : ∀ x, side (bar x) = !side x) (s : V → Fin m₀) (odd : ∀ x, s (bar x) = -s x)
    (hs : ∀ j, j ≠ 0 → ∀ S, (∀ x ∈ S, s x = j) → Joined G S → S.card ≤ δ) {z : ℕ}
    (zero : (univ.filter fun x => s x = 0).card = z) (m : ℕ) (le : m₀ ≤ m) :
    m * Fintype.card V - z + 1 ≤ ramseyNumber (max c (w+δ) + 1) (max F (m + max e (i-2)) + 1) := by
  have : NeZero m := ⟨by have := NeZero.pos m₀; omega⟩
  obtain ⟨t,t1,t2,t3⟩ := stretch le side hside s odd
  refine ramsey_flipped A hw hc hi hF he t t1 (fun j hj S hS cl => ?_) ?_
  · rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    · refine hs (s x) (fun c => hj ?_) S (fun y hy => t2 y x ((hS y hy).trans (hS x hx).symm)) cl
      rw [← hS x hx]
      exact (t3 x).mpr c
  · rw [← zero]
    congr 1
    ext x
    simp [t3 x]

/-- Lemma A for every number m ≥ m₀ of copies, from new points with labels below m₀. -/
theorem ramsey_added_all [Fintype V] {N : Type v} [Fintype N] (A : Antipodal G bar) {w c F e f : ℕ}
    (hw : ∀ S, Joined G S → S.card ≤ w) (hc : ∀ S, Cluster G S → S.card ≤ c) (hF : ∀ S, Multi G S → S.card ≤ F)
    (he : ∀ x H, (∀ y ∈ H, G.Adj x y) → Multi G H → H.card ≤ parts G H + e) (wc : w ≤ c)
    (S : N → Finset (Fin m₀)) (H : SimpleGraph N) (two : ∀ v, (S v).card ≤ 2)
    (star : ∀ (a : Fin m₀) (R : Finset N), Joined H R → (∀ v ∈ R, a ∈ S v) → R.card + w ≤ c)
    (red : ∀ R : Finset N, Joined H R → R.card ≤ c)
    (blue : ∀ B : Finset N, Apart H B → B.card ≤ f ∧ B.card ≤ (B.biUnion S).card) (m : ℕ) (le : m₀ ≤ m) :
    m * Fintype.card V + Fintype.card N + 1 ≤ ramseyNumber (c+1) (max (F+f) (m+e) + 1) := by
  classical
  refine ramsey_added A hw hc hF he (fun v => (S v).map (Fin.castLEEmb le)) H (fun v => by rw [card_map]; exact two v)
    (fun a R cl ha => ?_) red fun B ap => ?_
  · rcases R.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simpa using wc
    · obtain ⟨b,_,rfl⟩ := mem_map.mp (ha v hv)
      exact star b R cl fun u hu => (mem_map' _).mp (ha u hu)
  · have : (B.biUnion fun v => (S v).map (Fin.castLEEmb le)) = (B.biUnion S).map (Fin.castLEEmb le) := by
      ext a
      simp only [mem_biUnion,mem_map]
      constructor
      · rintro ⟨v,hv,b,hb,rfl⟩
        exact ⟨b,⟨v,hv,hb⟩,rfl⟩
      · rintro ⟨b,⟨v,hv,hb⟩,rfl⟩
        exact ⟨v,hv,b,hb,rfl⟩
    rw [this,card_map]
    exact blue B ap

open Copies.Double Copies.Bits

/-- R(9, m+5) ≥ 124 m + 1 for m ≥ 10. -/
theorem Flip61.family (m : ℕ) (hm : 10 ≤ m) : 124*m + 1 ≤ ramseyNumber 9 (m+5) := by
  have := ramsey_flipped_all (δ := 2) (antipodal Q61.facts) Q61.w6 Q61.c8 (fun _ ind => indep_le Q61.facts Q61.w6 ind)
    (fun _ mu => multi_le Q61.facts Q61.w6 Q61.c8 mu) Flip61.e4 (fun u => u.2) (fun _ => rfl) (Flip61.sOf 10 Flip61.T10)
    Flip61.table10.odd Flip61.table10.class_le Flip61.table10.zero m hm
  rw [show max (max (2*6) 8) (m + max 4 (6-2)) + 1 = m+5 by omega,card_W] at this
  have t : m * (2*(61+1)) - 0 + 1 ≤ ramseyNumber 9 (m+5) := this
  omega

/-- R(12, m+8) ≥ 316 m + 12 for m ≥ 10. -/
theorem New.family157 (m : ℕ) (hm : 10 ≤ m) : 316*m + 12 ≤ ramseyNumber 12 (m+8) := by
  have g := New.good157
  have := ramsey_added_all (f := 1) (antipodal Q157.facts) Q157.w8 Q157.c11 (fun _ mu => multi_le Q157.facts Q157.w8 Q157.c11 mu)
    Q157.e7 (by decide) (labels 10 New.S157_10) (graphOf 11 New.R157_10) (fun v => (g.size v).1)
    (fun a R cl ha => by have := g.star_le a R cl ha; omega) g.red_le (g.blue_le (by decide)) m hm
  rw [show max (max (2*8) 11 + 1) (m+7) + 1 = m+8 by omega,card_W,Fintype.card_fin] at this
  have t : m * (2*(157+1)) + 11 + 1 ≤ ramseyNumber 12 (m+8) := this
  omega

/-- R(13, m+9) ≥ 484 m + 89 for m ≥ 11. -/
theorem New.family241 (m : ℕ) (hm : 11 ≤ m) : 484*m + 89 ≤ ramseyNumber 13 (m+9) := by
  have g := New.good11
  have := ramsey_added_all (f := 3) (antipodal Q241.facts) Q241.w8 Q241.c12 Q241.F16
    Q241.e8 (by decide) (labels 11 New.S241_11) (graphOf 88 New.R241_11) (fun v => (g.size v).1)
    (fun a R cl ha => by have := g.star_le a R cl ha; omega) g.red_le (g.blue_le (by decide)) m hm
  rw [show max (16+3) (m+8) + 1 = m+9 by omega,card_W,Fintype.card_fin] at this
  have t : m * (2*(241+1)) + 88 + 1 ≤ ramseyNumber 13 (m+9) := this
  omega

/-- For every m ≥ 10 there is a graph on 124 m points without 9 pairwise adjacent and without m+5 pairwise non-adjacent points. -/
theorem plain_family61 (m : ℕ) (hm : 10 ≤ m) : ∃ G : SimpleGraph (Fin (124*m)),
    (∀ t : Finset (Fin (124*m)), t.card = 9 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin (124*m)), t.card = m+5 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) :=
  plain_of_lt (Flip61.family m hm)

/-- For every m ≥ 10 there is a graph on 316 m + 11 points without 12 pairwise adjacent and without m+8 pairwise non-adjacent points. -/
theorem plain_family157 (m : ℕ) (hm : 10 ≤ m) : ∃ G : SimpleGraph (Fin (316*m+11)),
    (∀ t : Finset (Fin (316*m+11)), t.card = 12 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin (316*m+11)), t.card = m+8 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) :=
  plain_of_lt (New.family157 m hm)

/-- For every m ≥ 11 there is a graph on 484 m + 88 points without 13 pairwise adjacent and without m+9 pairwise non-adjacent points. -/
theorem plain_family241 (m : ℕ) (hm : 11 ≤ m) : ∃ G : SimpleGraph (Fin (484*m+88)),
    (∀ t : Finset (Fin (484*m+88)), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin (484*m+88)), t.card = m+9 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) :=
  plain_of_lt (New.family241 m hm)

end Copies

#print axioms Copies.stretch
#print axioms Copies.ramsey_flipped_all
#print axioms Copies.ramsey_added_all
#print axioms Copies.Flip61.family
#print axioms Copies.New.family157
#print axioms Copies.New.family241
#print axioms Copies.plain_family61
#print axioms Copies.plain_family157
#print axioms Copies.plain_family241
