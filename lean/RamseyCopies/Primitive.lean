/- The facts of Root.lean and Powers.lean from lists of length about q.  That every nonzero class is a power of g follows by
   counting, and inverses are powers of g too. -/
import RamseyCopies.Root
import RamseyCopies.Powers

namespace Copies.Double
open Finset Spaced Circle

variable {q : ℕ} [NeZero q] {sq p g : ℕ} {nu : Fin q}

/-- As `Small`, with the order of g instead of the two fields that say that something exists. -/
structure Primitive (q sq p g : ℕ) [NeZero q] (nu : Fin q) : Prop where
  small : sq < 2^q
  even : 2 ∣ q-1
  two : 2 < q
  zero : sq.testBit 0 = false
  per : g^(q-1) % q = 1
  pow : ∀ k < q-1, g^k % q ≠ 0 ∧ sq.testBit (g^k % q) = (k % 2 == 0)
  ord : ∀ d < q-1, 0 < d → g^d % q ≠ 1
  minus : qr sq (-Fin.ofNat q 1) = true ∧ -Fin.ofNat q 1 ≠ 0
  non : nu ≠ 0 ∧ qr sq nu = false
  turn1 : ∀ x : Fin q, x ≠ 0 → turn x ≠ 0 ∧ turn (turn x) = x ∧ qr sq (turn x) = qr sq x
  turn3 : ∀ x : Fin q, x ≠ 0 → turn x * x = -Fin.ofNat q 1
  odd : Nat.Coprime 2 p
  dist : ∀ d < 3*(2*(q+1)), 0 < d → 2^d % p ≠ 1
  large : 3*(2*(q+1)) ≤ p

theorem all_powers (h : Primitive q sq p g nu) (n : ℕ) : g^n % q ≠ 0 ∧ sq.testBit (g^n % q) = (n % 2 == 0) := by
  have pos : 0 < q-1 := by have := h.two; omega
  have e : g^n % q = g^(n % (q-1)) % q := by
    conv_lhs => rw [← Nat.div_add_mod n (q-1),pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,h.per,one_pow,
      Nat.mod_eq_of_lt (show 1 < q by have := h.two; omega),one_mul,Nat.mod_mod]
  have := h.pow _ (Nat.mod_lt n pos)
  rw [Nat.mod_mod_of_dvd n h.even] at this
  rwa [e]

theorem powers_inj (h : Primitive q sq p g nu) {i j : ℕ} (hi : i < q-1) (hj : j < q-1) (e : g^i % q = g^j % q) : i = j := by
  have key : ∀ {i j : ℕ}, i < j → j < q-1 → g^i % q = g^j % q → False := by
    intro i j lt hj e
    refine h.ord (j-i) (by omega) (by omega) ?_
    have a : g^(q-1-i) * g^i % q = g^(q-1-i) * g^j % q := Nat.ModEq.mul_left _ e
    rw [← pow_add,← pow_add,show q-1-i+i = q-1 by omega,show q-1-i+j = q-1+(j-i) by omega,pow_add,Nat.mul_mod,h.per,
      one_mul,Nat.mod_mod] at a
    exact a.symm
  rcases Nat.lt_trichotomy i j with c|c|c
  · exact (key c hj e).elim
  · exact c
  · exact (key c hi e.symm).elim

theorem all_classes (h : Primitive q sq p g nu) (x : Fin q) (hx : x ≠ 0) : ∃ k < q-1, g^k % q = x.val := by
  have inj : Set.InjOn (fun k => Fin.ofNat q (g^k)) (range (q-1) : Set ℕ) := by
    intro i hi j hj e
    exact powers_inj h (mem_range.mp hi) (mem_range.mp hj) (congrArg Fin.val e)
  have sub : (range (q-1)).image (fun k => Fin.ofNat q (g^k)) ⊆ univ.erase 0 := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨fun c => (all_powers h k).1 ?_,mem_univ _⟩
    exact congrArg Fin.val c
  have all := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,card_range,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin])
  have := all ▸ mem_erase.mpr ⟨hx,mem_univ x⟩
  obtain ⟨k,hk,e⟩ := mem_image.mp this
  exact ⟨k,mem_range.mp hk,congrArg Fin.val e⟩

theorem small_of_primitive (h : Primitive q sq p g nu) : Small q sq p g nu where
  small := h.small
  even := h.even
  two := h.two
  zero := h.zero
  per := h.per
  pow := h.pow
  onto := all_classes h
  minus := h.minus
  non := h.non
  inv t ht := by
    have t0 : t ≠ 0 := by
      rintro rfl
      have : sq.testBit 0 = true := ht
      rw [h.zero] at this
      cases this
    obtain ⟨k,hk,e⟩ := all_classes h t t0
    have ev := (all_powers h k).2
    rw [e] at ev
    have ht : sq.testBit t.val = true := ht
    rw [ht] at ev
    have ek : k % 2 = 0 := by simpa using ev.symm
    refine ⟨Fin.ofNat q (g^(q-1-k)),?_,?_⟩
    · change sq.testBit (g^(q-1-k) % q) = true
      rw [(all_powers h _).2]
      have := h.even
      simp only [beq_iff_eq]
      omega
    · apply Fin.ext
      rw [Fin.val_mul,Fin.val_ofNat,Fin.val_ofNat,← e,← Nat.mul_mod,← pow_add,show q-1-k+k = q-1 by omega,h.per,
        Nat.mod_eq_of_lt (show 1 < q by have := h.two; omega)]
  turn1 := h.turn1
  turn3 := h.turn3
  odd := h.odd
  dist := h.dist
  large := h.large

theorem powers_of_primitive (h : Primitive q sq p g nu) {r s m b nb : ℕ} (hr : g*g % q = r) (hm : 2*m = q-1)
    (par : Par s m b nb) (pat : ∀ d < m, b.testBit (s*d) = qr sq (Fin.ofNat q (r^d) - Fin.ofNat q 1)) :
    Powers q sq r s m b nb := by
  have e : ∀ i, r^i % q = g^(2*i) % q := fun i => by
    rw [← hr,← Nat.pow_mod,pow_mul,pow_two]
  refine ⟨par,fun x hx => ?_,fun i _ => ?_,?_,fun d hd pos c => ?_,pat⟩
  · have hx : sq.testBit x.val = true := hx
    have x0 : x ≠ 0 := by
      rintro rfl
      have : sq.testBit 0 = true := hx
      rw [h.zero] at this
      cases this
    obtain ⟨k,hk,f⟩ := all_classes h x x0
    have ev := (all_powers h k).2
    rw [f,hx] at ev
    have ek : k % 2 = 0 := by simpa using ev.symm
    refine ⟨k/2,by omega,Fin.ext ?_⟩
    rw [Fin.val_ofNat,e,show 2*(k/2) = k by omega,f]
  · change sq.testBit (r^i % q) = true
    rw [e,(all_powers h _).2]
    simp
  · apply Fin.ext
    rw [Fin.val_ofNat,Fin.val_ofNat,e,hm,h.per,Nat.mod_eq_of_lt (show 1 < q by have := h.two; omega)]
  · refine h.ord (2*d) (by omega) (by omega) ?_
    have := congrArg Fin.val c
    rwa [Fin.val_ofNat,Fin.val_ofNat,e,Nat.mod_eq_of_lt (show 1 < q by have := h.two; omega)] at this

end Copies.Double

#print axioms Copies.Double.small_of_primitive
#print axioms Copies.Double.powers_of_primitive
