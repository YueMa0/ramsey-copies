/- Counting in all places at once.  Let R and J be sets of residues modulo N, and let J be written down twice, as a set of numbers below
   2N.  Then the digit N+v of the product of the two words is the number of points of R that are joined to v.  When the product is
   subtracted from a number with equal digits, all these numbers are compared with a bound at once, and the answers are single bits:
   one shift and one `land` remove from a set all points with too many neighbours in R. -/
import RamseyCopies.Parts

namespace Copies.Wheel
open Finset Search

variable {d N : ℕ} {J I : Finset ℕ}

/-! ### Numbers with given digits -/

theorem digits_lt (f : ℕ → ℕ) : ∀ n, (∀ j < n, f j < 2^d) → ∑ j ∈ range n, f j * 2^(d*j) < 2^(d*n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have a := ih fun j hj => h j (by omega)
    have b := h n (by omega)
    rw [sum_range_succ,show d*(n+1) = d + d*n by ring,pow_add]
    calc _ < 2^(d*n) + f n * 2^(d*n) := by omega
      _ = (f n + 1) * 2^(d*n) := by ring
      _ ≤ 2^d * 2^(d*n) := Nat.mul_le_mul_right _ b

theorem digits_bit (f : ℕ → ℕ) {i : ℕ} (hi : i < d) : ∀ n, (∀ j < n, f j < 2^d) → ∀ j < n,
    (∑ j ∈ range n, f j * 2^(d*j)).testBit (d*j+i) = (f j).testBit i := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro h j hj
    have a := digits_lt f n fun j hj => h j (by omega)
    rw [sum_range_succ,add_comm,mul_comm,Nat.testBit_two_pow_mul_add _ a]
    rcases Nat.lt_or_ge j n with c|c
    · have : d*j+i < d*n := by
        have := Nat.mul_le_mul_left d (show j+1 ≤ n from c)
        rw [Nat.mul_succ] at this
        omega
      rw [ite_eq_left this]
      exact ih (fun j hj => h j (by omega)) j c
    · obtain rfl : j = n := by omega
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-- The digits of a product of two words. -/
theorem word_mul {R S : Finset ℕ} {n : ℕ} (h : ∀ a ∈ R, ∀ b ∈ S, a+b < n) :
    word d R * word d S = ∑ j ∈ range n, (R.filter fun a => a ≤ j ∧ j-a ∈ S).card * 2^(d*j) := by
  have e : ∀ a ∈ R, 2^(d*a) * word d S = ∑ j ∈ range n, if a ≤ j ∧ j-a ∈ S then 2^(d*j) else 0 := by
    intro a ha
    rw [← sum_filter]
    unfold word
    rw [mul_sum]
    refine sum_bij' (fun b _ => a+b) (fun j _ => j-a) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      exact mem_filter.mpr ⟨mem_range.mpr (h a ha b hb),by omega,by rwa [Nat.add_sub_cancel_left]⟩
    · exact fun j hj => (mem_filter.mp hj).2.2
    · exact fun b _ => Nat.add_sub_cancel_left a b
    · intro j hj
      have := (mem_filter.mp hj).2.1
      change a+(j-a) = j
      omega
    · intro b _
      rw [← pow_add,Nat.mul_add]
  have first : word d R * word d S = ∑ a ∈ R, 2^(d*a) * word d S := by
    conv_lhs => rw [word,sum_mul]
  rw [first,sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-! ### A set modulo N, written down twice -/

/-- The numbers below 2N that belong to J modulo N. -/
def twice (N : ℕ) (J : Finset ℕ) : Finset ℕ := (range (2*N)).filter fun i => i % N ∈ J

theorem word_twice (hJ : J ⊆ range N) : Nat.mul (word d J) (2^(d*N)+1) = word d (twice N J) := by
  have e : twice N J = J ∪ J.image (· + N) := by
    ext i
    constructor
    · intro h
      obtain ⟨a,b⟩ := mem_filter.mp h
      have a := mem_range.mp a
      rcases Nat.lt_or_ge i N with c|c
      · rw [Nat.mod_eq_of_lt c] at b
        exact mem_union_left _ b
      · rw [Nat.mod_eq_sub_mod c,Nat.mod_eq_of_lt (by omega)] at b
        exact mem_union_right _ (mem_image.mpr ⟨i-N,b,by omega⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · have := mem_range.mp (hJ h)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.mod_eq_of_lt this]⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        have := mem_range.mp (hJ hj)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_mod_right,Nat.mod_eq_of_lt this]⟩
  have dis : Disjoint J (J.image (· + N)) := disjoint_left.mpr fun i a b => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    have := mem_range.mp (hJ a)
    have : j+N < N := this
    omega
  rw [e]
  unfold word
  rw [sum_union dis,sum_image (fun a _ b _ f => Nat.add_right_cancel f)]
  change (∑ i ∈ J, 2^(d*i)) * (2^(d*N)+1) = _
  rw [mul_add,mul_one,add_comm,sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← pow_add,Nat.mul_add]

/-- J moved by x, from the doubled word: the digits N, N+1, … of the product. -/
theorem turn2 (hd : 0 < d) (hI : I ⊆ range N) {S : Finset ℕ} (hS : S ⊆ range N) {x : ℕ} (hx : x < N) :
    Nat.land (Nat.shiftRight (Nat.mul (word d (twice N I)) (2^(d*x))) (d*N)) (word d S) = word d (S ∩ spin N x I) := by
  rw [land_word hd]
  congr 1
  ext i
  rw [mem_filter,mem_inter]
  refine and_congr_right fun hi => ?_
  have iN := mem_range.mp (hS hi)
  change ((word d (twice N I) * 2^(d*x)) >>> (d*N)).testBit (d*i) = true ↔ _
  have le : d*x ≤ d*N + d*i := (Nat.mul_le_mul_left d hx.le).trans (Nat.le_add_right _ _)
  have sub : d*N + d*i - d*x = d*(i+(N-x)) := by
    rw [← Nat.mul_add,← Nat.mul_sub]
    congr 1
    omega
  rw [Nat.testBit_shiftRight,Nat.testBit_mul_two_pow,decide_eq_true le,Bool.true_and,sub,word_digit hd,decide_eq_true_iff,mem_spin hI hx iN]
  constructor
  · exact fun h => (mem_filter.mp h).2
  · exact fun h => mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩

/-! ### The sieve -/

/-- The product of the words of R and of J, written down twice, counts the neighbours in R. -/
theorem count_all (c : Ctx d N J) {R : Finset ℕ} (hR : R ⊆ range N) : ∃ f : ℕ → ℕ, (∀ j, f j ≤ N) ∧
    (∀ v < N, f (N+v) = (R ∩ spin N v J).card) ∧ Nat.mul (word d R) (word d (twice N J)) = ∑ j ∈ range (3*N), f j * 2^(d*j) := by
  refine ⟨fun j => (R.filter fun a => a ≤ j ∧ j-a ∈ twice N J).card,fun j => (card_le_card (filter_subset _ _)).trans (card_range hR),?_,
    word_mul fun a ha b hb => ?_⟩
  · intro v hv
    change (R.filter fun a => a ≤ N+v ∧ N+v-a ∈ twice N J).card = _
    congr 1
    ext a
    rw [mem_filter,mem_inter]
    refine and_congr_right fun ha => ?_
    have aN := mem_range.mp (hR ha)
    have e : N+v-a = v+(N-a) := by omega
    have s : v ∈ spin N a J ↔ a ∈ spin N v J := ⟨c.sym a aN v hv,c.sym v hv a aN⟩
    rw [← s,mem_spin c.sub aN hv,e]
    constructor
    · exact fun h => (mem_filter.mp h.2).2
    · exact fun h => ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
  · have := mem_range.mp (hR ha)
    have := mem_range.mp (mem_filter.mp hb).1
    omega

/-- The top bit of a digit. -/
theorem top_bit {n u : ℕ} (hu : u < 2^(n+1)) : u.testBit n = decide (2^n ≤ u) := by
  rcases Nat.lt_or_ge u (2^n) with h|h
  · rw [Nat.testBit_lt_two_pow h,decide_eq_false (by omega)]
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_succ] at hu
    rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega),decide_eq_true h]
    rfl

/-- The digits of a number u in all places, minus the product. -/
theorem less_all {f : ℕ → ℕ} {n u : ℕ} (hf : ∀ j, f j ≤ u) :
    Nat.sub (Nat.mul u (word d (range n))) (∑ j ∈ range n, f j * 2^(d*j)) = ∑ j ∈ range n, (u - f j) * 2^(d*j) := by
  apply Nat.sub_eq_of_eq_add
  change u * word d (range n) = _
  rw [← sum_add_distrib,word,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Nat.sub_add_cancel (hf j)]

theorem more_all {f : ℕ → ℕ} {n u p : ℕ} (hf : ∀ j, f j ≤ u) :
    Nat.add (∑ j ∈ range n, (u - f j) * 2^(d*j)) (Nat.mul p (word d (range n))) = ∑ j ∈ range n, (u + p - f j) * 2^(d*j) := by
  change _ + p * word d (range n) = _
  rw [word,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Nat.sub_add_comm (hf j)]

/-- The points v of X with f(N+v) ≤ T. -/
theorem pick (hd : 0 < d) {f : ℕ → ℕ} {T : ℕ} (hT : T < 2^(d-1)) {X : Finset ℕ} (hX : X ⊆ range N) :
    Nat.land (Nat.shiftRight (∑ j ∈ range (3*N), (2^(d-1) + T - f j) * 2^(d*j)) (d*N+(d-1))) (word d X) =
      word d (X.filter fun v => f (N+v) ≤ T) := by
  have dd : d-1+1 = d := by omega
  have two : 2^d = 2^(d-1) + 2^(d-1) := by
    conv_lhs => rw [← dd,pow_succ]
    omega
  rw [land_word hd]
  congr 1
  refine filter_congr fun v hv => ?_
  have vN := mem_range.mp (hX hv)
  change ((∑ j ∈ range (3*N), (2^(d-1) + T - f j) * 2^(d*j)) >>> (d*N+(d-1))).testBit (d*v) = true ↔ _
  rw [Nat.testBit_shiftRight,show d*N+(d-1)+d*v = d*(N+v)+(d-1) by ring,
    digits_bit (fun j => 2^(d-1) + T - f j) (by omega) (3*N) (fun j _ => by omega) (N+v) (by omega),
    top_bit (by rw [dd]; omega),decide_eq_true_iff]
  omega

end Copies.Wheel
