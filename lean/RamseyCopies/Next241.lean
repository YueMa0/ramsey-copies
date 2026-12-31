/- q = 241: one more red point.  The bounds for R(13,s) of Q241.lean and Add241.lean and R(14,s) ≥ R(13,s) + 2s - 2 (Xu, Shao,
   Radziszowski; the proof in RamseyIncrement.XSR is by M. Tatarevic). -/
import RamseyCopies.Q241
import RamseyCopies.Add241
import RamseyIncrement.XSR

namespace Copies.Q241
open RamseyIncrement

/-- R(14,s) ≥ R(13,s) + 2s - 2. -/
theorem next_row {s b : ℕ} (h : b ≤ ramseyNumber 13 s) (hs : 5 ≤ s) : b + 2*s - 2 ≤ ramseyNumber 14 s := by
  have : ramseyNumber 13 s + 2*s - 2 ≤ ramseyNumber 14 s := xsr_ramsey_increment_left (by decide) hs
  omega

/-- R(14,17) ≥ 3905. -/
theorem bound14_17 : 3905 ≤ ramseyNumber 14 17 := next_row bound17 (by decide)
/-- R(14,18) ≥ 4403. -/
theorem bound14_18 : 4403 ≤ ramseyNumber 14 18 := next_row New.bound13_18 (by decide)
/-- R(14,19) ≥ 4927. -/
theorem bound14_19 : 4927 ≤ ramseyNumber 14 19 := next_row New.bound13_19 (by decide)
/-- R(14,20) ≥ 5451. -/
theorem bound14_20 : 5451 ≤ ramseyNumber 14 20 := next_row New.bound13_20 (by decide)

end Copies.Q241

#print axioms Copies.Q241.next_row
#print axioms Copies.Q241.bound14_17
#print axioms Copies.Q241.bound14_18
#print axioms Copies.Q241.bound14_19
#print axioms Copies.Q241.bound14_20
