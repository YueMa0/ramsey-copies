/- q = 397: the larger numbers of copies, with 399, 513 and 567 new points. -/
import RamseyCopies.Add397
import RamseyCopies.Ring399
import RamseyCopies.Ring513
import RamseyCopies.Ring567

namespace Copies.Q397
open RamseyIncrement

/-- R(15,29) ≥ 15524: 19 copies and 399 new points. -/
theorem bound29 : 15524 ≤ ramseyNumber 15 29 := ring_bound Ring399.conditions 19 (by decide) (by decide)
/-- R(15,30) ≥ 16434: 20 copies and 513 new points. -/
theorem bound30 : 16434 ≤ ramseyNumber 15 30 := ring_bound Ring513.conditions 20 (by decide) (by decide)
/-- R(15,31) ≥ 17284: 21 copies and 567 new points. -/
theorem bound31 : 17284 ≤ ramseyNumber 15 31 := ring_bound Ring567.conditions 21 (by decide) (by decide)
/-- R(15,32) ≥ 18080: 22 copies and 567 new points. -/
theorem bound32 : 18080 ≤ ramseyNumber 15 32 := ring_bound Ring567.conditions 22 (by decide) (by decide)
/-- R(15,33) ≥ 18876: 23 copies and 567 new points. -/
theorem bound33 : 18876 ≤ ramseyNumber 15 33 := ring_bound Ring567.conditions 23 (by decide) (by decide)
/-- R(15,34) ≥ 19672: 24 copies and 567 new points. -/
theorem bound34 : 19672 ≤ ramseyNumber 15 34 := ring_bound Ring567.conditions 24 (by decide) (by decide)

/-- R(15, m+10) ≥ 796 m + 568 for all m ≥ 21: the 567 new points for any number of copies. -/
theorem family_new (M : ℕ) (hM : 21 ≤ M) : 796*M + 568 ≤ ramseyNumber 15 (M+10) := by
  have := ring_bound Ring567.conditions M hM (by omega)
  omega

end Copies.Q397

#print axioms Copies.Q397.bound29
#print axioms Copies.Q397.family_new
#print axioms Copies.Q397.bound30
#print axioms Copies.Q397.bound31
#print axioms Copies.Q397.bound32
#print axioms Copies.Q397.bound33
#print axioms Copies.Q397.bound34
