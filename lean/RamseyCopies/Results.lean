/- The 58 lower bounds.  `ramsey_k_s` is the bound for the Ramsey number, with the definition in RamseyIncrement/RamseyNumber.lean;
   `plain_k_s` says the same with nothing but Finset, Fin and SimpleGraph.Adj: there is a graph on so many points without k pairwise
   adjacent and without s pairwise non-adjacent points. -/
import RamseyCopies.Plain
import RamseyCopies.Family
import RamseyCopies.Q293
import RamseyCopies.Q373
import RamseyCopies.Q397
import RamseyCopies.Add397
import RamseyCopies.More397
import RamseyCopies.Q433
import RamseyCopies.Q461
import RamseyCopies.Add733
import RamseyCopies.Q821
import RamseyCopies.Add953
import RamseyCopies.Next241
import RamseyCopies.Q797
import RamseyCopies.Q1277
import RamseyCopies.Add1361

namespace Copies.Results
open RamseyIncrement

/-- R(9,13) ≥ 975. -/
theorem ramsey_9_13 : 975 ≤ ramseyNumber 9 13 := Flip61.bound13
/-- A graph on 974 points without 9 pairwise adjacent and without 13 pairwise non-adjacent points. -/
theorem plain_9_13 : ∃ G : SimpleGraph (Fin 974),
    (∀ t : Finset (Fin 974), t.card = 9 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 974), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_9_13

/-- R(9,14) ≥ 1113. -/
theorem ramsey_9_14 : 1113 ≤ ramseyNumber 9 14 := Flip61.bound14
/-- A graph on 1112 points without 9 pairwise adjacent and without 14 pairwise non-adjacent points. -/
theorem plain_9_14 : ∃ G : SimpleGraph (Fin 1112),
    (∀ t : Finset (Fin 1112), t.card = 9 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 1112), t.card = 14 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_9_14

/-- R(9,15) ≥ 1241. -/
theorem ramsey_9_15 : 1241 ≤ ramseyNumber 9 15 := Flip61.bound15
/-- A graph on 1240 points without 9 pairwise adjacent and without 15 pairwise non-adjacent points. -/
theorem plain_9_15 : ∃ G : SimpleGraph (Fin 1240),
    (∀ t : Finset (Fin 1240), t.card = 9 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 1240), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_9_15

/-- R(12,17) ≥ 2845. -/
theorem ramsey_12_17 : 2845 ≤ ramseyNumber 12 17 := Q157.bound17
/-- A graph on 2844 points without 12 pairwise adjacent and without 17 pairwise non-adjacent points. -/
theorem plain_12_17 : ∃ G : SimpleGraph (Fin 2844),
    (∀ t : Finset (Fin 2844), t.card = 12 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 2844), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_12_17

/-- R(12,18) ≥ 3172. -/
theorem ramsey_12_18 : 3172 ≤ ramseyNumber 12 18 := New.bound12_18
/-- A graph on 3171 points without 12 pairwise adjacent and without 18 pairwise non-adjacent points. -/
theorem plain_12_18 : ∃ G : SimpleGraph (Fin 3171),
    (∀ t : Finset (Fin 3171), t.card = 12 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 3171), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_12_18

/-- R(13,17) ≥ 3873. -/
theorem ramsey_13_17 : 3873 ≤ ramseyNumber 13 17 := Q241.bound17
/-- A graph on 3872 points without 13 pairwise adjacent and without 17 pairwise non-adjacent points. -/
theorem plain_13_17 : ∃ G : SimpleGraph (Fin 3872),
    (∀ t : Finset (Fin 3872), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 3872), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_13_17

/-- R(13,18) ≥ 4369. -/
theorem ramsey_13_18 : 4369 ≤ ramseyNumber 13 18 := New.bound13_18
/-- A graph on 4368 points without 13 pairwise adjacent and without 18 pairwise non-adjacent points. -/
theorem plain_13_18 : ∃ G : SimpleGraph (Fin 4368),
    (∀ t : Finset (Fin 4368), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 4368), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_13_18

/-- R(13,19) ≥ 4891. -/
theorem ramsey_13_19 : 4891 ≤ ramseyNumber 13 19 := New.bound13_19
/-- A graph on 4890 points without 13 pairwise adjacent and without 19 pairwise non-adjacent points. -/
theorem plain_13_19 : ∃ G : SimpleGraph (Fin 4890),
    (∀ t : Finset (Fin 4890), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 4890), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_13_19

/-- R(13,20) ≥ 5413. -/
theorem ramsey_13_20 : 5413 ≤ ramseyNumber 13 20 := New.bound13_20
/-- A graph on 5412 points without 13 pairwise adjacent and without 20 pairwise non-adjacent points. -/
theorem plain_13_20 : ∃ G : SimpleGraph (Fin 5412),
    (∀ t : Finset (Fin 5412), t.card = 13 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 5412), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_13_20

/-- R(14,17) ≥ 3905. -/
theorem ramsey_14_17 : 3905 ≤ ramseyNumber 14 17 := Q241.bound14_17
/-- A graph on 3904 points without 14 pairwise adjacent and without 17 pairwise non-adjacent points. -/
theorem plain_14_17 : ∃ G : SimpleGraph (Fin 3904),
    (∀ t : Finset (Fin 3904), t.card = 14 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 3904), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_14_17

/-- R(14,18) ≥ 4403. -/
theorem ramsey_14_18 : 4403 ≤ ramseyNumber 14 18 := Q241.bound14_18
/-- A graph on 4402 points without 14 pairwise adjacent and without 18 pairwise non-adjacent points. -/
theorem plain_14_18 : ∃ G : SimpleGraph (Fin 4402),
    (∀ t : Finset (Fin 4402), t.card = 14 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 4402), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_14_18

/-- R(14,19) ≥ 4927. -/
theorem ramsey_14_19 : 4927 ≤ ramseyNumber 14 19 := Q241.bound14_19
/-- A graph on 4926 points without 14 pairwise adjacent and without 19 pairwise non-adjacent points. -/
theorem plain_14_19 : ∃ G : SimpleGraph (Fin 4926),
    (∀ t : Finset (Fin 4926), t.card = 14 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 4926), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_14_19

/-- R(14,20) ≥ 5451. -/
theorem ramsey_14_20 : 5451 ≤ ramseyNumber 14 20 := Q241.bound14_20
/-- A graph on 5450 points without 14 pairwise adjacent and without 20 pairwise non-adjacent points. -/
theorem plain_14_20 : ∃ G : SimpleGraph (Fin 5450),
    (∀ t : Finset (Fin 5450), t.card = 14 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 5450), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_14_20

/-- R(15,19) ≥ 5881. -/
theorem ramsey_15_19 : 5881 ≤ ramseyNumber 15 19 := Q293.bound19
/-- A graph on 5880 points without 15 pairwise adjacent and without 19 pairwise non-adjacent points. -/
theorem plain_15_19 : ∃ G : SimpleGraph (Fin 5880),
    (∀ t : Finset (Fin 5880), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 5880), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_19

/-- R(15,21) ≥ 8757. -/
theorem ramsey_15_21 : 8757 ≤ ramseyNumber 15 21 := Q397.bound21
/-- A graph on 8756 points without 15 pairwise adjacent and without 21 pairwise non-adjacent points. -/
theorem plain_15_21 : ∃ G : SimpleGraph (Fin 8756),
    (∀ t : Finset (Fin 8756), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 8756), t.card = 21 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_21

/-- R(15,22) ≥ 9567. -/
theorem ramsey_15_22 : 9567 ≤ ramseyNumber 15 22 := Q397.bound22
/-- A graph on 9566 points without 15 pairwise adjacent and without 22 pairwise non-adjacent points. -/
theorem plain_15_22 : ∃ G : SimpleGraph (Fin 9566),
    (∀ t : Finset (Fin 9566), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 9566), t.card = 22 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_22

/-- R(15,23) ≥ 10414. -/
theorem ramsey_15_23 : 10414 ≤ ramseyNumber 15 23 := Q397.bound23
/-- A graph on 10413 points without 15 pairwise adjacent and without 23 pairwise non-adjacent points. -/
theorem plain_15_23 : ∃ G : SimpleGraph (Fin 10413),
    (∀ t : Finset (Fin 10413), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 10413), t.card = 23 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_23

/-- R(15,24) ≥ 11257. -/
theorem ramsey_15_24 : 11257 ≤ ramseyNumber 15 24 := Q397.bound24
/-- A graph on 11256 points without 15 pairwise adjacent and without 24 pairwise non-adjacent points. -/
theorem plain_15_24 : ∃ G : SimpleGraph (Fin 11256),
    (∀ t : Finset (Fin 11256), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 11256), t.card = 24 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_24

/-- R(15,25) ≥ 12091. -/
theorem ramsey_15_25 : 12091 ≤ ramseyNumber 15 25 := Q397.bound25
/-- A graph on 12090 points without 15 pairwise adjacent and without 25 pairwise non-adjacent points. -/
theorem plain_15_25 : ∃ G : SimpleGraph (Fin 12090),
    (∀ t : Finset (Fin 12090), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 12090), t.card = 25 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_25

/-- R(15,26) ≥ 12961. -/
theorem ramsey_15_26 : 12961 ≤ ramseyNumber 15 26 := Q397.bound26
/-- A graph on 12960 points without 15 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_15_26 : ∃ G : SimpleGraph (Fin 12960),
    (∀ t : Finset (Fin 12960), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 12960), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_26

/-- R(15,29) ≥ 15524. -/
theorem ramsey_15_29 : 15524 ≤ ramseyNumber 15 29 := Q397.bound29
/-- A graph on 15523 points without 15 pairwise adjacent and without 29 pairwise non-adjacent points. -/
theorem plain_15_29 : ∃ G : SimpleGraph (Fin 15523),
    (∀ t : Finset (Fin 15523), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 15523), t.card = 29 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_29

/-- R(15,30) ≥ 16434. -/
theorem ramsey_15_30 : 16434 ≤ ramseyNumber 15 30 := Q397.bound30
/-- A graph on 16433 points without 15 pairwise adjacent and without 30 pairwise non-adjacent points. -/
theorem plain_15_30 : ∃ G : SimpleGraph (Fin 16433),
    (∀ t : Finset (Fin 16433), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 16433), t.card = 30 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_30

/-- R(15,31) ≥ 17284. -/
theorem ramsey_15_31 : 17284 ≤ ramseyNumber 15 31 := Q397.bound31
/-- A graph on 17283 points without 15 pairwise adjacent and without 31 pairwise non-adjacent points. -/
theorem plain_15_31 : ∃ G : SimpleGraph (Fin 17283),
    (∀ t : Finset (Fin 17283), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 17283), t.card = 31 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_31

/-- R(15,32) ≥ 18080. -/
theorem ramsey_15_32 : 18080 ≤ ramseyNumber 15 32 := Q397.bound32
/-- A graph on 18079 points without 15 pairwise adjacent and without 32 pairwise non-adjacent points. -/
theorem plain_15_32 : ∃ G : SimpleGraph (Fin 18079),
    (∀ t : Finset (Fin 18079), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 18079), t.card = 32 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_32

/-- R(15,33) ≥ 18876. -/
theorem ramsey_15_33 : 18876 ≤ ramseyNumber 15 33 := Q397.bound33
/-- A graph on 18875 points without 15 pairwise adjacent and without 33 pairwise non-adjacent points. -/
theorem plain_15_33 : ∃ G : SimpleGraph (Fin 18875),
    (∀ t : Finset (Fin 18875), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 18875), t.card = 33 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_33

/-- R(15,34) ≥ 19672. -/
theorem ramsey_15_34 : 19672 ≤ ramseyNumber 15 34 := Q397.bound34
/-- A graph on 19671 points without 15 pairwise adjacent and without 34 pairwise non-adjacent points. -/
theorem plain_15_34 : ∃ G : SimpleGraph (Fin 19671),
    (∀ t : Finset (Fin 19671), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 19671), t.card = 34 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_34

/-- R(15,35) ≥ 20503. -/
theorem ramsey_15_35 : 20503 ≤ ramseyNumber 15 35 := Q433.bound
/-- A graph on 20502 points without 15 pairwise adjacent and without 35 pairwise non-adjacent points. -/
theorem plain_15_35 : ∃ G : SimpleGraph (Fin 20502),
    (∀ t : Finset (Fin 20502), t.card = 15 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 20502), t.card = 35 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_15_35

/-- R(16,19) ≥ 6733. -/
theorem ramsey_16_19 : 6733 ≤ ramseyNumber 16 19 := Q373.bound19
/-- A graph on 6732 points without 16 pairwise adjacent and without 19 pairwise non-adjacent points. -/
theorem plain_16_19 : ∃ G : SimpleGraph (Fin 6732),
    (∀ t : Finset (Fin 6732), t.card = 16 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 6732), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_16_19

/-- R(16,26) ≥ 13477. -/
theorem ramsey_16_26 : 13477 ≤ ramseyNumber 16 26 := Q461.bound
/-- A graph on 13476 points without 16 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_16_26 : ∃ G : SimpleGraph (Fin 13476),
    (∀ t : Finset (Fin 13476), t.card = 16 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 13476), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_16_26

/-- R(17,25) ≥ 19085. -/
theorem ramsey_17_25 : 19085 ≤ ramseyNumber 17 25 := Q733.bound17_25
/-- A graph on 19084 points without 17 pairwise adjacent and without 25 pairwise non-adjacent points. -/
theorem plain_17_25 : ∃ G : SimpleGraph (Fin 19084),
    (∀ t : Finset (Fin 19084), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 19084), t.card = 25 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_25

/-- R(17,26) ≥ 20569. -/
theorem ramsey_17_26 : 20569 ≤ ramseyNumber 17 26 := Q733.bound17_26
/-- A graph on 20568 points without 17 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_17_26 : ∃ G : SimpleGraph (Fin 20568),
    (∀ t : Finset (Fin 20568), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 20568), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_26

/-- R(17,27) ≥ 22086. -/
theorem ramsey_17_27 : 22086 ≤ ramseyNumber 17 27 := Q733.bound17_27
/-- A graph on 22085 points without 17 pairwise adjacent and without 27 pairwise non-adjacent points. -/
theorem plain_17_27 : ∃ G : SimpleGraph (Fin 22085),
    (∀ t : Finset (Fin 22085), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 22085), t.card = 27 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_27

/-- R(17,28) ≥ 23601. -/
theorem ramsey_17_28 : 23601 ≤ ramseyNumber 17 28 := Q733.bound17_28
/-- A graph on 23600 points without 17 pairwise adjacent and without 28 pairwise non-adjacent points. -/
theorem plain_17_28 : ∃ G : SimpleGraph (Fin 23600),
    (∀ t : Finset (Fin 23600), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 23600), t.card = 28 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_28

/-- R(17,29) ≥ 25107. -/
theorem ramsey_17_29 : 25107 ≤ ramseyNumber 17 29 := Q733.bound17_29
/-- A graph on 25106 points without 17 pairwise adjacent and without 29 pairwise non-adjacent points. -/
theorem plain_17_29 : ∃ G : SimpleGraph (Fin 25106),
    (∀ t : Finset (Fin 25106), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 25106), t.card = 29 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_29

/-- R(17,30) ≥ 26649. -/
theorem ramsey_17_30 : 26649 ≤ ramseyNumber 17 30 := Q733.bound17_30
/-- A graph on 26648 points without 17 pairwise adjacent and without 30 pairwise non-adjacent points. -/
theorem plain_17_30 : ∃ G : SimpleGraph (Fin 26648),
    (∀ t : Finset (Fin 26648), t.card = 17 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 26648), t.card = 30 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_17_30

/-- R(18,25) ≥ 19133. -/
theorem ramsey_18_25 : 19133 ≤ ramseyNumber 18 25 := Q733.bound18_25
/-- A graph on 19132 points without 18 pairwise adjacent and without 25 pairwise non-adjacent points. -/
theorem plain_18_25 : ∃ G : SimpleGraph (Fin 19132),
    (∀ t : Finset (Fin 19132), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 19132), t.card = 25 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_25

/-- R(18,26) ≥ 20619. -/
theorem ramsey_18_26 : 20619 ≤ ramseyNumber 18 26 := Q733.bound18_26
/-- A graph on 20618 points without 18 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_18_26 : ∃ G : SimpleGraph (Fin 20618),
    (∀ t : Finset (Fin 20618), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 20618), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_26

/-- R(18,27) ≥ 23883. -/
theorem ramsey_18_27 : 23883 ≤ ramseyNumber 18 27 := Q821.bound27
/-- A graph on 23882 points without 18 pairwise adjacent and without 27 pairwise non-adjacent points. -/
theorem plain_18_27 : ∃ G : SimpleGraph (Fin 23882),
    (∀ t : Finset (Fin 23882), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 23882), t.card = 27 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_27

/-- R(18,28) ≥ 25577. -/
theorem ramsey_18_28 : 25577 ≤ ramseyNumber 18 28 := Q821.bound28
/-- A graph on 25576 points without 18 pairwise adjacent and without 28 pairwise non-adjacent points. -/
theorem plain_18_28 : ∃ G : SimpleGraph (Fin 25576),
    (∀ t : Finset (Fin 25576), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 25576), t.card = 28 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_28

/-- R(18,29) ≥ 27277. -/
theorem ramsey_18_29 : 27277 ≤ ramseyNumber 18 29 := Q821.bound29
/-- A graph on 27276 points without 18 pairwise adjacent and without 29 pairwise non-adjacent points. -/
theorem plain_18_29 : ∃ G : SimpleGraph (Fin 27276),
    (∀ t : Finset (Fin 27276), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 27276), t.card = 29 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_29

/-- R(18,30) ≥ 28975. -/
theorem ramsey_18_30 : 28975 ≤ ramseyNumber 18 30 := Q821.bound30
/-- A graph on 28974 points without 18 pairwise adjacent and without 30 pairwise non-adjacent points. -/
theorem plain_18_30 : ∃ G : SimpleGraph (Fin 28974),
    (∀ t : Finset (Fin 28974), t.card = 18 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 28974), t.card = 30 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_18_30

/-- R(19,24) ≥ 19153. -/
theorem ramsey_19_24 : 19153 ≤ ramseyNumber 19 24 := Q797.bound
/-- A graph on 19152 points without 19 pairwise adjacent and without 24 pairwise non-adjacent points. -/
theorem plain_19_24 : ∃ G : SimpleGraph (Fin 19152),
    (∀ t : Finset (Fin 19152), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 19152), t.card = 24 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_24

/-- R(19,25) ≥ 22897. -/
theorem ramsey_19_25 : 22897 ≤ ramseyNumber 19 25 := Q953.bound19_25
/-- A graph on 22896 points without 19 pairwise adjacent and without 25 pairwise non-adjacent points. -/
theorem plain_19_25 : ∃ G : SimpleGraph (Fin 22896),
    (∀ t : Finset (Fin 22896), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 22896), t.card = 25 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_25

/-- R(19,26) ≥ 24823. -/
theorem ramsey_19_26 : 24823 ≤ ramseyNumber 19 26 := Q953.bound19_26
/-- A graph on 24822 points without 19 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_19_26 : ∃ G : SimpleGraph (Fin 24822),
    (∀ t : Finset (Fin 24822), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 24822), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_26

/-- R(19,27) ≥ 38137. -/
theorem ramsey_19_27 : 38137 ≤ ramseyNumber 19 27 := Q1361.bound19_27
/-- A graph on 38136 points without 19 pairwise adjacent and without 27 pairwise non-adjacent points. -/
theorem plain_19_27 : ∃ G : SimpleGraph (Fin 38136),
    (∀ t : Finset (Fin 38136), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 38136), t.card = 27 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_27

/-- R(19,28) ≥ 40879. -/
theorem ramsey_19_28 : 40879 ≤ ramseyNumber 19 28 := Q1361.bound19_28
/-- A graph on 40878 points without 19 pairwise adjacent and without 28 pairwise non-adjacent points. -/
theorem plain_19_28 : ∃ G : SimpleGraph (Fin 40878),
    (∀ t : Finset (Fin 40878), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 40878), t.card = 28 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_28

/-- R(19,29) ≥ 43650. -/
theorem ramsey_19_29 : 43650 ≤ ramseyNumber 19 29 := Q1361.bound19_29
/-- A graph on 43649 points without 19 pairwise adjacent and without 29 pairwise non-adjacent points. -/
theorem plain_19_29 : ∃ G : SimpleGraph (Fin 43649),
    (∀ t : Finset (Fin 43649), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 43649), t.card = 29 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_29

/-- R(19,30) ≥ 46421. -/
theorem ramsey_19_30 : 46421 ≤ ramseyNumber 19 30 := Q1361.bound19_30
/-- A graph on 46420 points without 19 pairwise adjacent and without 30 pairwise non-adjacent points. -/
theorem plain_19_30 : ∃ G : SimpleGraph (Fin 46420),
    (∀ t : Finset (Fin 46420), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 46420), t.card = 30 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_30

/-- R(19,31) ≥ 49183. -/
theorem ramsey_19_31 : 49183 ≤ ramseyNumber 19 31 := Q1361.bound19_31
/-- A graph on 49182 points without 19 pairwise adjacent and without 31 pairwise non-adjacent points. -/
theorem plain_19_31 : ∃ G : SimpleGraph (Fin 49182),
    (∀ t : Finset (Fin 49182), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 49182), t.card = 31 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_31

/-- R(19,32) ≥ 51981. -/
theorem ramsey_19_32 : 51981 ≤ ramseyNumber 19 32 := Q1361.bound19_32
/-- A graph on 51980 points without 19 pairwise adjacent and without 32 pairwise non-adjacent points. -/
theorem plain_19_32 : ∃ G : SimpleGraph (Fin 51980),
    (∀ t : Finset (Fin 51980), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 51980), t.card = 32 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_32

/-- R(19,33) ≥ 54705. -/
theorem ramsey_19_33 : 54705 ≤ ramseyNumber 19 33 := Q1361.bound19_33
/-- A graph on 54704 points without 19 pairwise adjacent and without 33 pairwise non-adjacent points. -/
theorem plain_19_33 : ∃ G : SimpleGraph (Fin 54704),
    (∀ t : Finset (Fin 54704), t.card = 19 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 54704), t.card = 33 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_19_33

/-- R(20,25) ≥ 28117. -/
theorem ramsey_20_25 : 28117 ≤ ramseyNumber 20 25 := Q1277.bound20_25
/-- A graph on 28116 points without 20 pairwise adjacent and without 25 pairwise non-adjacent points. -/
theorem plain_20_25 : ∃ G : SimpleGraph (Fin 28116),
    (∀ t : Finset (Fin 28116), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 28116), t.card = 25 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_25

/-- R(20,26) ≥ 30692. -/
theorem ramsey_20_26 : 30692 ≤ ramseyNumber 20 26 := Q1277.bound20_26
/-- A graph on 30691 points without 20 pairwise adjacent and without 26 pairwise non-adjacent points. -/
theorem plain_20_26 : ∃ G : SimpleGraph (Fin 30691),
    (∀ t : Finset (Fin 30691), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 30691), t.card = 26 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_26

/-- R(20,27) ≥ 38189. -/
theorem ramsey_20_27 : 38189 ≤ ramseyNumber 20 27 := Q1361.bound20_27
/-- A graph on 38188 points without 20 pairwise adjacent and without 27 pairwise non-adjacent points. -/
theorem plain_20_27 : ∃ G : SimpleGraph (Fin 38188),
    (∀ t : Finset (Fin 38188), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 38188), t.card = 27 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_27

/-- R(20,28) ≥ 40933. -/
theorem ramsey_20_28 : 40933 ≤ ramseyNumber 20 28 := Q1361.bound20_28
/-- A graph on 40932 points without 20 pairwise adjacent and without 28 pairwise non-adjacent points. -/
theorem plain_20_28 : ∃ G : SimpleGraph (Fin 40932),
    (∀ t : Finset (Fin 40932), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 40932), t.card = 28 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_28

/-- R(20,29) ≥ 43706. -/
theorem ramsey_20_29 : 43706 ≤ ramseyNumber 20 29 := Q1361.bound20_29
/-- A graph on 43705 points without 20 pairwise adjacent and without 29 pairwise non-adjacent points. -/
theorem plain_20_29 : ∃ G : SimpleGraph (Fin 43705),
    (∀ t : Finset (Fin 43705), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 43705), t.card = 29 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_29

/-- R(20,30) ≥ 46479. -/
theorem ramsey_20_30 : 46479 ≤ ramseyNumber 20 30 := Q1361.bound20_30
/-- A graph on 46478 points without 20 pairwise adjacent and without 30 pairwise non-adjacent points. -/
theorem plain_20_30 : ∃ G : SimpleGraph (Fin 46478),
    (∀ t : Finset (Fin 46478), t.card = 20 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 46478), t.card = 30 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_20_30

/-- R(21,27) ≥ 38241. -/
theorem ramsey_21_27 : 38241 ≤ ramseyNumber 21 27 := Q1361.bound21_27
/-- A graph on 38240 points without 21 pairwise adjacent and without 27 pairwise non-adjacent points. -/
theorem plain_21_27 : ∃ G : SimpleGraph (Fin 38240),
    (∀ t : Finset (Fin 38240), t.card = 21 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬G.Adj x y) ∧
    (∀ t : Finset (Fin 38240), t.card = 27 → ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ G.Adj x y) := plain_of_lt ramsey_21_27

end Copies.Results
