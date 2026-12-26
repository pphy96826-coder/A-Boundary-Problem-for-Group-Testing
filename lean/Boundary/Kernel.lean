import Boundary.Rows.R3804
import Lower.Bridge

namespace HHW.Boundary.Kernel
open Lower Speed.Rows

theorem notSolvable_3_1_1 : ¬ Solvable 3 1 1 :=
  fun t => s0.fact (ofSolvable t)
theorem notSolvable_6_2_4 : ¬ Solvable 6 2 4 :=
  fun t => s1.fact (ofSolvable t)
theorem notSolvable_9_3_7 : ¬ Solvable 9 3 7 :=
  fun t => s4.fact (ofSolvable t)
theorem notSolvable_12_4_10 : ¬ Solvable 12 4 10 :=
  fun t => s14.fact (ofSolvable t)
theorem notSolvable_15_5_13 : ¬ Solvable 15 5 13 :=
  fun t => s40.fact (ofSolvable t)
theorem notSolvable_18_6_16 : ¬ Solvable 18 6 16 :=
  fun t => s139.fact (ofSolvable t)
theorem notSolvable_21_7_19 : ¬ Solvable 21 7 19 :=
  fun t => s803.fact (ofSolvable t)
theorem notSolvable_24_8_22 : ¬ Solvable 24 8 22 :=
  fun t => s3685.fact (ofSolvable t)
theorem notSolvable_23_7_20 : ¬ Solvable 23 7 20 :=
  fun t => s3684.fact (ofSolvable t)
theorem notSolvable_26_9_24 : ¬ Solvable 26 9 24 :=
  fun t => s3803.fact (ofSolvable t)
theorem notSolvable_24_7_20 : ¬ Solvable 24 7 20 :=
  fun t => s3801.fact (ofSolvable t)
theorem notSolvable_25_8_22 : ¬ Solvable 25 8 22 :=
  fun t => s3802.fact (ofSolvable t)

theorem first_eight (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 8) :
    ¬ Solvable (3*d) d (3*d-2) := by
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact notSolvable_3_1_1
  · exact notSolvable_6_2_4
  · exact notSolvable_9_3_7
  · exact notSolvable_12_4_10
  · exact notSolvable_15_5_13
  · exact notSolvable_18_6_16
  · exact notSolvable_21_7_19
  · exact notSolvable_24_8_22

#print axioms first_eight
#print axioms notSolvable_23_7_20
#print axioms notSolvable_26_9_24

end HHW.Boundary.Kernel
