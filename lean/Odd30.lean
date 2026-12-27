import Odd30.R400
import Budget.Comparison

namespace HHW.Odd30
open Lower HHW.Scale.Odd30

theorem notSolvable_11_2_6 : ¬ Solvable 11 2 6 :=
  fun t => u1.fact (ofSolvable t)

theorem exact_11_2 : Exact 11 2 7 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 11) (d := 2) 0 (by decide) (by decide)).forget
    notSolvable_11_2_6

theorem notSolvable_14_3_9 : ¬ Solvable 14 3 9 :=
  fun t => u4.fact (ofSolvable t)

theorem exact_14_3 : Exact 14 3 10 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 14) (d := 3) 0 (by decide) (by decide)).forget
    notSolvable_14_3_9

theorem notSolvable_17_4_12 : ¬ Solvable 17 4 12 :=
  fun t => u30.fact (ofSolvable t)

theorem exact_17_4 : Exact 17 4 13 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 17) (d := 4) 0 (by decide) (by decide)).forget
    notSolvable_17_4_12

theorem notSolvable_20_5_15 : ¬ Solvable 20 5 15 :=
  fun t => u60.fact (ofSolvable t)

theorem exact_20_5 : Exact 20 5 16 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 20) (d := 5) 0 (by decide) (by decide)).forget
    notSolvable_20_5_15

theorem notSolvable_23_6_18 : ¬ Solvable 23 6 18 :=
  fun t => u72.fact (ofSolvable t)

theorem exact_23_6 : Exact 23 6 19 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 23) (d := 6) 0 (by decide) (by decide)).forget
    notSolvable_23_6_18

theorem notSolvable_26_7_21 : ¬ Solvable 26 7 21 :=
  fun t => u384.fact (ofSolvable t)

theorem exact_26_7 : Exact 26 7 22 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 26) (d := 7) 0 (by decide) (by decide)).forget
    notSolvable_26_7_21

theorem notSolvable_27_8_23 : ¬ Solvable 27 8 23 :=
  fun t => u385.fact (ofSolvable t)

theorem exact_27_8 : Exact 27 8 24 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 27) (d := 8) 0 (by decide) (by decide)).forget
    notSolvable_27_8_23

theorem notSolvable_30_8_24 : ¬ Solvable 30 8 24 :=
  fun t => u399.fact (ofSolvable t)


/-- At offsets of five items above three times the defect count, the
    elementary pair bound is sharp for each of these six small counts. -/
theorem offset_five {d : Nat} (lo : 2 ≤ d) (hi : d ≤ 7) :
    Exact (3*d+5) d (3*d+1) := by
  have cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exact_11_2
  · exact exact_14_3
  · exact exact_17_4
  · exact exact_20_5
  · exact exact_23_6
  · exact exact_26_7

theorem exact_three_of_upper (upper : Solvable 32 8 25) :
    Exact 30 8 25 ∧ Exact 31 8 25 ∧ Exact 32 8 25 := by
  have l31 : ¬ Solvable 31 8 24 := fun t => notSolvable_30_8_24 (down_n t)
  have l32 : ¬ Solvable 32 8 24 := fun t => l31 (down_n t)
  exact ⟨exact_of_adjacent (down_n (down_n upper)) notSolvable_30_8_24,
    exact_of_adjacent (down_n upper) l31, exact_of_adjacent upper l32⟩

#print axioms offset_five
#print axioms notSolvable_30_8_24
#print axioms exact_three_of_upper

end HHW.Odd30
