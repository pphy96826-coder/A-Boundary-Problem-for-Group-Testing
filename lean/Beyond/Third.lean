import Odd8
import Beyond.Tail
import Beyond.Window
import Beyond.Odd

/-!
# Nine consecutive exact values by a common upper bound
-/

namespace HHW

theorem eight_third : M 33 8 = 26 ∧ M 34 8 = 26 ∧ M 35 8 = 26 := by
  have s := Budget.WidthShift.all_four (n := 35) (by decide : 8 ≤ 8)
  obtain ⟨a,b,c⟩ := Odd8.exact_three_of_upper s.toCapped.forget.forget
  exact ⟨M_eq_iff.mpr a,M_eq_iff.mpr b,M_eq_iff.mpr c⟩

#print axioms eight_third
end HHW
