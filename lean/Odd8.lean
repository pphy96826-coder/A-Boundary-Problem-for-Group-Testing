import Odd8.R871
import Budget.Comparison

namespace HHW.Odd8
open Lower HHW.Scale.Odd8

theorem notSolvable_33_8_25 : ¬ Solvable 33 8 25 :=
  fun t => u870.fact (ofSolvable t)


theorem exact_three_of_upper (upper : Solvable 35 8 26) :
    Exact 33 8 26 ∧ Exact 34 8 26 ∧ Exact 35 8 26 := by
  have l34 : ¬ Solvable 34 8 25 := fun t => notSolvable_33_8_25 (down_n t)
  have l35 : ¬ Solvable 35 8 25 := fun t => l34 (down_n t)
  exact ⟨exact_of_adjacent (down_n (down_n upper)) notSolvable_33_8_25,
    exact_of_adjacent (down_n upper) l34, exact_of_adjacent upper l35⟩

#print axioms notSolvable_33_8_25
#print axioms exact_three_of_upper

end HHW.Odd8
