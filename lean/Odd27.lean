import Longer.ElevenRows.W570
import Upper.Certified

/-! The 31-item lower-bound certificate already includes the required
    unrestricted 27-item subproblem. Its row 523 has no positive pools. -/

namespace HHW.Odd27
open Lower

theorem notSolvable_27_8_23 : ¬ Solvable 27 8 23 :=
  fun t => Longer.ElevenRows.w523.fact (ofSolvable t)

theorem notSolvable_28_8_23 : ¬ Solvable 28 8 23 :=
  fun t => notSolvable_27_8_23 (down_n t)

theorem notSolvable_29_8_23 : ¬ Solvable 29 8 23 :=
  fun t => notSolvable_28_8_23 (down_n t)

theorem exact27 : Exact 27 8 24 :=
  exact_of_adjacent (add_one (by decide) Upper.seed) notSolvable_27_8_23

theorem exact_three_of_upper (upper : Solvable 29 8 24) :
    Exact 27 8 24 ∧ Exact 28 8 24 ∧ Exact 29 8 24 :=
  ⟨exact27, exact_of_adjacent (down_n upper) notSolvable_28_8_23,
    exact_of_adjacent upper notSolvable_29_8_23⟩

#print axioms notSolvable_27_8_23
#print axioms exact27
#print axioms exact_three_of_upper

end HHW.Odd27
