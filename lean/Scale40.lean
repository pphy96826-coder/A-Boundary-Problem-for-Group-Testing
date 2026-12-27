import Scale40.Rows.R5143

namespace HHW.Scale
open Lower Rows40

/-- With exactly 13 defective items among 40, height 37 does not
    suffice to identify all the defective items. -/
theorem notSolvable_40_13_37 : ¬ Solvable 40 13 37 :=
  fun t => u5142.fact (ofSolvable t)

#print axioms notSolvable_40_13_37
end HHW.Scale
