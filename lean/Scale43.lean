import Scale43.Rows.R14655

namespace HHW.Scale
open Lower Rows43

/-- With exactly 14 defective items among 43, height 40 does not
    suffice to identify all the defective items. -/
theorem notSolvable_43_14_40 : ¬ Solvable 43 14 40 :=
  fun t => u14654.fact (ofSolvable t)

#print axioms notSolvable_43_14_40
end HHW.Scale
