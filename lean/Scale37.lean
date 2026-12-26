import Scale37.Rows.R4958

namespace HHW.Scale
open Lower Rows37

/-- With exactly twelve defective items among thirty-seven, height 34
    does not suffice to identify all the defective items. -/
theorem notSolvable_37_12_34 : ¬ Solvable 37 12 34 :=
  fun t => w4957.fact (ofSolvable t)

#print axioms notSolvable_37_12_34
end HHW.Scale
