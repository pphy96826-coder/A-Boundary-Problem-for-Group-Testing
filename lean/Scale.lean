import Scale.Rows.R966

namespace HHW.Scale
open Lower Rows

/-- With exactly eleven defective items among thirty-four, no adaptive
    OR-testing procedure is guaranteed to identify them in 31 queries. -/
theorem notSolvable_34_11_31 : ¬ Solvable 34 11 31 :=
  fun t => v965.fact (ofSolvable t)

#print axioms notSolvable_34_11_31
end HHW.Scale
