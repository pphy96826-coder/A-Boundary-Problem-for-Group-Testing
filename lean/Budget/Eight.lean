import Budget.EightRows.E12209

namespace HHW.Budget

/-- A strategy for 26 items with eight defectives and 23 tests must
    use at least nine tests of size three or more on some path. -/
theorem eight : ¬ Solvable 8 26 8 23 :=
  Eight.Rows.e12208.fact

theorem Eight.no23 : ¬ Solvable 8 26 8 23 := eight

#print axioms eight
end HHW.Budget
