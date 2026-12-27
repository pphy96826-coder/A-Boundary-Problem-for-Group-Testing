import Budget.RainbowSaturation
import Budget.RainbowEquality
import Budget.RainbowPath
import Budget.PairOptimal

/-!
# The first gap between the grouping estimate and the two graph bounds

Every physical test contains exactly two different original items.
The height-67 assumption forces the two extremal graphs simultaneously,
which the saturation argument rules out.
-/

namespace HHW.ExactPairs

theorem no_67 : ¬ Solvable 37 25 67 := by
  intro s
  obtain ⟨path⟩ := Rainbow.critical (by decide) (by decide) s
  obtain ⟨data⟩ := Rainbow.transition path
  exact data.impossible

theorem exact_37_25 : Exact 37 25 68 := by
  refine ⟨first_line_gap.2.2.2.1,?_⟩
  intro h lt s
  exact no_67 (s.lift (by omega))

#print axioms no_67
#print axioms exact_37_25

end HHW.ExactPairs
