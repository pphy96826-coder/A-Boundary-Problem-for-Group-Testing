import Odd9.R953
import Budget.Comparison

namespace HHW.Odd9
open Lower HHW.Scale.Odd9

theorem notSolvable_30_9_26 : ¬ Solvable 30 9 26 :=
  fun t => u952.fact (ofSolvable t)

theorem exact_30_9 : Exact 30 9 27 :=
  exact_of_adjacent
    (Budget.pair_upper (n := 30) (d := 9) 0 (by decide) (by decide)).forget
    notSolvable_30_9_26


#print axioms exact_30_9

end HHW.Odd9
