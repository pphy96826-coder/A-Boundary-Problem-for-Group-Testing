import Odd27
import Budget.ShiftEight
import Budget.WidthSparseNine
import Beyond.Allowance

/-!
On the odd-good layer n=29, d=8, the cost is smaller than the best
height attainable with only singletons and pairs. The lower bound
is a subproblem of the proof at 31 items.
-/
namespace HHW

theorem eight_three_values :
    Exact 27 8 24 ∧ Exact 28 8 24 ∧ Exact 29 8 24 :=
  Odd27.exact_three_of_upper Budget.shifted_eight29.forget

theorem eight_flat : M 27 8 = 24 ∧ M 28 8 = 24 ∧ M 29 8 = 24 := by
  obtain ⟨a,b,c⟩ := eight_three_values
  exact ⟨M_eq_iff.mpr a,M_eq_iff.mpr b,M_eq_iff.mpr c⟩

theorem eight_odd_saving : Budget.Solvable 18 29 8 24 ∧ ¬ Budget.Solvable 7 29 8 24 := by
  refine ⟨Budget.shifted_eight29, ?_⟩
  intro t
  have lower := (Budget.through_eight (by decide : 7 ≤ 8) (by decide : 7 < 8)
    (by decide : 8 < 29)).mp t
  omega

#print axioms eight_three_values
#print axioms eight_flat
#print axioms eight_odd_saving
end HHW
