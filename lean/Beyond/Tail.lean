import Beyond.Six
import Budget.WidthShift

/-!
# A uniform height bound and the six exceptions in the sparse range

Throughout, a pair strategy is allowed to use singletons as well.
-/

namespace HHW
namespace Budget.PairTail
variable {n d : Nat}

theorem uniform (hd : 8 ≤ d) :
    M n d ≤ min (n-1) (2*d+n/3-1) := by
  have le := M_le_iff.mpr (WidthShift.all_four (n := n) hd).toCapped.forget.forget
  omega

theorem six_iff (hd : 1 ≤ d) (start : 3*d+4 ≤ n) :
    M n d = min (n-1) ((n+3*d)/2-1) ↔ n = 3*d+5 ∧ 2 ≤ d ∧ d ≤ 7 :=
  iff_of_row WidthShift.row_four hd start

theorem four_suffices (hd : 1 ≤ d) (start : 3*d+4 ≤ n) :
    Joint 4 (d+3) (d+1) n d (WidthEven.pairCost n d-1) ↔
      ¬ (n = 3*d+5 ∧ 2 ≤ d ∧ d ≤ 7) :=
  four_of_row WidthShift.row_four hd start

theorem five_iff (hd : 1 ≤ d) :
    M (3*d+5) d = 3*d+1 ↔ 2 ≤ d ∧ d ≤ 7 := by
  have iff := six_iff hd (by omega : 3*d+4 ≤ 3*d+5)
  omega

end Budget.PairTail

theorem eight_second : M 30 8 = 25 ∧ M 31 8 = 25 ∧ M 32 8 = 25 := by
  have s := Budget.WidthShift.all_four (n := 32) (by decide : 8 ≤ 8)
  obtain ⟨a,b,c⟩ := Odd30.exact_three_of_upper s.toCapped.forget.forget
  exact ⟨M_eq_iff.mpr a,M_eq_iff.mpr b,M_eq_iff.mpr c⟩

#print axioms Budget.PairTail.uniform
#print axioms Budget.PairTail.six_iff
#print axioms Budget.PairTail.four_suffices
#print axioms Budget.PairTail.five_iff
#print axioms eight_second

end HHW
