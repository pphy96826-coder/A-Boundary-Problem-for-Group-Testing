import Beyond.Even
import Beyond.Fourteen
import Budget.Eight

/-!
# A change of behavior at the ninth large test

These implications use the proved eight-test exclusion and the witness
at budget nine. No oracle or finite search hypothesis remains here.
-/
namespace HHW.Budget
variable {b n d h : Nat}

theorem through_eight (small : b ≤ 8) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h :=
  through_eight_of_check eight small bd dn

theorem least_budget_even (hd : 9 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Solvable b n d ((n+3*d)/2-2) ↔ 9 ≤ b :=
  least_budget_even_of_check eight hd region even

theorem least_budget_diagonal (hd : 9 ≤ d) :
    Solvable b (3*d) d (3*d-2) ↔ 9 ≤ b :=
  least_budget_diagonal_of_check eight hd

theorem nine_cutoff (br : b ≤ 13) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-(if b < 9 then 0 else 1))/2-1) ≤ h :=
  nine_cutoff_of_checks eight nine26 (by rw [B_fourteen]; decide : 3*14 ≤ B 14 + 1)
    (by omega) bd dn

theorem least_budget26 : Solvable b 26 8 23 ↔ 9 ≤ b := by
  constructor
  · intro t
    exact Nat.le_of_not_gt fun lt => eight (t.weaken (by omega))
  · exact fun le => nine26.weaken le

#print axioms through_eight
#print axioms least_budget_even
#print axioms least_budget_diagonal
#print axioms nine_cutoff
#print axioms least_budget26
end HHW.Budget
