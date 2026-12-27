import Beyond.Allowance
import Beyond.Fifteen

/-!
# Exact costs through allowance fourteen above the critical count
-/

namespace HHW.Budget
variable {b n d h : Nat}

theorem cutoff_fourteen (br : b ≤ 14) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-(if b < 9 then 0 else 1))/2-1) ≤ h :=
  nine_cutoff_of_checks eight nine26 (by rw [B_fifteen]; decide : 3*15 ≤ B 15 + 1)
    (by omega) bd dn

#print axioms cutoff_fourteen
end HHW.Budget
