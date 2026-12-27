import Budget.WidthShiftBound
import Budget.PathTight

/-!
# Width four and five on the full shifted range

Each strategy counts both large tests and positive large tests along
every path. The only finite certificates are the two rows at d = 8.
-/

namespace HHW.Budget.WidthShift

variable {d n r : Nat}

theorem row_four : Row 4 2 1 := by
  intro k m hk le bound
  exact PathSeed.row_four hk le bound

theorem row_five : Row 5 1 1 := by
  intro k m hk le bound
  exact PathSeed.row_five hk le bound

theorem upper_four (hd : 8 ≤ d) (size : n ≤ 3*d+2+3*r) :
    Joint 4 (d+2+r) (d+1) n d (3*d-1+r) :=
  of_row (by decide) (by decide) (by decide) (.inr (by decide)) row_four hd size

theorem upper_five (hd : 8 ≤ d) (size : n ≤ 3*d+2+3*r) :
    Joint 5 (d+1+r) (d+1) n d (3*d-1+r) :=
  of_row (by decide) (by decide) (by decide) (.inl (by decide)) row_five hd size

theorem uniform_four (hd : 8 ≤ d) (space : 3*d ≤ n) :
    Joint 4 (n/3+2) (d+1) n d (2*d-1+n/3) :=
  uniform_four_of_row row_four hd space

theorem uniform_five (hd : 8 ≤ d) (space : 3*d ≤ n) :
    Joint 5 (n/3+1) (d+1) n d (2*d-1+n/3) :=
  uniform_five_of_row row_five hd space

theorem all_four (hd : 8 ≤ d) :
    Joint 4 (n/3+2) (d+1) n d (min (n-1) (2*d-1+n/3)) := by
  by_cases space : 3*d ≤ n
  · exact (uniform_four hd space).lift (by omega)
  · rw [Nat.min_eq_left (by omega)]
    exact Joint.individual (by decide)

theorem all_five (hd : 8 ≤ d) :
    Joint 5 (n/3+1) (d+1) n d (min (n-1) (2*d-1+n/3)) := by
  by_cases space : 3*d ≤ n
  · exact (uniform_five hd space).lift (by omega)
  · rw [Nat.min_eq_left (by omega)]
    exact Joint.individual (by decide)

theorem plus_five (hd : 8 ≤ d) : M (3*d+5) d ≤ 3*d :=
  five_of_row row_four hd

#print axioms uniform_four
#print axioms uniform_five
#print axioms all_four
#print axioms all_five
#print axioms plus_five

end HHW.Budget.WidthShift
