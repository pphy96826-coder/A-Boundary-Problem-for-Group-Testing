import Budget.WidthShiftCore

/-!
The two choices of width and relative allowances use the same recursion.
The numerical certificates enter only through the row parameter.
-/

namespace HHW.Budget.WidthShift

variable {d n w c p : Nat}

theorem uniform_of_row (hw : 4 ≤ w) (hc : 1 ≤ c) (hp : 1 ≤ p)
    (cap : 5 ≤ w ∨ 2 ≤ c) (row : Row w c p) (hd : 8 ≤ d) (space : 3*d ≤ n) :
    Joint w (n/3+c) (d+p) n d (2*d-1+n/3) := by
  have s := of_row hw hc hp cap row hd (by omega : n ≤ 3*d+2+3*(n/3-d))
  exact (s.weaken (by omega : _ ≤ n/3+c) (Nat.le_refl _)).lift (by omega)

theorem uniform_four_of_row (row : Row 4 2 1) (hd : 8 ≤ d) (space : 3*d ≤ n) :
    Joint 4 (n/3+2) (d+1) n d (2*d-1+n/3) :=
  uniform_of_row (by decide) (by decide) (by decide) (.inr (by decide)) row hd space

theorem uniform_five_of_row (row : Row 5 1 1) (hd : 8 ≤ d) (space : 3*d ≤ n) :
    Joint 5 (n/3+1) (d+1) n d (2*d-1+n/3) :=
  uniform_of_row (by decide) (by decide) (by decide) (.inl (by decide)) row hd space

theorem five_of_row (row : Row 4 2 1) (hd : 8 ≤ d) : M (3*d+5) d ≤ 3*d := by
  have s := uniform_four_of_row row hd (by omega : 3*d ≤ 3*d+5)
  exact Nat.le_trans (M_le_iff.mpr s.toCapped.forget.forget) (by omega)

#print axioms uniform_four_of_row
#print axioms uniform_five_of_row
#print axioms five_of_row

end HHW.Budget.WidthShift
