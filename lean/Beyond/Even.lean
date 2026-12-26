import Beyond.Thirteen
import Budget.NineFour

/-!
The finite width-five certificate yields a strict saving over the
singleton-and-pair formula on an infinite family. The matching budget
lower bound is stated with the separate finite hypothesis explicit.
-/
namespace HHW.Budget
variable {b n d h : Nat}

/-- The first counterexample already occurs with allowance nine. -/
theorem nine_last : Last 9 26 9 := by
  have p := (B_iff (by decide : 1 ≤ 9) (by decide : 9 < 26)).mpr
    (Nat.le_of_eq B_nine.symm)
  exact ⟨by decide, fun s => (M_individual.mp p).2 _ (by decide : 24 < 26-1)
    (Solvable.forget s), nine27⟩

/-- A uniform upper bound, including d=9. -/
theorem nine_upper (hd : 9 ≤ d) (dn : d < n) :
    Solvable 9 n d (min (n-1) ((n+3*d-1)/2-1)) :=
  nine_last.upper (by decide) hd dn

/-- The second formula for all budgets from nine through twelve. -/
theorem nine_to_twelve (lo : 9 ≤ b) (hi : b ≤ 12) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  exact_of_seed (by rw [B_thirteen]; decide : 3*13 ≤ B 13 + 1)
    (by omega) bd dn (nine26.weaken lo)

/-- On the diagonal an allowance of nine saves a test for all d at least nine. -/
theorem nine_diagonal (hd : 9 ≤ d) : Solvable 9 (3*d) d (3*d-2) :=
  (nine_upper hd (by omega : d < 3*d)).lift (by omega)

/-- The minimum allowance to improve on the pair formula is nine
    throughout the even-good region, given the finite lower check. -/
theorem least_budget_even_of_check (lo : ¬ Solvable 8 26 8 23)
    (hd : 9 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Solvable b n d ((n+3*d)/2-2) ↔ 9 ≤ b := by
  constructor
  · intro p
    apply Nat.le_of_not_gt
    intro smaller
    have l := (through_eight_of_check lo (by omega : b ≤ 8)
      (by omega : b < d) (by omega : d < n)).mp p
    omega
  · intro enough
    exact ((nine_upper hd (by omega : d < n)).weaken enough).lift (by omega)

theorem least_budget_diagonal_of_check (lo : ¬ Solvable 8 26 8 23)
    (hd : 9 ≤ d) :
    Solvable b (3*d) d (3*d-2) ↔ 9 ≤ b := by
  have e := least_budget_even_of_check (b := b) lo hd (Nat.le_refl _) (by omega)
  rwa [show (3*d+3*d)/2-2 = 3*d-2 by omega] at e

#print axioms nine_last
#print axioms nine_upper
#print axioms nine_to_twelve
#print axioms nine_diagonal
#print axioms least_budget_even_of_check
#print axioms least_budget_diagonal_of_check
end HHW.Budget
