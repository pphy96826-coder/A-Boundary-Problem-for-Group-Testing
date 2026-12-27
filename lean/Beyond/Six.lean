import Budget.ShiftEight
import Beyond.EvenCost
import Odd30
import Budget.WidthShiftBound
import Budget.WidthSparseCost
import Budget.WidthSingle

/-!
# Six exceptions to a saving over pairs, starting at n = 3d + 4

The sparse construction handles all offsets except five. At offset
five the six exceptional lower bounds are already unconditional. For
the upper bound the only extra input here is a finite row at d = 8.
-/
namespace HHW.Budget
namespace PairTail
open WidthEven
variable {n d : Nat}

def exceptional (n d : Nat) : Prop := n = 3*d+5 ∧ 2 ≤ d ∧ d ≤ 7

theorem exceptions (ex : exceptional n d) : M n d = pairCost n d := by
  obtain ⟨rfl,lo,hi⟩ := ex
  rw [M_eq_iff.mpr (Odd30.offset_five lo hi)]
  unfold pairCost
  omega

theorem triple_tail (hd : 1 ≤ d) (start : 3*d+4 ≤ n) (avoid : n ≠ 3*d+5) :
    Joint 3 (d+1) d n d (pairCost n d-1) := by
  have t := WidthSparse.joint_bound (n := n) (b := d+1) (z := d) hd (by omega)
  apply t.lift
  unfold WidthSparse.bill WidthSparse.pair pairCost
  split <;> omega

theorem one : Joint 4 1 1 8 1 3 :=
  (Joint.single_iff (by decide : 1 ≤ 4)).mpr (by decide +kernel)

theorem upper_of_row (row : WidthShift.Row 4 2 1) (hd : 1 ≤ d) (start : 3*d+4 ≤ n)
    (good : ¬ exceptional n d) : Joint 4 (d+3) (d+1) n d (pairCost n d-1) := by
  by_cases gap : n = 3*d+5
  · by_cases unit : d = 1
    · subst d
      subst n
      exact JointTree.expand one (by decide) (by decide) (by decide)
    have many : 8 ≤ d := by unfold exceptional at good; omega
    have u := WidthShift.uniform_four_of_row row many (by omega : 3*d ≤ n)
    exact (u.weaken (by omega) (Nat.le_refl _)).lift (by unfold pairCost; omega)
  · exact JointTree.expand (triple_tail hd start gap) (by omega) (by omega) (by decide)

theorem iff_of_row (row : WidthShift.Row 4 2 1) (hd : 1 ≤ d) (start : 3*d+4 ≤ n) :
    M n d = pairCost n d ↔ exceptional n d := by
  refine ⟨?_,exceptions⟩
  intro eq
  apply Classical.byContradiction
  intro no
  have le := M_le_iff.mpr (upper_of_row row hd start no).toCapped.forget.forget
  unfold pairCost at *
  omega

theorem four_of_row (row : WidthShift.Row 4 2 1) (hd : 1 ≤ d) (start : 3*d+4 ≤ n) :
    Joint 4 (d+3) (d+1) n d (pairCost n d-1) ↔ ¬ exceptional n d := by
  refine ⟨?_, upper_of_row row hd start⟩
  intro t ex
  have eq := exceptions ex
  have le := M_le_iff.mpr t.toCapped.forget.forget
  unfold pairCost at *
  omega

/-- In the six exceptions and at (8,1) the contrast with the pair cost
can already be decided without invoking the row. -/
theorem five_early (hd : 1 ≤ d) (small : d ≤ 8) :
    M (3*d+5) d = pairCost (3*d+5) d ↔ 2 ≤ d ∧ d ≤ 7 := by
  refine ⟨?_,fun a => exceptions ⟨rfl,a⟩⟩
  intro eq
  by_cases unit : d = 1
  · subst d
    have le := M_le_iff.mpr one.toCapped.forget.forget
    change M 8 1 = 4 at eq
    omega
  by_cases eight : d = 8
  · subst d
    have le : M 29 8 ≤ 24 := M_le_iff.mpr shifted_eight29.forget
    change M 29 8 = 25 at eq
    omega
  omega

#print axioms exceptions
#print axioms triple_tail
#print axioms one
#print axioms iff_of_row
#print axioms four_of_row
#print axioms five_early
end PairTail
end HHW.Budget
