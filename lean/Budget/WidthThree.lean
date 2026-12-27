import Budget.WidthThreeRows.T22107

namespace HHW.Budget

/-- A tree can never spend more large tests than its height. -/
private theorem cap_at_height {w b h : Nat} {P : List Nat → Prop}
    (t : CappedTree w b h P) : CappedTree w h h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q size _ _ _ _ no yes =>
    exact .ask q size (Nat.le_succ _) (.inr (Nat.lt_succ_self _)) no yes

/-- Tests of at most three items cannot attain height 23 on 26 items
    with eight defectives, even without a separate pathwise budget. -/
theorem no_width_three (b : Nat) : ¬ Capped 3 b 26 8 23 :=
  fun t => WidthThree.Rows.t22106.fact (cap_at_height t)

#print axioms no_width_three
end HHW.Budget
