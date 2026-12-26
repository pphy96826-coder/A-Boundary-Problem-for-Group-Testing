import Budget.Verify

/-!
Two adjacent budget checks at a single instance fix the cutoff
for every known unrestricted endpoint. The statements in this file
keep the finite inputs explicit.
-/

namespace HHW.Budget

variable {r b n d h : Nat}

/-- Transfer the finite test in either direction without using a large pool. -/
theorem charge_transfer (a : Nat) :
    Solvable a 27 9 25 ↔ Solvable a 26 8 23 := by
  constructor
  · intro p
    obtain ⟨k, eq, s⟩ := shortStep (by decide : 9 < 27) (by decide : 25 < 26) p
    exact s.lift (by omega)
  · exact pair_step (individual a 25 9)

/-- The lower and upper checks give the exact minimum budget. -/
theorem charge_minimum (lo : ¬ Solvable 8 26 8 23) (hi : Solvable 9 26 8 23) :
    (Solvable b 26 8 23 ↔ 9 ≤ b) ∧ (Solvable b 27 9 25 ↔ 9 ≤ b) := by
  rw [charge_transfer, and_self]
  exact ⟨fun p => Nat.le_of_not_gt fun small => lo (p.weaken (by omega)), hi.weaken⟩

/-- At any budget up to eight, no improvement over the pair formula
    is possible at any count above the budget, conditional on the finite check. -/
theorem through_eight_of_check (lo : ¬ Solvable 8 26 8 23)
    (small : b ≤ 8) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  by_cases low : b ≤ 7
  · exact through_seven low bd dn
  have eql : b = 8 := by omega
  subst b
  constructor
  · intro p
    apply Nat.le_of_not_gt
    intro better
    exact lo ((charge_transfer 8).mp ((beats_pair_iff 8).mp ⟨n,d,h,bd,dn,p,better⟩))
  · exact (pair_upper 8 (by omega) dn).lift

/-- A budget of nine selects the second formula all the way up to r-1.
    No values beyond the two finite checks and B r are required. -/
theorem nine_cutoff_of_checks (lo : ¬ Solvable 8 26 8 23) (hi : Solvable 9 26 8 23)
    (top : 3*r ≤ B r + 1) (br : b < r) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-(if b < 9 then 0 else 1))/2-1) ≤ h := by
  by_cases small : b < 9
  · rw [if_pos small, Nat.sub_zero]
    exact through_eight_of_check lo (by omega) bd dn
  · rw [if_neg small]
    exact exact_of_seed top br bd dn (hi.weaken (by omega))

#print axioms charge_transfer
#print axioms charge_minimum
#print axioms through_eight_of_check
#print axioms nine_cutoff_of_checks

end HHW.Budget
