import CoreProof

namespace HHW

/-- A single small lower bound suffices to locate the first violation. -/
theorem first_range_of_seven (small : ¬ Solvable 23 7 20)
    {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hn : n ≤ 26) :
    IndividualOptimal n d ↔ n ≤ 3*d := by
  have th := TwoFacts.before27 small upper26 n (by omega) hn
  rw [th.2.2 d hd lt]
  omega

/-- A complete answer for small defect counts for all sample sizes. -/
theorem through_nine_of_seven (small : ¬ Solvable 23 7 20)
    {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : d ≤ 9) :
    IndividualOptimal n d ↔ n ≤ 3*d ∧ n ≤ 26 := by
  by_cases hn : n ≤ 26
  · simpa [hn] using first_range_of_seven small hd lt hn
  · constructor
    · intro opt
      obtain ⟨k, th⟩ := Threshold.exists_for n (by omega)
      have := threshold_lower th (by omega)
      have := (th.2.2 d hd lt).mp opt
      omega
    · exact fun h => False.elim (hn h.2)

/-- For every n ≥ 27, 1 ≤ d ≤ n/3, individual testing can be improved. -/
theorem failure_region {n d : Nat} (hd : 1 ≤ d) (hn : 27 ≤ n) (le : 3*d ≤ n) :
    Solvable n d (n-2) := by
  obtain ⟨k, th⟩ := Threshold.exists_for n (by omega)
  have low := threshold_lower th hn
  apply Classical.byContradiction
  intro h
  have opt := (individual_iff (by omega)).mpr h
  have := (th.2.2 d hd (by omega)).mp opt
  omega

theorem diagonal_first_of_seven (small : ¬ Solvable 23 7 20)
    (d : Nat) (hd : 1 ≤ d) : IndividualOptimal (3*d) d ↔ d ≤ 8 :=
  diagonal_criterion upper26 (TwoFacts.first_eight small) d hd

/-- The whole table for 2 ≤ n ≤ 28, assuming just the lower bound at (23,7). -/
theorem threshold_table_of_seven (small : ¬ Solvable 23 7 20)
    (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 28) :
    Threshold n (if n < 27 then (n+2)/3 else n/3+1) :=
  TwoFacts.up_to_28 small upper26 n lo hi

end HHW
