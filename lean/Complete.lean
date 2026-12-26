import HHW
import Triple
import Choice
import Boundary.Kernel

/-! The exact boundary. The only additional numerical lower bound needed
    below is at (23,7). Its proof is checked inside the Lean kernel. -/
namespace HHW

theorem hard23 : ¬ Solvable 23 7 20 := Boundary.Kernel.notSolvable_23_7_20

/-- Sharp classification at exact density one third. -/
theorem one_third_iff (d : Nat) (hd : 1 ≤ d) :
    M (3*d) d = 3*d-1 ↔ d ≤ 8 :=
  M_individual.trans (diagonal_first_of_seven hard23 d hd)

/-- There is no smaller counterexample anywhere in the proposed region. -/
theorem before_27 {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hn : n < 27) :
    M n d = n-1 ↔ n ≤ 3*d :=
  M_individual.trans (first_range_of_seven hard23 hd lt (by omega))

theorem through_nine {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : d ≤ 9) :
    M n d = n-1 ↔ n ≤ 3*d ∧ n ≤ 26 :=
  M_individual.trans (through_nine_of_seven hard23 hd lt hi)

theorem smallest {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (dense : n ≤ 3*d) (short : M n d < n-1) : 27 ≤ n ∧ 9 ≤ d := by
  have hn : 27 ≤ n := Nat.le_of_not_gt fun lo =>
    (Nat.ne_of_lt short) ((before_27 hd lt lo).mpr dense)
  exact ⟨hn, by omega⟩

theorem dStar_table {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 28) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  (dStar_iff lo).mpr (threshold_table_of_seven hard23 _ lo hi)

theorem B_through_eight (d : Nat) (hd : 1 ≤ d) (hi : d ≤ 8) : B d = 3*d := by
  have hi' := (B_bounds hd).2
  have low := (B_iff hd (by omega : d < 3*d)).mp ((one_third_iff d hd).mpr hi)
  omega

theorem B_nine : B 9 = 26 := (B_spec (by decide)).unique (TwoFacts.last9 hard23 upper26)

theorem seven_cases {n : Nat} (lo : 23 ≤ n) (hi : n ≤ 25) : M n 7 = 21 :=
  M_eq_iff.mpr (TwoFacts.exact7 hard23 upper26 n lo hi)

theorem eight_cases {n : Nat} (lo : 24 ≤ n) (hi : n ≤ 26) : M n 8 = 23 :=
  M_eq_iff.mpr (TwoFacts.exact8 hard23 upper26 n lo hi)

theorem small_band {d s : Nat} (hd : 1 ≤ d) (ht : d ≤ 7) (hs : s ≤ 3) :
    M (3*d+s) d = 3*d-1+s/2 :=
  Profile.small_band hard23 hd ht hs

/- Explicit counterexamples to the equivalent strict inequalities in
   M.-G. Leu (2008), Section 3. Throughout this project M lists n first. -/
theorem split_equality : M 3 1 + M 24 8 = M 27 9 := by
  have first : M 3 1 = 2 := M_individual.mpr last_one.2.1
  rw [first, eight_cases (by decide) (by decide), M_27_9]

theorem shifted_failure : M (3*8+2) 8 < 3*8 := by
  rw [show 3*8+2 = 26 by decide, M_26_8]
  decide

theorem triple_equality : Triple.cost Triple.fixed 22 ∧ Triple.cost Triple.positive 22 :=
  Triple.equal_cost hard23

#print axioms one_third_iff
#print axioms before_27
#print axioms smallest
#print axioms through_nine
#print axioms dStar_table
#print axioms B_through_eight
#print axioms B_nine
#print axioms small_band
#print axioms split_equality
#print axioms shifted_failure
#print axioms triple_equality

end HHW
