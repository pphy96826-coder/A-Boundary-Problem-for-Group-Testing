import Upper.Certified
import Consequences

/-! These results use only the constructive 26-item certificate. The
    matching lower bounds in HHW.lean are logically independent of it. -/
namespace HHW

theorem upper26 : Solvable 26 8 23 := Upper.seed

theorem upper27 : Solvable 27 9 25 := upper27_of_seed8 upper26

theorem counterexample : ¬ IndividualOptimal 27 9 :=
  fun opt => opt.2 25 (by decide) upper27

theorem refute_finite_third :
    ¬ (∀ n d : Nat, 1 ≤ d → d < n → n ≤ 3*d → IndividualOptimal n d) :=
  fun rule => counterexample (rule 27 9 (by decide) (by decide) (by decide))

theorem all_ge_nine (d : Nat) (hd : 9 ≤ d) : Solvable (3*d) d (3*d-2) :=
  diagonal_of_single (by decide) hd upper27

theorem all_fail (d : Nat) (hd : 9 ≤ d) : ¬ IndividualOptimal (3*d) d :=
  fun opt => opt.2 (3*d-2) (by omega) (all_ge_nine d hd)

/-- A concrete adaptive tree asks nonempty pools with both outcomes possible
    at every node, and reconstructs every input with the promised weight. -/
theorem trees (d : Nat) (hd : 9 ≤ d) :
    ∃ t : ORTree (3*d), t.height ≤ 3*d-2 ∧
      t.Pruned (fun xs => xs.length = 3*d ∧ xs.count true = d) ∧
      ∀ xs : List Bool, xs.length = 3*d → xs.count true = d → t.eval xs = xs :=
  (all_ge_nine d hd).exists_pruned_tree

theorem general_upper (n d : Nat) (h : 17 ≤ n-d) :
    Solvable n d (min (n-1) ((n-d+1)/2+2*d-2)) :=
  off_diagonal (seeds_of_one upper26) n d h

theorem threshold_lower {n k : Nat} (th : Threshold n k) (hn : 27 ≤ n) :
    n/3 + 1 ≤ k := th.above_third (d₀ := 9) (by decide) hn upper27

#print axioms refute_finite_third
#print axioms trees
#print axioms general_upper
#print axioms threshold_lower

end HHW
