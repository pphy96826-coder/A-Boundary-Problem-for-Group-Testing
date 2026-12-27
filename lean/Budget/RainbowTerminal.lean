import Budget.RainbowLedger
import Budget.RainbowAssemble

/-!
# Exact criterion for attainment of the terminal graph bound

Every query has precisely two distinct physical items. The two
largest entries of the balanced partition of d into g-1 parts give
the credit available to the grouping strategy. Attainment forces
the same credit inequality on every adaptive decision tree.
-/

namespace HHW.ExactPairs

variable {d g q h : Nat}

open Rainbow.Terminal

theorem graph_necessary (hg : 2 ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d (2*d + S d (g-1))) :
    g/2-1 ≤ graphCredit g d := by
  by_cases small : g ≤ 3
  · omega
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨t,q,ρ,⟨input⟩⟩ := input_of_failure (by omega) hd s bad
  obtain ⟨M,R,w,c⟩ := certified_of_input input
  rcases c.cost.cases with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · obtain ⟨I,J,B,p⟩ := c.split_plan
    obtain ⟨a⟩ := p.assign
    exact a.impossible
  exact c.no_two

/-- The exact-pair optimum meets the terminal graph bound precisely
    when the two largest balanced parts provide enough credit. -/
theorem graph_exact_iff (hg : 2 ≤ g) (hd : 1 ≤ d) :
    Exact (g+d) d (2*d + S d (g-1)) ↔ g/2-1 ≤ graphCredit g d := by
  refine ⟨fun e => graph_necessary hg hd e.1,?_⟩
  intro credit
  by_cases two : g=2
  · subst g
    exact two_good_graph d
  exact graph_exact (by omega) credit

/-- A one-unit shortfall has an exact one-unit penalty. -/
theorem graph_one_extra (hg : 2 ≤ g) (hd : 1 ≤ d)
    (tight : g/2-1 = graphCredit g d + 1) :
    Exact (g+d) d (2*d + S d (g-1) + 1) := by
  constructor
  · have upper := graph_strategy (g:=g) (by omega) d
    rw [tight,Nat.add_sub_cancel_left] at upper
    exact upper
  intro h low sol
  have old := graph_necessary hg hd (sol.lift (show h ≤ 2*d+S d (g-1) by omega))
  omega

theorem terminal_line (hq : 1 ≤ q) (gap : q + (q+1)^2/4 < g/2-1)
    (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    (q+2)*d+1 ≤ h + (g-1)*Group.tri (q+1) :=
  strict_line_of_necessary (fun hg => graph_necessary (by omega)) hq gap hd s

theorem terminal_line_twice (hq : 1 ≤ q) (gap : q + (q+1)^2/4 < g/2-1)
    (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    2*(d*(q+2)+1) ≤ 2*h + (g-1)*(q*(q+1)) :=
  strict_line_twice_of_necessary (fun hg => graph_necessary (by omega)) hq gap hd s

#print axioms graph_necessary
#print axioms graph_exact_iff
#print axioms graph_one_extra
#print axioms terminal_line
#print axioms terminal_line_twice

end HHW.ExactPairs
