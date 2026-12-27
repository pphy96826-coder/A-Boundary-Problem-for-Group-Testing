import Budget.RainbowResult

/-!
# The corrected envelope through three times the number of good items

The simultaneous equality argument adds a supporting line for g ≥ 12.
The upper bounds remain constructions on physical pairs.
-/

namespace HHW.ExactPairs

variable {n d g h m q : Nat}

/-- The new obstruction is uniform in d, even when a different
    supporting line already gives a larger bound. -/
theorem third_line (hd : 1 ≤ d) (hg : 12 ≤ g) (s : Solvable (g+d) d h) :
    4*d+4 ≤ h+3*g := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨path⟩ := Rainbow.critical hd (by omega) s
  obtain ⟨bad⟩ := Rainbow.transition_general (g:=g) path hd (by omega) (by omega)
    (by omega) (by omega)
  exact bad.impossible

/-- All known obstructions needed for this range. -/
def refined (g d : Nat) :=
  max (envelope g d) (if 12 ≤ g then 4*d+4-3*g else 0)

theorem refined_lower (hg : 2 ≤ g) (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    refined g d ≤ h := by
  have e : envelope g d ≤ h := joint_bound hg hd s
  unfold refined
  split
  · next high => have := third_line hd high s; omega
  omega

theorem S_interval (hm : 1 ≤ m) (lo : m*q ≤ d) (hi : d ≤ m*(q+1)) :
    2*S d m + m*q*(q+1) = 2*d*q := by
  rw [Nat.mul_succ] at hi
  obtain ⟨xs,len,sum,near⟩ := Balance.pieces m q d lo hi
  have val := Balance.identity near
  rw [len,sum] at val
  have small := (Balance.minimum hm len sum).1
  have large := S_support hm d q
  omega

/-- The former gap at 12 and 13 good items. -/
theorem first_transition (lo : 12 ≤ g) (hi : g ≤ 13)
    (low : 2*g+1 ≤ d) (high : d ≤ 3*g-3) :
    Exact (g+d) d (4*d+4-3*g) := by
  constructor
  · have upper := line_upper (g:=g) (x:=4) (d:=d) (by omega) (by omega)
    have a := S_interval (m:=g-2) (q:=2) (d:=d-4) (by omega) (by omega) (by omega)
    have b := S_interval (m:=g-2) (q:=2) (d:=d-4-1) (by omega) (by omega) (by omega)
    unfold lineCost at upper
    rw [show Group.tri 4=6 by decide,show S 4 2=2 by decide] at upper
    exact upper.lift (by omega)
  intro h lt s
  have := third_line (by omega) lo s
  omega

private theorem refine_exact {k : Nat} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (old : Solvable (g+d) d k) (cap : k ≤ refined g d) :
    Exact (g+d) d (refined g d) :=
  ⟨old.lift cap,fun _ lt s => Nat.not_le_of_gt lt (refined_lower hg hd s)⟩

private theorem from_envelope (hg : 2 ≤ g) (hd : 1 ≤ d)
    (old : Exact (g+d) d (envelope g d)) :
    Exact (g+d) d (refined g d) :=
  refine_exact hg hd old.1 (Nat.le_max_left _ _)

theorem up_to_17 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g ≤ 17) :
    Exact (g+d) d (refined g d) := by
  by_cases small : g ≤ 11
  · exact from_envelope hg hd (few_good hg hd small)
  by_cases high : 14 ≤ g
  · exact from_envelope hg hd (middle_good high hd hi)
  by_cases low : d ≤ 2*g
  · exact from_envelope hg hd (twice hg hd low)
  by_cases dense : 3*g-2 ≤ d
  · exact from_envelope hg hd (graph_threshold_one (p:=3) (by omega)
      (by omega) (by omega))
  have ge : 12 ≤ g := by omega
  refine refine_exact hg hd
    (first_transition ge (by omega) (by omega) (by omega)).1 ?_
  rw [refined,if_pos ge]
  exact Nat.le_max_right _ _

/-- Includes all d with 4d strictly below 3n. -/
theorem through_three (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : d ≤ 3*g-1) :
    Exact (g+d) d (refined g d) := by
  by_cases small : g ≤ 17
  · exact up_to_17 hg hd small
  exact from_envelope hg hd (shadow_threshold_two (p:=2) (by omega) hd
    (by omega) (by omega))

theorem through_71 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g+d ≤ 71) :
    Exact (g+d) d (refined g d) := by
  by_cases small : g ≤ 17
  · exact up_to_17 hg hd small
  exact through_three hg hd (by omega)

#print axioms third_line
#print axioms first_transition
#print axioms up_to_17
#print axioms through_three
#print axioms through_71

end HHW.ExactPairs
