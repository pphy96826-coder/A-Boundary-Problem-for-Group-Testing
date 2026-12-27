import Budget.RainbowBroadFormula
import Budget.RainbowNearLate

/-!
# The corrected exact-pair formula through 23 good items

With one spare edge at the terminal graph, each terminal support
line indexed by q ≥ 3 increases by two at g ≥ q(q+3)+4.
-/

namespace HHW.ExactPairs

variable {q d g h : Nat}

theorem plus_two_line (hq : 3 ≤ q) (hg : q*(q+3)+4 ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    2*(d*(q+2)+2) ≤ 2*h+(g-1)*(q*(q+1)) := by
  have tq : 2*Group.tri (q+1) = q*(q+1) := by
    have e := Group.tri_twice (q+1)
    rw [Nat.add_sub_cancel, Nat.mul_comm (q+1)] at e
    exact e
  have even : (g-1)*(q*(q+1)) = 2*((g-1)*Group.tri (q+1)) := by
    rw [← tq, Nat.mul_left_comm]
  have eg : (g-1)*(q*(q+1))+q*(q+1) = g*(q*(q+1)) := by
    rw [← Nat.succ_mul,show (g-1).succ = g by omega]
  have ed : (d-1)*(q+2)+(q+2) = d*(q+2) := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  have eq : q*(q+3)=q*(q+1)+2*q := by
    rw [show q+3=q+1+2 by omega, Nat.mul_add, Nat.mul_comm q 2]
  rw [eq] at hg
  apply Nat.le_of_not_gt
  intro small
  have lc : 2*h+(g-1)*(q*(q+1)) ≤ 2*(d*(q+2))+2 := by omega
  have ec : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2) := by omega
  exact Rainbow.no_late hd (by omega) (by omega) hq hq (by omega) ec lc s

/-- Six consecutive values of g at every q ≥ 3 have a whole interval
    on which the two balanced lower bounds alone are insufficient. -/
theorem six_gap (hq : 3 ≤ q) (hg : q*(q+3) ≤ g) (hi : g ≤ q*(q+3)+5)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) : envelope g d < h := by
  have hd : 1 ≤ d := by omega
  have pos := Nat.mul_le_mul hq (by omega : 6 ≤ q+3)
  have e : (g-1)*q+q = g*q := by rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have e' : (g-1)*(q+1)+(q+1) = g*(q+1) := by
    rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have ec := S_interval (m:=g) (q:=q) (d:=d-1) (by omega) (by omega) (by omega)
  have lc := S_interval (m:=g-1) (q:=q) (d:=d) (by omega) (by omega) top
  have dq : 2*(d-1)*q + 2*q = 2*d*q := by
    rw [← Nat.add_mul,show 2*(d-1)+2=2*d by omega]
  have mul : (g-1)*q*(q+1)+q*(q+1)=g*q*(q+1) := by rw [← Nat.add_mul,e]
  have eq : q*(q+3)=q*(q+1)+2*q := by
    rw [show q+3=q+1+2 by omega, Nat.mul_add, Nat.mul_comm q 2]
  rw [Nat.mul_assoc 2 d q] at lc dq
  unfold envelope
  by_cases big : q*(q+3)+4 ≤ g
  · have bound := plus_two_line hq big hd s
    rw [← Nat.mul_assoc (g-1),Nat.mul_add d] at bound
    omega
  have bound := near_line hq hg hd s
  rw [← Nat.mul_assoc (g-1),Nat.mul_add d] at bound
  omega

theorem fourth_line_plus (hd : 1 ≤ d) (hg : 22 ≤ g) (s : Solvable (g+d) d h) :
    5*d+8 ≤ h+6*g := by
  have := plus_two_line (q:=3) (by decide) (by omega) hd s
  omega

theorem second_transition_right (lo : 22 ≤ g) (hi : g ≤ 23)
    (low : 3*g+1 ≤ d) (high : d ≤ 4*g-3) :
    Exact (g+d) d (5*d+8-6*g) := by
  constructor
  · have upper := line_upper (g:=g) (x:=5) (d:=d) (by omega) (by omega)
    have a := S_interval (m:=g-2) (q:=3) (d:=d-5) (by omega) (by omega) (by omega)
    have b := S_interval (m:=g-2) (q:=3) (d:=d-5-1) (by omega) (by omega) (by omega)
    unfold lineCost at upper
    rw [show Group.tri 5=10 by decide,show S 5 2=4 by decide] at upper
    exact upper.lift (by omega)
  intro h lt s
  have := fourth_line_plus (by omega) lo s
  omega

def corrected (g d : Nat) := max (raised g d) (if 22 ≤ g then 5*d+8-6*g else 0)

theorem corrected_lower (hg : 2 ≤ g) (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    corrected g d ≤ h := by
  have := raised_lower hg hd s
  unfold corrected
  split
  · next high => have := fourth_line_plus hd high s; omega
  omega

theorem corrected_exact {k : Nat} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (old : Solvable (g+d) d k) (cap : k ≤ corrected g d) :
    Exact (g+d) d (corrected g d) :=
  ⟨old.lift cap,fun _ lt s => Nat.not_le_of_gt lt (corrected_lower hg hd s)⟩

theorem up_to_23 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g ≤ 23) :
    Exact (g+d) d (corrected g d) := by
  by_cases small : g ≤ 21
  · exact corrected_exact hg hd (up_to_21 hg hd small).1 (Nat.le_max_left _ _)
  by_cases low : d ≤ 3*g
  · exact corrected_exact hg hd (through_thrice hg hd low).1 (Nat.le_max_left _ _)
  by_cases dense : 4*g-2 ≤ d
  · have large := graph_threshold (g:=g) (d:=d) (p:=4) (by omega) (by omega) (by omega)
    exact corrected_exact hg hd large.1
      (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        (Nat.le_max_left _ _))
  have ge : 22 ≤ g := by omega
  apply corrected_exact hg hd (second_transition_right ge hi (by omega) (by omega)).1
  rw [corrected,if_pos ge]
  exact Nat.le_max_right _ _

theorem through_96 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g+d ≤ 96) :
    Exact (g+d) d (corrected g d) := by
  by_cases small : g ≤ 23
  · exact up_to_23 hg hd small
  exact corrected_exact hg hd
    (through_thrice hg hd (by omega)).1 (Nat.le_max_left _ _)

#print axioms plus_two_line
#print axioms six_gap
#print axioms second_transition_right
#print axioms up_to_23
#print axioms through_96

end HHW.ExactPairs
