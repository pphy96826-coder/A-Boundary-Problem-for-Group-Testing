import Budget.RainbowFormula
import Budget.RainbowBroad

/-!
# Uniform separation of the graph and shadow support lines

If g ≥ q(q+3) and q ≥ 3, the q-th terminal supporting line can
be raised by one. The analogous threshold for q=2 is g ≥ 12. This uses the obstruction on the actual positive
path of an exact-pair decision tree.
-/

namespace HHW.ExactPairs

variable {q d g h : Nat}

theorem near_line (hq : 3 ≤ q) (hg : q*(q+3) ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    2*(d*(q+2)+1) ≤ 2*h+(g-1)*(q*(q+1)) := by
  have lo := Nat.mul_le_mul hq (by omega : 6 ≤ q+3)
  have hg' : 1 ≤ g := by omega
  have tq : 2*Group.tri (q+1) = q*(q+1) := by
    have e := Group.tri_twice (q+1)
    rw [Nat.add_sub_cancel, Nat.mul_comm (q+1)] at e
    exact e
  have even : (g-1)*(q*(q+1)) = 2*((g-1)*Group.tri (q+1)) := by
    rw [← tq, Nat.mul_left_comm]
  have eg : (g-1)*(q*(q+1))+q*(q+1) = g*(q*(q+1)) := by
    rw [← Nat.succ_mul,show (g-1).succ = g by omega]
  have ed : (d-1)*(q+2)+(q+2) = d*(q+2) := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  have eq : q*(q+3)=q*(q+1)+2*q := by
    rw [show q+3=q+1+2 by omega, Nat.mul_add, Nat.mul_comm q 2]
  rw [eq] at hg
  apply Nat.le_of_not_gt
  intro small
  have lc : 2*h+(g-1)*(q*(q+1)) ≤ 2*(d*(q+2)) := by omega
  have ec : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2)+2 := by omega
  exact Rainbow.no_early_slack hd hg' (by omega) hq (by omega) (by omega) ec lc s

theorem strong_line (hq : 2 ≤ q) (hg : q*(q+3)+2 ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    2*(d*(q+2)+1) ≤ 2*h+(g-1)*(q*(q+1)) := by
  by_cases two : q = 2
  · subst q
    have := third_line hd (by omega) s
    omega
  exact near_line (by omega) (by omega) hd s

theorem fourth_line (hd : 1 ≤ d) (hg : 18 ≤ g) (s : Solvable (g+d) d h) :
    5*d+7 ≤ h+6*g := by
  have := near_line (q:=3) (by decide) (by omega) hd s
  omega

theorem second_transition_center (lo : 20 ≤ g) (hi : g ≤ 21)
    (low : 3*g+1 ≤ d) (high : d ≤ 4*g-4) :
    Exact (g+d) d (5*d+7-6*g) := by
  constructor
  · have upper := line_upper (g:=g) (x:=5) (d:=d) (by omega) (by omega)
    have a := S_interval (m:=g-2) (q:=3) (d:=d-5) (by omega) (by omega) (by omega)
    have b := S_interval (m:=g-2) (q:=3) (d:=d-5-1) (by omega) (by omega) (by omega)
    unfold lineCost at upper
    rw [show Group.tri 5=10 by decide,show S 5 2=4 by decide] at upper
    exact upper.lift (by omega)
  intro h lt s
  have := fourth_line (by omega) (by omega) s
  omega

theorem second_transition_left (lo : 18 ≤ g) (hi : g ≤ 19)
    (low : 3*g ≤ d) (high : d ≤ 4*g-4) :
    Exact (g+d) d (5*d+7-6*g) := by
  constructor
  · have upper := line_upper (g:=g) (x:=4) (d:=d) (by omega) (by omega)
    have a := S_interval (m:=g-2) (q:=3) (d:=d-4) (by omega) (by omega) (by omega)
    have b := S_interval (m:=g-2) (q:=3) (d:=d-4-1) (by omega) (by omega) (by omega)
    unfold lineCost at upper
    rw [show Group.tri 4=6 by decide,show S 4 2=2 by decide] at upper
    exact upper.lift (by omega)
  intro h lt s
  have := fourth_line (by omega) lo s
  omega

def raised (g d : Nat) := max (refined g d) (if 18 ≤ g then 5*d+7-6*g else 0)

theorem raised_lower (hg : 2 ≤ g) (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    raised g d ≤ h := by
  have := refined_lower hg hd s
  unfold raised
  split
  · next high => have := fourth_line hd high s; omega
  omega

theorem raised_exact {k : Nat} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (old : Solvable (g+d) d k) (cap : k ≤ raised g d) :
    Exact (g+d) d (raised g d) :=
  ⟨old.lift cap,fun _ lt s => Nat.not_le_of_gt lt (raised_lower hg hd s)⟩

theorem up_to_21 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g ≤ 21) :
    Exact (g+d) d (raised g d) := by
  have old (s : Exact (g+d) d (refined g d)) : Exact (g+d) d (raised g d) :=
    raised_exact hg hd s.1 (Nat.le_max_left _ _)
  have base (s : Exact (g+d) d (envelope g d)) : Exact (g+d) d (raised g d) :=
    raised_exact hg hd s.1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  by_cases small : g ≤ 17
  · exact old (up_to_17 hg hd small)
  by_cases low : d ≤ 3*g-1
  · exact old (through_three hg hd low)
  by_cases dense : 4*g-3 ≤ d
  · exact base (graph_threshold_one (p:=4) (by omega) (by omega) (by omega))
  have ge : 18 ≤ g := by omega
  have cap : 5*d+7-6*g ≤ raised g d := by
    rw [raised,if_pos ge]
    exact Nat.le_max_right _ _
  by_cases left : g ≤ 19
  · exact raised_exact hg hd (second_transition_left ge left (by omega) (by omega)).1 cap
  by_cases edge : d ≤ 3*g
  · exact base (shadow_threshold_one (p:=2) (by omega) hd (by omega) (by omega))
  exact raised_exact hg hd (second_transition_center (by omega) hi (by omega) (by omega)).1 cap

theorem through_thrice (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : d ≤ 3*g) :
    Exact (g+d) d (raised g d) := by
  by_cases small : g ≤ 21
  · exact up_to_21 hg hd small
  exact raised_exact hg hd
    (shadow_threshold_one (p:=2) (by omega) hd (by omega) (by omega)).1
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

theorem through_88 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g+d ≤ 88) :
    Exact (g+d) d (raised g d) := by
  by_cases small : g ≤ 21
  · exact up_to_21 hg hd small
  exact through_thrice hg hd (by omega)

/-- At every coincidence of the balanced graph and shadow estimates
    with both ratios in [q,q+1], their common envelope is strictly too low. -/
theorem broad_gap (hq : 2 ≤ q) (hg : q*(q+3)+2 ≤ g) (hi : g ≤ q*(q+3)+3)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) : envelope g d < h := by
  have hd : 1 ≤ d := by omega
  have hg' : 1 ≤ g := by omega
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
  rw [eq] at hg hi
  have bound := strong_line hq (by rw [eq]; exact hg) hd s
  rw [← Nat.mul_assoc (g-1),Nat.mul_add d] at bound
  rw [Nat.mul_assoc 2 d q] at lc dq
  unfold envelope
  omega

#print axioms near_line
#print axioms strong_line
#print axioms second_transition_left
#print axioms up_to_21
#print axioms through_thrice
#print axioms through_88
#print axioms fourth_line
#print axioms second_transition_center
#print axioms broad_gap

end HHW.ExactPairs
