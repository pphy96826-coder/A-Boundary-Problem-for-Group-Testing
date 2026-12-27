import Budget.RainbowQuadratic

/-!
# Linear discrepancy for every sufficiently large good count

For every g at least three there is an explicit d=qg+1 at which
the maximum of the separate graph and shadow lower bounds loses
at least (13g−147√g−200)/378 tests. For every d the loss is at most
floor(g/2)−1 tests. These are worst-case adaptive exact-pair costs.
-/

namespace HHW.ExactPairs

variable {g d q h : Nat}

/-- Twice the signed difference between the separate lower bounds
    is 2 floor(g/2) − 2 − q(q+3) in the common supporting interval. -/
theorem balanced_difference (hg : 2 ≤ g)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1)) :
    2*(g/2-1+S (d-1) g) + q*(q+3) + 2 = 2*S d (g-1) + 2*(g/2) := by
  have first := Nat.mul_le_mul_right q (by omega : g-1 ≤ g)
  have last := Nat.mul_le_mul_right (q+1) (by omega : g-1 ≤ g)
  have ec := S_interval (m:=g) (q:=q) (d:=d-1) (by omega) (by omega) (by omega)
  have lc := S_interval (m:=g-1) (q:=q) (d:=d) (by omega) (by omega) top
  have shift : q*(q+3) = q*(q+1)+2*q := by
    rw [show q+3=q+1+2 by omega,Nat.mul_add,Nat.mul_comm q 2]
  have e : (g-1)*q+q = g*q := by rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have mul : (g-1)*q*(q+1)+q*(q+1)=g*q*(q+1) := by rw [← Nat.add_mul,e]
  have dq : 2*(d-1)*q + 2*q = 2*d*q := by
    rw [← Nat.add_mul,show 2*(d-1)+2=2*d by omega]
  omega

/-- The two central good counts at each slope. -/
theorem quadratic_gap (hq : 1 ≤ q)
    (hg : q*(q+3)+2 ≤ g) (hi : g ≤ q*(q+3)+3)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) :
    13*(q*q) + 378*envelope g d ≤ 378*h + 33*q + 36 := by
  have bound := quadratic_profile (by omega) hq lo top s
  have diff := balanced_difference (by omega) lo top
  have even : q*(q+3)=2*(Group.tri (q+1)+q) := by
    have e := Group.tri_twice (q+1)
    rw [Nat.add_sub_cancel,Nat.mul_comm (q+1)] at e
    rw [Nat.mul_add 2 _ q,e,show q+3=q+1+2 by omega,Nat.mul_add q,Nat.mul_comm q 2]
  unfold envelope
  omega

/-- Left endpoint of the range assigned to slope q+2. -/
def gapStart (q : Nat) := q*q + 3*q/2 + 1

theorem gap_slope (hg : 3 ≤ g) :
    ∃ q : Nat, 1 ≤ q ∧ gapStart q ≤ g ∧ g < gapStart (q+1) := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases edge : g=2
    · subst g
      exact ⟨1,by decide,by decide,by decide⟩
    obtain ⟨q,hq,a,b⟩ := ih (by omega)
    by_cases high : g+1 < gapStart (q+1)
    · exact ⟨q,hq,by omega,high⟩
    have inc : gapStart (q+1) < gapStart (q+1+1) := by
      simp only [gapStart,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    exact ⟨q+1,by omega,by omega,by omega⟩

theorem gap_window (hq : 1 ≤ q)
    (hg : gapStart q ≤ g) (hi : g < gapStart (q+1))
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) :
    13*g + 378*envelope g d ≤ 378*h + 147*q + 200 := by
  have sq := Nat.mul_le_mul_left q hq
  rw [Nat.mul_one] at sq
  simp only [gapStart,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hg hi
  have bound := quadratic_profile (by omega) hq lo top s
  have diff := balanced_difference (by omega) lo top
  rw [Nat.mul_add q, Nat.mul_comm q 3] at diff
  unfold envelope
  omega

private theorem least_exact {n : Nat} (s : Solvable n d h) : ∃ t, Exact n d t := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases better : ∃ t < h, Solvable n d t
    · obtain ⟨t,lt,st⟩ := better
      exact ih t lt st
    exact ⟨h,s,fun t lt st => better ⟨t,lt,st⟩⟩

/-- The upper bound is independent of d. -/
theorem gap_upper (hg : 3 ≤ g) (t : Exact (g+d) d h) :
    h ≤ envelope g d + (g/2-1) := by
  have le := Nat.le_of_not_gt (fun gt => t.2 _ gt (graph_strategy hg d))
  unfold envelope
  omega

/-- For each g use the displayed witness d=gq+1. The factor q in
    the error term satisfies q²≤g. -/
theorem linear_gap (hg : 3 ≤ g) :
    ∃ q h : Nat, 1 ≤ q ∧ q*q ≤ g ∧ gapStart q ≤ g ∧ g < gapStart (q+1) ∧
      Exact (g+(g*q+1)) (g*q+1) h ∧
      13*g ≤ 378*(h-envelope g (g*q+1)) + 147*q + 200 ∧
      h-envelope g (g*q+1) ≤ g/2-1 := by
  obtain ⟨q,hq,start,finish⟩ := gap_slope hg
  have sq := Nat.mul_le_mul_left q hq
  rw [Nat.mul_one] at sq
  have low := start
  unfold gapStart at low
  have top : g*q+1 ≤ (g-1)*(q+1) := by
    have e : (g-1)*q+q = g*q := by rw [← Nat.succ_mul,show (g-1).succ=g by omega]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨h,t⟩ := least_exact (graph_strategy hg (g*q+1))
  have lower := gap_window hq start finish (Nat.le_refl _) top t.1
  have upper := gap_upper hg t
  exact ⟨q,h,hq,by omega,start,finish,t,by omega,by omega⟩

/-- An integer-only linear bound with an explicit threshold. -/
theorem linear_gap_32 (hg : 16384 ≤ g) :
    ∃ d h : Nat, 1 ≤ d ∧ Exact (g+d) d h ∧
      g ≤ 32*(h-envelope g d) ∧ h-envelope g d ≤ g/2-1 := by
  obtain ⟨q,h,_,low,_,_,t,charge,high⟩ := linear_gap (by omega : 3 ≤ g)
  have size : 128*q ≤ g := by
    by_cases small : q ≤ 128
    · omega
    exact Nat.le_trans (Nat.mul_le_mul_right q (by omega : 128 ≤ q)) low
  exact ⟨g*q+1,h,by omega,t,by omega,high⟩

#print axioms balanced_difference
#print axioms quadratic_gap
#print axioms gap_window
#print axioms gap_upper
#print axioms linear_gap
#print axioms linear_gap_32

end HHW.ExactPairs
