import Budget.RainbowJoint
import Budget.RainbowNearFormula

/-!
# Arithmetic consequences of simultaneous slack

At a common supporting slope the exclusion in Rainbow.no_joint
raises one affine lower bound by b+1. In the shared interval of the
two balanced partitions this yields an unbounded additive gap over
the maximum of the two separate bounds.
-/

namespace HHW.ExactPairs

variable {q d g h a b k : Nat}

private theorem twice_slope (q : Nat) : 2*Group.tri (q+1) = q*(q+1) := by
  have e := Group.tri_twice (q+1)
  rw [Nat.add_sub_cancel, Nat.mul_comm (q+1)] at e
  exact e

private theorem shift_slope (q : Nat) : q*(q+3) = q*(q+1)+2*q := by
  rw [show q+3=q+1+2 by omega, Nat.mul_add, Nat.mul_comm q 2]

/-- A late allowance b excluded by the early allowance a raises
    the supporting line by b+1, with no restriction on d. -/
theorem joint_line (hq : 3 ≤ q) (cap : a+b+2 ≤ q)
    (room : a+b+3 ≤ q ∨ a=0)
    (hg : q*(q+3)+2+2*b ≤ g+2*a) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    2*(d*(q+2)+b+1) ≤ 2*h+(g-1)*(q*(q+1)) := by
  have even : (g-1)*(q*(q+1)) = 2*((g-1)*Group.tri (q+1)) := by
    rw [← twice_slope q,Nat.mul_left_comm]
  have shape := twice_slope q
  have pos := Nat.mul_le_mul_right q (by omega : 1 ≤ q+1)
  rw [Nat.mul_comm (q+1)] at pos
  rw [shift_slope] at hg
  have eg : (g-1)*(q*(q+1))+q*(q+1) = g*(q*(q+1)) := by
    rw [← Nat.succ_mul,show (g-1).succ = g by omega]
  have ed : (d-1)*(q+2)+(q+2) = d*(q+2) := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  apply Nat.le_of_not_gt
  intro small
  have lc : 2*h+(g-1)*(q*(q+1)) ≤ 2*(d*(q+2)+b) := by omega
  have ec : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2+a) := by omega
  exact Rainbow.no_joint hd (by omega) (by omega) hq hq cap (by omega) (by omega) ec lc s

/-- Both balanced estimates fall short by at least k throughout
    the common interval whenever the indicated allowances fit. -/
theorem joint_add (hq : 3 ≤ q) (cap : a+b+2 ≤ q)
    (room : a+b+3 ≤ q ∨ a=0)
    (hg : q*(q+3)+2+2*b ≤ g+2*a) (hi : g+2*k ≤ q*(q+3)+2*b+5)
    (level : k ≤ b+1) (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) : envelope g d + k ≤ h := by
  have bound := joint_line hq cap room hg (by omega) s
  have eq := shift_slope q
  have even := twice_slope q
  have e : (g-1)*q+q = g*q := by rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have e' : (g-1)*(q+1)+(q+1) = g*(q+1) := by
    rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have ec := S_interval (m:=g) (q:=q) (d:=d-1) (by omega) (by omega) (by omega)
  have lc := S_interval (m:=g-1) (q:=q) (d:=d) (by omega) (by omega) top
  have dq : 2*(d-1)*q + 2*q = 2*d*q := by
    rw [← Nat.add_mul,show 2*(d-1)+2=2*d by omega]
  have mul : (g-1)*q*(q+1)+q*(q+1)=g*q*(q+1) := by rw [← Nat.add_mul,e]
  rw [← Nat.mul_assoc (g-1),Nat.mul_add d] at bound
  rw [Nat.mul_assoc 2 d q] at lc dq
  unfold envelope
  omega

/-- For any k≥1 this gives a band of 4q−8k−2 successive good
    counts when q≥2k+1. Its centre has the largest guaranteed gap. -/
theorem joint_band (hk : 1 ≤ k) (hq : 2*k+1 ≤ q)
    (hg : q*(q+3)+4*k+4 ≤ g+2*q) (hi : g+4*k ≤ q*(q+3)+2*q+1)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) : envelope g d + k ≤ h := by
  by_cases early : g ≤ q*(q+3)+3
  · exact joint_add (a:=q-k-2) (b:=k-1) (q:=q) (by omega) (by omega)
      (.inl (by omega)) (by omega) (by omega) (by omega) lo top s
  exact joint_add (a:=k-1) (b:=(g-q*(q+3)-2)/2+k-1) (q:=q) (by omega) (by omega)
    (.inl (by omega)) (by omega) (by omega) (by omega) lo top s

/-- The exceptional zero-early-excess clause gives two further
    good counts at the upper end. At q=3 use the one-edge proof. -/
theorem joint_gap (hq : 3 ≤ q) (hg : q*(q+3)+8 ≤ g+2*q ∨ q*(q+3) ≤ g)
    (hi : g+1 ≤ q*(q+3)+2*q)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) : envelope g d < h := by
  by_cases small : q=3
  · exact six_gap hq (by omega) (by omega) lo top s
  by_cases core : g+4 ≤ q*(q+3)+2*q+1
  · exact joint_band (k:=1) (by decide) (by omega) (by omega) core lo top s
  exact joint_add (a:=0) (b:=q-2) (k:=1) hq (by omega)
    (.inr rfl) (by omega) (by omega) (by omega) lo top s

private theorem minimize {n : Nat} (sol : Solvable n d h) : ∃ t, Exact n d t := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases better : ∃ t < h, Solvable n d t
    · obtain ⟨t,lt,st⟩ := better
      exact ih t lt st
    exact ⟨h,sol,fun t lt st => better ⟨t,lt,st⟩⟩

/-- An explicit family with additive discrepancy at least k. The
    witness is an actual optimal height, certified to exist. -/
theorem unbounded_gap (k : Nat) (hk : 1 ≤ k) :
    let q := 2*k+1
    let g := q*(q+3)+2
    let d := g*q+1
    ∃ h, Exact (g+d) d h ∧ envelope g d + k ≤ h := by
  intro q g d
  have hq : q = 2*k+1 := rfl
  have hg : g = q*(q+3)+2 := rfl
  have hd : d = g*q+1 := rfl
  have pos := Nat.mul_le_mul_left q (by omega : 1 ≤ q+3)
  rw [Nat.mul_one] at pos
  have top : d ≤ (g-1)*(q+1) := by
    have e : (g-1)*q+q = g*q := by
      rw [← Nat.succ_mul,show (g-1).succ=g by omega]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨h,t⟩ := minimize (line_upper (g:=g) (x:=0) (d:=d) (by omega) (by omega))
  exact ⟨h,t,joint_band hk (by omega) (by omega) (by omega) (Nat.le_of_eq hd.symm) top t.1⟩

#print axioms joint_line
#print axioms joint_add
#print axioms joint_band
#print axioms joint_gap
#print axioms unbounded_gap

end HHW.ExactPairs
