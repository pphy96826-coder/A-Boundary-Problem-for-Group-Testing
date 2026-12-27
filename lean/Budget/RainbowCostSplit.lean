import Budget.RainbowCost

/-!
# The budget after splitting the merged class

A single covered part leaves less than floor(q/2) spare edges in
the augmented graph. Once it is partitioned into two cliques, the
same supporting-line offsets bound both clique sizes. This gives
the budget and the three size inequalities in (6) and (7).
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Stability (offset offset_formula)
open Group (tri)

variable {q ρ a m w D₀ ε Eₘ γ σ a₀ b₀ f I : Nat} {us : List Nat}

theorem offset_tri (s q : Nat) :
    2*tri s+q*(q+1) = 2*s*q+offset s q := by
  have eq := (offset_formula s q).1
  rw [Group.tri_twice,Nat.mul_assoc 2 s q]
  have sq : s*(s-1)+s=s*s := by
    cases s with
    | zero => rfl
    | succ s => rw [Nat.succ_sub_one,← Nat.mul_succ]
  omega

theorem penalty_even (us : List Nat) (q : Nat) :
    ∃ d, (us.map (fun u => offset u q)).sum = 2*d := by
  induction us with
  | nil => exact ⟨0,rfl⟩
  | cons u us ih =>
    obtain ⟨d,hd⟩ := ih
    have eq := offset_tri u q
    have even := Group.tri_twice (q+1)
    rw [Nat.add_sub_cancel,Nat.mul_comm (q+1)] at even
    rw [Nat.mul_assoc 2 u q] at eq
    rw [List.map_cons,List.sum_cons,hd]
    exact ⟨offset u q/2+d,by omega⟩

/-- Both contributions to the extra cost of an unbalanced split. -/
theorem split_offset (a₀ b₀ : Nat) :
    2*(tri a₀+tri b₀) = 2*S (a₀+b₀) 2 +
      offset a₀ ((a₀+b₀)/2) + offset b₀ ((a₀+b₀)/2) := by
  let k := (a₀+b₀)/2
  have left := offset_tri a₀ k
  have right := offset_tri b₀ k
  have eq := Balance.S_twice (by decide : 1 ≤ 2) (a₀+b₀)
  change 2*S (a₀+b₀) 2+2*k*(k+1)=2*(a₀+b₀)*k at eq
  rw [Nat.mul_assoc 2 k,Nat.mul_add 2 a₀,Nat.add_mul] at eq
  change _ = _ + offset a₀ k + offset b₀ k
  omega

def delta (q a₀ b₀ : Nat) := tri a₀+tri b₀ - S (q+2) 2

theorem split_size (size : a₀+b₀=q+2) :
    tri a₀+tri b₀ = S (q+2) 2 + delta q a₀ b₀ ∧
    q/2+1 ≤ a₀+delta q a₀ b₀ ∧ q/2+1 ≤ b₀+delta q a₀ b₀ := by
  have eq := split_offset a₀ b₀
  rw [size] at eq
  have left := (offset_formula a₀ ((q+2)/2)).2.1
  have right := (offset_formula b₀ ((q+2)/2)).2.1
  unfold delta
  omega

/-- The exact remaining budget B₀ in edge units. -/
def budget (q ρ D₀ a₀ b₀ : Nat) := q/2-1+ρ-D₀/2-delta q a₀ b₀

namespace Cost

variable (c : Cost q ρ a m w D₀ ε Eₘ γ σ us)
include c

theorem cases : (w=1 ∧ m=q+1) ∨ (w=2 ∧ (m=q ∨ m=q+1)) := by
  have hm := c.hm
  have hw := c.hw
  have big := c.large
  omega

theorem one_size (one : w=1) : m=q+1 := by
  have := c.cases
  omega

/-- The exceptional case at w = 2 cannot pay for the auxiliary vertex
    adjacent to all the exceptional members of the merged class. -/
theorem two_exceptional (two : w=2) (small : m=q)
    (charge : 2*(m+w)*q+Eₘ = I+2*(q*(q+1))) :
    I < 2*U q + 2*m := by
  have lt := c.strict
  rw [two,small,show q+2=q+1+1 by omega,Nat.mul_succ 2 (q+1),
    Nat.add_mul,Nat.mul_assoc 2 (q+1),Nat.mul_comm (q+1) q] at charge
  omega

theorem augmented (one : w=1) (charge : 2*(m+w)*q+Eₘ = I+2*(q*(q+1))) :
    I ≤ 2*S (q+2) 2+2*(q/2-1) := by
  have lt := c.strict_even
  have eq := J_eq q (q+2)
  have val := J_two q
  rw [show m+w=q+2 by have := c.one_size one; omega] at charge
  omega

theorem budget_exact (one : w=1) (size : a₀+b₀=q+2)
    (charge : 2*(m+w)*q+Eₘ = 2*(tri a₀+tri b₀+f)+2*(q*(q+1))) :
    f+ε+γ+σ ≤ budget q ρ D₀ a₀ b₀ ∧
    2*budget q ρ D₀ a₀ b₀ + D₀ + 2*delta q a₀ b₀ + 2 = 2*(q/2+ρ) := by
  have hi := c.cap
  have hq := c.hq
  have eq := J_eq q (q+2)
  have val := J_two q
  obtain ⟨k,hk⟩ := penalty_even us q
  rw [← c.penalty] at hk
  rw [show m+w=q+2 by have := c.one_size one; omega,(split_size size).1] at charge
  unfold budget
  omega

theorem split (one : w=1) (size : a₀+b₀=q+2)
    (charge : 2*(m+w)*q+Eₘ = 2*(tri a₀+tri b₀+f)+2*(q*(q+1))) :
    ∃ B, f+ε+γ+σ ≤ B ∧ B < q/2 ∧ B+2 ≤ a₀ ∧ B+2 ≤ b₀ ∧
      ∀ u ∈ us, B+q/2+1 ≤ u := by
  obtain ⟨pay,eq⟩ := c.budget_exact one size charge
  have extra : 2*ρ ≤ D₀ := by
    have hr := c.hr
    by_cases r : ρ=1
    · have pos := c.rare_penalty r
      omega
    omega
  obtain ⟨_,left,right⟩ := split_size size
  refine ⟨_,pay,by omega,by omega,by omega,?_⟩
  intro u mem
  have low := c.deficit u mem
  omega

end Cost

#print axioms Cost.split
#print axioms Cost.augmented
#print axioms Cost.two_exceptional

end HHW.ExactPairs.Rainbow.Terminal
