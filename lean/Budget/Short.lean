import Budget.Construct
import Budget.Split

namespace HHW.Budget

/-- Descending by one defective and one item saves two tests whenever
    individual testing was beaten, without increasing the budget. -/
theorem shortStep {b n d k : Nat} (hd : d+1 < n+1) (short : k < n)
    (s : Solvable b (n+1) (d+1) k) : ∃ h, k = h+2 ∧ Solvable b n d h := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have smaller : d+1 < n+1 := by
      by_cases last : d+1 = n+1
      · rw [last] at s
        have := one_good s
        omega
      omega
    cases k with
    | zero =>
      obtain ⟨_, hk, _⟩ := compressFull hd s
      omega
    | succ k =>
      obtain ⟨c, q, le, _, neg, pos⟩ := first hd s
      by_cases big : 2 ≤ q
      · obtain ⟨u, rfl, t⟩ := pos big
        exact ⟨u, rfl, t.weaken le⟩
      have t : Solvable b (n+1) (d+1) k := by
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
        · exact down_n (neg.weaken le)
        · exact neg.weaken le
      obtain ⟨u, rfl, w⟩ := ih smaller (by omega) t
      exact ⟨u+1, rfl, add_one (by omega) w⟩

/-- A strict saving is possible only at height at least twice the
    defective count. In particular a short tree has at least three good
    items if it has any defective item. -/
theorem twice_bad {b n d h : Nat} (hd : d < n) (short : h+2 ≤ n)
    (s : Solvable b n d h) : 2*d ≤ h := by
  induction d generalizing n h with
  | zero => omega
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k, rfl, u⟩ := shortStep hd (by omega) s
      have := ih (by omega) (by omega) u
      omega

end HHW.Budget
