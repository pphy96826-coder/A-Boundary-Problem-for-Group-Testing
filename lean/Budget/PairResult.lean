import Budget.PairsLower
import Budget.ExactPairs

/-!
# Exact two-item costs in the range n ≥ 2d + 1

The criterion below treats Conjecture 4.4 in the 2014 preprint by
Cariolaro, Shen and Zhang, arXiv:1407.3631v1. Our arguments put the
population size first. Division of natural numbers is rounded down.
-/

namespace HHW.ExactPairs

variable {n d h : Nat}

/-- The upper and lower bounds coincide, including the range with
    exactly one more good item than defective items. -/
theorem formula (hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    Exact n d ((n+3*d)/2-1) := by
  refine ⟨upper hd hn, ?_⟩
  intro t ht s
  exact Nat.not_le_of_gt ht (lower hd (by omega) s)

theorem solvable_iff (hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    Solvable n d h ↔ (n+3*d)/2-1 ≤ h :=
  ⟨lower hd (by omega), (upper hd hn).lift⟩

theorem exact_iff (hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    Exact n d h ↔ h = (n+3*d)/2-1 := by
  refine ⟨fun e => ?_, fun eq => eq.symm ▸ formula hd hn⟩
  have l := lower hd (by omega) e.1
  by_cases lt : (n+3*d)/2-1 < h
  · exact False.elim (e.2 _ lt (upper hd hn))
  · omega

/-- Proposed height in Conjecture 4.4 of arXiv:1407.3631v1. -/
def proposed (n d : Nat) := (n+1)/2+2*d-3

/-- The exact gap on the entire stated domain of the conjecture. -/
theorem gap (hd : 3 ≤ d) (hn : d ≤ n/2-1) (e : Exact n d h) :
    proposed n d = h + ((d-3+n%2)/2) := by
  have := (exact_iff (by omega : 1 ≤ d) (by omega : 2*d+1 ≤ n)).mp e
  unfold proposed
  omega

/-- Precisely those instances of the conjecture where equality holds. -/
theorem conjecture_iff (hd : 3 ≤ d) (hn : d ≤ n/2-1) :
    Exact n d (proposed n d) ↔ d = 3 ∨ (d = 4 ∧ n%2 = 0) := by
  rw [exact_iff (by omega) (by omega)]
  unfold proposed
  omega

/-- The smallest failure in both parameters. -/
theorem smallest :
    Exact 11 4 10 ∧ proposed 11 4 = 11 ∧ ¬ Exact 11 4 (proposed 11 4) ∧
    ∀ n d : Nat, 3 ≤ d → d ≤ n/2-1 → ¬ Exact n d (proposed n d) →
      11 ≤ n ∧ 4 ≤ d := by
  refine ⟨formula (by decide : 1 ≤ 4) (by decide : 2*4+1 ≤ 11), by decide, ?_, ?_⟩
  · rw [conjecture_iff (by decide) (by decide)]
    decide
  · intro n d hd hn h
    rw [conjecture_iff hd hn] at h
    omega

#print axioms formula
#print axioms gap
#print axioms conjecture_iff
#print axioms smallest

end HHW.ExactPairs
