import Budget.ExtraWindow
import Odd9
import Extension
import Beyond.Fourteen

/-!
# Four items are necessary and sufficient in the population difference test

All shorter lengths fail at the very same target, with 31 items and
10 defectives.  The last lower bound needed here is at 30 items.
-/

namespace HHW.Window

theorem thirty : M 30 9 = 27 := M_eq_iff.mpr Odd9.exact_30_9

theorem shared_failure {w : Nat} (lt : w < 4) :
    M (30-w) 9 + w ≤ M 30 9 + 1 ∧ ¬ dStar 31 ≤ 10 := by
  constructor
  · have disj : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    have a := M_27_9
    have b := M_28_9
    have c := M_29_9
    have u := thirty
    rcases disj with rfl|rfl|rfl|rfl
    · change M 30 9 + 0 ≤ M 30 9 + 1
      omega
    · change M 29 9 + 1 ≤ M 30 9 + 1
      omega
    · change M 28 9 + 2 ≤ M 30 9 + 1
      omega
    · change M 27 9 + 3 ≤ M 30 9 + 1
      omega
  · rw [dStar_through_43 (by decide) (by decide)]
    decide

theorem length_iff (w : Nat) :
    (∀ n d, d < n →
      (dStar (n+w+1) ≤ d+1 ↔ M n d + w ≤ M (n+w) d + 1)) ↔ 4 ≤ w := by
  refine ⟨?_, fun wide _ _ lt => threshold lt wide⟩
  intro ok
  apply Classical.byContradiction
  intro lt
  obtain ⟨rise,fail⟩ := shared_failure (by omega : w < 4)
  have claim := ok (30-w) 9 (by omega)
  rw [show 30-w+w = 30 by omega] at claim
  exact fail (claim.mpr rise)

#print axioms thirty
#print axioms shared_failure
#print axioms length_iff

end HHW.Window
