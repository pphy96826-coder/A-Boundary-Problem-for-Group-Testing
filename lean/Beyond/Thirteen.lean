import Beyond.Propagation
import Beyond.Charge
import Scale37

/-! Extending the unrestricted threshold to population size 40. -/
namespace HHW

theorem B_thirteen : B 13 = 38 :=
  (endpoint_iff (by decide : 9 ≤ 13)).mpr Scale.notSolvable_37_12_34

theorem through_thirteen_or_40 {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (range : d ≤ 13 ∨ n ≤ 40) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 13) B_thirteen hd lt range

theorem dStar_through_40 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 40) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 13) B_thirteen lo hi

theorem thirteen_values :
    M 37 12 = 35 ∧ M 38 12 = 35 ∧ M 38 13 = 37 ∧ M 39 13 = 37 := by
  obtain ⟨_, a, b, c, e, _⟩ :=
    extend_endpoint (by decide : 9 ≤ 12) Scale.notSolvable_37_12_34
  exact ⟨a, b, c, e⟩

theorem next_cases_thirteen :
    (M 40 13 = 37 ∧ B 14 = 40 ∧ dStar 41 = 15) ∨
    (M 40 13 = 38 ∧ B 14 = 41 ∧ dStar 41 = 14) :=
  next_cases_of_endpoint (by decide : 9 ≤ 13) B_thirteen

theorem thirteen_positive {n d h : Nat} (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ Budget.tests u xs ≤ h) :
    13 < d ∧ 41 ≤ n ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ Budget.positives 0 u xs ∧ d ≤ Budget.positives 2 u xs ∧
      13 ≤ Budget.positives 3 u xs :=
  strict_path_after (by decide : 9 ≤ 13) B_thirteen hd dn lt short u ok

theorem budget_through_twelve {b d h n : Nat} (small : b ≤ 12)
    (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d) :
    Budget.Solvable b n d h ↔ n-1 ≤ h :=
  Budget.below_diagonal (by rw [B_thirteen]; decide : 3*13 ≤ B 13 + 1)
    (by omega) hd dn lt

#print axioms B_thirteen
#print axioms through_thirteen_or_40
#print axioms dStar_through_40
#print axioms thirteen_values
#print axioms next_cases_thirteen
#print axioms thirteen_positive
#print axioms budget_through_twelve

end HHW
