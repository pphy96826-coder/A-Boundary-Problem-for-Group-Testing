import Beyond.Thirteen
import Scale40

/-! Finite lower bound at (40,13) and consequences through population size 43. -/
namespace HHW

theorem B_fourteen : B 14 = 41 :=
  (endpoint_iff (by decide : 9 ≤ 14)).mpr Scale.notSolvable_40_13_37

theorem through_fourteen_or_43 {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (range : d ≤ 14 ∨ n ≤ 43) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 14) B_fourteen hd lt range

theorem dStar_through_43 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 43) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 14) B_fourteen lo hi

theorem fourteen_values :
    M 40 13 = 38 ∧ M 41 13 = 38 ∧ M 41 14 = 40 ∧ M 42 14 = 40 := by
  obtain ⟨_, a, b, c, e, _⟩ :=
    extend_endpoint (by decide : 9 ≤ 13) Scale.notSolvable_40_13_37
  exact ⟨a, b, c, e⟩

theorem next_cases_fourteen :
    (M 43 14 = 40 ∧ B 15 = 43 ∧ dStar 44 = 16) ∨
    (M 43 14 = 41 ∧ B 15 = 44 ∧ dStar 44 = 15) :=
  next_cases_of_endpoint (by decide : 9 ≤ 14) B_fourteen

theorem fourteen_positive {n d h : Nat} (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ Budget.tests u xs ≤ h) :
    14 < d ∧ 44 ≤ n ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ Budget.positives 0 u xs ∧ d ≤ Budget.positives 2 u xs ∧
      14 ≤ Budget.positives 3 u xs :=
  strict_path_after (by decide : 9 ≤ 14) B_fourteen hd dn lt short u ok

theorem budget_through_thirteen {b d h n : Nat} (small : b ≤ 13)
    (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d) :
    Budget.Solvable b n d h ↔ n-1 ≤ h :=
  Budget.below_diagonal (by rw [B_fourteen]; decide : 3*14 ≤ B 14 + 1)
    (by omega) hd dn lt

#print axioms B_fourteen
#print axioms through_fourteen_or_43
#print axioms dStar_through_43
#print axioms fourteen_values
#print axioms next_cases_fourteen
#print axioms fourteen_positive
#print axioms budget_through_thirteen

end HHW
