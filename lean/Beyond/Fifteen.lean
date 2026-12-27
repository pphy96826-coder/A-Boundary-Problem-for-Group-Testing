import Beyond.Fourteen
import Scale43

/-! Finite lower bound at (43,14) and consequences through population size 46. -/
namespace HHW

theorem B_fifteen : B 15 = 44 :=
  (endpoint_iff (by decide : 9 ≤ 15)).mpr Scale.notSolvable_43_14_40

theorem through_fifteen_or_46 {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (range : d ≤ 15 ∨ n ≤ 46) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 15) B_fifteen hd lt range

theorem dStar_through_46 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 46) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 15) B_fifteen lo hi

theorem fifteen_values :
    M 43 14 = 41 ∧ M 44 14 = 41 ∧ M 44 15 = 43 ∧ M 45 15 = 43 := by
  obtain ⟨_, a, b, c, e, _⟩ :=
    extend_endpoint (by decide : 9 ≤ 14) Scale.notSolvable_43_14_40
  exact ⟨a, b, c, e⟩

theorem next_cases_fifteen :
    (M 46 15 = 43 ∧ B 16 = 46 ∧ dStar 47 = 17) ∨
    (M 46 15 = 44 ∧ B 16 = 47 ∧ dStar 47 = 16) :=
  next_cases_of_endpoint (by decide : 9 ≤ 15) B_fifteen

theorem fifteen_positive {n d h : Nat} (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ Budget.tests u xs ≤ h) :
    15 < d ∧ 47 ≤ n ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ Budget.positives 0 u xs ∧ d ≤ Budget.positives 2 u xs ∧
      15 ≤ Budget.positives 3 u xs :=
  strict_path_after (by decide : 9 ≤ 15) B_fifteen hd dn lt short u ok

theorem budget_through_fourteen {b d h n : Nat} (small : b ≤ 14)
    (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d) :
    Budget.Solvable b n d h ↔ n-1 ≤ h :=
  Budget.below_diagonal (by rw [B_fifteen]; decide : 3*15 ≤ B 15 + 1)
    (by omega) hd dn lt

#print axioms B_fifteen
#print axioms through_fifteen_or_46
#print axioms dStar_through_46
#print axioms fifteen_values
#print axioms next_cases_fifteen
#print axioms fifteen_positive
#print axioms budget_through_fourteen

end HHW
