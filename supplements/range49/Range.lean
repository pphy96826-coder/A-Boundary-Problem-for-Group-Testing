import Beyond.FifteenCost
import Beyond.Propagation

/-!
# Consequences of the 46-item lower certificate

The numerical hypothesis is explicit throughout this file.  The two C++
replays in this directory check it independently.  Lean verifies the
implications, including the dichotomy for the next population.
-/

namespace HHW.Range49

variable (cert : ¬ Solvable 46 15 43)

include cert

theorem last : B 16 = 47 :=
  (endpoint_iff (by decide : 9 ≤ 16)).mpr cert

theorem values :
    M 46 15 = 44 ∧ M 47 15 = 44 ∧ M 47 16 = 46 ∧ M 48 16 = 46 := by
  obtain ⟨_, a, b, c, e, _⟩ := extend_endpoint (by decide : 9 ≤ 15) cert
  exact ⟨a, b, c, e⟩

theorem optimal {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (range : d ≤ 16 ∨ n ≤ 49) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 16) (last cert) hd lt range

theorem threshold {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 49) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 16) (last cert) lo hi

theorem next_cases :
    (M 49 16 = 46 ∧ B 17 = 49 ∧ dStar 50 = 18) ∨
    (M 49 16 = 47 ∧ B 17 = 50 ∧ dStar 50 = 17) :=
  next_cases_of_endpoint (by decide : 9 ≤ 16) (last cert)

theorem tail {d : Nat} (hd : 16 ≤ d) :
    2*d+15 ≤ B d ∧ B d ≤ 3*d-1 := by
  have := B_bounds_of_endpoint (by decide : 9 ≤ 16) (last cert) hd
  omega

theorem at_least_sixteen {n d h : Nat} (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ Budget.tests u xs ≤ h) :
    16 < d ∧ 50 ≤ n ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ Budget.positives 0 u xs ∧ d ≤ Budget.positives 2 u xs ∧
      16 ≤ Budget.positives 3 u xs :=
  strict_path_after (by decide : 9 ≤ 16) (last cert) hd dn lt short u ok

theorem cost {b n d h : Nat} (br : b ≤ 15) (bd : b < d) (dn : d < n) :
    Budget.Solvable b n d h ↔
      min (n-1) ((n+3*d-(if b < 9 then 0 else 1))/2-1) ≤ h :=
  Budget.nine_cutoff_of_checks Budget.eight Budget.nine26
    (by rw [last cert]; decide : 3*16 ≤ B 16 + 1) (by omega) bd dn

#print axioms last
#print axioms values
#print axioms optimal
#print axioms threshold
#print axioms next_cases
#print axioms tail
#print axioms at_least_sixteen
#print axioms cost

end HHW.Range49
