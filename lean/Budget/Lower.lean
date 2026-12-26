import Budget.Short

/-!
# A finite sufficient condition for a global lower bound

For all positive counts up to r, suppose individual testing cannot be
beaten on n ≤ 3d − δ with budget b. The argument below also allows a
smaller budget a and counts d beyond r. A counterexample would have
n − h ≥ 2 and n + 3d − 2h ≥ δ + 4. Every branch chosen in the proof
preserves these inequalities together with a < d and a < r.
-/

namespace HHW.Budget

def Zone (b r δ : Nat) : Prop :=
  ∀ {n d : Nat}, 1 ≤ d → d ≤ r → d < n → n + δ ≤ 3*d → ¬ Solvable b n d (n-2)

variable {b r δ a n d h : Nat}

theorem Zone.no_short (zone : Zone b r δ) (ab : a ≤ b) (ar : a < r) (ad : a < d)
    (dn : d < n) (sn : h+2 ≤ n) (j : 2*h + δ + 4 ≤ n + 3*d) (s : Solvable a n d h) :
    False := by
  induction h using Nat.strongRecOn generalizing a n d with
  | ind h ih =>
    have twice := twice_bad dn sn s
    have many : d+3 ≤ n := by omega
    have edge : h+2 = n → r < d := by
      intro eq
      apply Nat.lt_of_not_ge
      intro le
      have cap : Solvable b n d (n-2) := (s.weaken ab).lift (by omega)
      exact zone (by omega) (by omega) dn (by omega) cap
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨c, q, le, small, neg, pos⟩ := first dn s
          have cb : c ≤ b := Nat.le_trans le ab
          have cr : c < r := Nat.lt_of_le_of_lt le ar
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) cb cr (by omega) (by omega) (by omega) (by omega) neg
          · obtain ⟨k, hk, t⟩ := pos (by omega)
            have cd : c < d := by
              rcases small with qsmall | dropped
              · have := edge (by omega)
                omega
              · omega
            exact ih k (by omega) cb cr cd (by omega) (by omega) (by omega) t

theorem Zone.lower (zone : Zone b r δ) (ab : a ≤ b) (ar : a < r) (ad : a < d)
    (dn : d < n) (s : Solvable a n d h) :
    min (n-1) ((n+3*d-δ)/2-1) ≤ h := by
  apply Nat.le_of_not_gt
  intro lt
  exact zone.no_short ab ar ad dn (by omega) (by omega) s

end HHW.Budget
