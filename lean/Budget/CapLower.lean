import Budget.CapGrowth
import Budget.Comparison

/-!
The width bound is retained through every branch. A negative certificate
at (29,9) rules out any improvements over the pair formula with width
four and allowance nine for every larger defective count.
-/
namespace HHW.Budget
namespace Capped
variable {w b a n d h r : Nat}

private theorem diagonal_lift (hw : 2 ≤ w) (hd : 1 ≤ d) (dn : d < n) (le : n ≤ 3*d)
    (s : Capped w b n d (n-2)) : Capped w b (3*d) d (3*d-2) :=
  (s.extend hw dn (by omega) le).lift (by omega)

private theorem no_short (hw : 2 ≤ w)
    (no : ¬ Capped w b (3*r) r (3*r-2))
    (ab : a ≤ b) (ar : a < r) (ad : a < d) (dn : d < n)
    (short : h+2 ≤ n) (line : 2*h+4 ≤ n+3*d)
    (s : Capped w a n d h) : False := by
  induction h using Nat.strongRecOn generalizing a d n with
  | ind h ih =>
    have twice := Budget.twice_bad dn short s.forget
    have edge : h+2 = n → r < d := by
      intro eq
      apply Nat.lt_of_not_ge
      intro le
      have diag := diagonal_lift hw (by omega) dn (by omega) (s.lift (by omega))
      have later := region (w := w) (n := 3*r) hw (by omega) diag (.inl le)
      exact no ((later.weaken ab).lift (by omega))
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨c,q,_,ca,small,neg,pos⟩ := first dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) neg
          obtain ⟨k, cost, yes⟩ := pos (by omega)
          have smaller : c < d := by
            rcases small with cheap | charged
            · have := edge (by omega)
              omega
            · omega
          exact ih k (by omega) (by omega) (by omega) smaller (by omega)
            (by omega) (by omega) yes

/-- A single impossible diagonal at count r rules out all savings
    over singleton-and-pair testing above a budget below r. -/
theorem exact_from_diagonal (hw : 2 ≤ w)
    (no : ¬ Capped w b (3*r) r (3*r-2))
    (ab : a ≤ b) (ar : a < r) (ad : a < d) (dn : d < n) :
    Capped w a n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro lt
    exact no_short hw no ab ar ad dn (by omega) (by omega) s
  · intro enough
    exact CappedTree.pair_only hw ((Budget.pair_upper 0 (by omega) dn).lift enough)

end Capped

variable {n d h b : Nat}

/-- The supplementary check at (29,9) implies this single diagonal exclusion. -/
theorem no_four_30 (check : ¬ Capped 4 9 29 9 26) : ¬ Capped 4 9 30 10 28 := by
  intro s
  obtain ⟨k, cost, t⟩ := Capped.shortStep (by decide : 2 ≤ 4)
    (by decide : 10 < 30) (by decide : 28 < 29) s
  exact check (t.lift (by omega))

theorem four_pair_of_check (check : ¬ Capped 4 9 29 9 26)
    (le : b ≤ 9) (bd : b < d) (dn : d < n) :
    Capped 4 b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h :=
  Capped.exact_from_diagonal (r := 10) (by decide) (no_four_30 check) le (by omega) bd dn

/-- Width four has sharp allowance ten on the whole diagonal from d=9. -/
theorem four_diagonal_of_check (check : ¬ Capped 4 9 29 9 26)
    (hd : 9 ≤ d) : Capped 4 b (3*d) d (3*d-2) ↔ 10 ≤ b := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro small
    by_cases e : d = 9
    · subst d
      have t := Capped.add_two (by decide : 2 ≤ 4) (by decide : 9 < 27)
        (by decide : 25+1 < 27) s
      exact check (t.weaken (by omega))
    · have l := (four_pair_of_check check (by omega : b ≤ 9)
        (by omega : b < d) (by omega : d < 3*d)).mp s
      omega
  · intro le
    exact (capped_diagonal hd).2.weaken le

/-- The same allowance is necessary and sufficient on the shifted diagonal. -/
theorem four_shifted_of_check (check : ¬ Capped 4 9 29 9 26)
    (hd : 8 ≤ d) : Capped 4 b (3*d+2) d (3*d-1) ↔ 10 ≤ b := by
  have step : Capped 4 b (3*d+2) d (3*d-1) ↔ Capped 4 b (3*(d+1)) (d+1) (3*(d+1)-2) := by
    rw [show 3*(d+1) = 3*d+3 by omega]
    constructor
    · intro s
      have no : Capped 4 b (3*d+1) (d+1) (3*d-1+1) :=
        (Capped.individual (by decide : 2 ≤ 4)).lift (by omega)
      exact (Capped.pair (by decide) no s).lift (by omega)
    · intro s
      obtain ⟨k, cost, t⟩ := Capped.shortStep (by decide : 2 ≤ 4)
        (by omega : d+1 < 3*d+3) (by omega : 3*d+3-2 < 3*d+2) s
      exact t.lift (by omega)
  exact step.trans (four_diagonal_of_check check (by omega))

#print axioms Capped.exact_from_diagonal
#print axioms four_pair_of_check
#print axioms four_diagonal_of_check
#print axioms four_shifted_of_check
end HHW.Budget
