import Budget.Comparison
import Further

/-!
# Consequences for the first budgets

For a fixed budget b and all defective counts d > b the height formula
depends on one integer. An unrestricted endpoint forces this integer
to be zero or one at each smaller budget. As b varies there is therefore
at most one transition between the two possible formulas.
-/

namespace HHW.Budget

variable {b d n h k r : Nat}

/-- A strict improvement over the singleton-and-pair bound anywhere
    with d > b is equivalent to one diagonal improvement. -/
theorem beats_pair_iff (b : Nat) :
    (∃ n d h, b < d ∧ d < n ∧ Solvable b n d h ∧ h < min (n-1) ((n+3*d)/2-1)) ↔
      Solvable b (3*(b+1)) (b+1) (3*(b+1)-2) := by
  constructor
  · rintro ⟨n, d, h, bd, dn, t, better⟩
    obtain ⟨k, s⟩ := exists_last b (b+1) (by omega)
    have lower := (s.exact_iff bd dn).mp t
    apply (s.exact_iff (by omega) (by omega)).mpr
    omega
  · intro t
    exact ⟨_, _, _, Nat.lt_succ_self _, by omega, t, by omega⟩

/-- Seven large tests cannot improve the pair bound at counts above
    the budget, regardless of the sample size. -/
theorem through_seven (small : b ≤ 7) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro t
    have l := unrestricted_lower (by omega : b < 8) bd dn t
    rw [B_through_eight 8 (by decide) (by decide)] at l
    simpa using l
  · exact (pair_upper b (by omega) dn).lift

/-- At an odd number of good items, a possible deficit of one does
    not change the floor in the elementary formula. -/
theorem pair_of_odd (top : 3*r ≤ B r + 1) (br : b < r) (bd : b < d)
    (dn : d < n) (odd : (n-d)%2 = 1) :
    Solvable b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro t
    have := unrestricted_lower br bd dn t
    omega
  · exact (pair_upper b (by omega) dn).lift

/-- Below the diagonal no restriction on d relative to b is needed. -/
theorem below_diagonal (top : 3*r ≤ B r + 1) (br : b < r) (hd : 1 ≤ d)
    (dn : d < n) (lt : n < 3*d) :
    Solvable b n d h ↔ n-1 ≤ h := by
  constructor
  · intro t
    apply Nat.le_of_not_gt
    intro short
    have := required_budget (by omega) top hd dn (by omega) (by omega) t
    omega
  · exact (individual b n d).lift

/-- The unrestricted twelve-defective endpoint already forces this
    many large tests on some path of any strict counterexample. -/
theorem twelve_required (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (t : Solvable b n d h) : 12 ≤ b :=
  required_budget (by decide : 1 ≤ 12) (by rw [B_twelve]; decide : 3*12 ≤ B 12 + 1)
    hd dn (by omega) short t

private theorem deficit_threshold (hr : 8 ≤ r) (top : 3*r ≤ B r + 1) :
    ∃ x, 8 ≤ x ∧ x ≤ r ∧ ∀ {b k}, b < r → Last b k (b+1) →
      3*(b+1)-k = (if b < x then 0 else 1) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases base : r = 8
    · refine ⟨8, by decide, hr, ?_⟩
      intro b k br s
      have cmp := s.unrestricted_le
      rw [B_through_eight _ (by omega) (by omega)] at cmp
      rw [if_pos (by omega)]
      omega
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨m, t⟩ := exists_last r (r+1) (by omega)
      have cmp := t.unrestricted_le
      by_cases flat : 3*(r+1) ≤ m
      · refine ⟨r+1, hr, Nat.le_refl _, ?_⟩
        intro b k br s
        have mono := s.deficit_mono t (by omega)
        rw [if_pos br]
        omega
      · have growth := B_growth (by omega : 1 ≤ r) (by omega : r ≤ r+1)
        obtain ⟨x, lo, hi, known⟩ := ih r (by omega) (by omega) (by omega)
        refine ⟨x, lo, by omega, ?_⟩
        intro b k br s
        by_cases prev : b < r
        · exact known prev s
        have eq : b = r := by omega
        subst b
        have := s.unique t
        rw [if_neg (by omega)]
        omega

/-- A single cut x works for all budgets below the endpoint r and
    all corresponding population sizes. No assertion that x < r is
    implicit in this formulation. -/
theorem cutoff (hr : 8 ≤ r) (top : 3*r ≤ B r + 1) :
    ∃ x, 8 ≤ x ∧ x ≤ r ∧ ∀ {b n d h}, b < r → b < d → d < n →
      (Solvable b n d h ↔ min (n-1) ((n+3*d-(if b < x then 0 else 1))/2-1) ≤ h) := by
  obtain ⟨x, lo, hi, known⟩ := deficit_threshold hr top
  refine ⟨x, lo, hi, ?_⟩
  intro b n d h br bd dn
  obtain ⟨k, s⟩ := exists_last b (b+1) (by omega)
  rw [← known br s]
  exact s.exact_iff bd dn

theorem cutoff_twelve :
    ∃ x, 8 ≤ x ∧ x ≤ 12 ∧ ∀ {b n d h}, b < 12 → b < d → d < n →
      (Solvable b n d h ↔ min (n-1) ((n+3*d-(if b < x then 0 else 1))/2-1) ≤ h) :=
  cutoff (by decide : 8 ≤ 12) (by rw [B_twelve]; decide)

/-- A budgeted certificate at (26,8) is sufficient to select the
    second formula wherever the unrestricted endpoint still applies. -/
theorem exact_of_seed (top : 3*r ≤ B r + 1) (br : b < r) (bd : b < d) (dn : d < n)
    (seed : Solvable b 26 8 23) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h := by
  have small : Solvable b 27 9 25 := pair_step (individual b 25 9) seed
  obtain ⟨k, s⟩ := exists_last b (b+1) (by omega)
  obtain ⟨m, t⟩ := exists_last b r (by omega)
  have cmp := t.unrestricted_le
  have nz : ¬ 3*(b+1)-k ≤ 0 := by
    intro eq
    exact (s.offset_iff 0).mpr eq (by decide : 1 ≤ 9) (by decide : 9 < 27) (by decide) small
  have := s.stable t br
  rw [s.exact_iff bd dn, show 3*(b+1)-k = 1 by omega]

end HHW.Budget
