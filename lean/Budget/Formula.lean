import Budget.Lower
import Budget.Upper

/-!
# Exact formula beyond the large-test budget

The boundary at defective count b + 1 suffices for every larger count.
The auxiliary statement `Last.lower` also allows other boundary counts
and smaller budgets. All boundary and optimum statements are relational,
so no choice of a minimizing tree is required.
-/

namespace HHW.Budget

variable {a b d h k m n r : Nat}

/-- The boundary deficit is nondecreasing up to the specified count. -/
theorem Last.zone (s : Last b k r) (_hr : 1 ≤ r) : Zone b r (3*r-k) := by
  intro n d hd le dn h
  obtain ⟨m, t⟩ := exists_last b d hd
  have := t.growth s hd le
  apply (t.iff dn).mpr
  omega

/-- A boundary measured at count r with budget b gives a lower bound
    with any budget a ≤ b strictly below both r and d. -/
theorem Last.lower (s : Last b k r) (ab : a ≤ b) (ar : a < r)
    (ad : a < d) (dn : d < n) (t : Solvable a n d h) :
    min (n-1) ((n+3*d-(3*r-k))/2-1) ≤ h :=
  Zone.lower (s.zone (by omega)) ab ar ad dn t

/-- Complete height criterion for all counts exceeding the budget. -/
theorem Last.exact_iff (s : Last b k (b+1)) (bd : b < d) (dn : d < n) :
    Solvable b n d h ↔ min (n-1) ((n+3*d-(3*(b+1)-k))/2-1) ≤ h :=
  ⟨s.lower (Nat.le_refl _) (Nat.lt_succ_self _) bd dn,
    (s.upper (by omega) bd dn).lift⟩

/-- A fixed budget has constant boundary deficit once d ≥ b + 1. -/
theorem Last.stable (s : Last b k (b+1)) (t : Last b n d) (bd : b < d) :
    3*d - n = 3*(b+1) - k := by
  have bounds := s.bounds (by omega)
  have growing := s.growth t (by omega) bd
  have lower := (s.exact_iff bd (Nat.lt_succ_of_lt t.1)).mp t.2.2
  omega

/-- For any nonnegative offset, the global question about individual
    optimality under a fixed budget reduces to its single boundary. -/
theorem Last.offset_iff (s : Last b k (b+1)) (c : Nat) :
    (∀ {n d : Nat}, 1 ≤ d → d < n → n+c ≤ 3*d → ¬ Solvable b n d (n-2)) ↔
      3*(b+1)-k ≤ c := by
  constructor
  · intro all
    have lt := s.1
    apply Nat.le_of_not_gt
    intro bad
    exact all (by omega) (Nat.lt_succ_of_lt lt) (by omega) s.2.2
  · intro le n d hd dn hc
    by_cases small : d ≤ b+1
    · exact (s.zone (by omega)) hd small dn (by omega)
    intro t
    have := (s.exact_iff (by omega) dn).mp t
    omega

/-- Existence of a single finite determining boundary, together with
    both the exact height formula and the eventual boundary progression. -/
theorem exact_formula (b : Nat) :
    ∃ k, Last b k (b+1) ∧
      (∀ {n d h : Nat}, b < d → d < n →
        (Solvable b n d h ↔ min (n-1) ((n+3*d-(3*(b+1)-k))/2-1) ≤ h)) ∧
      (∀ {n d : Nat}, b < d → Last b n d → 3*d - n = 3*(b+1) - k) := by
  obtain ⟨k, s⟩ := exists_last b (b+1) (by omega)
  exact ⟨k, s, fun bd dn => s.exact_iff bd dn, fun bd t => s.stable t bd⟩

end HHW.Budget
