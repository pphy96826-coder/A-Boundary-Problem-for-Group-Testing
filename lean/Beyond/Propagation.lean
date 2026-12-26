import Further
import Budget.Marked

/-!
An endpoint gives simultaneous information on every earlier size and on the
paths of a hypothetical improvement at any later size. All bounds here use
the unrestricted optimum. In particular the path conclusion is about a
single original tree, with the indicated answers on one input.
-/
namespace HHW

/-- No strict failure can precede a confirmed endpoint. -/
theorem first_strict_failure_after {r d n : Nat} (hr : 9 ≤ r) (top : B r = 3*r-1)
    (hd : 1 ≤ d) (lt : d < n) (dense : n < 3*d) (short : M n d < n-1) :
    ∃ t, r ≤ t ∧ t < d ∧ 3*t+2 ≤ n ∧
      B t = 3*t-1 ∧ B (t+1) = 3*t+1 ∧
      M (3*t+1) t = 3*t-2 ∧ M (3*t+2) (t+1) = 3*t ∧ dStar (3*t+2) = t+2 ∧
      (∀ e, 9 ≤ e → (B e = 3*e-1 ↔ e ≤ t)) ∧
      (∀ m e, 1 ≤ e → e < m → m < 3*e → m < 3*t+2 ∨ e ≤ t → M m e = m-1) := by
  obtain ⟨t, _, td, tn, bt, bs, mt, ms, dst, eq, before⟩ :=
    first_strict_failure hd lt dense short
  exact ⟨t, (eq r hr).mp top, td, tn, bt, bs, mt, ms, dst, eq, before⟩

/-- The endpoint also constrains every concrete tree witnessing a failure.
    The three counts are simultaneous, in the actual Boolean tree. -/
theorem strict_path_after {r d n h : Nat} (hr : 9 ≤ r) (top : B r = 3*r-1)
    (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ Budget.tests u xs ≤ h) :
    r < d ∧ 3*r+2 ≤ n ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ Budget.positives 0 u xs ∧ d ≤ Budget.positives 2 u xs ∧
      r ≤ Budget.positives 3 u xs := by
  have hp := Budget.joint_path_of_offset
    (show 3*r ≤ B r + 1 by omega) hd dn (by omega) short u ok
  have enough : 3*r+2 ≤ n := by
    apply Classical.byContradiction
    intro small
    have indiv := (optimal_of_endpoint hr top hd dn (.inr (by omega))).mpr (by omega)
    have bound : Budget.Solvable h n d h := by
      apply Budget.solvable_iff_exists_tree.mpr
      refine ⟨u, ?_⟩
      intro xs hn hw
      have o := ok xs hn hw
      exact ⟨o.1, o.2, Nat.le_trans (Budget.large_le_tests u xs) o.2⟩
    exact (M_individual.mp indiv).2 h (by omega) bound.forget
  exact ⟨hp.1, enough, hp.2⟩

#print axioms first_strict_failure_after
#print axioms strict_path_after
end HHW
