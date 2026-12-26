import Budget.MarkedForce
import Further

/-!
# Joint positive-path lower bounds

All three counts below refer to one and the same feasible path in the
original OR tree. No positivity is inferred from a hypothetical path in
a contracted tree. The bound on the largest pools uses an unrestricted
boundary value at one specified defective count.
-/

namespace HHW.Budget

variable {c d h n r : Nat}

/-- Every tree meeting both numerical inequalities has a single path with
    at least 2d positives, at least d positive nonsingletons and at least
    min(r,d) positive pools of size three or more. -/
theorem joint_path (top : 3*r ≤ B r + c) (dn : d < n)
    (short : h+2 ≤ n) (line : 2*h+c+4 ≤ n+3*d)
    (u : ORTree n) (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h) :
    ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ positives 0 u xs ∧ d ≤ positives 2 u xs ∧ min r d ≤ positives 3 u xs := by
  apply Classical.byContradiction
  intro bad
  apply Marked.force_initial top dn short line
  apply Marked.replay u (fun X hx => ⟨hx.1, hx.2.1⟩)
  rintro X ⟨nd, sub, len, _⟩
  have hw : (Bridge.vec n X).count true = d := by
    rw [← Bridge.idx_len, (Bridge.idx_vec nd sub).length_eq, len]
  have good := ok _ (Bridge.vec_len n X) hw
  have fail : ¬ (2*d ≤ positives 0 u (Bridge.vec n X) ∧ d ≤ positives 2 u (Bridge.vec n X) ∧
      min r d ≤ positives 3 u (Bridge.vec n X)) :=
    fun all => bad ⟨_, Bridge.vec_len n X, hw, all⟩
  exact ⟨good.1, good.2, by omega⟩

theorem large_le_tests (u : ORTree n) (xs : List Bool) : large u xs ≤ tests u xs := by
  induction u with
  | leaf => exact Nat.le_refl _
  | ask p no yes hn hy =>
    rw [large, tests, charge]
    split <;> split <;> omega

/-- A counterexample in the offset region has more than r defectives.
    In particular the third lower bound is r, without a truncation. -/
theorem joint_path_of_offset (top : 3*r ≤ B r + c)
    (hd : 1 ≤ d) (dn : d < n) (offset : n+c ≤ 3*d) (short : h+2 ≤ n)
    (u : ORTree n) (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h) :
    r < d ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ positives 0 u xs ∧ d ≤ positives 2 u xs ∧ r ≤ positives 3 u xs := by
  have rd : r < d := by
    apply Nat.lt_of_not_ge
    intro le
    have growth := B_growth hd le
    have opt := M_individual.mp ((B_iff hd dn).mpr (by omega))
    have s : Solvable h n d h := by
      apply solvable_iff_exists_tree.mpr
      refine ⟨u, ?_⟩
      intro xs hn hw
      have o := ok xs hn hw
      exact ⟨o.1, o.2, Nat.le_trans (large_le_tests u xs) o.2⟩
    exact opt.2 _ (by omega) s.forget
  have path := joint_path top dn short (by omega) u ok
  rw [Nat.min_eq_left (Nat.le_of_lt rd)] at path
  exact ⟨rd, path⟩

/-- The twelve-defective endpoint supplies a concrete necessary condition
    on any strict failure of the one-third conjecture. -/
theorem twelve_positive (hd : 1 ≤ d) (dn : d < n) (lt : n < 3*d)
    (short : h+2 ≤ n) (u : ORTree n) (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h) :
    12 < d ∧ ∃ xs, xs.length = n ∧ xs.count true = d ∧
      2*d ≤ positives 0 u xs ∧ d ≤ positives 2 u xs ∧ 12 ≤ positives 3 u xs :=
  joint_path_of_offset (by rw [B_twelve]; decide : 3*12 ≤ B 12+1)
    hd dn (by omega) short u ok

#print axioms Marked.Well.compress
#print axioms Marked.force_initial
#print axioms joint_path
#print axioms joint_path_of_offset
#print axioms twelve_positive

end HHW.Budget
