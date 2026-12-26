import Budget.Concrete
import Budget.Applications

/-! The exact formula and lower-bound consequences for concrete feasible paths. -/

namespace HHW.Budget

variable {b c d h k n r : Nat}

theorem Last.concrete_iff (s : Last b k (b+1)) (bd : b < d) (dn : d < n) :
    (∃ u : ORTree n, ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ large u xs ≤ b) ↔
    min (n-1) ((n+3*d-(3*(b+1)-k))/2-1) ≤ h :=
  solvable_iff_exists_tree.symm.trans (s.exact_iff bd dn)

/-- A large-test lower bound is witnessed by a single legal input.
    Both height and correctness are assumed only on the exact layer. -/
theorem large_path (hr : 1 ≤ r) (top : 3*r ≤ B r + c)
    (hd : 1 ≤ d) (dn : d < n) (short : h+2 ≤ n) (line : 2*h+c+4 ≤ n+3*d)
    (u : ORTree n) (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h) :
    ∃ xs, xs.length = n ∧ xs.count true = d ∧ min r d ≤ large u xs := by
  apply Classical.byContradiction
  intro bad
  have t : Solvable (min r d - 1) n d h := by
    apply solvable_iff_exists_tree.mpr
    refine ⟨u, ?_⟩
    intro xs hn hw
    obtain ⟨eq, height⟩ := ok xs hn hw
    have limit : ¬ min r d ≤ large u xs := fun le => bad ⟨xs, hn, hw, le⟩
    exact ⟨eq, height, by omega⟩
  have := unrestricted_lower (by omega : min r d - 1 < r) (by omega) dn t
  omega

/-- If the offset region is known at r, every strict saving in that
    region requires r large tests along some path, even without d ≥ r. -/
theorem large_path_of_offset (hr : 1 ≤ r) (top : 3*r ≤ B r + c)
    (hd : 1 ≤ d) (dn : d < n) (offset : n+c ≤ 3*d) (short : h+2 ≤ n)
    (u : ORTree n) (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h) :
    ∃ xs, xs.length = n ∧ xs.count true = d ∧ r ≤ large u xs := by
  apply Classical.byContradiction
  intro bad
  have t : Solvable (r-1) n d h := by
    apply solvable_iff_exists_tree.mpr
    refine ⟨u, ?_⟩
    intro xs hn hw
    obtain ⟨eq, height⟩ := ok xs hn hw
    have limit : ¬ r ≤ large u xs := fun le => bad ⟨xs, hn, hw, le⟩
    exact ⟨eq, height, by omega⟩
  have := required_budget hr top hd dn offset short t
  omega

end HHW.Budget
