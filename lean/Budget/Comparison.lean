import Budget.Formula
import Arithmetic

/-! Comparing pathwise budgets with each other and with unrestricted testing. -/

namespace HHW.Budget

variable {a b c k m n d r h : Nat}

/-- Relaxing the budget can only shorten the interval of individual optimality. -/
theorem Last.more_budget (s : Last b k d) (t : Last c m d) (bc : b ≤ c) : m ≤ k :=
  (s.iff t.1).mp (fun u => t.2.1 (u.weaken bc))

theorem Last.unrestricted_le (s : Last b k d) : B d ≤ k := by
  have p := B_spec s.positive
  exact (s.iff p.1).mp (fun u => p.2.1.2 _ (by have := p.1; have := s.positive; omega) u.forget)

/-- The stabilized boundary deficits form a nondecreasing sequence as
    the allowed number of large tests grows. -/
theorem Last.deficit_mono (s : Last b k (b+1)) (t : Last c m (c+1)) (bc : b ≤ c) :
    3*(b+1)-k ≤ 3*(c+1)-m := by
  obtain ⟨u, p⟩ := exists_last b (c+1) (by omega)
  rw [← s.stable p (by omega)]
  exact Nat.sub_le_sub_left (p.more_budget t bc) _

/-- A single unrestricted boundary yields a lower bound at all
    defective counts larger than the budget. -/
theorem unrestricted_lower (br : b < r) (bd : b < d) (dn : d < n)
    (t : Solvable b n d h) : min (n-1) ((n+3*d-(3*r-B r))/2-1) ≤ h := by
  obtain ⟨k, s⟩ := exists_last b r (by omega)
  have := s.unrestricted_le
  have := s.lower (Nat.le_refl _) br bd dn t
  omega

/-- An offset attained without restriction at count r excludes every
    strict saving at the same offset with fewer than r large tests.
    There is no assumption that d exceed the budget here. -/
theorem required_budget (hr : 1 ≤ r) (top : 3*r ≤ B r + c)
    (hd : 1 ≤ d) (dn : d < n) (offset : n+c ≤ 3*d)
    (short : h+2 ≤ n) (t : Solvable b n d h) : r ≤ b := by
  apply Nat.le_of_not_gt
  intro br
  obtain ⟨k, s⟩ := exists_last b (b+1) (by omega)
  obtain ⟨u, w⟩ := exists_last b r hr
  have cmp := w.unrestricted_le
  have eq := s.stable w br
  have bound : 3*(b+1)-k ≤ c := by omega
  exact (s.offset_iff c).mpr bound hd dn offset (t.lift (by omega))

/-- The elementary singleton-and-pair construction uses zero large tests. -/
theorem pair_upper (b : Nat) (hd : 1 ≤ d) (dn : d < n) :
    Solvable b n d (min (n-1) ((n+3*d)/2-1)) := by
  simpa using (last_one b).upper (by decide) hd dn

end HHW.Budget
