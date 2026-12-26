import Budget.Short

/-!
The first strict saving at a single defect count bounds all larger counts.
An extra pair of items costs at most one more query whenever the old tree
was already shorter than individual testing. This gives an elementary
proof by propagation along lines of slope three, followed by rounding.
-/

namespace HHW.Budget

variable {b n m d e h k j : Nat}

/-- In the region of strict savings, two more items cost at most one test. -/
theorem add_two (hd : d < n) (short : h+1 < n) (s : Solvable b n d h) :
    Solvable b (n+2) d (h+1) := by
  induction d generalizing n h with
  | zero => exact emptyBad _ _ _
  | succ d ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl, sub⟩ := shortStep hd (by omega) s
    have pos := ih (by omega) (by omega) sub
    exact (pair_step s pos).lift (by omega)

/-- A saving at (k+1,j) persists at (k+3r+1,j+r) for every r. -/
theorem propagate (hj : 1 ≤ j) (lt : j < k)
    (s : Solvable b (k+1) j (k-1)) (r : Nat) :
    Solvable b (k+3*r+1) (j+r) (k+3*r-1) := by
  induction r with
  | zero => simpa using s
  | succ r ih =>
    have pos := add_two (by omega) (by omega) ih
    have neg := individual b (k+3*r+2) (j+r+1)
    rw [show k+3*(r+1)+1 = k+3*r+2+2 by omega]
    exact (pair_step neg pos).lift (by omega)

/-- Propagation in the sample size at fixed defect count. -/
private theorem extend_even (hd : d < n) (short : h+1 < n) (s : Solvable b n d h)
    (r : Nat) : Solvable b (n+2*r) d (h+r) := by
  induction r with
  | zero => simpa using s
  | succ r ih =>
    rw [show n+2*(r+1) = n+2*r+2 by omega]
    exact add_two (h := h+r) (by omega) (by omega) ih

/-- For the opposite parity, start from the next size and fix one item good. -/
private theorem extend_all (hd : 1 ≤ d) (lt : d < k)
    (s : Solvable b (k+1) d (k-1)) (n : Nat) :
    Solvable b n d (min (n-1) ((n+k)/2-1)) := by
  by_cases hn : n ≤ k
  · rw [Nat.min_eq_left (by omega)]
    exact individual _ _ _
  let r := (n-k)/2
  have t := extend_even (by omega) (by omega) s r
  have split : k+1+2*r = n ∨ k+1+2*r = n+1 := by omega
  rcases split with size | size <;> rw [size] at t
  · exact t.lift (by omega)
  · exact (down_n t).lift (by omega)

/-- At fixed count, a strict saving survives every increase in sample size. -/
theorem saving_final (hd : 1 ≤ d) (lt : d < n) (le : n ≤ m)
    (s : Solvable b n d (n-2)) : Solvable b m d (m-2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction r with
  | zero => exact s
  | succ r ih => exact (add_one (by omega) ih).lift (by omega)

theorem Last.positive (s : Last b k d) : 1 ≤ d := by
  cases d with
  | zero => exact False.elim (s.2.1 (emptyBad _ _ _))
  | succ d => omega

/-- The individual-optimal region at fixed defect count is an initial interval. -/
theorem Last.iff (s : Last b k d) (hn : d < n) :
    ¬ Solvable b n d (n-2) ↔ n ≤ k := by
  have lt := s.1
  have hd := s.positive
  constructor
  · intro no
    apply Nat.le_of_not_gt
    intro gt
    exact no (saving_final hd (by omega : d < k+1) gt (s.2.2.lift (by omega)))
  · exact fun le t => s.2.1 (saving_final hd hn le t)

theorem Last.unique (s : Last b n d) (t : Last b m d) : n = m :=
  Nat.le_antisymm ((t.iff s.1).mp s.2.1) ((s.iff t.1).mp t.2.1)

/-- The first nontrivial boundary is independent of the large-test budget. -/
theorem last_one (b : Nat) : Last b 3 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro s
    have upper := Lower.count_le List.nodup_range (Tree.forget s)
    have lower : 2^1 < Lower.count (List.range 3) 1 [] := by decide
    exact Nat.not_le_of_gt lower upper
  · exact pair_step (n := 2) (d := 0) (individual b 2 1) (emptyBad b 3 0)

private theorem exists_before (hd : 1 ≤ d) (lt : d < n) (s : Solvable b n d (n-2)) :
    ∃ m, Last b m d := by
  induction n with
  | zero => omega
  | succ n ih =>
    have smaller : d < n := by
      by_cases same : d = n
      · subst n
        have := one_good s
        omega
      · omega
    by_cases prev : Solvable b n d (n-2)
    · exact ih smaller prev
    · exact ⟨n, smaller, prev, s.lift (by omega)⟩

theorem exists_last (b d : Nat) (hd : 1 ≤ d) : ∃ n, Last b n d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  have s := propagate (by decide) (by decide) (last_one b).2.2 r
  exact exists_before hd (by omega : 1+r < 3+3*r+1) (s.lift (by omega))

/-- A strict saving at (n+2,d+1) would descend to one at (n,d). -/
private theorem add_pair_lower (lt : d < n)
    (no : ¬ Solvable b n d (n-2)) : ¬ Solvable b (n+2) (d+1) n := by
  intro s
  obtain ⟨k, eq, sub⟩ := shortStep (by omega) (by omega) s
  exact no ((down_n sub).lift (by omega))

/-- The boundary grows by two or three items per new defective. -/
theorem Last.growth (cur : Last b n d) (nxt : Last b m e)
    (hd : 1 ≤ d) (le : d ≤ e) : n + 2*(e-d) ≤ m ∧ m ≤ n + 3*(e-d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  have lt := cur.1
  constructor
  · apply (nxt.iff (by omega : d+r < n+2*r)).mp
    clear nxt le
    induction r with
    | zero => exact cur.2.1
    | succ r ih =>
      rw [show n+2*(r+1) = n+2*r+2 by omega, Nat.add_sub_cancel]
      exact add_pair_lower (d := d+r) (by omega) ih
  · have up := propagate hd lt cur.2.2 r
    apply Nat.le_of_not_gt
    intro fail
    exact (nxt.iff (by omega : d+r < n+3*r+1)).mpr fail (up.lift (by omega))

theorem Last.bounds (s : Last b n d) (hd : 1 ≤ d) : 2*d+1 ≤ n ∧ n ≤ 3*d := by
  have := (last_one b).growth s (by decide) hd
  omega

/-- One finite boundary gives an upper bound at every larger defect count. -/
theorem Last.upper (s : Last b k j) (hj : 1 ≤ j) (le : j ≤ d) (hn : d < n) :
    Solvable b n d (min (n-1) ((n + 3*d - (3*j-k))/2-1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  have up := propagate hj s.1 s.2.2 r
  have := s.bounds hj
  exact (extend_all (by omega) (by omega) up n).lift (by omega)

end HHW.Budget
