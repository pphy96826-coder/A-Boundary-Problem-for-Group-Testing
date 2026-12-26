import Monotone
import Basic

namespace HHW

/-- The last nontrivial sample size with optimal individual testing at d defects. -/
def Last (n d : Nat) : Prop :=
  d < n ∧ IndividualOptimal n d ∧ ¬ IndividualOptimal (n+1) d

/-- Repeatedly fix extra items to be good. -/
theorem down_n_le {m n d h : Nat} (le : m ≤ n) (s : Solvable n d h) :
    Solvable m d h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact s
  | succ k ih => exact ih (down_n s)

/-- At a fixed defect count, optimality holds on an initial interval. -/
theorem individual_initial {m n d : Nat} (hd : d < m) (le : m ≤ n)
    (opt : IndividualOptimal n d) : IndividualOptimal m d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact opt
  | succ k ih =>
    apply ih
    refine ⟨individual _ _, ?_⟩
    intro t ht s
    exact opt.2 (t+1) (by omega) (add_one (n := m+k) (by omega) s)

theorem Last.iff {n d m : Nat} (cur : Last n d) (hd : d < m) :
    IndividualOptimal m d ↔ m ≤ n := by
  constructor
  · intro opt
    have := cur.1
    exact Nat.le_of_not_gt (fun h => cur.2.2 (individual_initial (by omega) h opt))
  · exact fun le => individual_initial hd le cur.2.1

theorem Last.unique {n m d : Nat} (a : Last n d) (b : Last m d) : n = m :=
  Nat.le_antisymm ((b.iff a.1).mp a.2.1) ((a.iff b.1).mp b.2.1)

private theorem zeroBad (n h : Nat) : Solvable n 0 h := by
  apply Can.leaf
  intro x y hx hy
  cases n <;> simp [masks] at hx hy <;> exact hx.trans hy.symm

/-- Three single-defect candidates require two tests. Four are solved by
    asking a pair and then a singleton. -/
theorem last_one : Last 3 1 := by
  refine ⟨by decide, (individual_iff (by decide)).mpr ?_, ?_⟩
  · intro s
    have upper := Lower.count_le List.nodup_range (Lower.ofSolvable s)
    have lower : 2^1 < Lower.count (List.range 3) 1 [] := by decide
    exact Nat.not_le_of_gt lower upper
  · intro opt
    exact opt.2 2 (by decide) (pair_step (n := 2) (d := 0) (individual 2 1) (zeroBad 3 0))

/-- Once the strategy beats individual testing, two additional items cost
    at most one more test. The one-good lower bound and the three-item
    base case justify subtracting two from the old height. -/
theorem add_two {n d h : Nat} (hd : d < n) (short : h+1 < n) (s : Solvable n d h) :
    Solvable (n+2) d (h+1) := by
  induction d generalizing n h with
  | zero => exact zeroBad _ _
  | succ d ih =>
    have bound := one_good (down_n_le (by omega : d+2 ≤ n) s)
    have hh : 2 ≤ h := by
      apply Nat.le_of_not_gt
      intro small
      have dz : d = 0 := by omega
      subst d
      exact last_one.2.1.2 h (by omega) (down_n_le (by omega) s)
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, h = k+2 := ⟨h-2, by omega⟩
    have sub := hhw_step hd (by omega) s
    have pos := ih (by omega) (by omega) sub
    exact (pair_step s pos).weaken_height (by omega)

/-- A single counterexample at density one third propagates indefinitely. -/
theorem diagonal_of_single {d₀ d : Nat} (hd₀ : 1 ≤ d₀) (le : d₀ ≤ d)
    (s : Solvable (3*d₀) d₀ (3*d₀-2)) : Solvable (3*d) d (3*d-2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction i with
  | zero => exact s
  | succ i ih =>
    have pos := add_two (by omega) (by omega) ih
    have neg := individual (3*(d₀+i)+1) (d₀+i+1)
    rw [show 3*(d₀+i.succ) = 3*(d₀+i)+1+2 by omega]
    exact (pair_step neg pos).weaken_height (by omega)

/-- One step of the lower bound is reversible when the target is exactly
    one test below the individual-testing budget. -/
theorem individual_pair_iff {n d : Nat} (hn : 3 ≤ n) (hd : d < n) :
    IndividualOptimal (n+1) (d+1) ↔ ¬ Solvable n d (n-3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  rw [individual_iff (by omega)]
  constructor
  · intro lower pos
    exact lower ((pair_step (individual (m+2) (d+1)) pos).weaken_height (by omega))
  · intro lower s
    exact lower (hhw_step (by omega) (by omega) s)

/-- Immediately after the last optimal size, the exact cost stays fixed. -/
theorem Last.after {n d : Nat} (cur : Last n d) : Exact (n+1) d (n-1) := by
  have dn := cur.1
  constructor
  · apply Classical.byContradiction
    intro no
    apply cur.2.2
    apply (individual_iff (by omega)).mpr
    rwa [show n+1-2 = n-1 by omega]
  · exact fun t ht s => cur.2.1.2 t ht (down_n s)

/-- The middle instance always admits n tests. The recurrence needs the
    stronger condition that n tests are necessary. -/
theorem Last.test_iff {n d : Nat} (cur : Last n d) :
    Exact (n+2) d n ↔ ¬ Solvable (n+2) d (n-1) := by
  have dn := cur.1
  constructor
  · exact fun ex => ex.2 _ (by omega)
  · intro no
    exact ⟨(add_one (by omega) cur.after.1).weaken_height (by omega),
      fun t ht s => no (s.weaken_height (by omega))⟩

/-- The two possible next boundaries, with the exact test deciding between them. -/
theorem next_last_cases {n d : Nat} (hd : 1 ≤ d) (cur : Last n d) :
    (Exact (n+2) d n → Last (n+3) (d+1)) ∧
    (¬ Exact (n+2) d n → Last (n+2) (d+1)) := by
  have dn := cur.1
  have low : IndividualOptimal (n+2) (d+1) := by
    apply (individual_pair_iff (by omega) (by omega)).mpr
    exact cur.after.2 _ (by omega)
  have middle : IndividualOptimal (n+3) (d+1) ↔ Exact (n+2) d n := by
    rw [individual_pair_iff (by omega) (by omega), cur.test_iff,
        show n+2-3 = n-1 by omega]
  have high : ¬ IndividualOptimal (n+4) (d+1) := by
    intro opt
    have upper := add_two (by omega) (by omega) cur.after.1
    exact (individual_pair_iff (by omega) (by omega)).mp opt
      (upper.weaken_height (by omega))
  exact ⟨fun e => ⟨by omega, middle.mpr e, high⟩,
    fun e => ⟨by omega, low, mt middle.mp e⟩⟩

open scoped Classical in
/-- The exact recurrence for the last size at which individual testing is optimal. -/
theorem next_last {n d : Nat} (hd : 1 ≤ d) (cur : Last n d) :
    Last (n+2 + if Exact (n+2) d n then 1 else 0) (d+1) := by
  obtain ⟨yes, no⟩ := next_last_cases hd cur
  split
  · exact yes (by assumption)
  · exact no (by assumption)

theorem exists_last (d : Nat) (hd : 1 ≤ d) : ∃ n, Last n d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact ⟨3, last_one⟩
    | succ d =>
      obtain ⟨n, cur⟩ := ih (by omega)
      exact ⟨_, next_last (by omega) cur⟩

theorem exists_unique_last (d : Nat) (hd : 1 ≤ d) :
    ∃ n, Last n d ∧ ∀ m, Last m d → m = n := by
  obtain ⟨n, cur⟩ := exists_last d hd
  exact ⟨n, cur, fun _ other => other.unique cur⟩

/-- The deficit from one third never decreases and grows by at most one
    per added defect. -/
theorem Last.growth {n m d e : Nat} (cur : Last n d) (nxt : Last m e)
    (hd : 1 ≤ d) (le : d ≤ e) : n + 2*(e-d) ≤ m ∧ m ≤ n + 3*(e-d) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction i generalizing m with
  | zero =>
    have := cur.unique nxt
    omega
  | succ i ih =>
    obtain ⟨k, prev⟩ := exists_last (d+i) (by omega)
    have := ih prev
    have eq := nxt.unique (next_last (d := d+i) (by omega) prev)
    split at eq <;> omega

theorem Last.bounds {n d : Nat} (cur : Last n d) (hd : 1 ≤ d) :
    2*d+1 ≤ n ∧ n ≤ 3*d := by
  have := last_one.growth cur (by decide) hd
  omega

/-- For fixed n, all larger nontrivial defect counts inherit optimality. -/
theorem individual_final {n d e : Nat} (le : d ≤ e) (he : e < n)
    (opt : IndividualOptimal n d) : IndividualOptimal n e := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction i with
  | zero => exact opt
  | succ i ih =>
    refine ⟨individual _ _, ?_⟩
    intro t ht s
    exact (ih (by omega)).2 t ht (down_bad he s)

private theorem thresholdFrom {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (opt : IndividualOptimal n d) : ∃ k, Threshold n k := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases earlier : ∃ j, 1 ≤ j ∧ j < d ∧ IndividualOptimal n j
    · obtain ⟨j, hj, jd, op⟩ := earlier
      exact ih j jd hj (by omega) op
    · refine ⟨d, hd, lt, ?_⟩
      intro j hj jn
      exact ⟨fun op => Nat.le_of_not_gt (fun jd => earlier ⟨j, hj, jd, op⟩),
        fun dj => individual_final dj jn opt⟩

theorem Threshold.exists_for (n : Nat) (hn : 2 ≤ n) : ∃ k, Threshold n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  apply thresholdFrom (d := m+1) (by omega) (by omega)
  refine ⟨individual _ _, ?_⟩
  intro t ht s
  exact Nat.not_le_of_gt ht (one_good s)

theorem Threshold.unique {n k l : Nat} (a : Threshold n k) (b : Threshold n l) :
    k = l := by
  have ak := (a.2.2 k a.1 a.2.1).mpr (Nat.le_refl _)
  have bl := (b.2.2 l b.1 b.2.1).mpr (Nat.le_refl _)
  exact Nat.le_antisymm ((a.2.2 l b.1 b.2.1).mp bl) ((b.2.2 k a.1 a.2.1).mp ak)

/-- A single saving at density one third pushes every later positive
    threshold strictly above the one-third line. -/
theorem Threshold.above_third {n k d₀ : Nat} (th : Threshold n k) (hd₀ : 1 ≤ d₀)
    (hn : 3*d₀ ≤ n) (s : Solvable (3*d₀) d₀ (3*d₀-2)) : n/3 + 1 ≤ k := by
  apply Nat.le_of_not_gt
  intro low
  have opt := (th.2.2 (n/3) (by omega) (by omega)).mpr (by omega)
  have atThird := individual_initial (m := 3*(n/3)) (by omega) (by omega) opt
  exact atThird.2 (3*(n/3)-2) (by omega) (diagonal_of_single hd₀ (by omega) s)

end HHW
