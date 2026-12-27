import Budget.ScheduleWitness

/-!
# An exact threshold for every suffix schedule

A schedule selects the numbers of later positive large answers at which a
negative large answer is marked. The least allowance for a one-test
saving at even good counts depends only on whether one is selected.
The lower endpoint at (29,9) remains explicit.
-/

namespace HHW.Budget.FirstNegative

variable {n d b h r : Nat} {fee other : Nat → Bool}

def threshold (fee : Nat → Bool) : Nat := 18 + (fee 1).toNat

/-- An odd allowance carries the same information for every schedule. -/
theorem change_at_odd (s : Metered fee 4 (2*b+1) n d h) :
    Metered other 4 (2*b+1) n d h := by
  obtain ⟨u,ok⟩ := Metered.iff_exists_tree.mp s
  refine Metered.iff_exists_tree.mpr ⟨u,?_⟩
  intro x hn hd
  obtain ⟨eq,ht,hw,sc⟩ := ok x hn hd
  exact ⟨eq,ht,hw,(rating_odd ..).mpr ((rating_odd ..).mp sc)⟩

/-- The compressed witness suffices for every schedule, with an odd
    allowance required only when the last position is charged. -/
theorem schedule_upper (enough : threshold fee ≤ b) (range : 9 ≤ d ∨ d+18 ≤ n) :
    Metered fee 4 b n d (min (n-1) ((n+3*d-1)/2-1)) := by
  have s : Metered exceptLast 4 18 n d (min (n-1) ((n+3*d-1)/2-1)) :=
    Metered.region (j := 9) (by decide) (by decide) exceptional27 range
  cases e : fee 1 with
  | false =>
    have reduced : Metered fee 4 18 n d (min (n-1) ((n+3*d-1)/2-1)) := by
      apply s.discount
      intro i on
      by_cases eq : i = 1
      · simp [eq,e] at on
      · simp [exceptLast,eq]
    exact reduced.weaken (by simpa [threshold,e] using enough)
  | true =>
    have odd := s.weaken (by decide : 18 ≤ 2*9+1)
    exact (change_at_odd (other := fee) odd).weaken (by simpa [threshold,e] using enough)

/-- At allowances below threshold, one may use the last-pair obstruction. -/
private theorem reduce_to_last (few : b < threshold fee) (s : Metered fee 4 b n d h) :
    Metered lastFee 4 18 n d h := by
  cases e : fee 1 with
  | false =>
    simp [threshold,e] at few
    have odd := s.weaken (by omega : b ≤ 2*8+1)
    exact (change_at_odd (other := lastFee) odd).weaken (by decide)
  | true =>
    simp [threshold,e] at few
    apply (s.weaken (by omega : b ≤ 18)).discount
    intro i paid
    simp [lastFee] at paid
    exact paid.symm ▸ e

theorem schedule_lower (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (few : b < threshold fee) :
    Metered fee 4 b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro s
    exact lower_of_check (last_iff.mp check) range dn (reduce_to_last few s)
  · intro enough
    exact CountTree.pair_only (by decide) ((Budget.pair_upper 0 (by unfold Range at range; omega) dn).lift enough)

/-- Sharp allowance for the first saving. -/
theorem schedule_exact (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Metered fee 4 b n d (min (n-1) ((n+3*d)/2-1) - 1) ↔ threshold fee ≤ b := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro few
    have no := (schedule_lower check range dn few).mp s
    unfold Range at range
    omega
  · intro enough
    unfold Range at range
    exact (schedule_upper (n := n) (d := d) enough (by omega)).lift (by omega)

/-- The band above threshold follows unconditionally from the witness
    and the positive-count lower bound. -/
theorem schedule_middle (top : 3*r ≤ B r + 1) (enough : threshold fee ≤ b)
    (br : b < 2*r) (bd : b < 2*d) (dn : d < n) :
    Metered fee 4 b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h := by
  constructor
  · intro s
    obtain ⟨u,ok⟩ := Metered.iff_exists_tree.mp s
    apply Budget.positive_lower (z := b/2) top (by omega) (by omega) dn u
    intro x hx dx
    obtain ⟨eq, ht, _, sc⟩ := ok x hx dx
    unfold rating at sc
    exact ⟨eq, ht, by omega⟩
  · intro ht
    unfold threshold at enough
    exact (schedule_upper (n := n) (d := d) enough (.inl (by omega))).lift ht

/-- The entire height function in the indicated band. -/
theorem schedule_height (check : LastEndpoint) (hd : 10 ≤ d) (dn : d < n)
    (br : b ≤ 27) (bd : b < 2*d) :
    Metered fee 4 b n d h ↔
      (if b < threshold fee then min (n-1) ((n+3*d)/2-1)
       else min (n-1) ((n+3*d-1)/2-1)) ≤ h := by
  split
  · next few => exact schedule_lower check (.inl hd) dn few
  · next enough =>
      exact schedule_middle (r := 14) (by rw [B_fourteen]; decide)
        (by omega) (by omega) bd dn

end HHW.Budget.FirstNegative
