import Budget.Verify

/-!
A one-unit increase in the allowance can move the individual-testing
boundary by at most one item. This works at a fixed number of defectives,
including counts at or below the allowance.
-/
namespace HHW.Budget
variable {b n d h r c k m : Nat}

/-- Filling extra positions with good items. -/
private theorem reduce_size {a : Nat} (s : Solvable b n d h) (le : a ≤ n) :
    Solvable b a d h := by
  induction le with
  | refl => exact s
  | step _ ih => exact ih (down_n s)

/-- At a large test there is enough room to replace that test by
    a pair after trimming the population to h+2. -/
private theorem Zone.before_charge (z : Zone b r c)
    (hd : 1 ≤ d) (dr : d ≤ r) (dn : d < n) (short : h+2 ≤ n)
    (edge : h+2+c ≤ 3*d) (slack : h+2 = n → h+3+c ≤ 3*d)
    (s : Solvable (b+1) n d h) : False := by
  induction h using Nat.strongRecOn generalizing n d with
  | ind h ih =>
    have twice := twice_bad dn short s
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨a, q, ab, small, neg, pos⟩ := first dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) hd dr (by omega) (by omega) (by omega)
              (by omega) (neg.weaken ab)
          obtain ⟨j, cost, t⟩ := pos (by omega)
          rcases small with pair | paid
          · exact ih j (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (t.weaken ab)
          · have rem : Solvable b (h+1+1) d j :=
              (reduce_size t (by omega)).weaken (by omega)
            have new := pair_step (individual b (h+1) (d+1)) rem
            exact z hd dr (by omega : d+1 < h+1+2) edge (new.lift (by omega))

theorem Zone.next_budget (z : Zone b r c) : Zone (b+1) r (c+1) := by
  intro n d hd dr dn close s
  exact z.before_charge hd dr dn (by omega) (by omega) (by omega) s

/-- At a fixed count each additional large test per path can
    decrease the last population for individual testing by at most one. -/
theorem Last.one_change (s : Last b k d) (t : Last (b+1) m d) :
    m ≤ k ∧ k ≤ m+1 := by
  have hd := s.positive
  have lower := t.1
  have bd := s.bounds hd
  refine ⟨s.more_budget t (by omega), ?_⟩
  apply Nat.le_of_not_gt
  intro lt
  exact Zone.next_budget (s.zone hd) hd (Nat.le_refl _) (by omega : d < m+1)
    (by omega) (t.2.2.lift (by omega))

/-- The stabilized deficits are nondecreasing, with jumps zero or one. -/
theorem Last.deficit_step (s : Last b k (b+1)) (t : Last (b+1) m (b+1+1)) :
    3*(b+1)-k ≤ 3*(b+1+1)-m ∧ 3*(b+1+1)-m ≤ 3*(b+1)-k+1 := by
  obtain ⟨u, w⟩ := exists_last b (b+1+1) (by omega)
  have one := w.one_change t
  rw [← s.stable w (by omega)]
  omega

#print axioms Zone.next_budget
#print axioms Last.one_change
#print axioms Last.deficit_step
end HHW.Budget
