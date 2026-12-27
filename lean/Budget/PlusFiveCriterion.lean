import Budget.EqualLower

/-!
# A sharp score criterion before the first budget saving

If a budget of r−1 cannot save a test at (3r,r), a tree with one more
large query still cannot have height h ≤ 3d−2 when at least three
labels more than h are present and d ≤ r. At the first large query,
replace its root by a pair on a reduced population.
-/

namespace HHW.Budget.Equal.PlusFive

variable {b d n m r h : Nat}

private theorem restrict (s : Solvable b n d h) (bound : m ≤ n) :
    Solvable b m d h := by
  induction bound with
  | refl => exact s
  | step _ ih => exact ih (down_n s)

/-- The first charged test can be replaced by a pair on h+2 labels.
The extra unit of slack on the boundary h+2=n is needed for the
uncharged positive branch of a pair. -/
theorem first_charge (zone : Zone b r 0)
    (hd : 1 ≤ d) (dr : d ≤ r) (dn : d < n) (short : h+2 ≤ n)
    (edge : h+2 ≤ 3*d) (slack : h+2 = n → h+3 ≤ 3*d)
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
          obtain ⟨c,q,le,small,neg,pos⟩ := first dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) hd dr (by omega) (by omega) (by omega) (by omega)
              (neg.weaken le)
          obtain ⟨u,cost,t⟩ := pos (by omega)
          rcases small with pairSize | charged
          · exact ih u (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (t.weaken le)
          · have rem : Solvable b (h+1+1) d u :=
              (restrict t (by omega)).weaken (by omega)
            have pad : Solvable b (h+1) (d+1) (u+1) := (individual ..).lift (by omega)
            have new := pair_step pad rem
            exact zone hd dr (by omega : d+1 < h+1+2) edge (new.lift (by omega))

theorem before (hd : 1 ≤ d) (dr : d ≤ r) (zone : Zone (r-1) r 0) :
    Zone (d-1) d 0 := by
  intro n e he ed en near s
  exact zone he (by omega) en near (s.weaken (by omega))

theorem no_deficit (hd : 1 ≤ d) (zone : Zone (d-1) d 0) : gamma d = 0 := by
  obtain ⟨k,last⟩ := exists_last (d-1) d hd
  rw [gamma_eq last]
  have top : 3*d ≤ k := (last.iff (by omega : d < 3*d)).mp
    (zone hd (Nat.le_refl _) (by omega : d < 3*d) (by omega))
  omega

/-- The zero function suffices in the disjoint-set account at score five. -/
theorem criterion (zone : Zone (r-1) r 0) : Criterion (fun _ => 0) 5 r := by
  intro d n h hd dr dn short score s
  have prev : Zone (d-1) d 0 := before hd dr zone
  have high : 3*d ≤ h+1 := by
    apply Nat.le_of_not_gt
    intro bad
    exact first_charge prev hd (Nat.le_refl _) dn short (by omega) (by omega)
      (s.weaken (by omega))
  have zero := no_deficit hd prev
  simp only [zero, Nat.add_zero, Nat.le_refl, true_and]
  omega

theorem zone_of_boundary (hd : 1 ≤ d)
    (no : ¬ Solvable (d-1) (3*d) d (3*d-2)) : Zone (d-1) d 0 := by
  obtain ⟨k,last⟩ := exists_last (d-1) d hd
  have top := (last.iff (by omega : d < 3*d)).mp no
  have z : Zone (d-1) d (3*d-k) := last.zone hd
  rw [Nat.sub_eq_zero_of_le top] at z
  intro n e he ed en near
  exact z he ed en near

#print axioms first_charge
#print axioms criterion
#print axioms zone_of_boundary

end HHW.Budget.Equal.PlusFive
