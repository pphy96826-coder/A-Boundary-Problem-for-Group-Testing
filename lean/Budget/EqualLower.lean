import Budget.EqualForce
import Complete

/-!
# Lower bounds at the critical budget

Write v for the number of active items, m for the number of disjoint
positive sets, w for their total size, and d for the number of additional
defectives. The available budget of large pools is d. With no initial
marks the parameters m and w are zero.
-/

namespace HHW.Budget.Equal

variable {v m w g d h j n : Nat} {U : List Nat} {R : List (List Nat)} {f : Nat → Nat}

/-- The ceiling of (w + d(v+m+3d+1) − g) / (2(d+1)), truncated at zero. -/
def target (v m d w g : Nat) : Nat :=
  (w + d*(v+m+3*d+1) - g + (2*(d+1)-1))/(2*(d+1))

theorem target_le :
    target v m d w g ≤ h ↔ w + d*(v+m+3*d+1) ≤ 2*(d+1)*h + g := by
  unfold target
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul h (2*(d+1)),
    Nat.mul_comm h]
  omega

private theorem from_account (cr : Criterion f (U.length+R.length+3*d-2*h) d)
    (fam : Family U R) (lt : d+R.length < U.length) (short : h+2 ≤ U.length)
    (score : 2*h ≤ U.length+R.length+3*d)
    (t : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total f d) ≤ h := by
  have bound := account cr fam (Nat.le_refl _) (.inr ⟨lt,short,by omega⟩) t
  have eq : d*(U.length+R.length+3*d+1) =
      d*(U.length+R.length+3*d-2*h+1) + d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by omega)
  have prod : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  rw [target_le, eq, prod]
  omega

private theorem positive_height (hd : 1 ≤ d) (lt : d < n) (s : Solvable d n d h) :
    1 ≤ h := by
  cases n with
  | zero => omega
  | succ n =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨k,rfl,_⟩ := compressFull lt s
      omega

/-- Sufficient free space for the lower bound. Every initial mark need
    only have size at least two. The count d is the excess over one
    defective per mark, not the total defective count. -/
theorem marked_lower (fam : Family U R) (lt : d+R.length < U.length)
    (space : R.flatten.length + 3*d*d+d ≤ U.length + R.length + total gamma d)
    (t : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  by_cases empty : d = 0
  · subst d
    rw [target_le]
    simpa [total] using terminal fam t
  by_cases tall : U.length + R.length ≤ 2*h
  · rw [target_le]
    have bound := Nat.mul_le_mul_left d tall
    have eq : d*(U.length+R.length+3*d+1) =
        d*(U.length+R.length) + 3*d*d + d := by grind
    have prod : 2*(d+1)*h = d*(2*h) + 2*h := by grind
    rw [eq,prod]
    omega
  obtain ⟨cost,compressed⟩ := fam.compress lt t
  have low := positive_height (by omega) (by omega) compressed
  exact from_account (sparse (by omega)) fam lt (by omega) (by omega) t

/-- For d large-test opportunities and d defectives, the sparse-region
    lower bound already holds at n ≥ 3d²+d−G_d. -/
theorem sparse_lower (dn : d < n) (space : 3*d*d+d ≤ n + total gamma d)
    (s : Solvable d n d h) : target n 0 d 0 (total gamma d) ≤ h := by
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  have bound := marked_lower (d := d) fam (by simpa using dn) (by simpa using space) s
  simpa using bound

/-- All population sizes, with no space assumption. The offsets eta
    come from budgets equal to the respective counts. -/
theorem general_lower (dn : d < n) (s : Solvable d n d h) :
    min (min (n-1) ((n+3*d-eta d)/2-1)) (target n 0 d 0 (total eta d)) ≤ h := by
  by_cases high : min (n-1) ((n+3*d-eta d)/2-1) ≤ h
  · exact Nat.le_trans (Nat.min_le_left _ _) high
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  have bound := from_account (d := d) (h := h) (f := eta) (U := List.range n) (R := [])
    (general (by simp; omega)) fam (by simpa using dn) (by simp; omega) (by simp; omega) s
  simp only [List.length_range, List.length_nil, List.flatten_nil] at bound
  exact Nat.le_trans (Nat.min_le_right _ _) bound

/-- The first term in the general minimum is always achievable. -/
theorem general_upper (hd : 1 ≤ d) (dn : d < n) :
    Solvable d n d (min (n-1) ((n+3*d-eta d)/2-1)) := by
  obtain ⟨k,t⟩ := exists_last d d hd
  rw [eta_eq t]
  exact t.upper hd (Nat.le_refl _) dn

theorem zero_through_eight (small : d ≤ 8) :
    total gamma d = 0 ∧ total eta d = 0 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨k,t⟩ := exists_last (d+1) (d+1) (by omega)
    have cmp := t.unrestricted_le
    rw [B_through_eight _ (by omega) small] at cmp
    have bounds := gamma_le_eta (by omega : 1 ≤ d+1)
    have e := eta_eq t
    obtain ⟨x,y⟩ := ih (by omega)
    rw [total,total,x,y]
    omega

#print axioms four_count
#print axioms Family.compress
#print axioms account
#print axioms marked_lower
#print axioms sparse_lower
#print axioms general_lower
#print axioms general_upper
#print axioms zero_through_eight

end HHW.Budget.Equal
