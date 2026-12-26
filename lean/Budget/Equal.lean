import Budget.EqualMain
import Budget.EqualMarked
import Budget.EqualProjection
import Budget.Exception
import Budget.Concrete

/-!
# The sparse critical-budget formula

When d large tests are allowed for d defectives and n+G_d ≥ 2d²+2d+3,
the exact number of tests is the ceiling of (d(n+3d+1)−G_d)/(2(d+1)).
The same strategy works with prior disjoint marks, subject to a
free-space bound. The separate fourteen-item example shows why one
cannot simply replace the constant 3 by 2.
-/

namespace HHW.Budget.Equal

variable {n d h : Nat} {U : List Nat} {R : List (List Nat)}

private theorem blank (n : Nat) : Family (List.range n) [] :=
  ⟨List.nodup_range,by simp,by simp,by simp⟩

/-- One large test permits a balanced split before the pair strategy. -/
theorem one_iff (size : 3 ≤ n) :
    Solvable 1 n 1 h ↔ target n 0 1 0 (total gamma 1) ≤ h := by
  by_cases three : n=3
  · subst n
    rw [(zero_through_eight (by decide : 1 ≤ 8)).1]
    change Solvable 1 3 1 h ↔ 2 ≤ h
    exact ⟨fun t => Nat.le_of_not_gt fun lt => (last_one 1).2.1 (t.lift (by omega)),
      (individual 1 3 1).lift⟩
  constructor
  · exact sparse_lower (by omega) (by omega)
  intro cap
  have w := blank n
  have base := (last_one 0).upper (by decide) (by decide : 1 ≤ 1)
    (by rw [List.length_range]; omega : 1 < (List.range n).length - n/2)
  have t := grouped (d := 1) (p := n/2) w (by omega) (by simp; omega) base
  rw [(zero_through_eight (by decide : 1 ≤ 8)).1] at cap
  unfold target at cap
  exact Tree.lift t (by rw [List.length_range]; omega)

theorem root (hd : 1 ≤ d) : Root d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v gate
    by_cases one : d = 1
    · subst d
      rw [(zero_through_eight (by decide : 1 ≤ 8)).1] at gate
      exact (one_iff (by omega)).mpr (Nat.le_refl _)
    have prev : Below (d+([] : List (List Nat)).length) :=
      fun hz le => ih _ (by simpa using le) hz
    have eq : 2*d*(d+1) = 2*d*d+2*d := by grind
    have t := strategy (blank v) (by simp) hd (by simp; omega) prev
      (by simpa [eq] using gate)
    simpa [Solvable] using t

theorem unmarked_upper (hd : 1 ≤ d) (gate : 2*d*d+2*d+3 ≤ n+total gamma d) :
    Solvable d n d (target n 0 d 0 (total gamma d)) :=
  root hd gate

theorem marked_upper (w : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (gate : 1 ≤ d → R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3 ≤
      U.length+total gamma d) :
    Solve d (target U.length R.length d R.flatten.length (total gamma d)) U (d+R.length) R := by
  by_cases empty : d=0
  · subst d
    simpa [target,total] using sharp_finish (b := 0) w lo
  have hd : 1 ≤ d := by omega
  have room := gate hd
  by_cases hn : 2 ≤ d+R.length
  · exact strategy w lo hd hn (fun hz _ => root hz) room
  have none := List.length_eq_zero_iff.mp (by omega : R.length=0)
  subst R
  have eq : 2*d*(d+1) = 2*d*d+2*d := by grind
  exact (full_iff w.unique).mpr (unmarked_upper hd (by simpa [eq] using room))

/-- Prior disjoint marks each contain at least one defective. The count
    d and budget d are in excess of this one per mark. At d=0 no free
    space is required. -/
theorem marked_iff (w : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (gate : 1 ≤ d → R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3 ≤
      U.length+total gamma d) :
    Solve d h U (d+R.length) R ↔ target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  refine ⟨?_,(marked_upper w lo gate).lift⟩
  intro t
  by_cases empty : d=0
  · subst d
    rw [target_le]
    simpa [total] using terminal w t
  have room := gate (by omega)
  by_cases one : d=1
  · subst d
    rw [(zero_through_eight (by decide : 1 ≤ 8)).1] at room
    exact marked_lower w (by omega) (by omega) t
  have le := Nat.mul_le_mul (by omega : d ≤ 2*(d+R.length)) (by omega : d ≤ d+1)
  exact projected_marked_lower (by omega) w (by omega) t

/-- Exact critical-budget formula without prior information. -/
theorem critical_iff (_hd : 1 ≤ d) (gate : 2*d*d+2*d+3 ≤ n+total gamma d) :
    Solvable d n d h ↔ target n 0 d 0 (total gamma d) ≤ h := by
  have eq : 2*d*(d+1) = 2*d*d+2*d := by grind
  simpa [Solvable] using marked_iff (d := d) (h := h) (blank n) (by simp)
    (by intro _; simpa [eq] using gate)

/-- Equivalent statement for Boolean OR trees on actual inputs. -/
theorem critical_tree_iff (hd : 1 ≤ d) (gate : 2*d*d+2*d+3 ≤ n+total gamma d) :
    (∃ u : ORTree n, ∀ xs, xs.length=n → xs.count true=d →
      u.eval xs=xs ∧ tests u xs ≤ h ∧ large u xs ≤ d) ↔
      d*(n+3*d+1) ≤ 2*(d+1)*h+total gamma d := by
  rw [←solvable_iff_exists_tree,critical_iff hd gate,target_le]
  simp

#print axioms sharp_finish
#print axioms auxiliary
#print axioms ready
#print axioms construct
#print axioms one_iff
#print axioms unmarked_upper
#print axioms marked_iff
#print axioms critical_iff
#print axioms critical_tree_iff

end HHW.Budget.Equal
