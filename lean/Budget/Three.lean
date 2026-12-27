import Budget.Affine
import Budget.ThreeLower
import Budget.ThreeUpper

/-!
# Three defectives with at most three large tests

For every n ≥ 4, the optimal height is the minimum of n−1 and
⌈3(n+10)/8⌉, with one additional test precisely at n=11,14,22.
-/

namespace HHW.Budget.Equal.Three

variable {n h m : Nat}

def cost (n : Nat) : Nat :=
  min (n-1) ((3*(n+10)+7)/8) + if n=11 ∨ n=14 ∨ n=22 then 1 else 0

private theorem pad (le : m ≤ n) (s : Solvable 3 n 3 h) : Solvable 3 m 3 h := by
  apply Tree.mono s
  rintro X ⟨nd,sub,tail⟩
  exact ⟨nd,fun i hi => List.mem_range.mpr
    (Nat.lt_of_lt_of_le (List.mem_range.mp (sub hi)) le),tail⟩

private theorem offset : eta 3 = 0 := by
  have z := (zero_through_eight (by decide : 3 ≤ 8)).2
  rw [show total eta 3 = total eta 2 + eta 3 by rfl] at z
  omega

theorem three_iff (dn : 3 < n) : Solvable 3 n 3 h ↔ cost n ≤ h := by
  have G := (zero_through_eight (by decide : 3 ≤ 8)).1
  by_cases big : 25 ≤ n
  · rw [Affine.extend_iff (by decide) (by omega) (by rw [G]),G]
    unfold target cost
    split <;> omega
  constructor
  · intro s
    have lower := general_lower dn s
    rw [(zero_through_eight (by decide : 3 ≤ 8)).2,offset] at lower
    unfold target at lower
    unfold cost
    split
    · rename_i ex
      rcases ex with rfl|rfl|rfl
      · exact Nat.le_of_not_gt (fun lt => lower11 (s.lift (by omega)))
      · exact Nat.le_of_not_gt (fun lt => lower14 (s.lift (by omega)))
      · exact Nat.le_of_not_gt (fun lt => lower22 (s.lift (by omega)))
    · omega
  intro cap
  unfold cost at cap
  by_cases small : n ≤ 10
  · have up := general_upper (by decide) dn
    rw [offset] at up
    exact up.lift (by omega)
  by_cases a : n ≤ 13
  · exact (pad a upper13).lift (by split at cap <;> omega)
  by_cases c : n ≤ 16
  · exact (pad c upper16).lift (by split at cap <;> omega)
  by_cases f : n ≤ 19
  · exact (pad f upper19).lift (by split at cap <;> omega)
  by_cases g : n ≤ 21
  · exact (pad g upper21).lift (by split at cap <;> omega)
  exact (pad (by omega : n ≤ 24) upper24).lift (by split at cap <;> omega)

theorem three_tree_iff (dn : 3 < n) :
    (∃ t : ORTree n, ∀ xs, xs.length=n → xs.count true=3 →
      t.eval xs=xs ∧ tests t xs ≤ h ∧ large t xs ≤ 3) ↔ cost n ≤ h := by
  rw [←solvable_iff_exists_tree,three_iff dn]

#print axioms three_iff
#print axioms three_tree_iff

end HHW.Budget.Equal.Three
