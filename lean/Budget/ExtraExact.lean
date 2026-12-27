import Budget.ExtraUpper
import Budget.ExtraWide

/-!
# The exact criterion with d+1 large tests

For sufficiently many items the same integer criterion applies to
every trial height. The large-size estimates are used only for two
consecutive heights, on either side of the change from failure to
success.
-/

namespace HHW.Budget.Extra

open Trial

variable {d n h : Nat}

private theorem enough (size : 128*(d+1)^4 ≤ n) : d*d ≤ n := by
  have c : 1 ≤ d+1 := by omega
  have rise (k : Nat) : (d+1)^k ≤ (d+1)^(k+1) := by
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left ((d+1)^k) c
    rwa [Nat.mul_one] at this
  have le : d*d ≤ (d+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.le_trans le (Nat.le_trans (rise 2) (Nat.le_trans (rise 3) (by omega : (d+1)^4 ≤ n)))

theorem crossing (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) :
    ∃ k, 1 ≤ k ∧ (Trial.mk d n k).Pass ∧ ¬(Trial.mk d n (k-1)).Pass ∧
      Solvable (d+1) n d k ∧ ¬Solvable (d+1) n d (k-1) := by
  obtain ⟨k,pos,yes,no⟩ := first_pass hd (enough size)
  obtain ⟨before,after⟩ := near_pair (t := ⟨d,n,k-1⟩) (u := ⟨d,n,k⟩)
    hd rfl rfl (show k-1+1=k by omega) no yes
  have previous := ample (t := ⟨d,n,k-1⟩) hd size before
  have current := ample (t := ⟨d,n,k⟩) hd size after
  exact ⟨k,pos,yes,no,trial_upper current yes,fun s => no (trial_lower previous s)⟩

theorem extra_iff (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) :
    Solvable (d+1) n d h ↔ (Trial.mk d n h).Pass := by
  obtain ⟨k,_,yes,no,start,bad⟩ := crossing hd size
  by_cases le : k ≤ h
  · exact ⟨fun _ => pass_mono (t := ⟨d,n,k⟩) (u := ⟨d,n,h⟩) rfl rfl le yes,fun _ => start.lift le⟩
  exact ⟨fun s => False.elim (bad (s.lift (by omega))),fun q =>
    False.elim (no (pass_mono (t := ⟨d,n,h⟩) (u := ⟨d,n,k-1⟩) rfl rfl (show h ≤ k-1 by omega) q))⟩

theorem extra_tree_iff (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) :
    (∃ u : ORTree n, ∀ xs, xs.length=n → xs.count true=d →
      u.eval xs=xs ∧ tests u xs ≤ h ∧ large u xs ≤ d+1) ↔
      (d : Int)-1 ≤ (Trial.mk d n h).Z := by
  rw [←solvable_iff_exists_tree]
  exact extra_iff hd size

#print axioms crossing
#print axioms extra_iff
#print axioms extra_tree_iff

end HHW.Budget.Extra
