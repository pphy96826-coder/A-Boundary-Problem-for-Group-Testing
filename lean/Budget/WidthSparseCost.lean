import Budget.WidthSparse
import Budget.WidthSparseNine

/-!
Two kinds of minima. The cheapest strict improvement over pairs depends
only on the parity of the number of good items once improvement is possible.
Achieving the full triple optimum may require a larger total allowance.
-/

namespace HHW.Budget.WidthSparse

variable {d n b z h r : Nat}

def tripleCost (n d : Nat) : Nat := 2*d+(n-2)/3

def beats (n d : Nat) : Prop := n = 3*d+4 ∨ 3*d+6 ≤ n

theorem cheaper_iff (hd : 1 ≤ d) (dn : d < n) :
    tripleCost n d < pair n d ↔ beats n d := by
  unfold tripleCost pair beats
  omega

theorem first_saving (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    Joint 3 b z n d (pair n d-1) ↔ beats n d ∧ d+(n-d)%2 ≤ b ∧ d ≤ z := by
  rw [joint_iff check hd hi dn, ← cheaper_iff hd dn]
  unfold bill tripleCost pair
  split <;> omega

theorem optimal_charge (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) (improves : beats n d) :
    Joint 3 b z n d (tripleCost n d) ↔
      max d (n+4*d-4-2*tripleCost n d) ≤ b ∧ d ≤ z := by
  rw [joint_iff check hd hi dn]
  have bound := (cheaper_iff hd dn).mpr improves
  unfold tripleCost at *
  unfold bill
  split <;> omega

/-- An effective triple at the root charges the negative child one unit
    of total allowance and no units of positive allowance. -/
private theorem firstJoint (dn : 9 < n+1) (s : Joint 3 b z (n+1) 9 (h+1)) :
    ∃ c q, q ≤ 3 ∧ c ≤ b ∧ (q ≤ 2 ∨ c < b) ∧ Joint 3 c z (n+1-q) 9 h := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := Joint.compressFull dn (.leaf one : JointTree 3 b z 0 _)
    omega
  | @ask _ _ c _ _ _ p width cost _ small no _ =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have len := nd.length_le_of_subset qp
    refine ⟨c,q.length,Nat.le_trans len width,cost,small.imp (Nat.le_trans len ·) And.left,?_⟩
    apply Joint.negative sub nd
    apply no.mono
    rintro X ⟨hx, miss⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, ix, ip⟩
    exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩

/-- Each of the first r negative answers on this ray must be to a triple.
    This transfers any exclusion with simultaneous allowances from 29 items. -/
theorem forced_prefix (check : ∀ b, ¬ Capped 3 b 26 8 23)
    (s : Joint 3 b z (29+3*r) 9 (26+r)) :
    r ≤ b ∧ Joint 3 (b-r) z 29 9 26 := by
  induction r generalizing b with
  | zero => exact ⟨Nat.zero_le _, s⟩
  | succ r ih =>
    rw [show 29+3*(r+1) = (31+3*r)+1 by omega] at s
    obtain ⟨c,q,size,le,charge,no⟩ := firstJoint (h := 26+r) (by omega) s
    have low := nine_lower check (by omega : 9 < 31+3*r+1-q) no.toCapped
    rw [show 31+3*r+1-q = 29+3*r by omega] at no
    obtain ⟨ok,t⟩ := ih no
    exact ⟨by omega, t.weaken (by omega) (Nat.le_refl _)⟩

theorem eleven_of_checks (check : ∀ b, ¬ Capped 3 b 26 8 23)
    (extra : ¬ Capped 3 10 29 9 26)
    (s : Capped 3 b (29+3*r) 9 (26+r)) : 11+r ≤ b := by
  obtain ⟨_,t⟩ := forced_prefix check (Joint.ofCapped s (Nat.le_refl _))
  apply Nat.le_of_not_lt
  intro tooFew
  exact extra (t.toCapped.weaken (by omega))

#print axioms first_saving
#print axioms optimal_charge
#print axioms forced_prefix
#print axioms eleven_of_checks

end HHW.Budget.WidthSparse
