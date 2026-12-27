import Budget.WidthShort

/-!
# When is the last unit of width needed?

Beyond height a the two largest widths give the same capacity threshold.
The distinction between widths s and s−1 is therefore confined to
exactly one height, and occurs only above a sharp private-row threshold.
-/

namespace HHW.Budget.WidthSharp

variable {s a h k w v : Nat}

/-- If the width covers the largest possible positive branch,
all earlier binary splits also fit. -/
private theorem compare_slots (le : k ≤ h) (limit : 2^h ≤ v) :
    slots v k + slots w (h+1) ≤ slots w k + slots v (h+1) := by
  induction le with
  | refl =>
    simp only [slots]
    omega
  | @step h le ih =>
    rw [Nat.pow_succ] at limit
    have := ih (by omega)
    have step (x : Nat) : slots x (h+1+1) = slots x (h+1) + min x (2^(h+1)) := rfl
    rw [step,step,Nat.pow_succ]
    omega

private theorem one_more (hw : 1 ≤ w) (le : k ≤ h) :
    slots w k + 1 ≤ slots w (h+1) := by
  induction le with
  | refl =>
    rw [slots]
    have p : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  | step le ih =>
    rw [slots]
    exact Nat.le_trans ih (Nat.le_add_right ..)

/-- Once two core queries fit besides the private search, width s−1
achieves any attainable height, however wide the original queries. -/
theorem lower_width (hs : 2 ≤ s) (ha : 1 ≤ a) (tall : a < h)
    (t : ∃ w b z, JointTree w b z h (family s a)) :
    ∃ b z, JointTree (s-1) b z h (family s a) := by
  obtain ⟨w,b,z,t⟩ := t
  have orig := (short_iff (w := w+1) (by omega) hs ha).mp
    ⟨b,z,t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega)⟩
  apply (short_iff (by omega) hs ha).mpr
  cases h with
  | zero => omega
  | succ h =>
    by_cases small : 2^h ≤ s-1
    · have := compare_slots (w := w+1) (by omega : a-1 ≤ h) small
      omega
    · have room := one_more (by omega : 1 ≤ s-1) (by omega : a-1 ≤ h-1)
      rw [show h-1+1 = h by omega] at room
      rw [slots]
      omega

theorem gap_iff (hs : 2 ≤ s) (ha : 1 ≤ a) :
    ((∃ w b z, JointTree w b z h (family s a)) ∧
      ¬ (∃ b z, JointTree (s-1) b z h (family s a))) ↔
      h = a ∧ s ≤ 2^(a-1) := by
  constructor
  · rintro ⟨yes,no⟩
    have le := Nat.le_of_not_gt (fun lt => no (lower_width hs ha lt yes))
    obtain ⟨w,b,z,t⟩ := yes
    have expanded : ∃ b z, JointTree (w+1) b z a (family s a) :=
      ⟨b,z,(t.lift le).expand (Nat.le_refl _) (Nat.le_refl _) (by omega)⟩
    have binary := ((at_private_iff (by omega) hs ha).mp expanded).2
    have := (short_sharp hs ha binary).2.2.1 w b z h t
    exact ⟨by omega,binary⟩
  · rintro ⟨rfl,binary⟩
    refine ⟨⟨s,(short_sharp hs ha binary).1⟩,fun impossible => ?_⟩
    have := ((at_private_iff (by omega) hs ha).mp impossible).1
    omega

#print axioms lower_width
#print axioms gap_iff

end HHW.Budget.WidthSharp
