import Budget.RainbowSelect
import Budget.RainbowPrune

/-!
# Sizes of the surviving colors at the merged node

Each crossing edge forbids at most one split representative for the
restoration argument. On the other side, the crossing edges and the
global deletion list together leave at least two intact vertices.
-/

namespace HHW.ExactPairs.Rainbow.Terminal.Assigned

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
    {M I J : Labels} {R : Groups} (a : Assigned s M R I J B)

include a

theorem enough : I.length ≤ a.choices.length + a.f :=
  Nat.le_trans (minus_add a.clean.1 (Near.frontier t.G I J))
    (Nat.add_le_add_left (frontier_bound t.G I J) _)

theorem choice_live : a.choices ≠ [] := by
  have left := a.plan.ilen
  have cap := a.allowance
  have le := a.enough
  exact List.length_pos_iff.mp (by omega)

theorem interior_len : 2 ≤ a.interior.length := by
  have lower := a.plan.jlen
  have cap := a.allowance
  have drop := s.drop_bound
  have cost : (Near.frontier t.G J I).length ≤ a.f := a.plan.lowR
  have room : J.length ≤ a.interior.length + (s.drop ++ Near.frontier t.G J I).length :=
    minus_add a.clean.2.1 _
  rw [List.length_append] at room
  omega

theorem head_len : 2 ≤ a.head.length := by
  have lower := a.plan.ilen
  unfold head
  split
  · next gone =>
    have spent := List.length_pos_of_mem gone
    have drop := s.drop_bound
    have cap := a.allowance
    omega
  rw [List.length_cons]
  omega

#print axioms enough
#print axioms choice_live
#print axioms interior_len
#print axioms head_len

end HHW.ExactPairs.Rainbow.Terminal.Assigned
