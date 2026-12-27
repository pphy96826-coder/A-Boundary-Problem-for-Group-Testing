import Budget.RainbowAssigned

/-!
# Surviving ordinary colours

The original deletion list may contain repeated vertices. Only its
private subset needs to be duplicate-free. If the distinguished leaf
is lost then at least one deletion is unavailable to every ordinary
colour, increasing each of the lower bounds by one.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M H I J : Labels} {R : Groups}

theorem Input.drop_bound (s : Input t d q ρ) :
    s.drop.length ≤ t.γ + (s.r-t.b) := by
  let V := priv (contacts t.G t.L) t.Y
  have nv : V.Nodup := List.Pairwise.filter _ t.initial.2.1
  have inc : V ⊆ meet s.T V :=
    fun _ m => mem_meet.mpr ⟨s.isolated.marked m,m⟩
  have low : t.b ≤ (meet s.T V).length := nv.length_le_of_subset inc
  have eq : (meet s.T V).length + (minus s.T V).length = s.T.length :=
    Graph.filter_lengths _ _
  have := s.deletion
  rw [drop,List.length_append]
  change t.γ + (minus s.T V).length ≤ _
  omega

namespace Assigned

variable (a : Assigned s M R I J B)
include a

/-- Before the global deletions, an ordinary colour is a list of
    distinct vertices, disjoint from the distinguished leaf. -/
theorem before_drop (h : H ∈ R) :
    (good t.G t.Y t.Z H ++ a.F H).Nodup ∧
      a.z ∉ good t.G t.Y t.Z H ++ a.F H := by
  have nd : (good t.G t.Y t.Z H).Nodup :=
    List.Pairwise.filter _ (meet_nd (member_nd a.plan.certified.hinge.clean.2.1 h) _)
  have nf := member_nd a.leaf_clean.2 (List.mem_map_of_mem (f:=a.F) h)
  have out : good t.G t.Y t.Z H ⊆ t.B.flatten := by
    intro i m
    exact group_mem (a.plan.certified.hinge.sub h) (mem_meet.mp (mem_good.mp m).1).1
  have dis : Avoid (good t.G t.Y t.Z H) (a.F H) :=
    fun i m f => t.terminal.2.2 _ (mem_meet.mp (a.leaf_in h f)).1 (out m)
  refine ⟨dis.nd nd nf,?_⟩
  intro m
  rcases List.mem_append.mp m with g | f
  · exact t.terminal.2.2 _ (mem_meet.mp a.mem).1 (out g)
  exact a.leaf_clean.1 (group_mem (List.mem_map_of_mem h) f)

/-- The crossing edges at the merged class do not consume any place
    in an ordinary class. The loss of z similarly spares one place. -/
theorem group_lower (h : H ∈ R) :
    q/2+1+a.f ≤ (a.group H).length ∧
      (a.z ∉ a.head → q/2+2+a.f ≤ (a.group H).length) := by
  let C := good t.G t.Y t.Z H ++ a.F H
  have inc : C ⊆ a.group H ++ s.drop := by
    intro i m
    by_cases gone : i ∈ s.drop
    · exact List.mem_append_right _ gone
    exact List.mem_append_left _ (mem_minus.mpr ⟨m,gone⟩)
  obtain ⟨nd,fresh⟩ := a.before_drop h
  have size : B+q/2+1 ≤ C.length + t.ε R := by
    have min := a.plan.ordinary H h
    have paid := good_size t.G t.Y t.Z H
    have cap : eps t.G t.Y t.Z H ≤ t.ε R := eps_le_sum h
    unfold C
    rw [List.length_append,a.leaf_size h]
    omega
  have charge := a.allowance
  have howmany := s.drop_bound
  constructor
  · have le : C.length ≤ (a.group H ++ s.drop).length := nd.length_le_of_subset inc
    rw [List.length_append (as:=a.group H) (bs:=s.drop)] at le
    omega
  intro lost
  have used : a.z ∈ s.drop := by
    apply Classical.byContradiction
    intro clear
    exact lost (a.head_mem.mpr (.inr ⟨rfl,clear⟩))
  have sub : a.z::C ⊆ a.group H ++ s.drop :=
    List.cons_subset.mpr ⟨List.mem_append_right _ used,inc⟩
  have le : (a.z::C).length ≤ (a.group H ++ s.drop).length :=
    (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub
  rw [List.length_cons,List.length_append (as:=a.group H) (bs:=s.drop)] at le
  omega

theorem room : ∀ H ∈ R, q/2+1 ≤ (a.group H).length := by
  intro H h
  have := (a.group_lower h).1
  omega

theorem extra : a.z ∉ a.head → ∀ H ∈ R, q/2+2 ≤ (a.group H).length := by
  intro lost H h
  have := (a.group_lower h).2 lost
  omega

end Assigned

#print axioms Input.drop_bound
#print axioms Assigned.room
#print axioms Assigned.extra

end HHW.ExactPairs.Rainbow.Terminal
