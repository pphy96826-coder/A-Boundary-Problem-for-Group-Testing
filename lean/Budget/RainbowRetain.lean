import Budget.RainbowAssigned

/-!
# Private vertices in the reduced colors

The only loss of private vertices is among the discarded ordinary
representatives. The excess contacts of the ordinary classes pay for
these losses. This leaves the same deletion budget, less the charge
for the crossing edges.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

variable {n g d q ρ B i : Nat} {t : Frame n g} {s : Input t d q ρ}
    {M I J : Labels} {R : Groups}

theorem Input.no_drop (s : Input t d q ρ) (m : i ∈ priv (contacts t.G t.L) t.Y) :
    i ∉ s.drop := by
  intro gone
  rcases List.mem_append.mp gone with heavy | other
  · have high : 2 < (contacts t.G t.L i).length :=
      of_decide_eq_true (List.mem_filter.mp heavy).2
    have one : (contacts t.G t.L i).length=1 := of_decide_eq_true (List.mem_filter.mp m).2
    omega
  exact (mem_minus.mp other).2 m

namespace Assigned

variable (a : Assigned s M R I J B)
include a

/-- Every surviving marked vertex is private. -/
theorem marked : ∀ y ∈ (a.head::a.interior::a.A).flatten, y ∈ s.T →
    (contacts t.G t.L y).length=1 := by
  intro y m mark
  have stay (keep : y ∉ s.drop) : (contacts t.G t.L y).length=1 := by
    have p : y ∈ priv (contacts t.G t.L) t.Y := Classical.byContradiction
      (fun no => keep (List.mem_append_right _ (mem_minus.mpr ⟨mark,no⟩)))
    exact of_decide_eq_true (List.mem_filter.mp p).2
  rcases List.mem_append.mp m with head | tail
  · rcases a.head_mem.mp head with left | ⟨rfl,keep⟩
    · obtain ⟨v,_,e⟩ := a.single y left
      simp [e]
    exact stay keep
  rcases List.mem_append.mp tail with inside | outside
  · exact stay (fun hit => (mem_minus.mp inside).2 (List.mem_append_left _ hit))
  obtain ⟨D,md,my⟩ := List.mem_flatten.mp outside
  obtain ⟨H,_,rfl⟩ := List.mem_map.mp md
  exact stay (a.group_mem_iff.mp my).2

private theorem retained (m : i ∈ priv (contacts t.G t.L) t.Y) :
    i ∈ (a.head::a.interior::a.A).flatten ∨ i ∈ (R.map (bad t.G t.Y t.Z)).flatten := by
  have keep := s.no_drop m
  obtain ⟨iy,v,e⟩ := mem_priv.mp m
  have left (h : i ∈ a.head) : i ∈ (a.head::a.interior::a.A).flatten :=
    group_mem (.head _) h
  have ordinary (H : Labels) (h : H ∈ R) (goodOrLeaf : i ∈ good t.G t.Y t.Z H ∨ i ∈ a.F H) :
      i ∈ (a.head::a.interior::a.A).flatten :=
    group_mem (.tail _ (.tail _ (List.mem_map_of_mem h)))
      (a.group_mem_iff.mpr ⟨goodOrLeaf,keep⟩)
  rcases List.mem_append.mp (t.parts.symm.subset iy) with leaf | rep
  · rcases List.mem_cons.mp (a.perm.symm.subset leaf) with eq | rest
    · exact .inl (left (a.head_mem.mpr (.inr ⟨eq,eq ▸ keep⟩)))
    obtain ⟨D,md,y⟩ := List.mem_flatten.mp rest
    obtain ⟨H,h,rfl⟩ := List.mem_map.mp md
    exact .inl (ordinary H h (.inr y))
  rcases List.mem_append.mp (a.plan.certified.hinge.combined.symm.subset rep) with center | other
  · rcases List.mem_append.mp (a.plan.part.symm.subset (mem_meet.mp center).1) with l | r
    · exact .inl (left (a.head_mem.mpr (.inl l)))
    have two := (a.both i r).2
    simp [e] at two
  obtain ⟨H,h,y⟩ := List.mem_flatten.mp (mem_meet.mp other).1
  have mh := mem_meet.mpr ⟨y,iy⟩
  rcases List.mem_append.mp ((good_bad t.G t.Y t.Z H).symm.subset mh) with good | bad
  · exact .inl (ordinary H h (.inl good))
  exact .inr (group_mem (List.mem_map_of_mem h) bad)

/-- Only the discarded ordinary representatives can reduce the original
private count. Their number is bounded by the ordinary excess. -/
theorem private_loss :
    t.b ≤ count (contacts t.G t.L) (a.head::a.interior::a.A) + t.ε R := by
  have nd : (priv (contacts t.G t.L) t.Y).Nodup := List.Pairwise.filter _ t.initial.2.1
  have inc : priv (contacts t.G t.L) t.Y ⊆
      priv (contacts t.G t.L) (a.head::a.interior::a.A).flatten ++
        (R.map (bad t.G t.Y t.Z)).flatten := by
    intro y m
    rcases a.retained m with stay | gone
    · exact List.mem_append_left _ (mem_priv.mpr ⟨stay,(mem_priv.mp m).2⟩)
    exact List.mem_append_right _ gone
  have hi := nd.length_le_of_subset inc
  rw [List.length_append] at hi
  exact Nat.le_trans hi (Nat.add_le_add_left (bad_count t.G t.Y t.Z R) _)

theorem margin :
    s.r+a.f ≤ count (contacts t.G t.L) (a.head::a.interior::a.A)+B := by
  have room := a.allowance
  have loss := a.private_loss
  omega

end Assigned

#print axioms Assigned.marked
#print axioms Assigned.margin

end HHW.ExactPairs.Rainbow.Terminal
