import Budget.RainbowAssigned

/-! # The ordinary colors and the intact class before its final deletions -/

namespace HHW.ExactPairs.Rainbow.Terminal.Assigned

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M I J H K : Labels} {R : Groups} (a : Assigned s M R I J B)

include a

/-- Before removal, regrouping simply interleaves the prescribed leaves
    with the classes in Y. Each reduced ordinary class is a sublist. -/
private theorem interleave (U : Groups) :
    (U.map a.group).flatten.Sublist (U.map (fun H => meet H t.Y ++ a.F H)).flatten ∧
    (U.map (fun H => meet H t.Y ++ a.F H)).flatten.Perm
      (meet U.flatten t.Y ++ (U.map a.F).flatten) := by
  induction U with
  | nil => exact ⟨List.Sublist.refl _,List.Perm.refl _⟩
  | cons H U ih =>
    have sub : (a.group H).Sublist (meet H t.Y ++ a.F H) :=
      (show (a.group H).Sublist (good t.G t.Y t.Z H ++ a.F H) from
        List.filter_sublist ..).trans ((List.filter_sublist ..).append (List.Sublist.refl _))
    simp only [List.map_cons,List.flatten_cons,meet_append]
    refine ⟨sub.append ih.1,?_⟩
    have swap : (a.F H ++ meet U.flatten t.Y).Perm (meet U.flatten t.Y ++ a.F H) :=
      List.perm_append_comm
    have first := ih.2.append_left (meet H t.Y ++ a.F H)
    have second := (swap.append_right (U.map a.F).flatten).append_left (meet H t.Y)
    simp only [List.append_assoc] at first second ⊢
    exact first.trans second

/-- Keep the entire original intact class J so the same disjointness
    certificate also applies when its discarded vertices are restored. -/
theorem collected :
    (a.head::J::a.A).flatten.Nodup ∧ (a.head::J::a.A).flatten ⊆ t.Y := by
  let D := (R.map (fun H => meet H t.Y ++ a.F H)).flatten
  obtain ⟨sub,ord⟩ := a.interleave R
  have center : (I++J).Perm (meet M t.Y) := by
    change (I++J).Perm (t.inside M)
    rw [a.plan.certified.full_inside]
    exact a.plan.part
  have all : ((I++J)++D).Perm (t.Cset ++ (R.map a.F).flatten) := by
    refine (center.append ord).trans ?_
    rw [← List.append_assoc]
    exact a.plan.certified.hinge.combined.append_right _
  have complete : (a.z::((I++J)++D)).Perm t.Y :=
    (List.Perm.cons _ (all.trans List.perm_append_comm)).trans
      ((a.perm.append_right _).trans t.parts)
  have head : a.head.Sublist (a.z::I) := by
    unfold Assigned.head
    split
    · exact List.sublist_cons_self _ _
    exact List.Sublist.refl _
  have keep : (a.head::J::a.A).flatten.Sublist (a.z::((I++J)++D)) := by
    rw [List.flatten_cons,List.flatten_cons,List.append_assoc]
    exact head.append (sub.append_left J)
  exact ⟨(complete.nodup_iff.mpr t.initial.2.1).sublist keep,keep.subset.trans complete.subset⟩

private theorem leaf_apart (h : H ∈ R) (k : K ∈ R) (ne : H ≠ K) :
    Avoid (a.F H) (a.F K) := by
  have nd := ((List.perm_cons_erase h).map a.F).flatten.nodup a.leaf_clean.2
  rw [List.map_cons,List.flatten_cons] at nd
  have tail := (List.mem_erase_of_ne ne.symm).mpr k
  exact fun _ i j => (nodup_split nd).2.2 _ i (group_mem (List.mem_map_of_mem tail) j)

/-- A retained representative only contacts leaves assigned to its own class. -/
theorem ordinary_sep : Near.Between t.G a.A := by
  intro X hx Y hy diff i hi j hj edge
  obtain ⟨H,h,rfl⟩ := List.mem_map.mp hx
  obtain ⟨K,k,rfl⟩ := List.mem_map.mp hy
  have ne : H ≠ K := fun eq => diff (congrArg a.group eq)
  have sep := a.leaf_apart h k ne
  rcases (a.group_mem_iff.mp hi).1 with u | u <;>
    rcases (a.group_mem_iff.mp hj).1 with v | v
  · exact a.plan.certified.hinge.ordinary_apart H h K k ne
      i (mem_meet.mp (mem_good.mp u).1).1 j (mem_meet.mp (mem_good.mp v).1).1 edge
  · have hit := mem_contacts.mpr ⟨edge,a.leaf_in k v⟩
    rw [a.mates _ h _ u] at hit
    exact sep _ hit v
  · have hit := mem_contacts.mpr ⟨adj_symm edge,a.leaf_in h u⟩
    rw [a.mates _ k _ v] at hit
    exact sep _ u hit
  exact t.stable _ (mem_meet.mp (a.leaf_in h u)).1 _ (mem_meet.mp (a.leaf_in k v)).1 edge

theorem ordinary_live : ∀ x ∈ a.A.flatten, x ∉ s.drop := by
  intro x m
  obtain ⟨D,d,i⟩ := List.mem_flatten.mp m
  obtain ⟨H,_,rfl⟩ := List.mem_map.mp d
  exact (a.group_mem_iff.mp i).2

#print axioms collected
#print axioms ordinary_sep
#print axioms ordinary_live

end HHW.ExactPairs.Rainbow.Terminal.Assigned
