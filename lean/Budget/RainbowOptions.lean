import Budget.RainbowPrivateBase

/-!
# An extra deletion for a private color with two vertices

The local candidates start with a private vertex i and either choose a
vertex of the internal color or retain the label opposite its neighbor.
Thus the special label may depend on i.
-/

namespace HHW.ExactPairs.Rainbow

def Options (P D : Labels) (other : Nat → Nat) (X : Labels) :=
  ∃ i ∈ P, ∃ j ∈ other i :: D, X=[i,j]

variable {P D : Labels} {other : Nat → Nat}

theorem rich_options (np : P.Nodup) (nd : D.Nodup)
    (live : P ≠ []) (small : P.length ≤ 2) (many : 2 ≤ D.length)
    (sep : Avoid P D) (out : ∀ i ∈ P, other i ∉ D ∧ other i ∉ P) :
    Rich (Options P D other) (P.length+1) := by
  obtain ⟨i0,mi0⟩ := List.exists_mem_of_ne_nil _ live
  have dis (i : Nat) (mi : i ∈ P) (j : Nat) (mj : j ∈ other i :: D) : j ∉ P := by
    rcases List.mem_cons.mp mj with rfl | m
    · exact (out i mi).2
    exact sep.symm _ m
  refine ⟨Options P D other,⟨[i0,other i0],i0,mi0,_,.head _,rfl⟩,fun _ f => f,?_⟩
  rintro K _ ⟨i,mi,j,mj,rfl⟩ free iso
  let V := (other i :: D).erase j
  have nod : (other i :: D).Nodup := List.nodup_cons.mpr ⟨(out _ mi).1,nd⟩
  have nv : V.Nodup := nod.erase j
  have eq : V.length=D.length := by
    unfold V
    rw [List.length_erase_of_mem mj]
    simp
  have sub : V ⊆ K := by
    intro z m
    obtain ⟨diff,h⟩ := nod.mem_erase_iff.mp m
    apply Classical.byContradiction
    intro outside
    have avoid : Avoid [i,z] K := by
      have f := free i (.head _)
      simp [Avoid,f,outside]
    have hit : z ∈ [i,j] := iso _ ⟨i,mi,z,h,rfl⟩ avoid (.tail _ (.head _))
    have miss := dis _ mi _ h
    simp at hit
    rcases hit with rfl | same
    · exact miss mi
    exact diff same
  have base := nv.length_le_of_subset sub
  by_cases one : P.length ≤ 1
  · omega
  have left : 0 < (P.erase i).length := by rw [List.length_erase_of_mem mi]; omega
  obtain ⟨k,mk⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp left)
  obtain ⟨ki,kp⟩ := np.mem_erase_iff.mp mk
  have kv : k ∉ V := fun m => dis _ mi _ (List.erase_subset m) kp
  have extra : ∃ z ∈ K, z ∉ V := by
    by_cases del : k ∈ K
    · exact ⟨k,del,kv⟩
    obtain ⟨z,mz,zv⟩ : ∃ z ∈ other k :: D, z ∉ V := by
      by_cases jd : j ∈ D
      · exact ⟨j,.tail _ jd,nod.not_mem_erase⟩
      have ji := (List.mem_cons.mp mj).resolve_right jd
      refine ⟨other k,.head _,?_⟩
      intro m
      obtain ⟨diff,h⟩ := nod.mem_erase_iff.mp m
      exact diff ((List.mem_cons.mp h).resolve_right (out k kp).1 |>.trans ji.symm)
    refine ⟨z,?_,zv⟩
    apply Classical.byContradiction
    intro no
    have hit : k ∈ [i,j] := iso _ ⟨k,kp,z,mz,rfl⟩
      (by simp [Avoid,del,no]) (.head _)
    simp at hit
    exact dis _ mi _ mj ((hit.resolve_left ki) ▸ kp)
  obtain ⟨z,zk,zv⟩ := extra
  have cost := (List.nodup_cons.mpr ⟨zv,nv⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨zk,sub⟩)
  rw [List.length_cons] at cost
  omega

end HHW.ExactPairs.Rainbow
