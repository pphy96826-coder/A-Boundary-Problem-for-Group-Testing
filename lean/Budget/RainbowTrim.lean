import Budget.RainbowMerge

/-!
# Removing one outside label from a clique partition

The labels used as the two independent sets are left intact.
A possible exceptional edge is harmless once one of its endpoints
has been removed from every group.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)

variable {G : Graph.Edges} {L A I J H : Labels} {C : Groups} {a u : Nat}

def trim (a : Nat) (C : Groups) := C.map (fun I => minus I [a])

theorem trim_length (a : Nat) (C : Groups) : (trim a C).length=C.length := List.length_map ..

theorem trim_flat (a : Nat) (C : Groups) : (trim a C).flatten = minus C.flatten [a] := by
  induction C with
  | nil => simp [trim,minus]
  | cons I C ih =>
    change (minus I [a]::trim a C).flatten = _
    rw [List.flatten_cons,List.flatten_cons,ih]
    exact (List.filter_append ..).symm

theorem trim_mem : u ∈ (trim a C).flatten ↔ u ∈ C.flatten ∧ u ≠ a := by
  rw [trim_flat,mem_minus,List.mem_singleton]

theorem trim_sub (a : Nat) (C : Groups) : (trim a C).flatten ⊆ C.flatten :=
  fun _ m => (trim_mem.mp m).1

theorem trim_clean (clean : (L++C.flatten).Nodup) (a : Nat) :
    (L++(trim a C).flatten).Nodup := by
  obtain ⟨nl,nc,dis⟩ := nodup_split clean
  have sep := dis.subset (List.Subset.refl L) (trim_sub a C)
  exact sep.nd nl (by rw [trim_flat]; exact List.Pairwise.filter _ nc)

theorem trim_many (clean : C.flatten.Nodup) (many : ∀ I ∈ C, 3 ≤ I.length)
    (a : Nat) : ∀ H ∈ trim a C, 2 ≤ H.length := by
  intro H h
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp h
  have left := minus_add (member_nd clean i) [a]
  simp only [List.length_cons,List.length_nil] at left
  have := many I i
  omega

theorem trim_apart (sep : ∀ I ∈ C, ∀ J ∈ C, I ≠ J →
      ∀ u ∈ I, u ≠ a → ∀ v ∈ J, v ≠ a → v ∉ neighbours u G) :
    ∀ I ∈ trim a C, ∀ J ∈ trim a C, I ≠ J →
      ∀ u ∈ I, ∀ v ∈ J, v ∉ neighbours u G := by
  intro I i J j ne u ui v vj
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp j
  obtain ⟨ud,ua⟩ := mem_minus.mp ui
  obtain ⟨ve,va⟩ := mem_minus.mp vj
  exact sep D d E e (fun eq => ne (congrArg (fun R => minus R [a]) eq))
    _ ud (fun eq => ua (List.mem_singleton.mpr eq)) _ ve (fun eq => va (List.mem_singleton.mpr eq))

theorem trim_initial (clean : (L++C.flatten).Nodup) (many : ∀ I ∈ C, 3 ≤ I.length)
    (loopless : Graph.Loopless G) (labels : Independent G L)
    (sep : ∀ I ∈ C, ∀ J ∈ C, I ≠ J →
      ∀ u ∈ I, u ≠ a → ∀ v ∈ J, v ≠ a → v ∉ neighbours u G) :
    Initial G L (trim a C) :=
  ⟨trim_clean clean a,trim_many (nodup_split clean).2.1 many a,loopless,labels,trim_apart sep⟩

theorem trim_complete
    (complete : ∀ I ∈ C, ∀ u ∈ I, ∀ v ∈ I, u ≠ v → v ∈ neighbours u G)
    (a : Nat) : ∀ H ∈ trim a C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ neighbours u G := by
  intro H h u uh v vh ne
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp h
  exact complete _ i _ (mem_minus.mp uh).1 _ (mem_minus.mp vh).1 ne

theorem Merge.trimmed (m : Merge G L A C H) (out : a ∉ A) :
    Merge G L A (trim a C) H := by
  intro u uh ue v vh ve ne no
  obtain ⟨cap,z,za,ze,edge⟩ := m _ uh (trim_sub _ _ ue) _ vh (trim_sub _ _ ve) ne no
  exact ⟨cap,z,za,trim_mem.mpr ⟨ze,fun eq => out (eq ▸ za)⟩,edge⟩

theorem trim_unique (clean : C.flatten.Nodup) (many : ∀ I ∈ C, 3 ≤ I.length)
    (a : Nat) :
    ∀ I ∈ trim a C, ∀ J ∈ trim a C, I ≠ J → I.length + J.length ≥ 5 := by
  intro I i J j ne
  have li := trim_many clean many a I i
  have lj := trim_many clean many a J j
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp j
  have neq : D ≠ E := fun eq => ne (congrArg (fun R => minus R [a]) eq)
  by_cases ad : a ∈ D
  · have out : a ∉ E := fun ae => neq (unique_group clean d e ad ae)
    have sub : E ⊆ minus E [a] := fun _ m =>
      mem_minus.mpr ⟨m,fun mem => out (List.mem_singleton.mp mem ▸ m)⟩
    have := (member_nd clean e).length_le_of_subset sub
    have := many E e
    omega
  have sub : D ⊆ minus D [a] := fun _ m =>
      mem_minus.mpr ⟨m,fun mem => ad (List.mem_singleton.mp mem ▸ m)⟩
  have := (member_nd clean d).length_le_of_subset sub
  have := many D d
  omega

theorem trim_regular {N : Neighbors} (reg : Regular N C) (many : Wide C) (a : Nat) :
    ∀ I ∈ trim a C, priv N I ≠ [] → Shared N I := by
  intro I i pos
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ pos
  obtain ⟨ud,one⟩ := mem_priv.mp m
  have pm : u ∈ priv N D := mem_priv.mpr ⟨(mem_minus.mp ud).1,one⟩
  obtain ⟨v,both⟩ := reg _ d (List.ne_nil_of_mem pm) (.inr many)
  exact ⟨v,fun _ h => both _ (mem_minus.mp h).1⟩

#print axioms trim_initial
#print axioms trim_regular

end HHW.ExactPairs.Rainbow
