import Budget.RainbowDeletion
import Budget.RainbowEquality

/-!
# Deleting a list of exceptions from two clique partitions

For two disjoint groups, a deleted label is counted at most once.
The deletion list itself may repeat a label.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)
open Stability (burden offset_bounds burden_one burden_two)

variable {G : Graph.Edges} {N : Neighbors} {L A I J H F : Labels}
    {C B : Groups} {u q a : Nat}

def dropSet (F : Labels) (C : Groups) := C.map (fun I => minus I F)

theorem dropSet_length (F : Labels) (C : Groups) : (dropSet F C).length=C.length :=
  List.length_map ..

theorem dropSet_flat (F : Labels) (C : Groups) :
    (dropSet F C).flatten = minus C.flatten F := by
  induction C with
  | nil => simp [dropSet,minus]
  | cons I C ih =>
    change (minus I F::dropSet F C).flatten = _
    rw [List.flatten_cons,List.flatten_cons,ih]
    exact (List.filter_append ..).symm

theorem dropSet_mem : u ∈ (dropSet F C).flatten ↔ u ∈ C.flatten ∧ u ∉ F := by
  rw [dropSet_flat,mem_minus]

theorem dropSet_sub (F : Labels) (C : Groups) : (dropSet F C).flatten ⊆ C.flatten :=
  fun _ m => (dropSet_mem.mp m).1

theorem dropSet_clean (clean : (L++C.flatten).Nodup) (F : Labels) :
    (L++(dropSet F C).flatten).Nodup := by
  obtain ⟨nl,nc,dis⟩ := nodup_split clean
  have sep := dis.subset (List.Subset.refl L) (dropSet_sub F C)
  exact sep.nd nl (by rw [dropSet_flat]; exact List.Pairwise.filter _ nc)

theorem dropSet_apart (sep : ∀ I ∈ C, ∀ J ∈ C, I ≠ J →
      ∀ u ∈ I, u ∉ F → ∀ v ∈ J, v ∉ F → v ∉ neighbours u G) :
    Near.Between G (dropSet F C) := by
  intro I i J j ne u ui v vj
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp j
  obtain ⟨ud,ua⟩ := mem_minus.mp ui
  obtain ⟨ve,va⟩ := mem_minus.mp vj
  exact sep D d E e (fun eq => ne (congrArg (fun R => minus R F) eq)) _ ud ua _ ve va

theorem dropSet_complete (complete : ∀ I ∈ C, Near.Complete G I)
    (F : Labels) : ∀ H ∈ dropSet F C, Near.Complete G H := by
  intro H h u uh v vh ne
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp h
  exact complete _ i _ (mem_minus.mp uh).1 _ (mem_minus.mp vh).1 ne

theorem dropSet_personal (reg : ∀ I ∈ C, priv N I ≠ [] → Shared N I) (F : Labels) :
    ∀ I ∈ dropSet F C, priv N I ≠ [] → Shared N I := by
  intro I i pos
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ pos
  obtain ⟨ud,one⟩ := mem_priv.mp m
  have pm : u ∈ priv N D := mem_priv.mpr ⟨(mem_minus.mp ud).1,one⟩
  obtain ⟨v,both⟩ := reg _ d (List.ne_nil_of_mem pm)
  exact ⟨v,fun _ h => both _ (mem_minus.mp h).1⟩

theorem dropSet_two (nd : C.flatten.Nodup) (i : I ∈ C) (j : J ∈ C)
    (diff : I ≠ J) (F : Labels) :
    I.length + J.length ≤ (minus I F).length + (minus J F).length + F.length := by
  have dis : Avoid I J := fun _ x y => diff (unique_group nd i j x y)
  have both := dis.nd (member_nd nd i) (member_nd nd j)
  have le := minus_add both F
  rw [List.length_append,show minus (I++J) F = minus I F ++ minus J F
      from List.filter_append I J,List.length_append] at le
  exact le

theorem dropSet_limits (nd : C.flatten.Nodup) (F : Labels) (q : Nat)
    (m : H ∈ dropSet F C) :
    2*q ≤ 2*H.length + 2*F.length + burden q C ∧
    2*H.length ≤ 2*q + 2 + burden q C := by
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp m
  have loss := minus_add (member_nd nd i) F
  have sub : (minus I F).length ≤ I.length := List.length_filter_le _ _
  have := burden_one i q
  have := offset_bounds I.length q
  omega

structure Spread (C : Groups) (q a : Nat) : Prop where
  lower : ∀ I ∈ C, q ≤ I.length+a
  sum : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → 2*q ≤ I.length + J.length + a

theorem spread_after (nd : C.flatten.Nodup)
    (bound : 2*F.length + burden q C ≤ 2*a) : Spread (dropSet F C) q a := by
  constructor
  · intro H m
    have := dropSet_limits nd F q m
    omega
  intro D d E e diff
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp d
  obtain ⟨J,j,rfl⟩ := List.mem_map.mp e
  have ne : I ≠ J := fun eq => diff (congrArg (fun R => minus R F) eq)
  have loss := dropSet_two nd i j ne F
  have := burden_two i j ne q
  have := offset_bounds I.length q
  have := offset_bounds J.length q
  omega

theorem Spread.more (s : Spread C q a) (nd : C.flatten.Nodup) (F : Labels) :
    Spread (dropSet F C) q (a+F.length) := by
  constructor
  · intro D m
    obtain ⟨I,i,rfl⟩ := List.mem_map.mp m
    have := s.lower _ i
    have := minus_add (member_nd nd i) F
    omega
  intro D d E e diff
  obtain ⟨I,i,rfl⟩ := List.mem_map.mp d
  obtain ⟨J,j,rfl⟩ := List.mem_map.mp e
  have ne : I ≠ J := fun eq => diff (congrArg (fun R => minus R F) eq)
  have := s.sum _ i _ j ne
  have := dropSet_two nd i j ne F
  omega

#print axioms spread_after
#print axioms Spread.more

end HHW.ExactPairs.Rainbow
