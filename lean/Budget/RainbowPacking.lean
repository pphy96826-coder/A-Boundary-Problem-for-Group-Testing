import Budget.RainbowTrace
import Budget.RainbowContacts

/-!
# Packing the earlier groups in the terminal graph

Each early clique loses at most one member to the terminal independent
set. Its remaining members must stay together in a single terminal
group. If two such remainders fill that group, regularity of the early
contacts rules out the packing at equality.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)

variable {G K : Graph.Edges} {L A I J H : Labels} {C B : Groups} {q : Nat}

/-- Only a local portion of the hypotheses on the terminal graph is
    needed when every early group contains at least three vertices. -/
structure Packing (G : Graph.Edges) (L A : Labels) (C B : Groups) (q : Nat) : Prop where
  early : Scene G (contacts G L) L C
  simple : ∀ u, (neighbours u G).Nodup
  complete : ∀ I ∈ C, ∀ u ∈ I, ∀ v ∈ I, u ≠ v → v ∈ neighbours u G
  regular : Regular (contacts G L) C
  lower : ∀ I ∈ C, q ≤ I.length
  minimum : 3 ≤ q
  stable : Independent G A
  place : ∀ v ∈ C.flatten, v ∈ A ∨ v ∈ B.flatten
  gather : ∀ H ∈ B, ∀ v ∈ H, v ∈ C.flatten → ∀ u ∈ neighbours v G, u ∈ A ∨ u ∈ H
  bound : ∀ v ∈ B.flatten, v ∈ C.flatten → (contacts G A v).length ≤ 2
  cap : ∀ H ∈ B, H.length+2 ≤ 2*q

namespace Packing

variable (s : Packing G L A C B q)
include s

private theorem outer (m : I ∈ C) : I.length ≤ (minus I A).length + 1 := by
  have split := (List.filter_append_perm (fun y => decide (y ∈ A)) I).length_eq
  rw [List.length_append] at split
  change (meet I A).length+(minus I A).length=I.length at split
  by_cases empty : meet I A = []
  · rw [empty,List.length_nil] at split
    omega
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨ui,ua⟩ := mem_meet.mp mu
  have nd := member_nd (nodup_split s.early.data.clean).2.1 m
  have few := (meet_nd nd A).length_le_of_subset (l₂:=[u]) (by
    intro v mv
    obtain ⟨vi,va⟩ := mem_meet.mp mv
    exact List.mem_singleton.mpr (Classical.byContradiction
      (fun ne => s.stable _ va _ ua (s.complete _ m _ vi _ ui ne))))
  simp only [List.length_cons,List.length_nil] at few
  omega

private theorem locate (m : I ∈ C) : ∃ H ∈ B, minus I A ⊆ H := by
  have size := s.lower _ m
  have left := s.outer m
  have pos := s.minimum
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil (minus I A)
    (List.length_pos_iff.mp (by omega))
  obtain ⟨ui,ua⟩ := mem_minus.mp mu
  have ub := (s.place _ (group_mem m ui)).resolve_left ua
  obtain ⟨H,h,uh⟩ := List.mem_flatten.mp ub
  refine ⟨H,h,?_⟩
  intro v mv
  obtain ⟨vi,va⟩ := mem_minus.mp mv
  by_cases uv : u=v
  · exact uv ▸ uh
  exact (s.gather _ h _ uh (group_mem m ui) _ (s.complete _ m _ ui _ vi uv)).resolve_left va

/-- If one of the early groups has lost a vertex, the terminal group
    containing its remainder must contain an earlier label. -/
theorem needs_label (i : I ∈ C) (h : H ∈ B) (inc : minus I A ⊆ H)
    (lost : (minus I A).length < I.length) (full : H ⊆ C.flatten) : False := by
  have initial := nodup_split s.early.data.clean
  have nd := member_nd initial.2.1 i
  have moved : ∃ z ∈ I, z ∈ A := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt lost (nd.length_le_of_subset
      (fun z m => mem_minus.mpr ⟨m,fun a => no ⟨z,m,a⟩⟩))
  obtain ⟨z,zi,za⟩ := moved
  have size := s.lower _ i
  have left := s.outer i
  have pos := s.minimum
  obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil (minus I A)
    (List.length_pos_iff.mp (by omega))
  obtain ⟨vi,va⟩ := mem_minus.mp vm
  have vz : v ≠ z := fun eq => va (eq.symm ▸ za)
  have localA : contacts G L v ⊆ A := by
    intro u m
    obtain ⟨adj,ul⟩ := mem_contacts.mp m
    exact (s.gather _ h _ (inc vm) (group_mem i vi) _ adj).resolve_right (fun a => initial.2.2 _ ul (full a))
  have zn : z ∉ contacts G L v :=
    fun m => initial.2.2 _ (mem_contacts.mp m).2 (group_mem i zi)
  have sub : z :: contacts G L v ⊆ contacts G A v :=
    List.cons_subset.mpr ⟨mem_contacts.mpr ⟨s.complete _ i _ vi _ zi vz,za⟩,
      fun _ m => mem_contacts.mpr ⟨(mem_contacts.mp m).1,localA m⟩⟩
  have le := (List.nodup_cons.mpr ⟨zn,List.Pairwise.filter _ (s.simple v)⟩).length_le_of_subset sub
  have small := s.bound _ (group_mem h (inc vm)) (group_mem i vi)
  rw [List.length_cons] at le
  have one : ∃ a, contacts G L v = [a] := by
    rcases s.early.data.shape v (group_mem i vi) with single | ⟨a,b,eq⟩
    · exact single
    · simp [eq] at le
      omega
  have privateV : v ∈ priv (contacts G L) I := mem_priv.mpr ⟨vi,one⟩
  have wide : Wide C := fun _ m => Nat.le_trans pos (s.lower _ m)
  obtain ⟨a,common⟩ := s.regular _ i (List.ne_nil_of_mem privateV) (.inr wide)
  exact s.stable _ za _ (localA (common _ vi)) (mem_contacts.mp (common _ zi)).1

private theorem disjoint (i : I ∈ C) (j : J ∈ C) (diff : I ≠ J)
    (h : H ∈ B) (u : minus I A ⊆ H) (v : minus J A ⊆ H) : False := by
  have nd := (nodup_split s.early.data.clean).2.1
  have dis : Avoid (minus I A) (minus J A) :=
    fun _ x y => diff (unique_group nd i j (mem_minus.mp x).1 (mem_minus.mp y).1)
  have clean := dis.nd (List.Pairwise.filter _ (member_nd nd i))
    (List.Pairwise.filter _ (member_nd nd j))
  have sub : (minus I A ++ minus J A) ⊆ H :=
    fun _ m => (List.mem_append.mp m).elim (fun a => u a) (fun b => v b)
  have low := clean.length_le_of_subset sub
  have cap := s.cap H h
  have si := s.lower _ i
  have sj := s.lower _ j
  have li := s.outer i
  have lj := s.outer j
  rw [List.length_append] at low
  have fill := filled clean sub (by rw [List.length_append]; omega)
  apply s.needs_label i h u (by omega)
  intro x m
  rcases List.mem_append.mp (fill m) with a | b
  · exact group_mem i (mem_minus.mp a).1
  exact group_mem j (mem_minus.mp b).1

/-- Each early group requires a different terminal group. -/
theorem length : C.length ≤ B.length := by
  classical
  let f := fun I : Labels => if m : I ∈ C then Classical.choose (s.locate m) else []
  have spec (I : Labels) (m : I ∈ C) : f I ∈ B ∧ minus I A ⊆ f I := by
    simp only [f,dif_pos m]
    exact Classical.choose_spec (s.locate m)
  have nd : (C.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ s.early.data.nodup
    intro I J i j ne eq
    exact s.disjoint i j ne (spec I i).1 (spec I i).2 (eq.symm ▸ (spec J j).2)
  have le := nd.length_le_of_subset (l₂:=B) (by
    intro H m
    obtain ⟨I,i,rfl⟩ := List.mem_map.mp m
    exact (spec I i).1)
  simpa using le

end Packing

#print axioms Packing.length

end HHW.ExactPairs.Rainbow
