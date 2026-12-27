import Budget.RainbowJointEnd

/-!
# When some terminal exceptions survive

A group of earlier replacements outside the terminal independent set
must occupy a single terminal group. A collision that fills that group
entirely is impossible if private vertices have a common contact.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)

variable {G : Graph.Edges} {L A I J H : Labels} {C B : Groups}

structure Seats (G : Graph.Edges) (L A : Labels) (C B : Groups) : Prop where
  early : Initial G L C
  simple : ∀ u, (neighbours u G).Nodup
  complete : ∀ I ∈ C, Near.Complete G I
  live : ∀ u ∈ C.flatten, 1 ≤ (contacts G L u).length
  stable : Independent G A
  cover : L++C.flatten ⊆ A++B.flatten
  clean : (A++B.flatten).Nodup
  gather : ∀ H ∈ B, ∀ v ∈ H, v ∈ C.flatten →
    ∀ u ∈ L++C.flatten, u ∈ neighbours v G → u ∈ A ∨ u ∈ H
  bound : ∀ v ∈ B.flatten, v ∈ C.flatten → (contacts G A v).length ≤ 2
  cap : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → ∀ H ∈ B, H.length+2 ≤ I.length+J.length
  common : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → ∀ H ∈ B, H.length+2=I.length+J.length →
    priv (contacts G L) I ≠ [] → Shared (contacts G L) I

namespace Seats

variable (s : Seats G L A C B)
include s

private theorem outer (i : I ∈ C) : I.length ≤ (minus I A).length+1 := by
  have ni := member_nd (nodup_split s.early.clean).2.1 i
  by_cases some : ∃ x ∈ I, x ∈ A
  · obtain ⟨x,m,a⟩ := some
    have sub : I ⊆ x::minus I A := by
      intro y my
      by_cases eq : y=x
      · exact List.mem_cons.mpr (.inl eq)
      exact .tail _ (mem_minus.mpr ⟨my,fun b => s.stable _ b _ a (s.complete _ i _ my _ m eq)⟩)
    exact ni.length_le_of_subset sub
  have sub : I ⊆ minus I A := fun y m => mem_minus.mpr ⟨m,fun a => some ⟨y,m,a⟩⟩
  exact Nat.le_succ_of_le (ni.length_le_of_subset sub)

private theorem locate (i : I ∈ C) : ∃ H ∈ B, minus I A ⊆ H := by
  have size := s.early.many _ i
  have left := s.outer i
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil (minus I A)
    (List.length_pos_iff.mp (by omega))
  obtain ⟨ui,ua⟩ := mem_minus.mp mu
  have ub := (List.mem_append.mp (s.cover (List.mem_append_right _ (group_mem i ui)))).resolve_left ua
  obtain ⟨H,h,uh⟩ := List.mem_flatten.mp ub
  refine ⟨H,h,?_⟩
  intro v mv
  obtain ⟨vi,va⟩ := mem_minus.mp mv
  by_cases uv : u=v
  · exact uv ▸ uh
  exact (s.gather _ h _ uh (group_mem i ui) _ (List.mem_append_right _ (group_mem i vi))
    (s.complete _ i _ ui _ vi uv)).resolve_left va

private theorem local_alignment (h : H ∈ B) (full : H ⊆ C.flatten) :
    Alignment G L A C [H] := by
  have sub : H ⊆ B.flatten := fun _ m => group_mem h m
  have clean := nodup_split s.clean
  refine ⟨s.early,s.simple,s.complete,s.live,s.stable,?_,?_,?_,?_⟩
  · intro X m v vm
    have eq := List.mem_singleton.mp m
    subst X
    exact s.gather _ h _ vm (full vm)
  · intro v vm
    have vh : v ∈ H := by simpa using vm
    exact s.bound _ (sub vh) (full vh)
  · simpa using member_nd clean.2.1 h
  simpa using clean.2.2.subset (List.Subset.refl _) sub

private theorem collision (i : I ∈ C) (j : J ∈ C) (diff : I ≠ J)
    (h : H ∈ B) (u : minus I A ⊆ H) (v : minus J A ⊆ H) : False := by
  have nd := (nodup_split s.early.clean).2.1
  have dis : Avoid (minus I A) (minus J A) :=
    fun _ x y => diff (unique_group nd i j (mem_minus.mp x).1 (mem_minus.mp y).1)
  have clean := dis.nd (List.Pairwise.filter _ (member_nd nd i))
    (List.Pairwise.filter _ (member_nd nd j))
  have sub : (minus I A ++ minus J A) ⊆ H :=
    fun _ m => (List.mem_append.mp m).elim (fun a => u a) (fun b => v b)
  have low := clean.length_le_of_subset sub
  have cap := s.cap _ i _ j diff H h
  have li := s.outer i
  have lj := s.outer j
  rw [List.length_append] at low
  have fill := filled clean sub (by rw [List.length_append]; omega)
  have full : H ⊆ C.flatten := by
    intro x m
    rcases List.mem_append.mp (fill m) with a | b
    · exact group_mem i (mem_minus.mp a).1
    exact group_mem j (mem_minus.mp b).1
  have align := s.local_alignment h full
  have many := s.early.many _ i
  obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil (minus I A) (List.length_pos_iff.mp (by omega))
  have xi := (mem_minus.mp xm).1
  obtain ⟨a,aa,eq,z,zi,za⟩ := align.single i (.head _) xi (u xm) full (by omega)
  have privX : x ∈ priv (contacts G L) I := mem_priv.mpr ⟨xi,a,eq⟩
  obtain ⟨y,both⟩ := s.common _ i _ j diff _ h (by omega) (List.ne_nil_of_mem privX)
  have ya := List.mem_singleton.mp (eq ▸ (both _ xi) : y ∈ [a])
  exact s.stable _ za _ (ya.symm ▸ aa) (mem_contacts.mp (both _ zi)).1

theorem length : C.length ≤ B.length := by
  classical
  let f := fun I : Labels => if m : I ∈ C then Classical.choose (s.locate m) else []
  have spec (I : Labels) (m : I ∈ C) : f I ∈ B ∧ minus I A ⊆ f I := by
    simp only [f,dif_pos m]
    exact Classical.choose_spec (s.locate m)
  have nd : (C.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ s.early.nodup
    intro I J i j ne eq
    exact s.collision i j ne (spec I i).1 (spec I i).2 (eq.symm ▸ (spec J j).2)
  have le := nd.length_le_of_subset (l₂:=B) (by
    intro H m
    obtain ⟨I,i,rfl⟩ := List.mem_map.mp m
    exact (spec I i).1)
  simpa using le

end Seats

#print axioms Seats.length

end HHW.ExactPairs.Rainbow
