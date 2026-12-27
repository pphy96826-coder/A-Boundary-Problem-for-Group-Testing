import Budget.RainbowNearScene

/-!
# Merging large earlier cliques

No separation between the earlier cliques is needed in this count.
If one terminal block meets two cliques whose combined size exceeds
its capacity by at least two, each clique has lost a vertex to the
terminal independent set and no earlier label remains in the block.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {G K : Graph.Edges} {L A I H : Labels} {C B : Groups} {q u : Nat}

private theorem leftover (stable : Independent G A) (nd : I.Nodup)
    (full : Near.Complete G I) : I.length ≤ (minus I A).length+1 := by
  by_cases some : ∃ x ∈ I, x ∈ A
  · obtain ⟨x,m,a⟩ := some
    have sub : I ⊆ x::minus I A := by
      intro y my
      by_cases eq : y=x
      · exact List.mem_cons.mpr (.inl eq)
      exact .tail _ (mem_minus.mpr ⟨my,fun b => stable _ b _ a (full _ my _ m eq)⟩)
    exact nd.length_le_of_subset sub
  have sub : I ⊆ minus I A := fun y m => mem_minus.mpr ⟨m,fun a => some ⟨y,m,a⟩⟩
  exact Nat.le_succ_of_le (nd.length_le_of_subset sub)

private theorem gather (late : Scene K (contacts K A) A B)
    (old : ∀ u v, v ∈ neighbours u G → v ∈ neighbours u K)
    (cover : C.flatten ⊆ A++B.flatten) (complete : Near.Complete G I)
    (i : I ∈ C) (h : H ∈ B) (ui : u ∈ I) (uh : u ∈ H) :
    minus I A ⊆ H := by
  intro v mv
  obtain ⟨vi,va⟩ := mem_minus.mp mv
  obtain ⟨D,d,vd⟩ := List.mem_flatten.mp
    ((List.mem_append.mp (cover (group_mem i vi))).resolve_left va)
  by_cases eq : D=H
  · exact eq ▸ vd
  by_cases uv : u=v
  · exact uv ▸ uh
  exact False.elim (late.apart _ h _ d (Ne.symm eq) _ uh _ vd
    (old _ _ (complete _ ui _ vi uv)))

theorem merge_wide (clean : (L++C.flatten).Nodup)
    (late : Scene K (contacts K A) A B)
    (old : ∀ u v, v ∈ neighbours u G → v ∈ neighbours u K)
    (cover : C.flatten ⊆ A++B.flatten)
    (complete : ∀ I ∈ C, Near.Complete G I)
    (low : ∀ I ∈ C, q ≤ I.length) (h : H ∈ B) (cap : H.length+2 ≤ 2*q) :
    Merge G L A C H := by
  intro u uh ue v vh ve ne no
  obtain ⟨I,i,ui⟩ := List.mem_flatten.mp ue
  obtain ⟨J,j,vj⟩ := List.mem_flatten.mp ve
  have diff : I ≠ J := fun e => no (complete _ i _ ui _ (e.symm ▸ vj) ne)
  have stable : Independent G A :=
    fun _ m _ a e => late.labels _ m _ a (old _ _ e)
  obtain ⟨_,nd,sep⟩ := nodup_split clean
  have ni := member_nd nd i
  have nj := member_nd nd j
  have li := leftover stable ni (complete _ i)
  have lj := leftover stable nj (complete _ j)
  have il := low I i
  have jl := low J j
  have dis : Avoid (minus I A) (minus J A) :=
    fun _ x y => diff (unique_group nd i j (mem_minus.mp x).1 (mem_minus.mp y).1)
  have both := dis.nd (List.Pairwise.filter _ ni) (List.Pairwise.filter _ nj)
  have sub : (minus I A ++ minus J A) ⊆ H := fun _ m =>
    (List.mem_append.mp m).elim
      (fun a => gather late old cover (complete _ i) i h ui uh a)
      (fun b => gather late old cover (complete _ j) j h vj vh b)
  have orig : (minus I A ++ minus J A) ⊆ C.flatten := fun _ m =>
    (List.mem_append.mp m).elim (fun a => group_mem i (mem_minus.mp a).1)
      (fun b => group_mem j (mem_minus.mp b).1)
  have le := both.length_le_of_subset sub
  rw [List.length_append] at le
  have full : H ⊆ C.flatten :=
    (filled both sub (by rw [List.length_append]; omega)).trans orig
  have empty : meet H L = [] := by
    apply Classical.byContradiction
    intro some
    obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨zh,zl⟩ := mem_meet.mp mz
    exact sep _ zl (full zh)
  refine ⟨by change (meet H L).length ≤ 1; simp [empty],?_⟩
  by_cases moved : ∃ z ∈ I, z ∈ A
  · obtain ⟨z,zi,za⟩ := moved
    have vz : u ≠ z :=
      fun eq => (nodup_split late.data.clean).2.2 _ (eq.symm ▸ za) (group_mem h uh)
    exact ⟨z,za,group_mem i zi,complete _ i _ ui _ zi vz⟩
  have stay := ni.length_le_of_subset (l₂:=minus I A)
    (fun z m => mem_minus.mpr ⟨m,fun a => moved ⟨z,m,a⟩⟩)
  omega

#print axioms merge_wide

end HHW.ExactPairs.Rainbow
