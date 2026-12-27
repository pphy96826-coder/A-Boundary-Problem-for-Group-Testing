import Budget.RainbowTrace
import Budget.RainbowExtract

/-!
# Local conditions forcing both partners in a merged terminal group

For a pair of earlier groups I,J, one terminal group H has room for
at most |I|+|J|-1 members. Some earlier vertices can have three or
more contacts. Only the existence of a contact is required until the
last incidence comparison, which forces a private vertex.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)

variable {G K : Graph.Edges} {L A I J H : Labels} {C B : Groups} {q : Nat}
    {u v : Nat}

structure Alignment (G : Graph.Edges) (L A : Labels) (C B : Groups) : Prop where
  early : Initial G L C
  simple : ∀ u, (neighbours u G).Nodup
  complete : ∀ I ∈ C, ∀ u ∈ I, ∀ v ∈ I, u ≠ v → v ∈ neighbours u G
  live : ∀ u ∈ C.flatten, 1 ≤ (contacts G L u).length
  stable : Independent G A
  gather : ∀ H ∈ B, ∀ v ∈ H, ∀ u ∈ L++C.flatten, u ∈ neighbours v G → u ∈ A ∨ u ∈ H
  bound : ∀ v ∈ B.flatten, (contacts G A v).length ≤ 2
  clean : B.flatten.Nodup
  disjoint : Avoid A B.flatten

namespace Alignment

theorem of_late
    (early : Initial G L C)
    (late : Scene K (contacts K A) A B)
    (simple : ∀ u, (neighbours u G).Nodup)
    (complete : ∀ I ∈ C, ∀ u ∈ I, ∀ v ∈ I, u ≠ v → v ∈ neighbours u G)
    (live : ∀ u ∈ C.flatten, 1 ≤ (contacts G L u).length)
    (cover : L++C.flatten ⊆ A++B.flatten)
    (old : ∀ u v, v ∈ neighbours u G → v ∈ neighbours u K) :
    Alignment G L A C B := by
  refine ⟨early,simple,complete,live,fun _ m _ a e => late.labels _ m _ a (old _ _ e),?_,?_,
    (nodup_split late.data.clean).2.1,(nodup_split late.data.clean).2.2⟩
  · intro H h v vh u m adj
    rcases List.mem_append.mp (cover m) with a | b
    · exact .inl a
    obtain ⟨J,j,uj⟩ := List.mem_flatten.mp b
    by_cases eq : J=H
    · exact .inr (eq ▸ uj)
    exact False.elim (late.apart _ j _ h eq _ uj _ vh (adj_symm (old _ _ adj)))
  intro v vm
  have nd : (contacts G A v).Nodup := List.Pairwise.filter _ (simple v)
  have sub : contacts G A v ⊆ contacts K A v := fun _ m =>
    mem_contacts.mpr ⟨old _ _ (mem_contacts.mp m).1,(mem_contacts.mp m).2⟩
  have le := nd.length_le_of_subset sub
  rcases late.data.shape v vm with ⟨u,eq⟩ | ⟨u,w,eq⟩
  · simp [eq] at le
    omega
  · simpa [eq] using le

variable (s : Alignment G L A C B)
include s

theorem outer (m : I ∈ C) : I.length ≤ (minus I A).length + 1 := by
  have split := (List.filter_append_perm (fun y => decide (y ∈ A)) I).length_eq
  rw [List.length_append] at split
  change (meet I A).length+(minus I A).length=I.length at split
  by_cases empty : meet I A = []
  · rw [empty,List.length_nil] at split
    omega
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨ui,ua⟩ := mem_meet.mp mu
  have nd := member_nd (nodup_split s.early.clean).2.1 m
  have few := (meet_nd nd A).length_le_of_subset (l₂:=[u]) (by
    intro v mv
    obtain ⟨vi,va⟩ := mem_meet.mp mv
    exact List.mem_singleton.mpr (Classical.byContradiction
      (fun ne => s.stable _ va _ ua (s.complete _ m _ vi _ ui ne))))
  simp only [List.length_cons,List.length_nil] at few
  omega

theorem together (i : I ∈ C) (h : H ∈ B) (ui : u ∈ I) (uh : u ∈ H) :
    minus I A ⊆ H := by
  intro v mv
  obtain ⟨vi,va⟩ := mem_minus.mp mv
  by_cases uv : u=v
  · exact uv ▸ uh
  exact (s.gather _ h _ uh _ (List.mem_append_right _ (group_mem i vi))
    (s.complete _ i _ ui _ vi uv)).resolve_left va

/-- If all the earlier contacts of a representative are retained, a
    moved clique mate leaves room for just one of those contacts. -/
theorem single (i : I ∈ C) (h : H ∈ B) (vi : v ∈ I) (vh : v ∈ H)
    (full : H ⊆ C.flatten) (lost : (minus I A).length < I.length) :
    ∃ a ∈ A, contacts G L v = [a] ∧ ∃ z ∈ I, z ∈ A := by
  have initial := nodup_split s.early.clean
  have nd := member_nd initial.2.1 i
  have moved : ∃ z ∈ I, z ∈ A := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt lost (nd.length_le_of_subset
      (fun z m => mem_minus.mpr ⟨m,fun a => no ⟨z,m,a⟩⟩))
  obtain ⟨z,zi,za⟩ := moved
  have vz : v ≠ z := fun eq => s.disjoint _ (eq.symm ▸ za) (group_mem h vh)
  have localA : contacts G L v ⊆ A := by
    intro x m
    obtain ⟨adj,xl⟩ := mem_contacts.mp m
    exact (s.gather _ h _ vh _ (List.mem_append_left _ xl) adj).resolve_right
      (fun a => initial.2.2 _ xl (full a))
  have zn : z ∉ contacts G L v :=
    fun m => initial.2.2 _ (mem_contacts.mp m).2 (group_mem i zi)
  have sub : z :: contacts G L v ⊆ contacts G A v :=
    List.cons_subset.mpr ⟨mem_contacts.mpr ⟨s.complete _ i _ vi _ zi vz,za⟩,
      fun _ m => mem_contacts.mpr ⟨(mem_contacts.mp m).1,localA m⟩⟩
  have le := (List.nodup_cons.mpr ⟨zn,List.Pairwise.filter _ (s.simple v)⟩).length_le_of_subset sub
  have small := s.bound _ (group_mem h vh)
  rw [List.length_cons] at le
  have pos := s.live _ (group_mem i vi)
  have one : ∃ a, contacts G L v = [a] := List.length_eq_one_iff.mp (by omega)
  obtain ⟨a,eq⟩ := one
  exact ⟨a,localA (by simp [eq]),eq,z,zi,za⟩

theorem merge_or (h : H ∈ B)
    (cap : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → H.length+1 ≤ I.length+J.length)
    (regular : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → H.length+1 = I.length+J.length →
      priv (contacts G L) J ≠ [] → Shared (contacts G L) J ∨
      ∀ u ∈ I, ∀ v ∈ J, ∃ z ∈ contacts G L u, z ∈ contacts G L v) :
    Merge G L A C H := by
  intro u uh ue v vh ve ne no
  obtain ⟨I,i,ui⟩ := List.mem_flatten.mp ue
  obtain ⟨J,j,vj⟩ := List.mem_flatten.mp ve
  have diff : I ≠ J := fun eq => no (s.complete _ i _ ui _ (eq.symm ▸ vj) ne)
  have nd := (nodup_split s.early.clean).2.1
  have dis : Avoid (minus I A) (minus J A) :=
    fun _ x y => diff (unique_group nd i j (mem_minus.mp x).1 (mem_minus.mp y).1)
  have clean := dis.nd (List.Pairwise.filter _ (member_nd nd i))
    (List.Pairwise.filter _ (member_nd nd j))
  have sub : (minus I A ++ minus J A) ⊆ H := fun _ m =>
    (List.mem_append.mp m).elim (fun a => s.together i h ui uh a) (fun b => s.together j h vj vh b)
  have orig : (minus I A ++ minus J A) ⊆ C.flatten := fun _ m =>
    (List.mem_append.mp m).elim (fun a => group_mem i (mem_minus.mp a).1)
      (fun b => group_mem j (mem_minus.mp b).1)
  have small := cap _ i _ j diff
  have li := s.outer i
  have lj := s.outer j
  constructor
  · have front : meet H L ⊆ L := fun _ m => (mem_meet.mp m).2
    have sep := (nodup_split s.early.clean).2.2.subset front orig
    have both := sep.nd (meet_nd (member_nd s.clean h) _) clean
    have fit := both.length_le_of_subset (l₂:=H) (fun _ m =>
      (List.mem_append.mp m).elim (fun a => (mem_meet.mp a).1) (fun b => sub b))
    rw [List.length_append,List.length_append] at fit
    change (meet H L).length ≤ 1
    omega
  by_cases moved : ∃ z ∈ I, z ∈ A
  · obtain ⟨z,zi,za⟩ := moved
    have uz : u ≠ z := fun eq => s.disjoint _ (eq.symm ▸ za) (group_mem h uh)
    exact ⟨z,za,group_mem i zi,s.complete _ i _ ui _ zi uz⟩
  have stay := (member_nd nd i).length_le_of_subset (l₂:=minus I A)
    (fun z m => mem_minus.mpr ⟨m,fun a => moved ⟨z,m,a⟩⟩)
  have low := clean.length_le_of_subset sub
  rw [List.length_append] at low
  have full : H ⊆ C.flatten :=
    (filled clean sub (by rw [List.length_append]; omega)).trans orig
  obtain ⟨a,aa,eq,z,zj,za⟩ := s.single j h vj vh full (by omega)
  have privV : v ∈ priv (contacts G L) J := mem_priv.mpr ⟨vj,a,eq⟩
  rcases regular _ i _ j diff (by omega) (List.ne_nil_of_mem privV) with ⟨x,common⟩ | link
  · have xa := List.mem_singleton.mp (eq ▸ (common _ vj) : x ∈ [a])
    exact False.elim (s.stable _ za _ (xa.symm ▸ aa) (mem_contacts.mp (common _ zj)).1)
  obtain ⟨x,xu,xz⟩ := link u ui z zj
  obtain ⟨adj,xl⟩ := mem_contacts.mp xu
  have xa := (s.gather _ h _ uh _ (List.mem_append_left _ xl) adj).resolve_right
    (fun xh => (nodup_split s.early.clean).2.2 _ xl (full xh))
  exact False.elim (s.stable _ za _ xa (mem_contacts.mp xz).1)

theorem merge (h : H ∈ B)
    (cap : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → H.length+1 ≤ I.length+J.length)
    (regular : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → H.length+1 = I.length+J.length →
      priv (contacts G L) J ≠ [] → Shared (contacts G L) J) :
    Merge G L A C H :=
  s.merge_or h cap (fun _ i _ j ne eq p => .inl (regular _ i _ j ne eq p))

theorem linked (h : H ∈ B) (small : H.length ≤ 4)
    (unique : ∀ I ∈ C, ∀ J ∈ C, I ≠ J → I.length+J.length ≥ 5)
    (link : ∀ I ∈ C, priv (contacts G L) I ≠ [] → Shared (contacts G L) I ∨
      ∃ D ∈ C, D ≠ I ∧ D.length=2 ∧
        ∀ u ∈ D, ∀ v ∈ I, ∃ z ∈ contacts G L u, z ∈ contacts G L v) :
    Merge G L A C H := by
  apply s.merge_or h (fun I i J j ne => by have := unique _ i _ j ne; omega)
  intro I i J j ne eq p
  rcases link _ j p with ok | ⟨D,d,dj,two,both⟩
  · exact .inl ok
  have low := unique _ d _ j dj
  have lo := s.early.many _ i
  have di : D=I := by
    apply Classical.byContradiction
    intro nope
    have := unique _ d _ i nope
    omega
  exact .inr (di ▸ both)

theorem balanced (h : H ∈ B) (hq : 2 ≤ q)
    (lower : ∀ I ∈ C, q ≤ I.length) (small : H.length + 1 ≤ 2*q)
    (regular : Regular (contacts G L) C) : Merge G L A C H := by
  apply s.merge h
  · intro I i J j _
    have := lower I i
    have := lower J j
    omega
  intro I i J j _ eq p
  apply regular J j p
  by_cases wide : 3 ≤ q
  · exact .inr (fun _ m => Nat.le_trans wide (lower _ m))
  have := lower I i
  have := lower J j
  exact .inl (by omega)

end Alignment

#print axioms Alignment.merge
#print axioms Alignment.linked
#print axioms Alignment.balanced

end HHW.ExactPairs.Rainbow
