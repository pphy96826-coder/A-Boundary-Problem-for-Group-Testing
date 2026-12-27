import Budget.RainbowTrim
import Budget.RainbowEquality
import Budget.RainbowPacking
import Budget.RainbowNearScene
import Budget.RainbowSaturation

/-!
# One exceptional terminal vertex

An exceptional vertex in the earlier complement can be omitted from
both clique partitions. If the exceptions occur only among earlier
labels, the shorter packing argument is available directly.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent degree total)

variable {n r d g h q p a : Nat} {G : Graph.Edges} {L A X T : Labels} {C B : Groups}

private theorem contact_pair (X : Labels) (two : X.length=2) : ∃ a b, X=[a,b] := by
  cases X with
  | nil => simp at two
  | cons a X =>
    rw [List.length_cons] at two
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by omega : X.length=1)
    exact ⟨a,b,rfl⟩

private theorem trim_sum (clean : C.flatten.Nodup) (many : ∀ I ∈ C, q ≤ I.length)
    (a : Nat) :
    ∀ I ∈ trim a C, ∀ J ∈ trim a C, I ≠ J → 2*q ≤ I.length + J.length + 1 := by
  intro I i J j ne
  obtain ⟨D,d,rfl⟩ := List.mem_map.mp i
  obtain ⟨E,e,rfl⟩ := List.mem_map.mp j
  have neq : D ≠ E := fun eq => ne (congrArg (fun R => minus R [a]) eq)
  have ld := many D d
  have le := many E e
  have sd := minus_add (member_nd clean d) [a]
  have se := minus_add (member_nd clean e) [a]
  simp only [List.length_cons,List.length_nil] at sd se
  by_cases ad : a ∈ D
  · have out : a ∉ E := fun ae => neq (unique_group clean d e ad ae)
    have sub : E ⊆ minus E [a] := fun _ m =>
      mem_minus.mpr ⟨m,fun mem => out (List.mem_singleton.mp mem ▸ m)⟩
    have := (member_nd clean e).length_le_of_subset sub
    omega
  have sub : D ⊆ minus D [a] := fun _ m =>
      mem_minus.mpr ⟨m,fun mem => ad (List.mem_singleton.mp mem ▸ m)⟩
  have := (member_nd clean d).length_le_of_subset sub
  omega

theorem Critical.cut_late (s : Critical n d h) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (f : Front s.G n g q L C)
    (l : Isolated n (g-1) s.K A X []) (flat : B.flatten.Perm X)
    (length : B.length=g-1)
    (large : ∀ H ∈ B, 3 ≤ H.length) (small : ∀ H ∈ B, H.length+2 ≤ 2*q)
    (ae : a ∈ C.flatten) (ax : a ∈ X)
    (upper : ∀ v ∈ X, v ≠ a → (contacts s.K A v).length ≤ 2)
    (sep : ∀ I ∈ B, ∀ J ∈ B, I ≠ J →
      ∀ u ∈ I, u ≠ a → ∀ v ∈ J, v ≠ a → v ∉ neighbours u s.K) : False := by
  have last := (List.Perm.append_left A flat).trans l.partition
  have clean := last.nodup_iff.mpr List.nodup_range
  have en := nodup_split f.scene.data.clean
  have wide : Wide C := fun _ m => Nat.le_trans hq (f.lower _ m)
  have early := trim_initial (a:=a) f.scene.data.clean wide f.scene.loopless f.scene.labels
    (fun _ i _ j ne _ ui _ _ vj _ => f.scene.apart _ i _ j ne _ ui _ vj)
  have late : Scene s.K (contacts s.K A) A (trim a B) := by
    refine ⟨⟨trim_clean clean a,trim_many (nodup_split clean).2.1 large a,?_⟩,
      l.loopless,l.labels,fun _ _ _ m => (mem_contacts.mp m).2,
      fun _ _ _ m e => mem_contacts.mpr ⟨e,m⟩,trim_apart sep⟩
    intro v m
    obtain ⟨vb,va⟩ := trim_mem.mp m
    have lo := l.at_least_two (flat.subset vb)
    have up := upper _ (flat.subset vb) va
    exact .inr (contact_pair _ (by omega))
  have retain : A ⊆ L++(trim a C).flatten := by
    intro v va
    rcases List.mem_append.mp (f.first.symm.subset (l.left va)) with m | m
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ (trim_mem.mpr ⟨m,fun eq => l.nd.2.2 _ (eq ▸ va) ax⟩)
  have sub : L++(trim a C).flatten ⊆ L++C.flatten :=
    append_sub (List.subset_append_left _ _) ((trim_sub a C).trans (List.subset_append_right _ _))
  have cover : L++(trim a C).flatten ⊆ A++(trim a B).flatten := by
    intro v m
    have va : v ≠ a := by
      rcases List.mem_append.mp m with u | u
      · exact fun eq => en.2.2 _ (eq ▸ u) ae
      exact (trim_mem.mp u).2
    rcases List.mem_append.mp (last.symm.subset (f.first.subset (sub m))) with u | u
    · exact List.mem_append_left _ u
    exact List.mem_append_right _ (trim_mem.mpr ⟨u,va⟩)
  have comp := trim_complete f.complete a
  have align := Alignment.of_late early late s.simpleG comp
    (fun _ m => f.live _ (trim_sub a C m)) cover s.old
  have together : ∀ H ∈ trim a B, Merge s.G L A (trim a C) H := by
    intro H mh
    obtain ⟨D,md,rfl⟩ := List.mem_map.mp mh
    have le := small _ md
    have smaller : (minus D [a]).length ≤ D.length :=
      List.length_filter_le _ _
    apply align.merge (List.mem_map.mpr ⟨D,md,rfl⟩)
    · intro I i J j ne
      have := trim_sum en.2.1 f.lower a _ i _ j ne
      omega
    exact fun _ _ _ j _ _ => trim_regular f.regular wide a _ j
  obtain ⟨t⟩ := s.bridge hg sz l early late (sub.trans f.first.subset) retain cover
    ((trim_sub a B).trans flat.subset) f.size ((trim_length a C).trans f.length)
    ((trim_length a B).trans length) comp together
  exact t.impossible

theorem Critical.clear_late (s : Critical n d h) (hg : 1 ≤ g)
    (hq : 3 ≤ q) (f : Front s.G n g q L C)
    (l : Isolated n (g-1) s.K A X []) (flat : B.flatten.Perm X)
    (length : B.length=g-1) (small : ∀ H ∈ B, H.length+2 ≤ 2*q)
    (upper : ∀ v ∈ X, v ∈ C.flatten → (contacts s.K A v).length ≤ 2)
    (sep : ∀ I ∈ B, ∀ J ∈ B, I ≠ J →
      ∀ u ∈ I, u ∈ C.flatten → ∀ v ∈ J, v ∉ neighbours u s.K) : False := by
  have last := (List.Perm.append_left A flat).trans l.partition
  have pack : Packing s.G L A C B q := by
    refine ⟨f.scene,s.simpleG,f.complete,f.regular,f.lower,hq,
      fun _ m _ a e => l.labels _ m _ a (s.old _ _ e),
      fun _ m => List.mem_append.mp (last.symm.subset
        (f.first.subset (List.mem_append_right _ m))),?_,?_,small⟩
    · intro I i u ui ue v uv
      have vr : v ∈ List.range n :=
        (Graph.adjacent.mp uv).elim (fun e => (s.domG _ _ e).2) (fun e => (s.domG _ _ e).1)
      rcases List.mem_append.mp (last.symm.subset vr) with a | b
      · exact .inl a
      obtain ⟨J,j,vj⟩ := List.mem_flatten.mp b
      exact .inr (by
        by_cases eq : I=J
        · exact eq.symm ▸ vj
        exact False.elim (sep _ i _ j eq _ ui ue _ vj (s.old _ _ uv)))
    intro v vm ve
    have nd : (contacts s.G A v).Nodup := List.Pairwise.filter _ (s.simpleG v)
    have sub : contacts s.G A v ⊆ contacts s.K A v := fun _ m =>
      mem_contacts.mpr ⟨s.old _ _ (mem_contacts.mp m).1,(mem_contacts.mp m).2⟩
    exact Nat.le_trans (nd.length_le_of_subset sub) (upper _ (flat.subset vm) ve)
  have le := pack.length
  have len := f.length
  omega

#print axioms Critical.cut_late
#print axioms Critical.clear_late

end HHW.ExactPairs.Rainbow
