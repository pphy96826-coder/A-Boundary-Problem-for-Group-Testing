import Budget.RainbowPanel

/-! # The two terminal subtrees immediately below a specified color -/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (neighbours)

variable {n g : Nat} {H : Labels}

/-- The two children of a designated terminal color and the rest of
    the hierarchy. -/
structure Fork (t : Frame n g) (H : Labels) where
  left : Labels
  right : Labels
  out : Labels
  a : Groups
  b : Groups
  c : Groups
  labels : t.A.Perm ((left++right)++out)
  colors : t.B.Perm ((H::(a++b))++c)
  lenL : a.length+1=left.length
  lenR : b.length+1=right.length
  closeL : Contacts t.K a.flatten t.A left
  closeR : Contacts t.K b.flatten t.A right
  split : ∀ z ∈ H, ∀ u ∈ t.A, u ∈ neighbours z t.K →
    ∀ v ∈ t.A, v ∈ neighbours z t.K → u ≠ v →
      (u ∈ left ∧ v ∈ right) ∨ (u ∈ right ∧ v ∈ left)
  closeH : Contacts t.K H t.A (left++right)

private theorem double (t : Frame n g) (y : Nat) (m : y ∈ t.B.flatten) :
    ∃ u v, (contacts t.K t.A) y=[u,v] := by
  rcases t.late.data.shape y m with ⟨u,e⟩ | h
  · have z := t.pair y m
    simp [e] at z
  exact h

theorem Frame.focus (t : Frame n g) (here : H ∈ t.B) : Nonempty (Fork t H) := by
  obtain ⟨x,_,tree⟩ := t.terminal_tree
  obtain ⟨l,r,o,a,b,c,labels,colors,cut,tl,tr⟩ := tree.focus here
  have edge {D : Labels} (m : D ∈ t.B) {y : Nat} (d : y ∈ D) :
      ∃ u v, Edges x (contacts t.K t.A) D u v ∧ (contacts t.K t.A) y=[u,v] := by
    obtain ⟨u,v,e⟩ := double t _ (group_mem m d)
    exact ⟨u,v,⟨y,d,.inl e⟩,e⟩
  have close {U : Groups} {V : Labels} (tr : Hierarchy (Edges x (contacts t.K t.A)) V U)
      (inc : U ⊆ t.B) : Contacts t.K U.flatten t.A V := by
    intro y my u mu e
    obtain ⟨D,d,yd⟩ := List.mem_flatten.mp my
    obtain ⟨p,q,pq,eq⟩ := edge (inc d) yd
    obtain ⟨i,j⟩ := tr.bound D d _ _ pq
    have v := t.late.incident _ (group_mem (inc d) yd) _ mu e
    simp [eq] at v
    rcases v with rfl | rfl <;> assumption
  have sub : a++b ⊆ t.B := fun _ m =>
    colors.symm.subset (List.mem_append_left _ (.tail _ m))
  refine ⟨⟨l,r,o,a,b,c,labels,colors,tl.size,tr.size,
    close tl ((List.subset_append_left _ _).trans sub),
    close tr ((List.subset_append_right _ _).trans sub),?_,?_⟩⟩
  · intro z mz u mu eu v mv ev ne
    obtain ⟨p,q,pq,eq⟩ := edge here mz
    have u1 := t.late.incident _ (group_mem here mz) _ mu eu
    have v1 := t.late.incident _ (group_mem here mz) _ mv ev
    simp [eq] at u1 v1
    have t := cut p q pq
    grind
  intro z mz u mu e
  obtain ⟨p,q,pq,eq⟩ := edge here mz
  have u1 := t.late.incident _ (group_mem here mz) _ mu e
  simp [eq] at u1
  have t := cut p q pq
  simp only [List.mem_append]
  grind

end HHW.ExactPairs.Rainbow.Terminal
