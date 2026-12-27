import Budget.RainbowTrace

/-!
# The unique terminal clique containing two representatives
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {n g i j : Nat} {L X Y Z H J : Labels}
  {C U V : Groups} {t : Transition n g}

theorem Transition.same_clique (t : Transition n g)
    (m : H ∈ t.B) (a : i ∈ H) (b : j ∈ t.B.flatten)
    (e : j ∈ neighbours i t.K) : j ∈ H := by
  obtain ⟨K,h,q⟩ := List.mem_flatten.mp b
  by_cases eq : H=K
  · exact eq.symm ▸ q
  exact False.elim (t.late.apart _ m _ h eq _ a _ q e)

theorem Transition.same_initial (t : Transition n g)
    (m : H ∈ t.C) (a : i ∈ H) (b : j ∈ t.C.flatten)
    (e : j ∈ neighbours i t.G) : j ∈ H := by
  obtain ⟨K,h,q⟩ := List.mem_flatten.mp b
  by_cases eq : H=K
  · exact eq.symm ▸ q
  exact False.elim (t.early.apart _ m _ h eq _ a _ q e)

theorem subset_flat {U V : Groups} (h : U ⊆ V) : U.flatten ⊆ V.flatten := by
  intro i m
  obtain ⟨H,j,k⟩ := List.mem_flatten.mp m
  exact group_mem (h j) k

theorem Transition.same_side (t : Transition n g)
    (sub : U ⊆ t.B) (a : i ∈ U.flatten) (b : j ∈ t.B.flatten)
    (e : j ∈ neighbours i t.K) : j ∈ U.flatten := by
  obtain ⟨H,m,y⟩ := List.mem_flatten.mp a
  exact group_mem m (t.same_clique (sub m) y b e)

namespace Trace

variable (w : Trace t)

theorem fill (m : H ∈ t.B) : 1 ≤ (meet H w.W).length := by
  apply Nat.le_of_not_gt
  intro none
  have no (v : Nat) (mv : v ∈ H) : v ∉ w.W := by
    intro mem
    have pos := List.length_pos_of_mem (mem_meet.mpr ⟨mv,mem⟩)
    omega
  have size := t.late.data.many H m
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by omega))
  have ind : Independent t.G (u::w.W) := by
    apply Graph.Independent.cons t.early.loopless w.stable
    intro v mv e
    exact no _ (t.same_clique m mu (w.later mv) (t.old _ _ e)) mv
  have sub := List.cons_subset.mpr ⟨t.late_out (group_mem m mu),w.earlier.trans t.early_out⟩
  obtain ⟨_,hx,hy⟩ := t.forced _ (List.nodup_cons.mpr ⟨no _ mu,w.clean⟩) sub ind
    (by simp [w.width])
  have eq (x : Nat) (l : x ∈ t.L) (a : x ∈ u::w.W) : x=u :=
    (List.mem_cons.mp a).resolve_right (fun b => t.initial.2.2 _ l (w.earlier b))
  exact t.sep ((eq _ t.critical.1 hx).trans (eq _ t.critical.2 hy).symm)

theorem load (sub : U ⊆ t.B) : U.length ≤ (meet U.flatten w.W).length := by
  induction U with
  | nil => simp
  | cons H U ih =>
    obtain ⟨m,q⟩ := List.cons_subset.mp sub
    have first := w.fill m
    have tail := ih q
    rw [List.length_cons,List.flatten_cons,meet_append,List.length_append]
    omega

theorem merged : ∃ H ∈ t.B, 2 ≤ (meet H w.W).length := by
  apply Classical.byContradiction
  intro bad
  have le (U : Groups) (sub : U ⊆ t.B) :
      (meet U.flatten w.W).length ≤ U.length := by
    induction U with
    | nil => simp [meet]
    | cons H U ih =>
      obtain ⟨m,q⟩ := List.cons_subset.mp sub
      have first : (meet H w.W).length < 2 := Nat.lt_of_not_ge (fun p => bad ⟨_,m,p⟩)
      have tail := ih q
      rw [List.length_cons,List.flatten_cons,meet_append,List.length_append]
      omega
  have h := le t.B (List.Subset.refl _)
  rw [meet_size t.terminal.2.1 w.clean w.later,w.width] at h
  have full := t.lastColors
  omega

end Trace

theorem Hierarchy.focus {E : Labels → Nat → Nat → Prop} (tree : Hierarchy E L C)
    (here : H ∈ C) :
    ∃ (l r o : Labels) (a b c : Groups),
      L.Perm ((l++r)++o) ∧ C.Perm ((H::(a++b))++c) ∧
      (∀ u v, E H u v → (u ∈ l ∧ v ∈ r) ∨ (u ∈ r ∧ v ∈ l)) ∧
      Hierarchy E l a ∧ Hierarchy E r b := by
  induction tree with
  | leaf u => simp at here
  | @node L C J x y p q lp cp cut tl tr ihl ihr =>
    rcases List.mem_cons.mp (cp.subset here) with head | tail
    · subst J
      exact ⟨x,y,[],p,q,[],by simpa using lp,by simpa using cp,cut,tl,tr⟩
    rcases List.mem_append.mp tail with m | m
    · obtain ⟨l,r,o,a,b,c,labels,colors,e,u,v⟩ := ihl m
      refine ⟨l,r,o++y,a,b,c++J::q,?_,?_,e,u,v⟩
      · simpa only [List.append_assoc] using lp.trans (labels.append_right y)
      have mid : (J::(p++q)).Perm (((H::(a++b))++c) ++ J::q) := by
        have w := List.Perm.cons J (colors.append_right q)
        exact w.trans List.perm_middle.symm
      simpa only [List.append_assoc] using cp.trans mid
    obtain ⟨l,r,o,a,b,c,labels,colors,e,u,v⟩ := ihr m
    refine ⟨l,r,o++x,a,b,c++J::p,?_,?_,e,u,v⟩
    · simpa only [List.append_assoc] using
        (lp.trans List.perm_append_comm).trans (labels.append_right x)
    have mid : (J::(q++p)).Perm (((H::(a++b))++c) ++ J::p) :=
      (List.Perm.cons J (colors.append_right p)).trans List.perm_middle.symm
    simpa only [List.append_assoc] using
      (cp.trans (List.Perm.cons J List.perm_append_comm)).trans mid

/-- The two children of a designated terminal color and the rest of
    the hierarchy. -/
structure Fork (t : Transition n g) (H : Labels) where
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

private theorem double (t : Transition n g) (y : Nat) (m : y ∈ t.B.flatten) :
    ∃ u v, t.M y=[u,v] := by
  rcases t.late.data.shape y m with ⟨u,e⟩ | h
  · have z := t.pair y m
    simp [e] at z
  exact h

theorem Transition.focus (t : Transition n g) (here : H ∈ t.B) : Nonempty (Fork t H) := by
  obtain ⟨x,_,tree⟩ := t.terminal_tree
  obtain ⟨l,r,o,a,b,c,labels,colors,cut,tl,tr⟩ := tree.focus here
  have edge {D : Labels} (m : D ∈ t.B) {y : Nat} (d : y ∈ D) :
      ∃ u v, Edges x t.M D u v ∧ t.M y=[u,v] := by
    obtain ⟨u,v,e⟩ := double t _ (group_mem m d)
    exact ⟨u,v,⟨y,d,.inl e⟩,e⟩
  have close {U : Groups} {V : Labels} (tr : Hierarchy (Edges x t.M) V U)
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

end HHW.ExactPairs.Rainbow
