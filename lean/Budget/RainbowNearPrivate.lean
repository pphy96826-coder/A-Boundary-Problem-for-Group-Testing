import Budget.RainbowBudget

/-!
# A private color without a common neighbor forces an interior pair

The nonroot side at a private color must have weight at most one at
equality. In the two-leaf case, every member of the interior pair
sees both leaves. At least one of these leaves is an actual contact
of each member of the original color.
-/

namespace HHW.ExactPairs.Rainbow

variable {N : Neighbors} {x : Nat} {H D L M V : Labels} {A B C : Groups}

def Linked (N : Neighbors) (C : Groups) :=
  ∀ H ∈ C, priv N H ≠ [] → Shared N H ∨
    ∃ D ∈ C, D ≠ H ∧ D.length=2 ∧ ∀ u ∈ D, ∀ v ∈ H, ∃ z ∈ N u, z ∈ N v

private theorem linked_mono (sub : A ⊆ C) (a : Linked N A)
    (h : H ∈ A) (live : priv N H ≠ []) :
    Shared N H ∨ ∃ D ∈ C, D ≠ H ∧ D.length=2 ∧ ∀ u ∈ D, ∀ v ∈ H, ∃ z ∈ N u, z ∈ N v := by
  rcases a _ h live with yes | ⟨D,d,t⟩
  · exact .inl yes
  exact .inr ⟨D,sub d,t⟩

private theorem linked_append (q : C.Perm (A++B))
    (a : Linked N A) (b : Linked N B) : Linked N C := by
  intro H m hp
  rcases List.mem_append.mp (q.subset m) with u | v
  · exact linked_mono ((List.subset_append_left _ _).trans q.symm.subset) a u hp
  exact linked_mono ((List.subset_append_right _ _).trans q.symm.subset) b v hp

private theorem two_contacts (b : Block x N L [D] H) (out : x ∉ L)
    (distinct : ∀ y ∈ (H::[D]).flatten, (N y).Nodup)
    (u : Nat) (m : u ∈ D) : L ⊆ N u := by
  have md : u ∈ ([D] : Groups).flatten := group_mem (.head _) m
  have sub := attach b.localData.1 b.tree md
  have size : L.length=2 := b.tree.size.symm
  rcases b.localData.1.shape _ md with ⟨v,h⟩ | ⟨v,w,h⟩
  · exact False.elim (out (b.tree.bound _ (.head _) x v ⟨u,m,.inr ⟨h,rfl⟩⟩).1)
  intro z mz
  apply Classical.byContradiction
  intro miss
  have nd := distinct u (group_mem (.tail _ (.head _)) m)
  have le := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨mz,sub⟩)
  simp [h,size] at le

private theorem block_linked (b : Block x N L A H) (out : x ∉ L)
    (distinct : ∀ y ∈ (H::A).flatten, (N y).Nodup)
    (hits : ∀ y ∈ H, ∃ z ∈ L, z ∈ N y)
    (tight : ¬ Rich (Fits N L (H::A)) (count N (H::A)+1)) :
    Linked N (H::A) := by
  intro J m live
  rcases List.mem_cons.mp m with rfl | ma
  · by_cases one : L.length=1
    · obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
      refine .inl ⟨u,?_⟩
      intro v mv
      obtain ⟨z,mz,ez⟩ := hits _ mv
      have e : z=u := by simpa using mz
      exact e ▸ ez
    have small : weight A ≤ 1 := by
      apply Nat.le_of_not_gt
      intro big
      apply tight
      rw [count_cons,no_private b.tree out,Nat.add_zero]
      have pos := List.length_pos_iff.mpr live
      exact (b.all_choices live).relax (by omega) (fun _ h => h)
    have low := weight_ge b.localData.1.many
    have sz := b.tree.size
    obtain ⟨D,rfl⟩ := List.length_eq_one_iff.mp (by omega : A.length=1)
    have nd := (List.nodup_cons.mp b.data.nodup).1
    have ne : D ≠ J := fun e => nd (e ▸ List.Mem.head _)
    have lb := b.localData.1.many D (.head _)
    simp [weight] at small
    refine .inr ⟨D,.tail _ (.head _),ne,by omega,?_⟩
    intro u mu v mv
    obtain ⟨z,ml,mz⟩ := hits _ mv
    exact ⟨z,two_contacts b out distinct u mu ml,mz⟩
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨h,v,n⟩ := mem_priv.mp my
  exact False.elim (out (b.tree.bound J ma x v ⟨y,h,.inr ⟨n,rfl⟩⟩).1)

private theorem linked_branch (s : Data N L C) (p : L.Perm (M++V))
    (q : C.Perm (H::(A++B))) (cross : ∀ u v, Edges x N H u v →
      (u ∈ M ∧ v ∈ V) ∨ (u ∈ V ∧ v ∈ M))
    (t : Hierarchy (Edges x N) M A) (other : Hierarchy (Edges x N) V B) (root : x ∈ V)
    (distinct : ∀ y ∈ C.flatten, (N y).Nodup)
    (tight : ¬ Rich (Fits N L C) (count N C+1))
    (ih : Data N V B → (∀ y ∈ B.flatten, (N y).Nodup) →
      (¬ Rich (Fits N V B) (count N B+1)) → Linked N B) : Linked N C := by
  have qq : C.Perm ((H::A)++B) := q
  obtain ⟨left,right,_⟩ := s.split p qq
  have sep := (nodup_split (p.nodup (nodup_split s.clean).1)).2.2
  have away : x ∉ M := fun m => sep _ m root
  have side (y z : Nat) (m : y ∈ H) (eq : N y=[z]) : z ∈ M := by
    rcases cross x z ⟨y,m,.inr ⟨eq,rfl⟩⟩ with h | h
    · exact False.elim (away h.1)
    exact h.2
  have block : Block x N M A H := by
    refine ⟨left,t,?_⟩
    intro y m
    obtain ⟨h,z,eq⟩ := mem_priv.mp m
    simpa [eq] using side _ _ h eq
  have hits (y : Nat) (m : y ∈ H) : ∃ z ∈ M, z ∈ N y := by
    rcases left.shape y (group_mem (.head _) m) with ⟨z,eq⟩ | ⟨a,b,eq⟩
    · exact ⟨z,side _ _ m eq,by simp [eq]⟩
    rcases cross a b ⟨y,m,.inl eq⟩ with h | h
    · exact ⟨a,h.1,by simp [eq]⟩
    exact ⟨b,h.2,by simp [eq]⟩
  have shared : M.length=1 → Shared N H := by
    intro one
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
    refine ⟨u,?_⟩
    intro v mv
    obtain ⟨z,mz,ez⟩ := hits _ mv
    have e : z=u := by simpa using mz
    exact e ▸ ez
  have both := qq.symm.flatten.subset
  rw [List.flatten_append] at both
  rw [count_perm N qq,count_append] at tight
  apply linked_append qq
  · apply block_linked block away (fun _ m => distinct _ (both (List.mem_append_left _ m))) hits
    intro high
    apply tight
    have more := Rich.merge s p qq high (other.gain right root).1
    exact more.relax (by omega) (fun _ h => h)
  apply ih right (fun _ m => distinct _ (both (List.mem_append_right _ m)))
  intro high
  apply tight
  rw [Nat.add_assoc]
  exact Rich.merge s p qq (block.score away shared).1 high

theorem Hierarchy.linked (t : Hierarchy (Edges x N) L C) (s : Data N L C)
    (root : x ∈ L) (distinct : ∀ y ∈ C.flatten, (N y).Nodup)
    (tight : ¬ Rich (Fits N L C) (count N C+1)) : Linked N C := by
  induction t with
  | leaf u => simp [Linked]
  | @node L C i l r a b p q cross tl tr ihl ihr =>
    rcases List.mem_append.mp (p.subset root) with left | right
    · have pl : L.Perm (r++l) := p.trans List.perm_append_comm
      have pc : C.Perm (i::(b++a)) := q.trans (List.Perm.cons _ List.perm_append_comm)
      exact linked_branch s pl pc (fun u v e => (cross u v e).symm) tr tl left distinct tight
        (fun d => ihl d left)
    exact linked_branch s p q cross tl tr right distinct tight (fun d => ihr d right)

theorem Scene.private_linked {G : Graph.Edges} {n d h : Nat} {P : Labels → Prop}
    (s : Scene G N L C) (root : x ∈ L) (colors : C.length+1=L.length)
    (rigid : Rigid G N x L C) (distinct : ∀ y ∈ C.flatten, (N y).Nodup)
    (t : Tree n h P) (host : L++C.flatten ⊆ List.range n)
    (size : L.length+d=n) (many : 2 ≤ L.length)
    (dom : Graph.Within (List.range n) G) (ok : ∀ X, Shadow.Family n (d+1) G X → P X)
    (short : h ≤ count N C+(L.length+1)/2) : Linked N C := by
  apply (s.system root colors rigid).hierarchy.linked s.data root distinct
  intro rich
  have := rich.le_budget (s.budget t host size many dom ok short)
  omega

#print axioms Scene.private_linked

end HHW.ExactPairs.Rainbow
