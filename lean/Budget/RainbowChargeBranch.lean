import Budget.RainbowCharge

/-!
# The private-color branch at a general deletion budget

For a private color H, follow the path toward the mandatory label.
The subtree away from that label has total weight at most one plus
the excess of the deletion budget over the number of private vertices.
If each pair of other colors exceeds this allowance, the subtree has
either one leaf or two leaves, with a single internal color in the
latter case.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

variable {G : Graph.Edges} {N : Neighbors} {x β : Nat}
    {H D J L M V : Labels} {A B C : Groups}

/-- The branch away from the mandatory label x at the node of H. -/
def SmallBranch (N : Neighbors) (x β : Nat) (L : Labels) (C : Groups) (H : Labels) :=
  ∃ M A, M ⊆ L ∧ A ⊆ C ∧ H ∉ A ∧ Block x N M A H ∧ x ∉ M ∧
    (∀ y ∈ H, ∃ z ∈ M, z ∈ N y) ∧ weight A ≤ β+1

private theorem step (s : Data N L C) (p : L.Perm (M++V))
    (q : C.Perm (J::(A++B))) (cross : ∀ u v, Edges x N J u v →
      (u ∈ M ∧ v ∈ V) ∨ (u ∈ V ∧ v ∈ M))
    (t : Hierarchy (Edges x N) M A) (other : Hierarchy (Edges x N) V B)
    (root : x ∈ V) (mem : H ∈ C) (live : priv N H ≠ [])
    (cap : ∀ k, Rich (Fits N L C) k → k ≤ count N C + β)
    (ih : Data N V B → H ∈ B → (∀ k, Rich (Fits N V B) k → k ≤ count N B + β) →
      SmallBranch N x β V B H) :
    SmallBranch N x β L C H := by
  have qq : C.Perm ((J::A)++B) := q
  obtain ⟨left,right,_⟩ := s.split p qq
  have sep := (nodup_split (p.nodup (nodup_split s.clean).1)).2.2
  have away : x ∉ M := fun m => sep _ m root
  have side (y z : Nat) (m : y ∈ J) (eq : N y=[z]) : z ∈ M := by
    rcases cross x z ⟨y,m,.inr ⟨eq,rfl⟩⟩ with h | h
    · exact False.elim (away h.1)
    exact h.2
  have block : Block x N M A J := by
    refine ⟨left,t,?_⟩
    intro y m
    obtain ⟨h,z,eq⟩ := mem_priv.mp m
    simpa [eq] using side _ _ h eq
  have hits (y : Nat) (m : y ∈ J) : ∃ z ∈ M, z ∈ N y := by
    rcases left.shape y (group_mem (.head _) m) with ⟨z,eq⟩ | ⟨a,b,eq⟩
    · exact ⟨z,side _ _ m eq,by simp [eq]⟩
    rcases cross a b ⟨y,m,.inl eq⟩ with h | h
    · exact ⟨a,h.1,by simp [eq]⟩
    exact ⟨b,h.2,by simp [eq]⟩
  have shared : M.length=1 → Shared N J := by
    intro one
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
    refine ⟨u,?_⟩
    intro v mv
    obtain ⟨z,mz,ez⟩ := hits _ mv
    exact (List.mem_singleton.mp mz) ▸ ez
  rw [count_perm N qq,count_append] at cap
  rcases List.mem_cons.mp (q.subset mem) with rfl | below
  · have lower := cap _ (Rich.merge s p qq (block.all_choices live) (other.gain right root).1)
    rw [count_cons,no_private t away] at lower
    have pos := List.length_pos_iff.mpr live
    exact ⟨M,A,(List.subset_append_left _ _).trans p.symm.subset,
      fun _ a => q.symm.subset (.tail _ (List.mem_append_left _ a)),
      (List.nodup_cons.mp left.nodup).1,block,away,hits,by omega⟩
  rcases List.mem_append.mp below with a | b
  · obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ live
    obtain ⟨h,z,eq⟩ := mem_priv.mp my
    exact False.elim (away (t.bound _ a x z ⟨y,h,.inr ⟨eq,rfl⟩⟩).1)
  have capB (k : Nat) (high : Rich (Fits N V B) k) : k ≤ count N B + β := by
    have bound := cap _ (Rich.merge s p qq (block.score away shared).1 high)
    omega
  obtain ⟨U,E,uv,eb,rest⟩ := ih right b capB
  exact ⟨U,E,(uv.trans (List.subset_append_right _ _)).trans p.symm.subset,
    (eb.trans (List.subset_append_right _ _)).trans qq.symm.subset,rest⟩

/-- The weight bound (9), with no assumption on the sizes of pairs
of colors and no equality requirement on the deletion budget. -/
theorem small_branch (tree : Hierarchy (Edges x N) L C) (s : Data N L C)
    (root : x ∈ L) (mem : H ∈ C) (live : priv N H ≠ [])
    (cap : ∀ k, Rich (Fits N L C) k → k ≤ count N C + β) :
    SmallBranch N x β L C H := by
  induction tree with
  | leaf u => simp at mem
  | @node L C i l r a b p q cross tl tr ihl ihr =>
    rcases List.mem_append.mp (p.subset root) with left | right
    · have pl : L.Perm (r++l) := p.trans List.perm_append_comm
      have pc : C.Perm (i::(b++a)) := q.trans (List.Perm.cons _ List.perm_append_comm)
      exact step s pl pc (fun u v e => (cross u v e).symm) tr tl left mem live cap
        (fun d => ihl d left)
    exact step s p q cross tl tr right mem live cap (fun d => ihr d right)

private theorem no_loop (sys : System (Edges x N) L C)
    (mem : D ∈ C) (u : Nat) (e : Edges x N D u u) : False := by
  have hit := (sys.bound _ mem _ _ e).1
  have bad := sys.forest [u] (by simp) (by simpa using hit) (by simp)
    [D] (by simp) (by simpa using mem) (by
      intro J m
      have h := List.mem_singleton.mp m
      subst J
      exact ⟨u,.head _,u,.head _,e⟩)
  simp at bad

private theorem two_leaves (sys : System (Edges x N) L C) (mem : D ∈ C)
    (block : Block x N M [D] H) (away : x ∉ M)
    (hits : ∀ y ∈ H, ∃ z ∈ M, z ∈ N y) :
    ∃ u v, u ≠ v ∧ (∀ i ∈ D, N i=[u,v] ∨ N i=[v,u]) ∧
      (∀ j ∈ H, u ∈ N j ∨ v ∈ N j) := by
  have size : M.length=2 := block.tree.size.symm
  obtain ⟨u,v,rfl⟩ : ∃ u v, M=[u,v] := by
    cases M with
    | nil => simp at size
    | cons a l =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by simpa using size : l.length=1)
      exact ⟨a,b,rfl⟩
  have sep : u ≠ v := by simpa using (nodup_split block.data.clean).1
  refine ⟨u,v,sep,?_,?_⟩
  · intro y m
    rcases block.localData.1.shape y (group_mem (.head _) m) with ⟨a,e⟩ | ⟨a,b,e⟩
    · exact False.elim (away (block.tree.bound _ (.head _) x a ⟨y,m,.inr ⟨e,rfl⟩⟩).1)
    have edge : Edges x N D a b := ⟨y,m,.inl e⟩
    obtain ⟨ma,mb⟩ := block.tree.bound _ (.head _) a b edge
    have diff : a ≠ b := fun z => no_loop sys mem a (z ▸ edge)
    simp at ma mb
    rw [e]
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> simp_all
  intro y m
  obtain ⟨z,mz,hz⟩ := hits _ m
  rcases List.mem_cons.mp mz with rfl | m'
  · exact .inl hz
  exact .inr ((List.mem_singleton.mp m') ▸ hz)

/-- If no pair of other colors fits the allowance, a private color H
has a common label or is supported by the two labels of one other
color. All members of that color touch both labels. -/
theorem charge_branch (s : Scene G N L C) (root : x ∈ L)
    (colors : C.length+1=L.length) (rigid : Rigid G N x L C)
    (bound : Budget (Fits N L C) (count N C + β))
    (mem : H ∈ C) (live : priv N H ≠ [])
    (heavy : ∀ D ∈ C, D ≠ H → ∀ E ∈ C, E ≠ H → D ≠ E → β+1 < weight [D,E]) :
    Shared N H ∨ ∃ D ∈ C, D ≠ H ∧ weight [D] ≤ β+1 ∧
      ∃ u v, u ≠ v ∧ (∀ i ∈ D, N i=[u,v] ∨ N i=[v,u]) ∧
        (∀ j ∈ H, u ∈ N j ∨ v ∈ N j) := by
  have sys := s.system root colors rigid
  obtain ⟨M,A,_,sub,out,block,away,hits,small⟩ :=
    small_branch sys.hierarchy s.data root mem live (fun _ r => r.le_budget bound)
  cases A with
  | nil =>
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show M.length=1 from block.tree.size.symm)
    refine .inl ⟨u,?_⟩
    intro y m
    obtain ⟨z,mz,hz⟩ := hits _ m
    exact (List.mem_singleton.mp mz) ▸ hz
  | cons D A =>
    have d := sub (.head _)
    have dh : D ≠ H := fun e => out (e ▸ List.Mem.head _)
    cases A with
    | nil => exact .inr ⟨D,d,dh,small,two_leaves sys d block away hits⟩
    | cons E A =>
      have e := sub (.tail _ (.head _))
      have eh : E ≠ H := fun eq => out (.tail _ (eq ▸ List.Mem.head _))
      have de : D ≠ E := fun eq =>
        (List.nodup_cons.mp block.localData.1.nodup).1 (eq ▸ List.Mem.head _)
      have big := heavy D d dh E e eh de
      change D.length-1+(E.length-1+weight A) ≤ β+1 at small
      change β+1 < D.length-1+(E.length-1+0) at big
      omega

#print axioms small_branch
#print axioms charge_branch

end HHW.ExactPairs.Rainbow.Terminal
