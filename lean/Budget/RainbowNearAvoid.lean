import Budget.RainbowNearCore

/-!
# Avoiding the far endpoints of a small cut

When the far side is tight, one can choose a vertex from each of
its separated cliques away from the cut. If the near side had a
nonedge, adding both endpoints would violate the independence bound.
-/

namespace HHW.ExactPairs.Rainbow.Near
open Graph

/-- Pick an independent representative from every group outside a
    forbidden list smaller than each group. -/
theorem independent_avoiding {G : Graph.Edges} {C : Groups} {F : Labels}
    (loopless : Loopless G) (nd : C.flatten.Nodup)
    (sep : Between G C) (wide : ∀ H ∈ C, F.length < H.length) :
    ∃ Y : Labels, Y.Nodup ∧ Y ⊆ C.flatten ∧ Y.length = C.length ∧
      Independent G Y ∧ Avoid Y F := by
  induction C with
  | nil => exact ⟨[],by simp [Independent,Avoid]⟩
  | cons H C ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨nh,nc,dis⟩ := nodup_split nd
    have large := wide H (.head _)
    have pick : ∃ x ∈ H, x ∉ F := by
      apply Classical.byContradiction
      intro no
      have sub : H ⊆ F := fun x hx => Classical.byContradiction
        (fun out => no ⟨x,hx,out⟩)
      exact Nat.not_le_of_gt large (nh.length_le_of_subset sub)
    obtain ⟨x,hx,out⟩ := pick
    obtain ⟨Y,ny,sub,len,ind,free⟩ := ih nc
      (fun A ha B hb => sep A (.tail _ ha) B (.tail _ hb))
      (fun H h => wide H (.tail _ h))
    have xy : x ∉ Y := fun m => dis x hx (sub m)
    refine ⟨x :: Y,List.nodup_cons.mpr ⟨xy,ny⟩,?_,by simp [len],?_,?_⟩
    · rw [List.flatten_cons]
      exact List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hx),
        sub.trans (List.subset_append_right ..)⟩
    · apply ind.cons loopless
      intro y hy
      obtain ⟨D,dc,yd⟩ := List.mem_flatten.mp (sub hy)
      have ne : H ≠ D := fun e =>
        dis x hx (List.mem_flatten.mpr ⟨D,dc,e ▸ hx⟩)
      exact sep H (.head _) D (.tail _ dc) ne _ hx _ yd
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact out
      · exact free _ m

/-- At most two forbidden vertices leave a transversal in every
    tight far side with q ≥ 3. Thus all near pairs are adjacent. -/
theorem avoid_missing {G : Graph.Edges} {X A B : Labels} {r q : Nat}
    (hq : 3 ≤ q) (loopless : Graph.Loopless G)
    (simple : ∀ u, (Graph.neighbours u G).Nodup)
    (nd : X.Nodup) (perm : (A++B).Perm X)
    (bound : Support G X (r+1)) (small : Support G B r)
    (tight : Graph.total B (Graph.degree G B)+r*(q*(q+1))=B.length*q+B.length*q)
    (few : (frontier G B A).length ≤ 2) : Complete G A := by
  obtain ⟨_,nb,dis⟩ := nodup_split (perm.symm.nodup nd)
  obtain ⟨C,cp,len,sizes,_,sep⟩ := turan_general (q := q) (by omega)
    loopless simple nb small tight
  have wide : ∀ H ∈ C, (frontier G B A).length < H.length := by
    intro H m
    have := (sizes H m).1
    omega
  obtain ⟨Y,ny,sub,ly,ind,free⟩ :=
    independent_avoiding loopless (cp.symm.nodup nb) sep wide
  have yb : Y ⊆ B := sub.trans cp.subset
  have cross : ∀ u ∈ A, ∀ y ∈ Y, y ∉ neighbours u G :=
    fun u hu y hy edge => free y hy (mem_frontier.mpr ⟨yb hy,u,hu,edge⟩)
  intro u hu v hv ne
  apply Classical.byContradiction
  intro missing
  have n : (u :: v :: Y).Nodup := List.nodup_cons.mpr
    ⟨fun m => (List.mem_cons.mp m).elim ne (fun h => dis _ hu (yb h)),
      List.nodup_cons.mpr ⟨fun m => dis _ hv (yb m),ny⟩⟩
  have inc : u :: v :: Y ⊆ X := by
    apply List.Subset.trans _ perm.subset
    exact List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hu),
      List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hv),
        yb.trans (List.subset_append_right ..)⟩⟩
  have big : Independent G (u :: v :: Y) := by
    apply (ind.cons loopless (cross v hv)).cons loopless
    intro z m
    rcases List.mem_cons.mp m with rfl | zy
    · exact missing
    · exact cross u hu z zy
  have le := bound _ n inc big
  rw [List.length_cons,List.length_cons,ly,len] at le
  omega

#print axioms independent_avoiding
#print axioms avoid_missing

end HHW.ExactPairs.Rainbow.Near
