import Budget.RainbowStability

/-!
# Canonical clique partitions under small deletions

The private vertices guaranteed by the stability theorem allow every
independent set to be extended to a transversal. Even after deleting
fewer than q−δ vertices, the original partition restricts to the unique
cover by at most r cliques. The competing cover can have overlaps.
-/

namespace HHW.ExactPairs.Rainbow.Stability
open Graph Near

variable {G : Graph.Edges} {X Y F U H K : Labels} {C D : Groups} {r q : Nat}

private theorem touches_lower (nd : C.flatten.Nodup)
    (touch : ∀ H ∈ C, ∃ i ∈ H, i ∈ Y) : C.length ≤ Y.length := by
  induction C generalizing Y with
  | nil => simp
  | cons H C ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,nc,dis⟩ := nodup_split nd
    obtain ⟨i,hi,iy⟩ := touch H (.head _)
    have left : ∀ K ∈ C, ∃ j ∈ K, j ∈ Y.erase i := by
      intro K m
      obtain ⟨j,jk,jy⟩ := touch K (.tail _ m)
      have ne : j ≠ i := fun e => dis i hi (List.mem_flatten.mpr ⟨K,m,e ▸ jk⟩)
      exact ⟨j,jk,(List.mem_erase_of_ne ne).mpr jy⟩
    have le := ih nc left
    have := List.length_pos_of_mem iy
    rw [List.length_erase_of_mem iy] at le
    rw [List.length_cons]
    omega

theorem cover_bound (cl : ∀ H ∈ D, Complete G H)
    (nd : Y.Nodup) (ind : Independent G Y) (cover : Y ⊆ D.flatten) :
    Y.length ≤ D.length := by
  induction D generalizing Y with
  | nil =>
    simpa using nd.length_le_of_subset cover
  | cons H D ih =>
    rw [List.flatten_cons] at cover
    have rest : ∀ K ∈ D, Complete G K := fun _ m => cl _ (.tail _ m)
    by_cases hit : ∃ x ∈ H, x ∈ Y
    · obtain ⟨x,xh,xy⟩ := hit
      have rem : Y.erase x ⊆ D.flatten := by
        intro y hy
        have yr := List.mem_of_mem_erase hy
        rcases List.mem_append.mp (cover yr) with yh | yd
        · have ne : x ≠ y := fun e => nd.not_mem_erase (e ▸ hy)
          exact False.elim (ind _ xy _ yr (cl H (.head _) x xh y yh ne))
        exact yd
      have ii : Independent G (Y.erase x) :=
        fun _ a _ b => ind _ (List.mem_of_mem_erase a) _ (List.mem_of_mem_erase b)
      have le := ih rest (nd.erase x) ii rem
      rw [List.length_erase_of_mem xy] at le
      rw [List.length_cons]
      omega
    · have rem : Y ⊆ D.flatten := fun x hx =>
        (List.mem_append.mp (cover hx)).resolve_left (fun m => hit ⟨x,m,hx⟩)
      have le := ih rest nd ind rem
      rw [List.length_cons]
      omega

theorem cover_hits (cl : ∀ H ∈ D, Complete G H)
    (nd : Y.Nodup) (ind : Independent G Y) (cover : Y ⊆ D.flatten)
    (tight : D.length ≤ Y.length) (m : H ∈ D) :
    ∃ x ∈ H, x ∈ Y := by
  apply Classical.byContradiction
  intro miss
  have rem : Y ⊆ (D.erase H).flatten := by
    intro x xy
    obtain ⟨K,k,xk⟩ := List.mem_flatten.mp (cover xy)
    have ne : K ≠ H := fun e => miss ⟨x,e ▸ xk,xy⟩
    exact List.mem_flatten.mpr ⟨K,(List.mem_erase_of_ne ne).mpr k,xk⟩
  have le := cover_bound (fun _ b => cl _ (List.mem_of_mem_erase b)) nd ind rem
  have := List.length_pos_of_mem m
  rw [List.length_erase_of_mem m] at le
  omega

/-- Extend an independent set, adding only vertices with no neighbours
    beyond their own blocks. -/
theorem Partition.extend (p : Partition G X r q C) (loopless : Loopless G)
    (nd : X.Nodup) (room : 2*F.length + slack G X r q < 2*q)
    (nu : U.Nodup) (inc : U ⊆ X) (ind : Independent G U) (free : Avoid U F) :
    ∃ Y : Labels, Y.Nodup ∧ Y ⊆ X ∧ Y.length = r ∧ Independent G Y ∧
      Avoid Y F ∧ U ⊆ Y ∧ ∀ i ∈ Y, i ∉ U →
        ∃ H ∈ C, i ∈ H ∧ ∀ j ∈ X, j ∈ neighbours i G → j ∈ H := by
  have fill (D : Groups) (sub : D ⊆ C) :
      ∃ Y : Labels, Y.Nodup ∧ Y ⊆ X ∧ Independent G Y ∧ Avoid Y F ∧ U ⊆ Y ∧
        (∀ i ∈ Y, i ∉ U → ∃ H ∈ C, i ∈ H ∧ ∀ j ∈ X, j ∈ neighbours i G → j ∈ H) ∧
        (∀ H ∈ D, ∃ i ∈ H, i ∈ Y) := by
    induction D with
    | nil => exact ⟨U,nu,inc,ind,free,List.Subset.refl _,fun _ m h => False.elim (h m),
        by simp⟩
    | cons H D ih =>
      obtain ⟨Y,ny,yx,iy,ay,uy,priv,touch⟩ := ih (fun _ m => sub (.tail _ m))
      by_cases hit : ∃ x ∈ H, x ∈ Y
      · refine ⟨Y,ny,yx,iy,ay,uy,priv,?_⟩
        intro K k
        rcases List.mem_cons.mp k with rfl | m
        · exact hit
        · exact touch _ m
      have hc : H ∈ C := sub (.head _)
      obtain ⟨i,ih,out,inside⟩ := p.privateVertices H hc F room
      have ix := p.perm.subset (List.mem_flatten.mpr ⟨H,hc,ih⟩)
      have iy' : i ∉ Y := fun m => hit ⟨i,ih,m⟩
      refine ⟨i::Y,List.nodup_cons.mpr ⟨iy',ny⟩,List.cons_subset.mpr ⟨ix,yx⟩,
        ?_,?_,List.subset_cons_of_subset i uy,?_,?_⟩
      · exact iy.cons loopless (fun j jy adj => hit ⟨j,inside j (yx jy) adj,jy⟩)
      · intro j m
        rcases List.mem_cons.mp m with rfl | k
        · exact out
        · exact ay _ k
      · intro j m jn
        rcases List.mem_cons.mp m with rfl | k
        · exact ⟨H,hc,ih,inside⟩
        · exact priv j k jn
      · intro K k
        rcases List.mem_cons.mp k with rfl | m
        · exact ⟨i,ih,.head _⟩
        · obtain ⟨j,jk,jy⟩ := touch _ m
          exact ⟨j,jk,.tail _ jy⟩
  obtain ⟨Y,ny,yx,iy,ay,uy,priv,touch⟩ := fill C (List.Subset.refl _)
  have lo := touches_lower (p.perm.symm.nodup nd) touch
  have hi := cover_bound p.cliques ny iy (yx.trans p.perm.symm.subset)
  exact ⟨Y,ny,yx,(Nat.le_antisymm hi lo).trans p.count,iy,ay,uy,priv⟩

/-- A competing cover by at most r cliques must consist of the
    restrictions of the original blocks, one copy of each. Membership
    is compared extensionally, so vertex and block order are immaterial. -/
theorem Partition.canonical (p : Partition G X r q C) (loopless : Loopless G)
    (nd : X.Nodup) (room : 2*F.length + slack G X r q < 2*q)
    (cl : ∀ K ∈ D, Complete G K) (cover : ∀ i, i ∈ D.flatten ↔ i ∈ X ∧ i ∉ F)
    (len : D.length ≤ r) :
    D.length = r ∧
    (∀ H ∈ C, ∃ K ∈ D, ∀ i, i ∈ K ↔ i ∈ H ∧ i ∉ F) ∧
    (∀ K ∈ D, ∃ H ∈ C, ∀ i, i ∈ K ↔ i ∈ H ∧ i ∉ F) := by
  have identify (H K : Labels) (hc : H ∈ C) (kd : K ∈ D)
      (w : ∃ x ∈ K, x ∈ H ∧ ∀ j ∈ X, j ∈ neighbours x G → j ∈ H) :
      ∀ i, i ∈ K ↔ i ∈ H ∧ i ∉ F := by
    obtain ⟨x,xk,xh,inside⟩ := w
    have upper (j : Nat) (jk : j ∈ K) : j ∈ H ∧ j ∉ F := by
      obtain ⟨jx,out⟩ := (cover j).mp (List.mem_flatten.mpr ⟨K,kd,jk⟩)
      by_cases eq : x = j
      · exact ⟨eq ▸ xh,out⟩
      · exact ⟨inside j jx (cl K kd _ xk _ jk eq),out⟩
    intro i
    refine ⟨upper i,?_⟩
    rintro ⟨ih,out⟩
    have ix := p.perm.subset (List.mem_flatten.mpr ⟨H,hc,ih⟩)
    have ind : Independent G [i] := by
      have em : Independent G [] := by simp [Independent]
      exact em.cons loopless (by simp)
    obtain ⟨Y,ny,yx,ly,iy,ay,uy,_⟩ := p.extend loopless nd room
      (by simp) (by simp [ix]) ind (by simp [Avoid,out])
    have yd : Y ⊆ D.flatten := fun j m => (cover j).mpr ⟨yx m,ay j m⟩
    obtain ⟨j,jk,jy⟩ := cover_hits cl ny iy yd (ly.symm ▸ len) kd
    have eq : i=j := Classical.byContradiction
      (fun ne => iy i (uy (.head _)) j jy (p.cliques H hc i ih j (upper j jk).1 ne))
    exact eq ▸ jk
  obtain ⟨Y,ny,yx,ly,iy,ay,_,priv⟩ := p.extend (U:=[]) loopless nd room
    (by simp) (by simp) (by simp [Independent]) (by simp [Avoid])
  have yd : Y ⊆ D.flatten := fun j m => (cover j).mpr ⟨yx m,ay j m⟩
  have lower := cover_bound cl ny iy yd
  refine ⟨by omega,?_,?_⟩
  · intro H hc
    obtain ⟨x,xh,out,inside⟩ := p.privateVertices H hc F room
    have xx := p.perm.subset (List.mem_flatten.mpr ⟨H,hc,xh⟩)
    obtain ⟨K,kd,xk⟩ := List.mem_flatten.mp ((cover x).mpr ⟨xx,out⟩)
    exact ⟨K,kd,identify H K hc kd ⟨x,xk,xh,inside⟩⟩
  · intro K kd
    obtain ⟨x,xk,xy⟩ := cover_hits cl ny iy yd (by omega) kd
    obtain ⟨H,hc,xh,inside⟩ := priv x xy (by simp)
    exact ⟨H,hc,identify H K hc kd ⟨x,xk,xh,inside⟩⟩

#print axioms Partition.extend
#print axioms Partition.canonical

end HHW.ExactPairs.Rainbow.Stability
