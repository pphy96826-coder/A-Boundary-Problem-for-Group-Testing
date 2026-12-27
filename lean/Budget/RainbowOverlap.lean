import Budget.RainbowBalance

/-!
# A collision between two block decompositions

When the earlier graph has more blocks, some earlier block A
has no strict majority in any terminal block H. Averaging its
missing degrees and the terminal external degrees then bounds
|A|^2 in terms of |A||H|/2 and the two losses.
-/

namespace HHW.ExactPairs.Rainbow.Discrepancy
open Graph Near Stability Marked

variable {G K : Graph.Edges} {X A H : Labels} {C D : Groups} {u : Nat}

private theorem max_degree (loop : Loopless G)
    (simple : ∀ i, (neighbours i G).Nodup) (m : u ∈ A) :
    degree G A u + 1 ≤ A.length := by
  have no : u ∉ neighbours u G :=
    fun edge => loop _ _ ((adjacent.mp edge).elim id id) rfl
  have clean : (u :: meet (neighbours u G) A).Nodup :=
    List.nodup_cons.mpr ⟨fun a => no (mem_meet.mp a).1,meet_nd (simple u) _⟩
  exact clean.length_le_of_subset (List.cons_subset.mpr
    ⟨m,fun _ x => (mem_meet.mp x).2⟩)

private def deficit (G : Graph.Edges) (A : Labels) (u : Nat) :=
  A.length - (degree G A u + 1)

private theorem total_deficit (loop : Loopless G)
    (simple : ∀ i, (neighbours i G).Nodup) (A : Labels) :
    total A (deficit G A) = missing G A := by
  have eq : total A (deficit G A) + (total A (degree G A) + total A (fun _ => 1)) =
      total A (fun _ => A.length) := by
    rw [←total_add,←total_add]
    refine congrArg List.sum (List.map_congr_left ?_)
    exact fun _ m => Nat.sub_add_cancel (max_degree loop simple m)
  rw [total_constant,total_constant,Nat.mul_one] at eq
  unfold missing incidences
  omega

private theorem local_bound (loop : Loopless G)
    (simple : ∀ i, (neighbours i G).Nodup) (clean : ∀ i, (neighbours i K).Nodup)
    (old : ∀ i j, j ∈ neighbours i G → j ∈ neighbours i K)
    (nd : X.Nodup) (perm : D.flatten.Perm X) (ax : A ⊆ X)
    (m : u ∈ A) (hd : H ∈ D) (uh : u ∈ H) :
    A.length ≤ (meet A H).length + deficit G A u + external K X D u := by
  let R := meet (neighbours u G) A
  let U := meet (neighbours u K) H
  have nr : R.Nodup := meet_nd (simple u) _
  have nx : H ⊆ X := fun i h => perm.subset (group_mem hd h)
  have no : u ∉ neighbours u G :=
    fun edge => loop _ _ ((adjacent.mp edge).elim id id) rfl
  have inner : (u :: meet R H).Nodup := List.nodup_cons.mpr
    ⟨fun k => no (mem_meet.mp (mem_meet.mp k).1).1,meet_nd nr _⟩
  have first := inner.length_le_of_subset (l₂:=meet A H)
    (List.cons_subset.mpr ⟨mem_meet.mpr ⟨m,uh⟩,fun i k => mem_meet.mpr
      ⟨(mem_meet.mp (mem_meet.mp k).1).2,(mem_meet.mp k).2⟩⟩)
  rw [List.length_cons] at first
  have dis : Avoid (minus R H) U :=
    fun _ rm mk => (mem_minus.mp rm).2 (mem_meet.mp mk).2
  have outer := dis.nd (List.Pairwise.filter _ nr) (meet_nd (clean u) H)
  have next := outer.length_le_of_subset (l₂:=meet (neighbours u K) X) (by
    intro i k
    rcases List.mem_append.mp k with v | v
    · obtain ⟨edge,ia⟩ := mem_meet.mp (mem_minus.mp v).1
      exact mem_meet.mpr ⟨old _ _ edge,ax ia⟩
    exact mem_meet.mpr ⟨(mem_meet.mp v).1,nx (mem_meet.mp v).2⟩)
  rw [List.length_append] at next
  change (minus R H).length + degree K H u ≤ degree K X u at next
  have split := (List.filter_append_perm (fun i => decide (i ∈ H)) R).length_eq
  rw [List.length_append] at split
  change (meet R H).length+(minus R H).length=degree G A u at split
  unfold deficit external internal
  rw [home_eq (perm.symm.nodup nd) hd uh]
  omega

theorem locate (loop : Loopless G)
    (simple : ∀ i, (neighbours i G).Nodup) (clean : ∀ i, (neighbours i K).Nodup)
    (old : ∀ i j, j ∈ neighbours i G → j ∈ neighbours i K)
    (nd : X.Nodup) (perm : D.flatten.Perm X)
    (na : A.Nodup) (ax : A ⊆ X) (live : A ≠ []) :
    ∃ H ∈ D, A.length*A.length ≤ A.length*(meet A H).length +
      missing G A + total X (external K X D) := by
  let f := fun i => deficit G A i + external K X D i
  obtain ⟨u,m,best⟩ := Turan.least f live
  obtain ⟨H,hd,uh⟩ := List.mem_flatten.mp (perm.symm.subset (ax m))
  have point : A.length ≤ (meet A H).length + f u := by
    unfold f
    rw [←Nat.add_assoc]
    exact local_bound loop simple clean old nd perm ax m hd uh
  have mult := Nat.mul_le_mul_left A.length point
  rw [Nat.mul_add] at mult
  have low := (Turan.total_compare (B:=A) (f:=fun _ => f u) (g:=f) best).1
  rw [total_constant] at low
  have sum : total A f = missing G A + total A (external K X D) := by
    unfold f
    rw [total_add _ (deficit G A) (external K X D),total_deficit loop simple]
  have high := total_sub nd na ax (external K X D)
  exact ⟨H,hd,by omega⟩

private theorem nodup_blocks (nd : C.flatten.Nodup) (live : ∀ H ∈ C, H ≠ []) :
    C.Nodup := by
  induction C with
  | nil => simp
  | cons H C ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,nc,dis⟩ := nodup_split nd
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (live H (.head _))
    exact List.nodup_cons.mpr ⟨fun k => dis _ m (group_mem k m),
      ih nc (fun _ h => live _ (.tail _ h))⟩

private theorem majority (nd : C.flatten.Nodup) (live : ∀ H ∈ C, H ≠ [])
    (large : ∀ A ∈ C, ∃ H ∈ D, H.length < 2*(meet A H).length) :
    C.length ≤ D.length := by
  classical
  let f := fun A : Labels => if m : A ∈ C then Classical.choose (large A m) else []
  have spec (A : Labels) (m : A ∈ C) : f A ∈ D ∧ (f A).length < 2*(meet A (f A)).length := by
    simp only [f,dif_pos m]
    exact Classical.choose_spec (large A m)
  have injective : (C.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nodup_blocks nd live)
    intro I J i j ne eq
    have two := (spec J j).2
    rw [←eq] at two
    have one := (spec I i).2
    have dis : Avoid (meet I (f I)) (meet J (f I)) :=
      fun _ x y => ne (unique_group nd i j (mem_meet.mp x).1 (mem_meet.mp y).1)
    have nums := dis.nd (meet_nd (member_nd nd i) _) (meet_nd (member_nd nd j) _)
    have high := nums.length_le_of_subset (l₂:=f I) (fun _ m =>
      (List.mem_append.mp m).elim (fun v => (mem_meet.mp v).2) (fun v => (mem_meet.mp v).2))
    rw [List.length_append] at high
    omega
  have len := injective.length_le_of_subset (l₂:=D) (by
    intro H m
    obtain ⟨A,a,rfl⟩ := List.mem_map.mp m
    exact (spec A a).1)
  simpa using len

theorem unavoidable (loop : Loopless G)
    (simple : ∀ i, (neighbours i G).Nodup) (clean : ∀ i, (neighbours i K).Nodup)
    (old : ∀ i j, j ∈ neighbours i G → j ∈ neighbours i K)
    (nd : X.Nodup) (perm : D.flatten.Perm X) (nc : C.flatten.Nodup)
    (sub : C.flatten ⊆ X) (live : ∀ H ∈ C, H ≠ []) (gap : D.length < C.length) :
    ∃ A ∈ C, ∃ H ∈ D, 2*(A.length*A.length) ≤ A.length*H.length +
      2*missing G A + 2*total X (external K X D) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt gap
  apply majority nc live
  intro A a
  obtain ⟨H,h,fit⟩ := locate loop simple clean old nd perm (member_nd nc a)
    (fun _ m => sub (group_mem a m)) (live A a)
  refine ⟨H,h,?_⟩
  apply Nat.lt_of_not_ge
  intro small
  have := Nat.mul_le_mul_left A.length small
  rw [Nat.mul_left_comm A.length 2] at this
  exact no ⟨A,a,H,h,by omega⟩

#print axioms unavoidable

end HHW.ExactPairs.Rainbow.Discrepancy
