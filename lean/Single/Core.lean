import Arithmetic
import Synchronization

/-! A positive pool of size s among n items. A pool larger than the
    universe has the same effect as testing the entire universe. -/
namespace HHW.Single
open Lower Synchronization

variable {s r n m d e h k a : Nat} {U V X Y p q : List Nat} {R : List (List Nat)}

theorem pad {P : List Nat → Prop} (tree : Tree h P) (le : h ≤ k) : Tree k P := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction l with
  | zero => exact tree
  | succ l ih =>
    exact Tree.ask [] (ih.mono (fun _ h => h.1)) (ih.mono (fun _ h => h.1))

theorem mono_d (nu : U.Nodup) (lt : d < U.length) (ed : e ≤ d)
    (tree : Solve h U d R) : Solve h U e R := by
  have common := common_tree nu lt (upward_meets R) tree
  apply common.restrict
  · intro X Y hx hy _
    have := hx.2.2.1
    have := hy.2.2.1
    omega
  · exact fun _ hx => ⟨hx.1, hx.2.1, Nat.le_trans (Nat.le_of_eq hx.2.2.1) ed, hx.2.2.2⟩

theorem in_avoid : a ∈ avoid U p ↔ a ∈ U ∧ a ∉ p := by simp [avoid]

theorem avoid_nd (hu : U.Nodup) (p : List Nat) : (avoid U p).Nodup :=
  hu.sublist List.filter_sublist

theorem partition (hu : U.Nodup) (hp : p.Nodup) (sub : p ⊆ U) :
    (p ++ avoid U p).Perm U := by
  have nd : (p ++ avoid U p).Nodup := List.nodup_append.mpr
    ⟨hp, avoid_nd hu _, fun a ha b hb e => (in_avoid.mp hb).2 (e ▸ ha)⟩
  apply (List.perm_ext_iff_of_nodup nd hu).mpr
  intro i
  rw [List.mem_append, in_avoid]
  exact ⟨fun h => h.elim (fun hi => sub hi) And.left,
    fun hi => if m : i ∈ p then .inl m else .inr ⟨hi,m⟩⟩

theorem avoid_len (hu : U.Nodup) (hp : p.Nodup) (sub : p ⊆ U) :
    (avoid U p).length = U.length - p.length := by
  have len := (partition hu hp sub).length_eq
  rw [List.length_append] at len
  omega

private theorem map_to (hu : U.Nodup) (len : U.length = V.length) :
    ∃ f : Nat → Nat, U.map f = V := by
  induction U generalizing V with
  | nil => exact ⟨id, by simpa using (List.length_eq_zero_iff.mp len.symm).symm⟩
  | cons a U ih =>
    cases V with
    | nil => simp at len
    | cons b V =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp hu
      obtain ⟨f,hf⟩ := ih nd (by simpa using len)
      refine ⟨fun x => if x = a then b else f x, ?_⟩
      rw [List.map_cons, if_pos rfl]
      exact congrArg (List.cons b) ((List.map_congr_left
        (fun x hx => if_neg (show x ≠ a from fun e => out (e ▸ hx)))).trans hf)

theorem full_relabel (hu : U.Nodup) (hv : V.Nodup) (len : U.length = V.length)
    (tree : Solve h U d []) : Solve h V d [] := by
  obtain ⟨f,eq⟩ := map_to hv len.symm
  exact renameSolve f (by rw [eq]; exact hu) (by rw [eq]; exact List.Subset.refl _)
    (by simp) tree

theorem relabel (hu : U.Nodup) (hp : p.Nodup) (sp : p ⊆ U)
    (hv : V.Nodup) (hq : q.Nodup) (sq : q ⊆ V)
    (len : U.length = V.length) (size : p.length = q.length)
    (tree : Solve h U d [p]) : Solve h V d [q] := by
  have pu := partition hu hp sp
  have qv := partition hv hq sq
  obtain ⟨f,eq⟩ := map_to (hv.perm qv.symm)
    (qv.length_eq.trans (len.symm.trans pu.length_eq.symm))
  have eq' := List.append_inj_left ((List.map_append (f := f) (l₁ := q)
    (l₂ := avoid V q)).symm.trans eq) (by simpa using size.symm)
  refine renameSolve f ?_ ?_ ?_ tree
  · apply (qv.map f).nodup_iff.mp
    rw [eq]
    exact hu.perm pu.symm
  · exact (qv.map f).symm.subset.trans (by rw [eq]; exact pu.subset)
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact ⟨q, List.mem_cons_self, by rw [eq']; exact List.Subset.refl _⟩

/-- The minimax cost with the initial pool known positive. -/
private theorem exists_min (s n d : Nat) :
    ∃ h, Solve h (List.range n) d [List.range s] ∧
      ∀ k, Solve k (List.range n) d [List.range s] → h ≤ k := by
  have base : Solve (n-1) (List.range n) d [List.range s] :=
    weakenSolve (List.Subset.refl _) (by simp) (ofSolvable (individual n d))
  suffices ∀ h, Solve h (List.range n) d [List.range s] →
      ∃ k, Solve k (List.range n) d [List.range s] ∧
        ∀ j, Solve j (List.range n) d [List.range s] → k ≤ j from this _ base
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro tree
    by_cases lower : ∃ k, k < h ∧ Solve k (List.range n) d [List.range s]
    · obtain ⟨k,lt,t⟩ := lower
      exact ih k lt t
    · exact ⟨h,tree,fun k t => Nat.le_of_not_gt (fun lt => lower ⟨k,lt,t⟩)⟩

noncomputable def H (s n d : Nat) := Classical.choose (exists_min s n d)

theorem H_spec (s n d : Nat) : Solve (H s n d) (List.range n) d [List.range s] :=
  (Classical.choose_spec (exists_min s n d)).1

theorem H_le : H s n d ≤ h ↔ Solve h (List.range n) d [List.range s] :=
  ⟨pad (H_spec s n d), (Classical.choose_spec (exists_min s n d)).2 h⟩

theorem H_labels (hu : U.Nodup) (hp : p.Nodup) (sp : p ⊆ U) :
    H p.length U.length d ≤ h ↔ Solve h U d [p] := by
  have sub : List.range p.length ⊆ List.range U.length :=
    List.range_subset.mpr (hp.length_le_of_subset sp)
  rw [H_le]
  exact ⟨relabel List.nodup_range List.nodup_range sub hu hp sp (by simp) (by simp),
    relabel hu hp sp List.nodup_range List.nodup_range sub (by simp) (by simp)⟩

theorem M_labels (hu : U.Nodup) : M U.length d ≤ h ↔ Solve h U d [] := by
  rw [M_le_iff, solvable_iff_solve]
  exact ⟨full_relabel List.nodup_range hu (by simp), full_relabel hu List.nodup_range (by simp)⟩

theorem H_le_M (s n d : Nat) : H s n d ≤ M n d :=
  H_le.mpr (weakenSolve (List.Subset.refl _) (by simp) (ofSolvable (minimax n d).1))

theorem H_upper (s n d : Nat) : H s n d ≤ n-1 :=
  Nat.le_trans (H_le_M s n d) (M_le_iff.mpr (individual n d))

theorem H_n_mono (s d : Nat) (mn : m ≤ n) : H s m d ≤ H s n d :=
  H_le.mpr (weakenSolve (List.range_subset.mpr mn)
    (fun p hp => ⟨p,hp,List.Subset.refl _⟩) (H_spec s n d))

theorem H_s_mono (n d : Nat) (rs : r ≤ s) : H r n d ≤ H s n d := by
  apply H_le.mpr
  refine weakenSolve (List.Subset.refl _) ?_ (H_spec s n d)
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact ⟨_,List.mem_cons_self,List.range_subset.mpr rs⟩

theorem H_d_mono (s : Nat) (lt : d < n) (ed : e ≤ d) : H s n e ≤ H s n d :=
  H_le.mpr (mono_d List.nodup_range (by simpa using lt) ed (H_spec s n d))

theorem H_auto (hd : 1 ≤ d) (dense : n < s+d) : H s n d = M n d := by
  apply Nat.le_antisymm (H_le_M _ _ _)
  rw [M_le_iff, solvable_iff_solve]
  apply Tree.mono (H_spec s n d)
  rintro X ⟨nd, sub, len, _⟩
  refine ⟨nd,sub,len,?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  apply Classical.byContradiction
  intro miss
  have disjoint : X ⊆ avoid (List.range n) (List.range (min s n)) := by
    intro i hi
    refine in_avoid.mpr ⟨sub hi, fun hit => miss ⟨i,hi,?_⟩⟩
    exact List.range_subset.mpr (Nat.min_le_left _ _) hit
  have upper := nd.length_le_of_subset disjoint
  rw [avoid_len List.nodup_range List.nodup_range (List.range_subset.mpr (Nat.min_le_right _ _)),
      List.length_range, List.length_range] at upper
  omega

theorem H_pos (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n) : 1 ≤ H s n d := by
  have key : H 2 n 1 ≤ H s n d := Nat.le_trans (H_s_mono n 1 hs) (H_d_mono s lt hd)
  apply Nat.le_of_not_gt
  intro small
  have tree := H_le.mp (show H 2 n 1 ≤ 0 by omega)
  have val (x : Nat) (hx : x < 2) : Valid (List.range n) 1 [List.range 2] [x] := by
    refine ⟨by simp, ?_, rfl, ?_⟩
    · exact List.cons_subset.mpr ⟨List.mem_range.mpr (by omega), List.nil_subset _⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨x,List.mem_cons_self,List.mem_range.mpr hx⟩
  have p := Pair.zero_unique tree (val 0 (by decide)) (val 1 (by decide))
  have : 0 ∈ [1] := p.subset List.mem_cons_self
  simp at this

end HHW.Single
