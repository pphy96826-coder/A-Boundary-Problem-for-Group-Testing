import Single.Pair

namespace HHW.Single
open Lower

variable {s n m d h a : Nat} {X U p q : List Nat} {R : List (List Nat)}

theorem miss_sub (sub : X ⊆ U) (miss : ¬ Touch q X) : X ⊆ avoid U q :=
  fun i hi => in_avoid.mpr ⟨sub hi,fun qi => miss ⟨i,hi,qi⟩⟩

theorem miss_erase (hu : U.Nodup) (sub : X ⊆ U) (miss : ¬ Touch [a] X) :
    X ⊆ U.erase a :=
  fun i hi => hu.mem_erase_iff.mpr
    ⟨fun e => miss ⟨i,hi,List.mem_singleton.mpr e⟩,sub hi⟩

theorem join (split : Split h U d R q) : Solve (h+1) U d R := by
  apply Tree.ask q
  · apply Tree.mono split.1
    rintro X ⟨hx,miss⟩
    exact ⟨hx.1,miss_sub hx.2.1 miss,hx.2.2⟩
  · apply Tree.mono split.2
    rintro X ⟨hx,t⟩
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | m
    · exact t
    · exact hx.2.2.2 p m

theorem H_zero_bad (s n : Nat) : H s n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [H_le]
  apply Tree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1,List.length_eq_zero_iff.mp hy.2.2.1]

theorem H_all_bad (s n : Nat) : H s n n = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [H_le]
  apply Tree.leaf
  intro X Y hx hy
  have full (A) (ha : Valid (List.range n) n [List.range s] A) :
      A.Perm (List.range n) := by
    have perm := partition List.nodup_range ha.1 ha.2.1
    have len := perm.length_eq
    rw [List.length_append,ha.2.2.1,List.length_range] at len
    simpa only [List.length_eq_zero_iff.mp (show (avoid (List.range n) A).length = 0 by omega),
      List.append_nil] using perm
  exact (full X hx).trans (full Y hy).symm

theorem H_one_bad (sn : s ≤ n) : H s n 1 = M s 1 := by
  apply Nat.le_antisymm
  · rw [H_le]
    apply Tree.mono (ofSolvable (minimax s 1).1)
    intro X hx
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hx.2.2.1
    obtain ⟨i,ix,ip⟩ := hx.2.2.2 _ List.mem_cons_self
    exact ⟨hx.1,List.cons_subset.mpr ⟨List.mem_singleton.mp ix ▸ ip,List.nil_subset _⟩,
      rfl,by simp⟩
  · have low := H_n_mono s 1 sn
    rwa [H_auto (by decide : 1 ≤ 1) (by omega : s < s+1)] at low

theorem M_lift (lt : d < n) (short : M (n+1) (d+1) < n) :
    M n d + 2 ≤ M (n+1) (d+1) := by
  have t := (minimax (n+1) (d+1)).1
  have lb := one_good (down_n_le (by omega : d+2 ≤ n+1) t)
  have two : 2 ≤ M (n+1) (d+1) := by
    by_cases hd : d = 0
    · subst d
      exact Nat.le_of_not_gt fun bad => last_one.2.1.2 _ bad (down_n_le (by omega) t)
    · omega
  obtain ⟨h, eq⟩ : ∃ h, M (n+1) (d+1) = h+2 := ⟨_, (Nat.sub_add_cancel two).symm⟩
  rw [eq] at t ⊢
  exact Nat.add_le_add_right (M_le_iff.mpr (hhw_step (by omega) (by omega) t)) 2

/-- Testing a new member of the positive pool costs one test. -/
theorem expand (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n) :
    H (s+1) (n+1) d ≤ H s n d + 1 := by
  by_cases small : n < s
  · rw [H_auto hd (by omega : n < s+d)]
    exact Nat.le_trans (H_le_M _ _ _) (M_le_iff.mpr (add_one lt (minimax n d).1))
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨_,(Nat.sub_add_cancel hd).symm⟩
  have pos : M n k ≤ H s n (k+1) := by
    have key := H_s_mono n (k+1) hs
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [H_two (by omega)] at key
    exact Nat.le_trans (M_le_iff.mpr (add_one (by omega) (minimax m k).1)) key
  let U := List.range (n+1)
  let p := List.range (s+1)
  have hu : U.Nodup := List.nodup_range
  have hp : p.Nodup := List.nodup_range
  have au : 0 ∈ U := List.mem_range.mpr (by omega)
  have ap : 0 ∈ p := List.mem_range.mpr (by omega)
  have sub : p ⊆ U := List.range_subset.mpr (by omega)
  have sub' : p.erase 0 ⊆ U.erase 0 := by
    intro i hi
    obtain ⟨ne,ip⟩ := hp.mem_erase_iff.mp hi
    exact hu.mem_erase_iff.mpr ⟨ne,sub ip⟩
  have len : (U.erase 0).length = n := by
    rw [List.length_erase_of_mem au]
    simp [U]
  have sz : (p.erase 0).length = s := by
    rw [List.length_erase_of_mem ap]
    simp [p]
  rw [H_le]
  apply Tree.ask [0]
  · have neg : Solve (H s n (k+1)) (U.erase 0) (k+1) [p.erase 0] := by
      rw [← H_labels (hu.erase _) (hp.erase _) sub',len,sz]
      exact Nat.le_refl _
    apply Tree.mono neg
    rintro X ⟨hx,miss⟩
    refine ⟨hx.1,miss_erase hu hx.2.1 miss,hx.2.2.1,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    obtain ⟨i,ix,ip⟩ := hx.2.2.2 p List.mem_cons_self
    exact ⟨i,ix,hp.mem_erase_iff.mpr ⟨fun e => miss ⟨i,ix,List.mem_singleton.mpr e⟩,ip⟩⟩
  · have yes : Solve (H s n (k+1)) (U.erase 0) k [] := by
      rw [← M_labels (hu.erase _),len]
      exact pos
    apply restore (a := 0) yes
    rintro X ⟨hx,i,ix,iq⟩
    have ax : 0 ∈ X := List.mem_singleton.mp iq ▸ ix
    refine ⟨hx.1,ax,hx.1.erase _,?_,by rw [List.length_erase_of_mem ax,hx.2.2.1]; omega,by simp⟩
    intro j hj
    obtain ⟨ne,jx⟩ := hx.1.mem_erase_iff.mp hj
    exact hu.mem_erase_iff.mpr ⟨ne,hx.2.1 jx⟩

theorem add_item (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n) :
    H s (n+1) d ≤ H s n d + 1 :=
  Nat.le_trans (H_s_mono _ _ (Nat.le_succ _)) (expand hs hd lt)

/-- Testing a pair of fresh outside items. -/
theorem pair_upper (sn : s ≤ n) (d : Nat) :
    H s (n+2) (d+1) ≤ max (H s n (d+1)+1) (H s (n+1) d+2) := by
  let U := List.range (n+2)
  let p := List.range s
  let q := [n,n+1]
  have hu : U.Nodup := List.nodup_range
  have hp : p.Nodup := List.nodup_range
  have sub : p ⊆ U := List.range_subset.mpr (by omega)
  have an : n ∈ U := List.mem_range.mpr (by omega)
  have na : n ∉ p := fun m => Nat.not_lt_of_ge sn (List.mem_range.mp m)
  have nb : n+1 ∉ p := fun m => by have := List.mem_range.mp m; omega
  have hq : q.Nodup := by simp [q]
  have sq : q ⊆ U := by
    intro i hi
    simp [q] at hi
    exact List.mem_range.mpr (by omega)
  have neg : Solve (H s n (d+1)) (avoid U q) (d+1) [p] := by
    have inside : p ⊆ avoid U q := by
      intro i hi
      have := List.mem_range.mp hi
      refine in_avoid.mpr ⟨sub hi,?_⟩
      simp [q]
      omega
    rw [← H_labels (avoid_nd hu q) hp inside,avoid_len hu hq sq]
    simp [U,p,q]
  have sub' : p ⊆ U.erase n := fun i hi =>
    hu.mem_erase_iff.mpr ⟨fun e => na (e ▸ hi),sub hi⟩
  have tree : Solve (H s (n+1) d) (U.erase n) d [p] := by
    rw [← H_labels (hu.erase _) hp sub', List.length_erase_of_mem an]
    simp [p,U]
  have pos : Solve (H s (n+1) d + 1) U (d+1) [q,p] :=
    use_pair hu (by simpa using na) (by simpa using nb) tree
  rw [H_le,show max (H s n (d+1)+1) (H s (n+1) d+2) =
      max (H s n (d+1)) (H s (n+1) d+1)+1 by omega]
  exact join (q := q) ⟨pad neg (Nat.le_max_left _ _),pad pos (Nat.le_max_right _ _)⟩

theorem H_pair_bound (hd : 1 ≤ d) :
    H s (n+2) (d+1) ≤ max (H s n (d+1)+1) (H s (n+1) d+2) := by
  by_cases sn : s ≤ n
  · exact pair_upper sn d
  rw [H_auto (by omega : 1 ≤ d+1) (by omega : n < s+(d+1)),
      H_auto hd (by omega : n+1 < s+d)]
  exact Nat.le_trans (H_le_M _ _ _) (M_le_iff.mpr
    (pair_step (minimax n (d+1)).1 (minimax (n+1) d).1))

#print axioms expand
#print axioms H_pair_bound

end HHW.Single
