import Single.Indices

/-! The indices p and q as maximum first query sizes. -/
namespace HHW.Single
open Lower
variable {s n m d k : Nat} {U A : List Nat} {R : List (List Nat)}

theorem first_distinct (tree : Solve (k+1) U d R) (hu : U.Nodup) :
    ∃ A, A.Nodup ∧ A ⊆ U ∧ Split k U d R A := by
  obtain ⟨q,sub,t⟩ := first_split tree
  let A := U.filter (fun x => x ∈ q)
  have qa : q ⊆ A := fun _ m => List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩
  have aq : A ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  exact ⟨A,hu.sublist List.filter_sublist,(fun _ m => (List.mem_filter.mp m).1),t.neg qa,t.pos aq⟩

theorem split_cost (hu : U.Nodup) (ha : A.Nodup) (sub : A ⊆ U) :
    Split k U d [] A ↔ M (U.length-A.length) d ≤ k ∧ H A.length U.length d ≤ k := by
  unfold Split
  rw [← M_labels (avoid_nd hu _),avoid_len hu ha sub,← H_labels hu ha sub]

/-- Some optimal strategy starts with a query on s distinct items. -/
def First (n d s : Nat) : Prop :=
  1 ≤ M n d ∧ ∃ A, A.Nodup ∧ A ⊆ List.range n ∧ A.length = s ∧
    Split (M n d-1) (List.range n) d [] A

theorem first_iff : First n d s ↔
    s ≤ n ∧ M (n-s) d + 1 ≤ M n d ∧ H s n d + 1 ≤ M n d := by
  constructor
  · rintro ⟨pos,A,ha,sub,rfl,t⟩
    have len := ha.length_le_of_subset sub
    rw [split_cost List.nodup_range ha sub,List.length_range] at t
    rw [List.length_range] at len
    omega
  · rintro ⟨sn,lo,hi⟩
    have sub := List.range_subset.mpr sn
    refine ⟨by omega,List.range s,List.nodup_range,sub,List.length_range,?_⟩
    rw [split_cost List.nodup_range List.nodup_range sub,List.length_range,List.length_range]
    omega

theorem exists_first (hd : 1 ≤ d) (lt : d < n) : ∃ s, First n d s := by
  have pos := Nat.le_trans (H_pos (by decide : 2 ≤ 2) hd lt) (H_le_M _ _ _)
  have tree := ofSolvable (minimax n d).1
  rw [← Nat.sub_add_cancel pos] at tree
  obtain ⟨A,ha,sub,split⟩ := first_distinct tree List.nodup_range
  exact ⟨A.length,pos,A,ha,sub,rfl,split⟩

theorem M_sub (d : Nat) (mn : m ≤ n) : M m d ≤ M n d :=
  M_le_iff.mpr (down_n_le mn (minimax n d).1)

theorem p_first_iff (hd : 1 ≤ d) (hs : 2 ≤ s) :
    First (B d+1) d s ↔ s ≤ p d := by
  rw [first_iff, Profile.next1 hd]
  have key := (p_spec hd).2 s hs
  unfold P at key
  have := p_bounds hd
  have := (B_bounds hd).1
  have neg := M_le_iff.mpr (individual (B d+1-s) d)
  omega

theorem q_first_iff (hd : 1 ≤ d) (hs : 2 ≤ s) (fin : q d = some k) :
    First (B d+2) d s ↔ s ≤ k := by
  obtain ⟨large,_,limit⟩ := q_finite hd fin
  rw [first_iff, (Profile.jump hd).2.mp large]
  have key := limit s hs
  unfold Q at key
  have := q_finite_bounds hd fin
  have := (B_bounds hd).1
  have neg := M_le_iff.mpr (individual (B d+2-s) d)
  omega

theorem p_max (hd : 1 ≤ d) :
    First (B d+1) d (p d) ∧ ∀ s, First (B d+1) d s → s ≤ p d := by
  have lo := (p_spec hd).1
  refine ⟨(p_first_iff hd lo).mpr (Nat.le_refl _),?_⟩
  intro s h
  by_cases hs : 2 ≤ s
  · exact (p_first_iff hd hs).mp h
  · omega

theorem q_max (hd : 1 ≤ d) (fin : q d = some k) :
    First (B d+2) d k ∧ ∀ s, First (B d+2) d s → s ≤ k := by
  have lo := (q_finite_bounds hd fin).1
  refine ⟨(q_first_iff hd lo fin).mpr (Nat.le_refl _),?_⟩
  intro s h
  by_cases hs : 2 ≤ s
  · exact (q_first_iff hd hs fin).mp h
  · omega

/-- The small jump admits a first query on three items and requires
    at least three items in every optimal first query. -/
theorem first_infinite (hd : 1 ≤ d) (inf : q d = none) :
    First (B d+2) d 3 ∧ ∀ s, First (B d+2) d s → 3 ≤ s := by
  have value := Profile.next2 hd
  rw [(q_infinite hd).mp inf] at value
  have bd := (B_bounds hd).1
  have opt := (B_iff hd (by omega : d < B d)).mpr (Nat.le_refl _)
  have all (s : Nat) (f : First (B d+2) d s) : 3 ≤ s := by
    rw [first_iff] at f
    apply Nat.le_of_not_gt
    intro small
    have := M_sub d (by omega : B d ≤ B d+2-s)
    omega
  refine ⟨?_,all⟩
  obtain ⟨s,f⟩ := exists_first hd (by omega : d < B d+2)
  have sz := all s f
  have hi := H_s_mono (B d+2) d sz
  have neg := M_le_iff.mpr (individual (B d+2-3) d)
  rw [first_iff] at f ⊢
  omega

theorem q_infinite_iff_three (hd : 1 ≤ d) :
    q d = none ↔ H 3 (B d+2) d ≤ B d-2 := by
  have := (B_bounds hd).1
  have value := Profile.next2 hd
  constructor
  · intro inf
    have f := first_iff.mp (first_infinite hd inf).1
    rw [(q_infinite hd).mp inf] at value
    omega
  · intro small
    rw [q_infinite hd]
    have neg := M_le_iff.mpr (individual (B d+2-3) d)
    have sub : List.range 3 ⊆ List.range (B d+2) := List.range_subset.mpr (by omega)
    have t : Split (B d-2) (List.range (B d+2)) d [] (List.range 3) := by
      rw [split_cost List.nodup_range List.nodup_range sub,List.length_range,List.length_range]
      omega
    have pos := M_le_iff.mpr (toSolvable (join t))
    have := (Profile.jump hd).1
    omega

theorem p_three (hd : 1 ≤ d) (inf : q d = none) : 3 ≤ p d := by
  rw [← (p_spec hd).2 3 (by decide)]
  exact Nat.le_trans (H_n_mono _ _ (by omega : B d+1 ≤ B d+2))
    ((q_infinite_iff_three hd).mp inf)

#print axioms p_max
#print axioms q_max
#print axioms first_infinite
#print axioms q_infinite_iff_three
#print axioms p_three

end HHW.Single
