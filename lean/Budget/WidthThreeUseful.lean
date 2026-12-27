import Budget.WidthThreeBase

namespace HHW.Budget.WidthThree.Engine
open Lower (Valid Touch avoid count Canon)
variable {W b c d h : Nat} {U X q lo hi : List Nat} {R : List (List Nat)}

open Eight (valid_positive)

private theorem shortest (hu : U.Nodup) (multi : 1 < count U d R)
    (t : Solve W b (h+1) U d R) :
    ∃ k, k ≤ h ∧ Solve W b (k+1) U d R ∧ ¬ Solve W b k U d R := by
  induction h with
  | zero =>
    refine ⟨0, Nat.le_refl _, t, ?_⟩
    intro s
    cases s with
    | leaf one => exact Nat.not_le_of_gt multi (Lower.count_one hu one)
  | succ h ih =>
    by_cases short : Solve W b (h+1) U d R
    · obtain ⟨k, le, small, no⟩ := ih short
      exact ⟨k, Nat.le_succ_of_le le, small, no⟩
    · exact ⟨_, Nat.le_refl _, t, short⟩

structure Useful (W : Nat) (c h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (q : List Nat) : Prop where
  fork : Fork W c h U d R q
  miss : ∃ X, Valid (avoid U q) d R X
  hit : ∃ X, Valid U d (q :: R) X

theorem useful (hu : U.Nodup) (multi : 1 < count U d R) (t : Solve W b (h+1) U d R) :
    ∃ c q, q.length ≤ W ∧ c ≤ b ∧ (q.length ≤ 2 ∨ c < b) ∧ q ⊆ U ∧ Canon U R q ∧ Useful W c h U d R q := by
  obtain ⟨k, le, u, minimal⟩ := shortest hu multi t
  obtain ⟨c, p, width, cost, size, sub, fork⟩ := first_fork hu u
  obtain ⟨q, sub, canon, len, f⟩ := canonical_fork hu sub fork
  refine ⟨c, q, len.symm ▸ width, cost, len.symm ▸ size, sub, canon,
    ⟨CappedTree.lift f.1 le, CappedTree.lift f.2 le⟩, ?_, ?_⟩
  · apply Classical.byContradiction
    intro empty
    apply minimal
    apply CappedTree.weaken _ cost
    apply CappedTree.mono f.2
    intro X hx
    refine ⟨hx.1, hx.2.1, hx.2.2.1, List.forall_mem_cons.mpr ⟨?_, hx.2.2.2⟩⟩
    apply Classical.byContradiction
    intro miss
    apply empty
    refine ⟨X, hx.1, ?_, hx.2.2⟩
    intro i hi
    exact List.mem_filter.mpr ⟨hx.2.1 hi, decide_eq_true (fun iq => miss ⟨i,hi,iq⟩)⟩
  · apply Classical.byContradiction
    intro empty
    apply minimal
    apply CappedTree.weaken _ cost
    apply CappedTree.mono f.1
    intro X hx
    refine ⟨hx.1, ?_, hx.2.2⟩
    intro i hi
    refine List.mem_filter.mpr ⟨hx.2.1 hi, decide_eq_true ?_⟩
    intro iq
    exact empty ⟨X, hx.1, hx.2.1, hx.2.2.1, List.forall_mem_cons.mpr ⟨⟨i,hi,iq⟩, hx.2.2.2⟩⟩

theorem Useful.lo_pos (s : Useful W c h U d R q) (l : lo ⊆ q) :
    0 < count (avoid U lo) d R := by
  obtain ⟨X, hx⟩ := s.miss
  apply valid_positive (X := X)
  refine ⟨hx.1, ?_, hx.2.2⟩
  intro i hi
  obtain ⟨mem, miss⟩ := List.mem_filter.mp (hx.2.1 hi)
  exact List.mem_filter.mpr ⟨mem, decide_eq_true (fun a => of_decide_eq_true miss (l a))⟩

theorem Useful.hi_lt (s : Useful W c h U d R q) (u : q ⊆ hi) :
    count (avoid U hi) d R < count U d R := by
  obtain ⟨X, hx⟩ := s.hit
  have pos : 0 < count U d (hi :: R) := by
    apply valid_positive (X := X)
    obtain ⟨⟨i,ix,iq⟩,rest⟩ := List.forall_mem_cons.mp hx.2.2.2
    exact ⟨hx.1,hx.2.1,hx.2.2.1,List.forall_mem_cons.mpr ⟨⟨i,ix,u iq⟩,rest⟩⟩
  have := Lower.count_split U d R hi
  omega

end HHW.Budget.WidthThree.Engine
