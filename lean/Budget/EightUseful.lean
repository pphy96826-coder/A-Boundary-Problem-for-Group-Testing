import Budget.EightBase

namespace HHW.Budget.Eight
open Lower (Valid Touch avoid count Canon)
variable {b c d h : Nat} {U X q lo hi : List Nat} {R : List (List Nat)}

/-- Every candidate contributes to the count; this direction allows the
    interval checker to ignore queries with a forced outcome. -/
theorem valid_positive (hx : Valid U d R X) : 0 < count U d R := by
  induction U generalizing d X R with
  | nil =>
    have z := hx.1.length_le_of_subset hx.2.1
    have x : X = [] := List.length_eq_zero_iff.mp (by simpa using z)
    subst X
    have rd := hx.2.2.1
    subst d
    cases R with
    | nil => simp
    | cons p R =>
      obtain ⟨a, ha, _⟩ := hx.2.2.2 p List.mem_cons_self
      contradiction
  | cons a U ih =>
    cases d with
    | zero =>
      have x := List.length_eq_zero_iff.mp hx.2.2.1
      subst X
      cases R with
      | nil => simp
      | cons p R =>
        obtain ⟨i, hi, _⟩ := hx.2.2.2 p List.mem_cons_self
        contradiction
    | succ d =>
      rw [Lower.count_step]
      by_cases ax : a ∈ X
      · have take : Valid U d (R.filter fun p => a ∉ p) (X.erase a) := by
          refine ⟨hx.1.erase _, ?_, ?_, ?_⟩
          · intro i hi
            obtain ⟨ne, hx'⟩ := hx.1.mem_erase_iff.mp hi
            exact (List.mem_cons.mp (hx.2.1 hx')).resolve_left ne
          · rw [List.length_erase_of_mem ax, hx.2.2.1, Nat.succ_sub_one]
          · intro p hp
            obtain ⟨hr, miss⟩ := List.mem_filter.mp hp
            obtain ⟨i, ix, ip⟩ := hx.2.2.2 p hr
            exact ⟨i, hx.1.mem_erase_iff.mpr ⟨by rintro rfl; exact of_decide_eq_true miss ip, ix⟩, ip⟩
        have := ih take
        omega
      · have skip : Valid U (d + 1) R X := by
          refine ⟨hx.1, ?_, hx.2.2⟩
          intro i hi
          exact (List.mem_cons.mp (hx.2.1 hi)).resolve_left (by rintro rfl; exact ax hi)
        have := ih skip
        omega

/-- A shortest nontrivial strategy cannot begin with a forced answer. -/
private theorem shortest (hu : U.Nodup) (multi : 1 < count U d R)
    (t : Solve b (h+1) U d R) :
    ∃ k, k ≤ h ∧ Solve b (k+1) U d R ∧ ¬ Solve b k U d R := by
  induction h with
  | zero =>
    refine ⟨0, Nat.le_refl _, t, ?_⟩
    intro s
    cases s with
    | leaf one => exact Nat.not_le_of_gt multi (Lower.count_one hu one)
  | succ h ih =>
    by_cases short : Solve b (h+1) U d R
    · obtain ⟨k, le, small, no⟩ := ih short
      exact ⟨k, Nat.le_succ_of_le le, small, no⟩
    · exact ⟨_, Nat.le_refl _, t, short⟩

structure Useful (c h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (q : List Nat) : Prop where
  fork : Fork c h U d R q
  miss : ∃ X, Valid (avoid U q) d R X
  hit : ∃ X, Valid U d (q :: R) X

theorem useful (hu : U.Nodup) (multi : 1 < count U d R) (t : Solve b (h+1) U d R) :
    ∃ c q, c ≤ b ∧ (q.length ≤ 2 ∨ c < b) ∧ q ⊆ U ∧ Canon U R q ∧ Useful c h U d R q := by
  obtain ⟨k, le, u, minimal⟩ := shortest hu multi t
  obtain ⟨c, p, cost, size, sub, fork⟩ := first_fork hu u
  obtain ⟨q, sub, canon, len, f⟩ := canonical_fork hu sub fork
  refine ⟨c, q, cost, len.symm ▸ size, sub, canon,
    ⟨Tree.lift f.1 le, Tree.lift f.2 le⟩, ?_, ?_⟩
  · apply Classical.byContradiction
    intro empty
    apply minimal
    apply Tree.weaken _ cost
    apply Tree.mono f.2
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
    apply Tree.weaken _ cost
    apply Tree.mono f.1
    intro X hx
    refine ⟨hx.1, ?_, hx.2.2⟩
    intro i hi
    refine List.mem_filter.mpr ⟨hx.2.1 hi, decide_eq_true ?_⟩
    intro iq
    exact empty ⟨X, hx.1, hx.2.1, hx.2.2.1, List.forall_mem_cons.mpr ⟨⟨i,hi,iq⟩, hx.2.2.2⟩⟩

theorem Useful.lo_pos (s : Useful c h U d R q) (l : lo ⊆ q) :
    0 < count (avoid U lo) d R := by
  obtain ⟨X, hx⟩ := s.miss
  apply valid_positive (X := X)
  refine ⟨hx.1, ?_, hx.2.2⟩
  intro i hi
  obtain ⟨mem, miss⟩ := List.mem_filter.mp (hx.2.1 hi)
  exact List.mem_filter.mpr ⟨mem, decide_eq_true (fun a => of_decide_eq_true miss (l a))⟩

theorem Useful.hi_lt (s : Useful c h U d R q) (u : q ⊆ hi) :
    count (avoid U hi) d R < count U d R := by
  obtain ⟨X, hx⟩ := s.hit
  have pos : 0 < count U d (hi :: R) := by
    apply valid_positive (X := X)
    obtain ⟨⟨i,ix,iq⟩,rest⟩ := List.forall_mem_cons.mp hx.2.2.2
    exact ⟨hx.1,hx.2.1,hx.2.2.1,List.forall_mem_cons.mpr ⟨⟨i,ix,u iq⟩,rest⟩⟩
  have := Lower.count_split U d R hi
  omega

end HHW.Budget.Eight
