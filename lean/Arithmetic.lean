import Extent

namespace HHW

private theorem exists_exact (n d : Nat) : ∃ t, Exact n d t := by
  suffices ∀ h, Solvable n d h → ∃ t, Exact n d t from this _ (individual n d)
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro upper
    by_cases shorter : ∃ t, t < h ∧ Solvable n d t
    · obtain ⟨t, ht, s⟩ := shorter
      exact ih t ht s
    · exact ⟨h, upper, fun t ht s => shorter ⟨t, ht, s⟩⟩

/-- Minimum worst-case number of adaptive OR tests. -/
noncomputable def M (n d : Nat) : Nat := Classical.choose (exists_exact n d)

theorem minimax (n d : Nat) : Exact n d (M n d) := Classical.choose_spec (exists_exact n d)

theorem M_le_iff {n d h : Nat} : M n d ≤ h ↔ Solvable n d h :=
  ⟨(minimax n d).1.weaken_height, fun s =>
    Nat.le_of_not_gt fun lt => (minimax n d).2 h lt s⟩

theorem M_eq_iff {n d h : Nat} : M n d = h ↔ Exact n d h := by
  constructor
  · intro e
    exact e ▸ minimax n d
  · intro e
    exact Nat.le_antisymm (M_le_iff.mpr e.1)
      (Nat.le_of_not_gt fun lt => e.2 _ lt (minimax n d).1)

theorem M_individual {n d : Nat} : M n d = n-1 ↔ IndividualOptimal n d := M_eq_iff

/-- Least positive bad count for which the optimum is n-1. The convention
    for n < 2 is 0, as there are then no layers with 1 ≤ d < n. -/
noncomputable def dStar (n : Nat) : Nat :=
  if h : 2 ≤ n then Classical.choose (Threshold.exists_for n h) else 0

theorem dStar_spec {n : Nat} (hn : 2 ≤ n) : Threshold n (dStar n) := by
  rw [dStar, dif_pos hn]
  exact Classical.choose_spec (Threshold.exists_for n hn)

theorem dStar_iff {n k : Nat} (hn : 2 ≤ n) : dStar n = k ↔ Threshold n k := by
  exact ⟨fun e => e ▸ dStar_spec hn, fun t => (dStar_spec hn).unique t⟩

theorem individual_at_iff {n d : Nat} (hd : 1 ≤ d) (lt : d < n) :
    M n d = n-1 ↔ dStar n ≤ d :=
  M_individual.trans ((dStar_spec (n := n) (by omega)).2.2 d hd lt)

/-- Last problem size for which individual testing is optimal at d bad
    items. Only the case d ≥ 1 is needed. -/
noncomputable def B (d : Nat) : Nat :=
  if h : 1 ≤ d then Classical.choose (exists_last d h) else 0

theorem B_spec {d : Nat} (hd : 1 ≤ d) : Last (B d) d := by
  rw [B, dif_pos hd]
  exact Classical.choose_spec (exists_last d hd)

theorem B_iff {n d : Nat} (hd : 1 ≤ d) (lt : d < n) :
    M n d = n-1 ↔ n ≤ B d := M_individual.trans ((B_spec hd).iff lt)

theorem B_one : B 1 = 3 := (B_spec (by decide)).unique last_one

theorem recurrence {d : Nat} (hd : 1 ≤ d) :
    B (d+1) = B d + 2 + if M (B d + 2) d = B d then 1 else 0 := by
  have eq := (B_spec (by omega : 1 ≤ d+1)).unique (next_last hd (B_spec hd))
  classical
  simpa only [M_eq_iff] using eq

theorem B_bounds {d : Nat} (hd : 1 ≤ d) : 2*d+1 ≤ B d ∧ B d ≤ 3*d :=
  (B_spec hd).bounds hd

theorem B_growth {d e : Nat} (hd : 1 ≤ d) (le : d ≤ e) :
    B d + 2*(e-d) ≤ B e ∧ B e ≤ B d + 3*(e-d) :=
  (B_spec hd).growth (B_spec (by omega)) hd le

theorem save_on_third (d : Nat) (hd : 9 ≤ d) :
    M (3*d) d ≤ 3*d-2 := M_le_iff.mpr (all_ge_nine d hd)

theorem B_strict {d : Nat} (hd : 9 ≤ d) : B d < 3*d := by
  apply Nat.lt_of_not_ge
  intro ge
  exact all_fail d hd ((B_spec (d := d) (by omega)).iff (by omega) |>.mpr ge)

theorem dStar_lower {n : Nat} (hn : 27 ≤ n) : n/3+1 ≤ dStar n :=
  threshold_lower (dStar_spec (by omega)) hn

theorem dStar_strict {n : Nat} (hn : 27 ≤ n) : n < 3*dStar n := by
  have := dStar_lower hn
  omega

theorem general_bound {n d : Nat} (h : 17 ≤ n-d) :
    M n d ≤ min (n-1) ((n-d+1)/2+2*d-2) := M_le_iff.mpr (general_upper n d h)

end HHW
