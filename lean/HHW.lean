import Arithmetic
import Lower

namespace HHW

/-- The embedded 26-item strategy also attains the minimax value. -/
theorem exact26 : Exact 26 8 23 :=
  exact_of_adjacent upper26 Lower.notSolvable_26_8_22

/-- Exactly nine defective items among 27. -/
theorem exact27 : Exact 27 9 25 :=
  exact_of_adjacent upper27 Lower.notSolvable_27_9_24

theorem exact27_10 : Exact 27 10 26 :=
  exact_of_adjacent (individual 27 10) Lower.notSolvable_27_10_25

theorem threshold27 : Threshold 27 10 :=
  threshold_of_neighbors (by decide) (by decide) upper27 Lower.notSolvable_27_10_25

/-- Explicit statement in the legal adaptive Boolean OR-tree model. -/
theorem exact27_concrete :
    (∃ t : ORTree 27, t.height ≤ 25 ∧ ∀ xs : List Bool,
      xs.length = 27 → xs.count true = 9 → t.eval xs = xs) ∧
    ∀ t : ORTree 27, (∀ xs : List Bool, xs.length = 27 → xs.count true = 9 →
      t.eval xs = xs) → 25 ≤ t.height := exact27.concrete

theorem M_26_8 : M 26 8 = 23 := M_eq_iff.mpr exact26

theorem M_27_9 : M 27 9 = 25 := M_eq_iff.mpr exact27

theorem M_27_10 : M 27 10 = 26 := M_eq_iff.mpr exact27_10

theorem dStar_27 : dStar 27 = 10 := (dStar_iff (by decide)).mpr threshold27

theorem at_27 (d : Nat) (hd : 1 ≤ d) (lt : d < 27) :
    M 27 d = 26 ↔ 10 ≤ d := by
  rw [← dStar_27]
  exact individual_at_iff hd lt

theorem exact_counterexample : M 27 9 = 25 ∧ 25 < 27 - 1 ∧ 27 = 3 * 9 :=
  ⟨M_27_9, by decide, by decide⟩

theorem counterexample_tree :
    ∃ t : ORTree 27, t.height = 25 ∧
      t.Pruned (fun xs => xs.length = 27 ∧ xs.count true = 9) ∧
      ∀ xs : List Bool, xs.length = 27 → xs.count true = 9 → t.eval xs = xs := by
  obtain ⟨t, le, pruned, correct⟩ := upper27.exists_pruned_tree
  exact ⟨t, Nat.le_antisymm le (exact27_concrete.2 t correct), pruned, correct⟩

#print axioms M_26_8
#print axioms M_27_9
#print axioms M_27_10
#print axioms dStar_27
#print axioms counterexample_tree
#print axioms save_on_third
#print axioms recurrence
#print axioms exact26
#print axioms exact27
#print axioms exact27_10
#print axioms threshold27
#print axioms exact27_concrete

end HHW
