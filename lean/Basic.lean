import Propagation
import Concrete

namespace HHW

/-- The minimax value is h, witnessed by a tree and a matching lower bound. -/
def Exact (n d h : Nat) := Solvable n d h ∧ ∀ t < h, ¬ Solvable n d t

/-- Individual testing, with the last answer inferred, attains the minimum. -/
def IndividualOptimal (n d : Nat) := Exact n d (n-1)

/-- The first positive defect count at which individual testing is optimal. -/
def Threshold (n k : Nat) : Prop :=
  1 ≤ k ∧ k < n ∧ ∀ d, 1 ≤ d → d < n → (IndividualOptimal n d ↔ k ≤ d)

theorem Can.weaken_height {h t : Nat} {P : Nat → Prop} (s : Can h P) (ht : h ≤ t) :
    Can t P := by
  induction s generalizing t with
  | leaf one => exact .leaf one
  | ask q _ _ no yes =>
    cases t with
    | zero => omega
    | succ t => exact .ask q (no (by omega)) (yes (by omega))

theorem Solvable.weaken_height {n d h t : Nat}
    (s : Solvable n d h) (ht : h ≤ t) : Solvable n d t := Can.weaken_height s ht

theorem exact_of_adjacent {n d h : Nat} (upper : Solvable n d (h+1))
    (lower : ¬ Solvable n d h) : Exact n d (h+1) :=
  ⟨upper, fun t ht small => lower (small.weaken_height (by omega))⟩

theorem individual_iff {n d : Nat} (hn : 2 ≤ n) :
    IndividualOptimal n d ↔ ¬ Solvable n d (n-2) := by
  constructor
  · intro opt
    exact opt.2 _ (by omega)
  · intro lower
    refine ⟨individual _ _, ?_⟩
    exact fun t ht small => lower (small.weaken_height (by omega))

theorem Exact.concrete {n d h : Nat} (e : Exact n d h) :
    (∃ t : ORTree n, t.height ≤ h ∧ ∀ xs : List Bool,
      xs.length = n → xs.count true = d → t.eval xs = xs) ∧
    ∀ t : ORTree n, (∀ xs : List Bool, xs.length = n → xs.count true = d →
      t.eval xs = xs) → h ≤ t.height := by
  refine ⟨e.1.exists_tree, fun t correct => Nat.le_of_not_gt ?_⟩
  intro lt
  exact e.2 _ lt (solvable_iff_exists_tree.mpr ⟨t, Nat.le_refl _, correct⟩)

end HHW
