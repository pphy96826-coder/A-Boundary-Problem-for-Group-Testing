import Basic
import Monotone

namespace HHW

/-- A short 26-item strategy supplies *all* eight seeds. Each application
    of the descent theorem removes a bad item and saves two questions. -/
theorem seeds_of_one (seed : Solvable 26 8 23) (d : Nat)
    (_hd : 1 ≤ d) (top : d ≤ 8) : Solvable (18+d) d (7+2*d) := by
  suffices step : ∀ t : Nat, ∀ k : Nat, k+t = 8 → Solvable (18+k) k (7+2*k) from
    step (8-d) d (by omega)
  intro t
  induction t with
  | zero =>
    intro k he
    have : k = 8 := by omega
    subst k
    exact seed
  | succ t ih =>
    intro k he
    have s : Solvable (18+k+1) (k+1) (7+2*k+2) := by
      rw [show 7+2*k+2 = 7+2*(k+1) by omega, Nat.add_assoc 18 k 1]
      exact ih (k+1) (by omega)
    exact hhw_step (by omega) (by omega) s

theorem easier_layer {n d k h : Nat} (hk : k ≤ d) (hd : d < n)
    (s : Solvable n d h) : Solvable n k h := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => exact s
  | succ r ih => exact ih (by omega) (down_bad hd s)

theorem threshold_of_neighbors {n d : Nat} (hd : 1 ≤ d) (lt : d+1 < n)
    (short : Solvable n d (n-2)) (hard : ¬ Solvable n (d+1) (n-2)) :
    Threshold n (d+1) := by
  refine ⟨by omega, lt, ?_⟩
  intro k _ kn
  rw [individual_iff (by omega)]
  exact ⟨fun not_s => Nat.le_of_not_gt fun lo =>
      not_s (easier_layer (by omega) (by omega) short),
    fun hi s => hard (easier_layer hi kn s)⟩

theorem diagonal_criterion (upper : Solvable 26 8 23)
    (small : ∀ d : Nat, 1 ≤ d → d ≤ 8 → ¬ Solvable (3*d) d (3*d-2))
    (d : Nat) (hd : 1 ≤ d) : IndividualOptimal (3*d) d ↔ d ≤ 8 := by
  rw [individual_iff (by omega)]
  exact ⟨fun hard => Nat.le_of_not_gt fun hi =>
      hard (diagonal (seeds_of_one upper) d hi),
    small d hd⟩

end HHW
