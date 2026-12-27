import Beyond.Allowance
import Budget.WidthSparse
import Budget.WidthEven

/-!
# The first saving over singletons and pairs for an even number of good items

The total allowance is determined here without external hypotheses.
For the positive allowance, the 26-item exclusion is stated separately.
-/
namespace HHW.Budget
variable {w n d b z : Nat}

def enoughEven (a n d : Nat) : Prop :=
  (d ≤ a ∧ 3*d+4 ≤ n) ∨ (9 ≤ a ∧ d+18 ≤ n)

private theorem enough_joint (hd : 1 ≤ d) (region : 3*d ≤ n)
    (even : (n-d)%2 = 0) (ok : enoughEven (min b z) n d) :
    Joint 5 b z n d ((n+3*d)/2-2) := by
  rcases ok with ⟨a,c⟩|⟨a,c⟩
  · have y := Joint.extend (by decide : 2 ≤ 3) (by omega : d < 3*d+4) (by omega)
      (WidthSparse.plus_four d) c
    exact (JointTree.expand y (by omega) (by omega) (by omega)).lift (by omega)
  · exact (Joint.upper (.inr c) (.inl ⟨by decide,by omega⟩) (by omega)).lift (by omega)

private theorem necessary_even (hd : 1 ≤ d) (region : 3*d ≤ n)
    (even : (n-d)%2 = 0) (s : Solvable b n d ((n+3*d)/2-2)) :
    3*d+4 ≤ n ∨ d+18 ≤ n := by
  apply (WidthEven.improve_iff hd region even).mp
  have t := M_le_iff.mpr s.forget
  unfold WidthEven.pairCost
  omega

/-- For every total allowance, including the endpoints with d ≤ 8. -/
theorem total_even_iff (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Solvable b n d ((n+3*d)/2-2) ↔ enoughEven b n d := by
  constructor
  · intro s
    have good := necessary_even hd region even s
    by_cases enough : 9 ≤ b
    · unfold enoughEven; omega
    by_cases small : b < d
    · have bound := (through_eight (by omega) small (by omega : d < n)).mp s
      omega
    by_cases edge : n = 26 ∧ d = 8
    · rcases edge with ⟨rfl,rfl⟩
      exact (enough ((least_budget26 (b := b)).mp s)).elim
    unfold enoughEven; omega
  · intro ok
    exact (enough_joint (b := b) (z := b) hd region even (by simpa using ok)).toCapped.forget

/-- A matching criterion under a bound on positive large answers only. -/
theorem positive_even_of_check (check : ¬ PositiveOnly 8 26 8 23)
    (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    PositiveOnly z n d ((n+3*d)/2-2) ↔ enoughEven z n d := by
  constructor
  · intro s
    obtain ⟨w,hw,t⟩ := s.joint
    have good := necessary_even hd region even t.toCapped.forget
    by_cases enough : 9 ≤ z
    · unfold enoughEven; omega
    by_cases small : z < d
    · have bound := (positive_eight_of_check check (by omega) small (by omega : d < n)).mp s
      omega
    by_cases edge : n = 26 ∧ d = 8
    · rcases edge with ⟨rfl,rfl⟩
      have bigger : Joint w 23 8 26 8 23 := JointTree.expand t (Nat.le_refl _) (by omega) (Nat.le_refl _)
      exact (check bigger.positive_only).elim
    unfold enoughEven; omega
  · intro ok
    exact (enough_joint (b := z) (z := z) hd region even (by simpa using ok)).positive_only

/-- For widths at least five, one strategy realizes both constraints. -/
theorem wide_even_of_check (check : ¬ PositiveOnly 8 26 8 23) (hw : 5 ≤ w)
    (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Joint w b z n d ((n+3*d)/2-2) ↔ enoughEven (min b z) n d := by
  constructor
  · intro s
    exact (positive_even_of_check check hd region even).mp s.limit.positive_only
  · intro ok
    exact JointTree.expand (enough_joint hd region even ok) (Nat.le_refl _) (Nat.le_refl _) hw

/-- The two cutoffs at width four meet the sparse construction.
The two finite exclusions are the only numerical hypotheses. -/
theorem four_even_of_checks (check : ¬ PositiveOnly 8 26 8 23)
    (narrow : ¬ Capped 4 9 29 9 26) (hd : 1 ≤ d) (region : 3*d ≤ n)
    (even : (n-d)%2 = 0) :
    Joint 4 b z n d ((n+3*d)/2-2) ↔
      (d ≤ min b z ∧ 3*d+4 ≤ n) ∨ (10 ≤ b ∧ 9 ≤ z ∧ d+18 ≤ n) := by
  constructor
  · intro s
    have e := (positive_even_of_check check hd region even).mp s.limit.positive_only
    unfold enoughEven at e
    by_cases many : 10 ≤ d
    · have exactRow := (joint_even_of_checks check narrow (by decide : 4 ≤ 4) many region even).mp s
      omega
    by_cases space : 3*d+4 ≤ n
    · omega
    rcases (show (n=3*d ∧ d=9) ∨ (n=3*d+2 ∧ 8 ≤ d) by omega) with
      ⟨rfl,eq⟩|⟨rfl,hi⟩
    · subst d
      have row := (joint_diagonal_of_checks (b := b) (z := z) check narrow
        (by decide : 4 ≤ 4) (by decide : 9 ≤ 9)).mp s
      omega
    · rw [show (3*d+2+3*d)/2-2 = 3*d-1 by omega] at s
      have row := (joint_shifted_of_checks check narrow (by decide : 4 ≤ 4) hi).mp s
      omega
  · rintro (⟨a,c⟩|⟨a,p,c⟩)
    · have y := Joint.extend (by decide : 2 ≤ 3) (by omega : d < 3*d+4) (by omega)
        (WidthSparse.plus_four d) c
      exact (JointTree.expand y (by omega) (by omega) (by omega)).lift (by omega)
    · exact (Joint.upper (.inr c) (.inr ⟨by decide,a⟩) p).lift (by omega)

#print axioms four_even_of_checks
#print axioms total_even_iff
#print axioms positive_even_of_check
#print axioms wide_even_of_check
end HHW.Budget
