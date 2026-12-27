import Budget.ExtraLocal
import Beyond.Unit

/-!
# Sampling the local increments at triangular numbers

If the stabilized deficit has not passed one by d, its growth over k
more counts is bounded by a triangular number. Under a numerical gap
condition, the single new local increment detects any crossing up to
the new count. This subsamples the criterion without losing any finite
prefix ending at a triangular number.
-/

namespace HHW.Budget.Square

open Equal

variable {i j d k m n : Nat}

def tri (m : Nat) := m*(m+1)/2

theorem tri_succ (m : Nat) : tri (m+1) = tri m + (m+1) := by
  have eq : (m+1)*(m+1+1) = m*(m+1)+2*(m+1) := by grind
  unfold tri
  omega

theorem tri_mono (le : i ≤ j) : tri i ≤ tri j := by
  unfold tri
  have := Nat.mul_le_mul le (by omega : i+1 ≤ j+1)
  omega

theorem le_tri (m : Nat) : m ≤ tri m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [tri_succ]
    omega

theorem gamma_step (hd : 1 ≤ d) : gamma (d+1) ≤ gamma d+1 := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨a,s⟩ := exists_last d (d+1) (by omega)
    obtain ⟨b,t⟩ := exists_last (d+1) (d+1+1) (by omega)
    rw [gamma_eq s,gamma_eq t]
    exact (s.deficit_step t).2

/-- A bound on the total growth over a block of consecutive counts. -/
theorem triangular_bound (hd : 1 ≤ d) (cap : gamma d ≤ 1) (k : Nat) :
    gamma (d+k) ≤ k+1 ∧ total gamma (d+k) ≤ total gamma d + k + tri k := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨cap, Nat.le_refl _⟩
  | succ k ih =>
    have := gamma_step (by omega : 1 ≤ d+k)
    rw [← Nat.add_assoc,total,tri_succ]
    omega

/-- One new bit tests a whole interval starting after a known safe count.
    The reverse direction has no gap condition. -/
theorem skip (hd : 9 ≤ d) (cap : gamma d ≤ 1) (room : tri k ≤ d+k+2) :
    bit 4 (d+k) = 1 ↔ gamma (d+k) ≤ 1 := by
  have later : 9 ≤ d+k := by omega
  constructor
  · intro bitone
    have first := (no_plateau shifted hd).mp ((shifted_prefix hd).mpr cap)
    have prior := (score_iff (r := 4) (by omega : 1 ≤ d) 1).mp (by omega)
    have many := (triangular_bound (by omega) cap k).2
    have maxscore := (score_iff (r := 4) (by omega : 1 ≤ d+k) 2).mpr (by omega)
    have par := parity (by omega : 1 ≤ d+k) 4
    exact (shifted_prefix later).mp ((no_plateau shifted later).mpr (by omega))
  · intro yes
    exact (shifted_prefix later).mpr yes (d+k) later (Nat.le_refl _)

private theorem eligible (hm : 4 ≤ m) : 9 ≤ tri m := by
  have := tri_mono hm
  have : tri 4 = 10 := by decide
  omega

/-- A triangular block of samples is equivalent to the pointwise
    deficit test at its last count. -/
theorem triangular_prefix (hm : 4 ≤ m) :
    (∀ j, 4 ≤ j → j ≤ m → bit 4 (tri j) = 1) ↔ gamma (tri m) ≤ 1 := by
  constructor
  · intro samples
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction k with
    | zero =>
      have safe := (shifted_prefix (by decide : 9 ≤ 9)).mp
        ((no_plateau shifted (by decide : 9 ≤ 9)).mpr shifted.first_score)
      exact (skip (d := 9) (k := 1) (by decide) safe (by decide)).mp
        (samples 4 (by decide) (by decide))
    | succ k ih =>
      have before := ih (fun j hj le => samples j hj (by omega))
      rw [← Nat.add_assoc,tri_succ]
      have last := samples (4+k+1) (by omega) (by omega)
      rw [tri_succ] at last
      have room : tri (4+k+1) ≤ tri (4+k)+(4+k+1)+2 := by
        rw [tri_succ]
        omega
      exact (skip (eligible (by omega)) before room).mp last
  · intro cap j hj le
    exact (shifted_prefix (eligible hm)).mpr cap _ (eligible hj) (tri_mono le)

/-- The full and sampled lists detect exactly the same finite prefixes
    whenever the endpoint is triangular. -/
theorem triangular_dense (hm : 4 ≤ m) :
    (∀ j, 4 ≤ j → j ≤ m → bit 4 (tri j) = 1) ↔
    ¬ Solvable (tri m-1) (3*tri m-1) (tri m) (3*tri m-3) := by
  rw [triangular_prefix hm,← shifted_dense (eligible hm),shifted_prefix (eligible hm)]

/-- Only the two adjacent populations at triangular counts are needed. -/
theorem strict_triangle :
    (∀ n d, 1 ≤ d → d < n → n < 3*d → HHW.IndividualOptimal n d) ↔
    (∀ m, 4 ≤ m → bit 4 (tri m) = 1) := by
  rw [strict_local shifted]
  constructor
  · exact fun all m hm => all _ (eligible hm)
  · intro samples d hd
    have enough := (triangular_prefix (by omega : 4 ≤ d)).mp (fun j hj _ => samples j hj)
    exact (shifted_prefix (eligible (by omega : 4 ≤ d))).mpr enough d hd (le_tri d)

/-- Unrestricted finite consequence with only m−3 local comparisons. -/
theorem triangle_finite (hm : 4 ≤ m) (samples : ∀ j, 4 ≤ j → j ≤ m → bit 4 (tri j) = 1)
    (hi : 1 ≤ i) (lt : i < n) (bound : n < 3*i) (small : n ≤ 3*(tri m/3)+7) :
    HHW.IndividualOptimal n i :=
  local_finite (eligible hm) ((shifted_prefix (eligible hm)).mpr
    ((triangular_prefix hm).mp samples)) hi lt bound small

#print axioms gamma_step
#print axioms triangular_bound
#print axioms skip
#print axioms triangular_prefix
#print axioms triangular_dense
#print axioms strict_triangle
#print axioms triangle_finite

end HHW.Budget.Square
