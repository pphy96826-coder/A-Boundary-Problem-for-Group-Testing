import Budget.EqualBounds

/-!
# A projected layer bound and the critical-budget lower bound

A short tree with score at least d+2 must have height at least 3d−1.
The proof projects along short steps until a suitable shifted layer
has more inputs than the remaining leaves. This lets us use the
critical-budget lower bound already at d²+1−G_d for d at least two.
-/

namespace HHW.Budget.Equal

open Lower (binom)

variable {b d h j n r : Nat} {U : List Nat} {R : List (List Nat)}

/-- A tree whose height is below 3d−1 would project to a tree on
    4i+1 items and i defectives of height at most 3i−1. -/
theorem projected_height (hd : 1 ≤ d) (dn : d < n) (short : h+2 ≤ n)
    (score : d+2+2*h ≤ n+3*d) (s : Solvable b n d h) : 3*d ≤ h+1 := by
  induction d generalizing n h with
  | zero => omega
  | succ d ih =>
    by_cases small : d = 0
    · have := twice_bad dn short s
      omega
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k,rfl,t⟩ := shortStep dn (by omega) s
      have prev := ih (by omega) (by omega) (by omega) (by omega) t
      apply Nat.le_of_not_gt
      intro bad
      have small := HHW.down_n_le (by omega : 4*d+1 ≤ n) t.forget
      have cap := Lower.count_le List.nodup_range (Lower.ofSolvable small)
      change binom (List.range (4*d+1)).length d ≤ 2^k at cap
      rw [List.length_range,show k = 3*d-1 by omega] at cap
      exact Nat.not_lt_of_le cap (shifted_count (by omega))

theorem projected_criterion (large : r+2 ≤ j) (first : 4 ≤ j) : Criterion gamma j r := by
  intro d n h hd dr dn short score s
  have ht := projected_height hd dn short (by omega) s
  have pay := gamma_bound hd
  omega

/-- Positive sets need only have size at least two. The threshold
    uses the number of free items plus the number of disjoint sets. -/
theorem projected_marked_lower (hd : 2 ≤ d) (fam : Family U R)
    (space : R.flatten.length + d*d + 1 ≤ U.length + R.length + total gamma d)
    (t : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  have size : 2*d+R.length+1 ≤ U.length := by
    have g := total_bound d
    have marks : 2*R.length ≤ R.flatten.length :=
      (show Family R.flatten R from ⟨fam.apart,fam.apart,List.Subset.refl _,fam.size⟩).card
    by_cases small : d = 2
    · subst d
      rw [(zero_through_eight (by decide : 2 ≤ 8)).1] at space
      omega
    have sq := Nat.mul_le_mul_left d (by omega : 3 ≤ d)
    omega
  by_cases enough : U.length+R.length+2*d ≤ 2*h+1
  · rw [target_le]
    have le := Nat.mul_le_mul_left (d+1) enough
    have a : d*(U.length+R.length+3*d+1)+(U.length+R.length)+(d+1) =
        (d+1)*(U.length+R.length+2*d)+d*d+1 := by grind
    have b : (d+1)*(2*h+1) = 2*(d+1)*h + (d+1) := by grind
    omega
  let j := U.length+R.length+3*d-2*h
  have cr : Criterion gamma j d :=
    projected_criterion (r := d) (j := j) (by unfold j; omega) (by unfold j; omega)
  have bound := account cr fam (Nat.le_refl _) (.inr (by unfold j; omega)) t
  rw [target_le]
  have a : d*(U.length+R.length+3*d+1) = d*(j+1)+d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by unfold j; omega)
  have b : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  omega

theorem projected_lower (hd : 2 ≤ d) (space : d*d+1 ≤ n+total gamma d)
    (t : Solvable d n d h) : target n 0 d 0 (total gamma d) ≤ h := by
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  simpa using projected_marked_lower hd fam (by simpa using space) t

#print axioms projected_height
#print axioms projected_marked_lower
#print axioms projected_lower

end HHW.Budget.Equal
