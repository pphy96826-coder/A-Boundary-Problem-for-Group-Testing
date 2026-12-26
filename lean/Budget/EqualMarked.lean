import Budget.EqualBounds

/-!
# A quadratic lower bound allowing initial positive sets

The count d is in excess of one defective per positive set.
There is no upper bound on the number or sizes of the disjoint
positive sets. Each set must have size at least two.
-/

namespace HHW.Budget.Equal

variable {d h : Nat} {U : List Nat} {R : List (List Nat)}

/-- The free-space threshold also permits one unit of compression for
    each given set. The number of actual defectives is d + R.length. -/
theorem marked_quadratic_lower (hd : 2 ≤ d) (fam : Family U R)
    (space : R.flatten.length + 2*d*d ≤ U.length + R.length + total gamma d)
    (t : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  have size : d+R.length+2 ≤ U.length := by
    have sq := Nat.mul_le_mul_left d hd
    have g := total_bound d
    have marks : 2*R.length ≤ R.flatten.length :=
      (show Family R.flatten R from ⟨fam.apart,fam.apart,List.Subset.refl _,fam.size⟩).card
    rw [Nat.mul_assoc] at space
    omega
  obtain ⟨cost,compressed⟩ := fam.compress (by omega) t
  have tall : d+R.length+1 ≤ h := by
    by_cases short : h+2 ≤ U.length
    · have := twice_bad (by omega) (by omega) compressed
      omega
    omega
  by_cases enough : U.length+R.length+d ≤ 2*h
  · rw [target_le]
    have le := Nat.mul_le_mul_left (d+1) enough
    have a : d*(U.length+R.length+3*d+1)+(U.length+R.length) =
        (d+1)*(U.length+R.length+d)+2*d*d := by grind
    have b : (d+1)*(2*h) = 2*(d+1)*h := by grind
    omega
  let j := U.length+R.length+3*d-2*h
  have cr : Criterion gamma j d :=
    sharper (r := d) (j := j) (by unfold j; omega) (by unfold j; omega)
  have bound := account cr fam (Nat.le_refl _) (.inr (by unfold j; omega)) t
  rw [target_le]
  have a : d*(U.length+R.length+3*d+1) = d*(j+1)+d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by unfold j; omega)
  have b : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  omega

#print axioms marked_quadratic_lower

end HHW.Budget.Equal
