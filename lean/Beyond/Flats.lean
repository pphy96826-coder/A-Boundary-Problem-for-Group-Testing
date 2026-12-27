import Beyond.Third

/-!
# Two finite stretches of unrestricted costs

An endpoint with the right lower bound certifies the next two sizes
from the path construction. There is a one-test exception at (27,9).
-/

namespace HHW
variable {n d : Nat}

theorem sharp_block (hd : 8 ≤ d)
    (hard : 2*d + n/3 - 1 ≤ M (3*(n/3)) d) :
    M n d = min (n-1) (2*d + n/3 - 1) := by
  have larger := M_le_iff.mpr (down_n_le (by omega : 3*(n/3) ≤ n) (minimax n d).1)
  exact Nat.le_antisymm (Budget.PairTail.uniform hd)
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hard larger))

theorem eight_through_35 (lo : 8 < n) (hi : n ≤ 35) :
    M n 8 = min (n-1) (15 + n/3) := by
  have target : 2*8+n/3-1 = 15+n/3 := by omega
  by_cases small : n ≤ 24
  · have eq := (through_fourteen_or_43 (by decide : 1 ≤ 8) lo (.inl (by decide))).mpr
      (by omega)
    omega
  by_cases few : n < 27
  · have eq := (through_fourteen_or_43 (by decide : 1 ≤ 8)
      (by decide : 8 < 24) (.inl (by decide))).mpr (by decide)
    have large := M_le_iff.mpr (down_n_le (by omega : 24 ≤ n) (minimax n 8).1)
    have cap := Budget.PairTail.uniform (n := n) (by decide : 8 ≤ 8)
    omega
  rw [←target]
  apply sharp_block (by decide)
  rcases (show n/3 = 9 ∨ n/3 = 10 ∨ n/3 = 11 by omega) with a|a|a
  · rw [a]
    exact Nat.le_of_eq eight_flat.1.symm
  · rw [a]
    exact Nat.le_of_eq eight_second.1.symm
  · rw [a]
    exact Nat.le_of_eq eight_third.1.symm

theorem nine_through_32 (lo : 9 < n) (hi : n ≤ 32) :
    M n 9 = if n = 27 then 25 else min (n-1) (17+n/3) := by
  split
  · next eq => rw [eq, M_27_9]
  · next distinct =>
    by_cases small : n ≤ 26
    · have eq := (through_fourteen_or_43 (by decide : 1 ≤ 9) lo (.inl (by decide))).mpr
        (by omega)
      omega
    by_cases few : n < 30
    · have disj : n = 28 ∨ n = 29 := by omega
      rcases disj with rfl|rfl
      · exact M_28_9
      · exact M_29_9
    rw [show 17+n/3 = 2*9+n/3-1 by omega]
    apply sharp_block (by decide)
    rw [show n/3 = 10 by omega]
    exact Nat.le_of_eq Window.thirty.symm

#print axioms sharp_block
#print axioms eight_through_35
#print axioms nine_through_32

end HHW
