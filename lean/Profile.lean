import Arithmetic

namespace HHW.Profile

theorem next1 {d : Nat} (hd : 1 ≤ d) :
    M (B d + 1) d = B d - 1 := M_eq_iff.mpr (B_spec hd).after

theorem jump {d : Nat} (hd : 1 ≤ d) :
    (B (d+1) = B d + 2 ∨ B (d+1) = B d + 3) ∧
    (B (d+1) = B d + 3 ↔ M (B d+2) d = B d) := by
  rw [recurrence hd]
  split <;> omega

theorem next2 {d : Nat} (hd : 1 ≤ d) :
    M (B d + 2) d + 3 = B (d+1) := by
  have dn := (B_spec hd).1
  have ub : M (B d+2) d ≤ B d-1+1 := M_le_iff.mpr (add_one (by omega : d < B d+1) (B_spec hd).after.1)
  have lb : M (B d+1) d ≤ M (B d+2) d := M_le_iff.mpr (down_n (n := B d+1) (minimax (B d+2) d).1)
  have one := next1 hd
  obtain ⟨cases, exact⟩ := jump hd
  omega

/-- Once individual testing has stopped being optimal, the whole tail
    is bounded by the next threshold. -/
theorem upper {n d : Nat} (hd : 1 ≤ d) (hn : B d < n) :
    2 * M n d + 5 ≤ n + B (d+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have dn := (B_spec hd).1
    have slack := (jump hd).1
    by_cases one : n = B d+1
    · subst n
      have := next1 hd
      omega
    by_cases two : n = B d+2
    · subst n
      have := next2 hd
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have dt : d < m := by omega
    have short : M m d + 1 < m := by
      have le : M m d ≤ m-1 := M_le_iff.mpr (individual m d)
      have iff := B_iff hd dt
      omega
    have prev := ih m (by omega) (by omega)
    have bound := M_le_iff.mpr (add_two dt short (minimax m d).1)
    omega

/-- Equivalently, the next threshold is the best possible constant for
    this affine upper bound. Equality already occurs at one of the
    first two sizes after the current threshold. -/
theorem optimal_constant {d : Nat} (hd : 1 ≤ d) (r : Nat) :
    B (d+1) ≤ r ↔ ∀ n, B d < n → 2*M n d + 5 ≤ n + r := by
  constructor
  · exact fun h n hn => Nat.le_trans (upper hd hn) (Nat.add_le_add_left h n)
  · intro h
    have dn := (B_spec hd).1
    have one := next1 hd
    have two := next2 hd
    have a := h (B d+1) (by omega)
    have b := h (B d+2) (by omega)
    have slack := (jump hd).1
    omega

theorem first_three {d : Nat} (hd : 1 ≤ d)
    (high : B (d+1) = B d+3) (s : Nat) (hs : s ≤ 3) :
    M (B d + s) d = B d - 1 + s/2 := by
  have dn := (B_spec hd).1
  have two := next2 hd
  have a := upper (n := B d+3) hd (by omega)
  have b := M_le_iff.mpr (down_n (n := B d+2) (minimax (B d+3) d).1)
  have cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · simpa using (M_eq_iff.mpr (B_spec hd).2.1)
  · simpa using next1 hd
  · omega
  · omega

theorem small_band (base : ¬ Solvable 23 7 20) {d s : Nat}
    (hd : 1 ≤ d) (ht : d ≤ 7) (hs : s ≤ 3) :
    M (3*d+s) d = 3*d-1+s/2 := by
  have diag (t : Nat) (lo : 1 ≤ t) (hi : t ≤ 8) : B t = 3*t := by
    have sol := (individual_iff (by omega : 2 ≤ 3*t)).mpr (TwoFacts.first_eight base t lo hi)
    have lower := ((B_spec lo).iff (by omega : t < 3*t)).mp sol
    exact Nat.le_antisymm (B_bounds lo).2 lower
  have bd := diag d hd (by omega)
  have next := diag (d+1) (by omega) (by omega)
  rw [← bd]
  exact first_three hd (by omega) s hs

#print axioms upper
#print axioms optimal_constant
#print axioms small_band

end HHW.Profile
