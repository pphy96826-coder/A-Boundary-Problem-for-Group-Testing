import Extension
import Longer.Eleven

/-! The lower bound at (31, 10) fixes the boundary for eleven
    defectives and the threshold through 34 items. -/
namespace HHW

theorem B_eleven : B 11 = 32 :=
  (endpoint_iff (by decide : 9 ≤ 11)).mpr Longer.eleven

theorem through_eleven {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : d ≤ 11) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 11) B_eleven hd lt (.inl hi)

theorem through_34 {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : n ≤ 34) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 11) B_eleven hd lt (.inr hi)

theorem dStar_through_34 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 34) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 11) B_eleven lo hi

theorem ten_band {s : Nat} (hs : s ≤ 3) : M (29+s) 10 = 28+s/2 :=
  band_of_endpoint (t := 11) B_eleven (by decide : 9 ≤ 10) (by decide) hs

theorem M_31_10 : M 31 10 = 29 := ten_band (s := 2) (by decide)

theorem M_32_10 : M 32 10 = 29 := ten_band (s := 3) (by decide)

theorem M_32_11 : M 32 11 = 31 :=
  (B_iff (by decide : 1 ≤ 11) (by decide : 11 < 32)).mpr (Nat.le_of_eq B_eleven.symm)

theorem M_33_11 : M 33 11 = 31 := by
  have h := Profile.next1 (by decide : 1 ≤ 11)
  rw [B_eleven] at h
  exact h

theorem B_bounds_eleven {d : Nat} (hd : 11 ≤ d) :
    2*d+10 ≤ B d ∧ B d ≤ 3*d-1 := by
  have h := B_growth (by decide : 1 ≤ 11) hd
  rw [B_eleven] at h
  omega

theorem dStar_sandwich_eleven {n : Nat} (lo : 31 ≤ n) :
    n/3+1 ≤ dStar n ∧ dStar n ≤ (n-9)/2 := by
  refine ⟨dStar_lower (by omega), ?_⟩
  rw [← individual_at_iff (by omega) (by omega), B_iff (by omega) (by omega)]
  have h := B_bounds_eleven (by omega : 11 ≤ (n-9)/2)
  omega

/-- The two possible outcomes of the next minimax problem, including
    the corresponding threshold for 35 items. -/
theorem next_cases :
    (M 34 11 = 31 ∧ B 12 = 34 ∧ dStar 35 = 13) ∨
    (M 34 11 = 32 ∧ B 12 = 35 ∧ dStar 35 = 12) := by
  have cost := Profile.next2 (by decide : 1 ≤ 11)
  rw [B_eleven, show 32+2 = 34 by decide, show 11+1 = 12 by decide] at cost
  have b := B_bounds_eleven (by decide : 11 ≤ 12)
  have k := dStar_sandwich_eleven (by decide : 31 ≤ 35)
  have h := individual_at_iff (by decide : 1 ≤ 12) (by decide : 12 < 35)
  rw [B_iff (by decide) (by decide)] at h
  omega

#print axioms B_eleven
#print axioms through_eleven
#print axioms through_34
#print axioms dStar_through_34
#print axioms M_31_10
#print axioms M_32_10
#print axioms M_32_11
#print axioms M_33_11
#print axioms B_bounds_eleven
#print axioms dStar_sandwich_eleven
#print axioms next_cases

end HHW
