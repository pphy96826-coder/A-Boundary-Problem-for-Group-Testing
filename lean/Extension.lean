import Complete
import Longer.Ten

/-! A lower bound at (3t−2, t−1) determines the individual-testing
    threshold through 3t+1 items and through t defective items. -/
namespace HHW

/-- One lower bound at the preceding defective count detects whether
    the last optimal size attains its upper bound at t. -/
theorem endpoint_iff {t : Nat} (ht : 9 ≤ t) :
    B t = 3*t-1 ↔ ¬ Solvable (3*t-2) (t-1) (3*t-5) := by
  have h := individual_pair_iff (n := 3*t-2) (d := t-1) (by omega) (by omega)
  rw [show 3*t-2+1 = 3*t-1 by omega, show t-1+1 = t by omega,
      show 3*t-2-3 = 3*t-5 by omega, ← M_individual, B_iff (by omega) (by omega)] at h
  rw [← h]
  have := B_strict ht
  omega

/-- A single attained endpoint forces every intervening jump to be three. -/
theorem B_of_endpoint {t d : Nat} (top : B t = 3*t-1) (lo : 9 ≤ d) (hi : d ≤ t) :
    B d = 3*d-1 := by
  have := B_growth (by omega : 1 ≤ d) hi
  have := B_strict lo
  omega

/-- Every problem with at most t defectives or at most 3t+1 items is settled. -/
theorem optimal_of_endpoint {t n d : Nat} (ht : 9 ≤ t) (top : B t = 3*t-1)
    (hd : 1 ≤ d) (lt : d < n) (range : d ≤ t ∨ n ≤ 3*t+1) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) := by
  rw [B_iff hd lt]
  by_cases small : d ≤ 8
  · rw [B_through_eight d hd small]
    omega
  by_cases within : d ≤ t
  · rw [B_of_endpoint top (by omega) within]
    omega
  have := B_growth (by omega : 1 ≤ t) (by omega : t ≤ d)
  omega

theorem dStar_of_endpoint {t n : Nat} (ht : 9 ≤ t) (top : B t = 3*t-1)
    (lo : 2 ≤ n) (hi : n ≤ 3*t+1) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 := by
  by_cases small : n < 27
  · exact dStar_table lo (by omega)
  rw [if_neg small]
  apply Nat.le_antisymm _ (dStar_lower (by omega))
  rw [← individual_at_iff (by omega) (by omega),
      optimal_of_endpoint ht top (by omega) (by omega) (.inr hi)]
  omega

/-- The exact cost of the four sizes from the last optimal one through
    the third size after it, at each forced jump of three. -/
theorem band_of_endpoint {t d s : Nat} (top : B t = 3*t-1)
    (lo : 9 ≤ d) (hi : d < t) (hs : s ≤ 3) :
    M (3*d-1+s) d = 3*d-2+s/2 := by
  have cur := B_of_endpoint top lo (by omega)
  have next := B_of_endpoint top (by omega : 9 ≤ d+1) hi
  have a := Profile.first_three (by omega : 1 ≤ d) (by omega) s hs
  rw [cur, show 3*d-1-1 = 3*d-2 by omega] at a
  exact a

/-- Thus even a cofinal sequence of these lower bounds would give the
    full strict classification after size 26. -/
theorem strict_classification_iff :
    (∀ n d, 1 ≤ d → d < n → 27 ≤ n → (M n d = n-1 ↔ n < 3*d)) ↔
    (∀ k, ∃ t, k ≤ t ∧ ¬ Solvable (3*t-2) (t-1) (3*t-5)) := by
  constructor
  · intro h k
    let t := k+10
    have ht : 10 ≤ t := by omega
    refine ⟨t, by omega, (endpoint_iff (by omega)).mp ?_⟩
    have e := h (3*t-1) t (by omega) (by omega) (by omega)
    rw [B_iff (by omega) (by omega)] at e
    have := B_strict (by omega : 9 ≤ t)
    omega
  · intro h n d hd lt hn
    obtain ⟨t, le, lower⟩ := h (d+9)
    have ht : 9 ≤ t := by omega
    rw [optimal_of_endpoint ht ((endpoint_iff ht).mpr lower) hd lt (.inl (by omega))]
    omega

theorem B_ten : B 10 = 29 := (endpoint_iff (by decide : 9 ≤ 10)).mpr Longer.ten

theorem through_ten {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : d ≤ 10) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 10) B_ten hd lt (.inl hi)

theorem through_31 {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : n ≤ 31) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 10) B_ten hd lt (.inr hi)

theorem dStar_through_31 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 31) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 10) B_ten lo hi

theorem nine_band {s : Nat} (hs : s ≤ 3) : M (26+s) 9 = 25+s/2 :=
  band_of_endpoint (t := 10) B_ten (by decide : 9 ≤ 9) (by decide) hs

theorem M_28_9 : M 28 9 = 26 := nine_band (s := 2) (by decide)

theorem M_29_9 : M 29 9 = 26 := nine_band (s := 3) (by decide)

theorem M_29_10 : M 29 10 = 28 :=
  (B_iff (by decide : 1 ≤ 10) (by decide : 10 < 29)).mpr (Nat.le_of_eq B_ten.symm)

theorem M_30_10 : M 30 10 = 28 := by
  have h := Profile.next1 (by decide : 1 ≤ 10)
  rw [B_ten] at h
  exact h

/-- The endpoint at ten bounds every later threshold. -/
theorem dStar_sandwich {n : Nat} (lo : 29 ≤ n) :
    n/3+1 ≤ dStar n ∧ dStar n ≤ (n-8)/2 := by
  refine ⟨dStar_lower (by omega), ?_⟩
  rw [← individual_at_iff (by omega) (by omega), B_iff (by omega) (by omega)]
  have h := B_growth (by decide : 1 ≤ 10) (by omega : 10 ≤ (n-8)/2)
  rw [B_ten] at h
  omega

#print axioms endpoint_iff
#print axioms strict_classification_iff
#print axioms B_ten
#print axioms through_ten
#print axioms through_31
#print axioms dStar_through_31
#print axioms M_28_9
#print axioms M_29_9
#print axioms M_29_10
#print axioms M_30_10
#print axioms dStar_sandwich

end HHW
