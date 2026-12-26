import Next
import Scale

/-! A certificate at (34,11) settles the boundary at twelve defectives.
    The general lemmas below also describe the next unresolved instance
    after any certified endpoint. -/
namespace HHW

theorem B_bounds_of_endpoint {t d : Nat} (ht : 9 ≤ t) (top : B t = 3*t-1)
    (hd : t ≤ d) : 2*d+t-1 ≤ B d ∧ B d ≤ 3*d-1 := by
  have := B_growth (by omega : 1 ≤ t) hd
  omega

theorem dStar_sandwich_of_endpoint {t n : Nat} (ht : 9 ≤ t) (top : B t = 3*t-1)
    (lo : 27 ≤ n) (hn : 3*t-2 ≤ n) :
    n/3+1 ≤ dStar n ∧ dStar n ≤ (n+2-t)/2 := by
  refine ⟨dStar_lower lo, ?_⟩
  rw [← individual_at_iff (by omega) (by omega), B_iff (by omega) (by omega)]
  have := B_bounds_of_endpoint ht top (by omega : t ≤ (n+2-t)/2)
  omega

/-- The first as-yet-undetermined threshold and the minimax problem
    deciding it. The two outcomes differ by exactly one test. -/
theorem next_cases_of_endpoint {t : Nat} (ht : 9 ≤ t) (top : B t = 3*t-1) :
    (M (3*t+1) t = 3*t-2 ∧ B (t+1) = 3*t+1 ∧ dStar (3*t+2) = t+2) ∨
    (M (3*t+1) t = 3*t-1 ∧ B (t+1) = 3*t+2 ∧ dStar (3*t+2) = t+1) := by
  have cost := Profile.next2 (by omega : 1 ≤ t)
  rw [top, show 3*t-1+2 = 3*t+1 by omega] at cost
  have bounds := B_bounds_of_endpoint ht top (by omega : t ≤ t+1)
  have k := dStar_sandwich_of_endpoint ht top (by omega : 27 ≤ 3*t+2) (by omega)
  have h := individual_at_iff (by omega : 1 ≤ t+1) (by omega : t+1 < 3*t+2)
  rw [B_iff (by omega) (by omega)] at h
  omega

/-- A new certificate gives the extended endpoint, both adjacent pairs
    of exact costs and the classification for the enlarged range. -/
theorem extend_endpoint {t : Nat} (ht : 9 ≤ t)
    (lower : ¬ Solvable (3*t+1) t (3*t-2)) :
    B (t+1) = 3*t+2 ∧
    M (3*t+1) t = 3*t-1 ∧ M (3*t+2) t = 3*t-1 ∧
    M (3*t+2) (t+1) = 3*t+1 ∧ M (3*t+3) (t+1) = 3*t+1 ∧
    (∀ n d, 1 ≤ d → d < n → d ≤ t+1 ∨ n ≤ 3*t+4 →
      (M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d))) := by
  have hi : 9 ≤ t+1 := by omega
  have top : B (t+1) = 3*(t+1)-1 := by
    apply (endpoint_iff hi).mpr
    rw [show 3*(t+1)-2 = 3*t+1 by omega, show t+1-1 = t by omega,
        show 3*(t+1)-5 = 3*t-2 by omega]
    exact lower
  have a := band_of_endpoint top ht (by omega) (by decide : 2 ≤ 3)
  have b := band_of_endpoint top ht (by omega) (by decide : 3 ≤ 3)
  rw [show 3*t-1+2 = 3*t+1 by omega] at a
  rw [show 3*t-1+3 = 3*t+2 by omega] at b
  have c := M_eq_iff.mpr (B_spec (by omega : 1 ≤ t+1)).2.1
  have e := Profile.next1 (by omega : 1 ≤ t+1)
  rw [show B (t+1) = 3*t+2 by omega] at c e
  rw [show 3*t+2+1 = 3*t+3 by omega] at e
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact fun _ _ hd lt r => optimal_of_endpoint hi top hd lt (by omega)

theorem B_twelve : B 12 = 35 :=
  (endpoint_iff (by decide : 9 ≤ 12)).mpr Scale.notSolvable_34_11_31

theorem through_twelve_or_37 {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (range : d ≤ 12 ∨ n ≤ 37) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  optimal_of_endpoint (by decide : 9 ≤ 12) B_twelve hd lt range

theorem through_twelve {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : d ≤ 12) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  through_twelve_or_37 hd lt (.inl hi)

theorem through_37 {n d : Nat} (hd : 1 ≤ d) (lt : d < n) (hi : n ≤ 37) :
    M n d = n-1 ↔ n ≤ 3*d ∧ (27 ≤ n → n < 3*d) :=
  through_twelve_or_37 hd lt (.inr hi)

theorem dStar_through_37 {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 37) :
    dStar n = if n < 27 then (n+2)/3 else n/3+1 :=
  dStar_of_endpoint (by decide : 9 ≤ 12) B_twelve lo hi

theorem eleven_band {s : Nat} (hs : s ≤ 3) : M (32+s) 11 = 31+s/2 :=
  band_of_endpoint (t := 12) B_twelve (by decide : 9 ≤ 11) (by decide) hs

theorem M_34_11 : M 34 11 = 32 := eleven_band (s := 2) (by decide)

theorem M_35_11 : M 35 11 = 32 := eleven_band (s := 3) (by decide)

theorem M_35_12 : M 35 12 = 34 :=
  (B_iff (by decide : 1 ≤ 12) (by decide : 12 < 35)).mpr (Nat.le_of_eq B_twelve.symm)

theorem M_36_12 : M 36 12 = 34 := by
  have h := Profile.next1 (by decide : 1 ≤ 12)
  rw [B_twelve] at h
  exact h

theorem B_bounds_twelve {d : Nat} (hd : 12 ≤ d) :
    2*d+11 ≤ B d ∧ B d ≤ 3*d-1 := by
  have := B_bounds_of_endpoint (by decide : 9 ≤ 12) B_twelve hd
  omega

theorem dStar_sandwich_twelve {n : Nat} (lo : 34 ≤ n) :
    n/3+1 ≤ dStar n ∧ dStar n ≤ (n-10)/2 := by
  have := dStar_sandwich_of_endpoint (by decide : 9 ≤ 12) B_twelve (by omega : 27 ≤ n) lo
  rw [show n+2-12 = n-10 by omega] at this
  exact this

theorem next_cases_twelve :
    (M 37 12 = 34 ∧ B 13 = 37 ∧ dStar 38 = 14) ∨
    (M 37 12 = 35 ∧ B 13 = 38 ∧ dStar 38 = 13) :=
  next_cases_of_endpoint (by decide : 9 ≤ 12) B_twelve

private theorem first_short_jump {d : Nat} (lo : 12 ≤ d) (miss : B d < 3*d-1) :
    ∃ t, 12 ≤ t ∧ t < d ∧ B t = 3*t-1 ∧ B (t+1) = 3*t+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have prev : 12 ≤ d := by
      by_cases eq : d+1 = 12
      · rw [eq, B_twelve] at miss
        omega
      omega
    by_cases gap : B d < 3*d-1
    · obtain ⟨t, ht, td, top, step⟩ := ih prev gap
      exact ⟨t, ht, by omega, top, step⟩
    have bound := B_strict (by omega : 9 ≤ d)
    have jump := (Profile.jump (by omega : 1 ≤ d)).1
    exact ⟨d, prev, by omega, by omega, by omega⟩

/-- Any failure of the strict rule forces a first failure at (3t+2,t+1)
    that is minimal in both coordinates. It saves exactly one test,
    and the last optimal size stays below 3e−1 for all later e. -/
theorem first_strict_failure {n d : Nat} (hd : 1 ≤ d) (lt : d < n)
    (dense : n < 3*d) (short : M n d < n-1) :
    ∃ t, 12 ≤ t ∧ t < d ∧ 3*t+2 ≤ n ∧
      B t = 3*t-1 ∧ B (t+1) = 3*t+1 ∧
      M (3*t+1) t = 3*t-2 ∧ M (3*t+2) (t+1) = 3*t ∧ dStar (3*t+2) = t+2 ∧
      (∀ e, 9 ≤ e → (B e = 3*e-1 ↔ e ≤ t)) ∧
      (∀ m e, 1 ≤ e → e < m → m < 3*e → m < 3*t+2 ∨ e ≤ t → M m e = m-1) := by
  have bad : ¬ (d ≤ 12 ∨ n ≤ 37) := fun r =>
    (Nat.ne_of_lt short) ((through_twelve_or_37 hd lt r).mpr (by omega))
  have miss : B d < n := Nat.lt_of_not_ge fun le =>
    (Nat.ne_of_lt short) ((B_iff hd lt).mpr le)
  obtain ⟨t, ht, td, top, step⟩ := first_short_jump (d := d) (by omega) (by omega)
  have ht' : 9 ≤ t := by omega
  have size := B_growth (by omega : 1 ≤ t+1) td
  have edge := next_cases_of_endpoint ht' top
  have cost := Profile.next1 (by omega : 1 ≤ t+1)
  rw [step, show 3*t+1+1 = 3*t+2 by omega] at cost
  refine ⟨t, ht, td, by omega, top, step, by omega, by omega, by omega, ?_, ?_⟩
  · intro e he
    refine ⟨fun best => Nat.le_of_not_gt fun gt => ?_, B_of_endpoint top he⟩
    have := B_of_endpoint best (by omega : 9 ≤ t+1) gt
    omega
  · intro m e he em hm range
    exact (optimal_of_endpoint ht' top he em (by omega)).mpr (by omega)

#print axioms first_strict_failure
#print axioms next_cases_of_endpoint
#print axioms extend_endpoint
#print axioms B_twelve
#print axioms through_twelve_or_37
#print axioms dStar_through_37
#print axioms M_34_11
#print axioms M_35_11
#print axioms M_35_12
#print axioms M_36_12
#print axioms B_bounds_twelve
#print axioms dStar_sandwich_twelve
#print axioms next_cases_twelve

end HHW
