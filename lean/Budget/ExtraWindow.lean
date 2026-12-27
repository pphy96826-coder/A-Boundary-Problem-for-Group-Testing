import Budget.Comparison
import Complete

/-!
# Unrestricted individual optimality from differences on the preceding layer

At sufficiently separated populations, the difference between two
unrestricted minimax costs detects individual optimality at the next
population and the next defective count. The two observations may be
made strictly outside the problem being tested.
-/

namespace HHW.Window

variable {d i n w : Nat}

private theorem ordinary (n d : Nat) : M n d ≤ n-1 :=
  M_le_iff.mpr (individual _ _)

private theorem grow (lt : d < n) (k : Nat) : M (n+k) d ≤ M n d+k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc]
    have := M_le_iff.mpr (add_one (by omega : d < n+k) (minimax (n+k) d).1)
    omega

/-- Once the left endpoint admits a strict saving, the cost rises by at
    most w−2 over any w ≥ 4 further items. -/
theorem short (lt : d < n) (wide : 4 ≤ w) (better : M n d < n-1) :
    M (n+w) d + 2 ≤ M n d + w := by
  have one := add_two lt (by omega) (minimax n d).1
  have two := add_two (by omega) (by omega) one
  have bound := M_le_iff.mpr two
  have last := grow (by omega : d < n+2+2) (w-4)
  rw [show n+2+2+(w-4) = n+w by omega] at last
  omega

/-- An exact test that only uses costs at count d and at smaller
    populations than the target instance. -/
theorem preceding (lt : d < n) (wide : 4 ≤ w) :
    IndividualOptimal (n+w+1) (d+1) ↔ M n d + w ≤ M (n+w) d + 1 := by
  rw [individual_pair_iff (by omega) (by omega), ← M_le_iff]
  have upper := ordinary n d
  constructor
  · omega
  · intro rise
    by_cases yes : M n d < n-1
    · have := short lt wide yes
      omega
    omega

/-- The same test locates the unrestricted defective-count threshold. -/
theorem threshold (lt : d < n) (wide : 4 ≤ w) :
    dStar (n+w+1) ≤ d+1 ↔ M n d + w ≤ M (n+w) d + 1 := by
  rw [← (dStar_spec (by omega : 2 ≤ n+w+1)).2.2 _ (by omega) (by omega),
    preceding lt wide]

/-- Count failures of the difference test on the first k layers,
    beginning with the zero-defective layer. -/
noncomputable def failures (n w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => failures n w k + if M n k+w ≤ M (n+w) k+1 then 0 else 1

theorem count {k : Nat} (wide : 4 ≤ w) (bound : k ≤ n) :
    failures n w k = min k (dStar (n+w+1)-1) := by
  induction k with
  | zero => simp [failures]
  | succ k ih =>
    have prior := ih (by omega)
    have key := threshold (by omega : k < n) wide
    rw [failures,prior]
    split <;> omega

/-- For N=n+w+1 ≥ 2w−1, the entire threshold is obtained from two
    smaller populations, n and n+w. -/
theorem recover (wide : 4 ≤ w) (room : w ≤ n+2) :
    dStar (n+w+1) = 1+failures n w n := by
  have bd := B_bounds (by omega : 1 ≤ n+1)
  have ok := (B_iff (d := n+1) (by omega) (by omega : n+1 < n+w+1)).mpr (by omega)
  have hi := (individual_at_iff (by omega) (by omega : n+1 < n+w+1)).mp ok
  have lo := (dStar_spec (by omega : 2 ≤ n+w+1)).1
  rw [count wide (Nat.le_refl _)]
  omega

/-- At the strict one-third boundary the four-item difference has a
    particularly simple exact value. -/
theorem four (hd : 2 ≤ d) :
    3*(d+1)-1 ≤ B (d+1) ↔ M (3*d+1) d = M (3*d-3) d+3 := by
  have key := preceding (by omega : d < 3*d-3) (by decide : 4 ≤ 4)
  rw [show 3*d-3+4=3*d+1 by omega, show 3*d+1+1=3*(d+1)-1 by omega,
    (B_spec (by omega : 1 ≤ d+1)).iff (by omega)] at key
  have top := M_le_iff.mpr (Budget.pair_upper 0 (by omega)
    (by omega : d < 3*d+1)).forget
  have low := ordinary (3*d-3) d
  constructor
  · intro safe
    by_cases better : M (3*d-3) d < 3*d-3-1
    · have := short (by omega : d < 3*d-3) (by decide : 4 ≤ 4) better
      rw [show 3*d-3+4=3*d+1 by omega] at this
      omega
    omega
  omega

/-- One difference at count d checks every smaller count and all
    populations through 3d+4. -/
theorem finite (hd : 2 ≤ d) (rise : M (3*d+1) d = M (3*d-3) d+3)
    (hi : 1 ≤ i) (lt : i < n) (strict : n < 3*i) (bound : i ≤ d+1 ∨ n ≤ 3*d+4) :
    IndividualOptimal n i := by
  have safe := (four hd).mpr rise
  rw [(B_spec hi).iff lt]
  by_cases le : i ≤ d+1
  · have := B_growth hi le
    omega
  · have := B_growth (by omega : 1 ≤ d+1) (by omega : d+1 ≤ i)
    omega

/-- Arbitrarily late occurrences of the three-test increment suffice
    for the entire strict one-third assertion. -/
theorem cofinal :
    (∀ n i, 1 ≤ i → i < n → n < 3*i → IndividualOptimal n i) ↔
    (∀ m, ∃ d, m < d ∧ M (3*d+1) d = M (3*d-3) d+3) := by
  constructor
  · intro all m
    let d := m+2
    refine ⟨d,by omega,(four (by omega)).mp ?_⟩
    exact ((B_spec (by omega : 1 ≤ d+1)).iff (by omega)).mp
      (all _ _ (by omega) (by omega) (by omega))
  · intro often n i hi lt strict
    obtain ⟨d,late,rise⟩ := often (i+2)
    exact finite (by omega) rise hi lt strict (.inl (by omega))

/-- A one-step increase entirely at or above 3d detects the next
    boundary, provided no earlier strict failure has occurred. -/
theorem adjacent (hd : 9 ≤ d) (prior : 3*d-1 ≤ B d) :
    M (3*d+1) d = M (3*d) d + 1 ↔ 3*(d+1)-1 ≤ B (d+1) := by
  have left := (B_iff (by omega) (by omega : d < 3*d-1)).mpr prior
  have up := save_on_third d hd
  have low := M_le_iff.mpr (down_n_le (by omega : 3*d-1 ≤ 3*d) (minimax (3*d) d).1)
  have right := grow (by omega : d < 3*d) 1
  have step := individual_pair_iff (by omega : 3 ≤ 3*d+1) (by omega : d < 3*d+1)
  rw [(B_spec (by omega : 1 ≤ d+1)).iff (by omega),← M_le_iff,
    show 3*d+1+1 = 3*(d+1)-1 by omega] at step
  omega

/-- The entire sequence of preceding increments is equivalent to one
    unrestricted boundary inequality. -/
theorem sparse_prefix (hd : 9 ≤ d) :
    (∀ i, 9 ≤ i → i ≤ d → M (3*i+1) i = M (3*i) i+1) ↔
    3*(d+1)-1 ≤ B (d+1) := by
  constructor
  · intro seen
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction k with
    | zero =>
      have first := B_nine
      exact (adjacent (d := 9) (by decide) (by omega)).mp (seen 9 (by decide) (by decide))
    | succ k ih =>
      have prior := ih (fun i lo hi => seen i lo (by omega))
      rw [← Nat.add_assoc 9 k 1]
      exact (adjacent (by omega : 9 ≤ 9+k+1) prior).mp (seen _ (by omega) (by omega))
  · intro last i lo hi
    have before := B_growth (by omega : 1 ≤ i) (by omega : i ≤ d+1)
    have next := B_growth (by omega : 1 ≤ i+1) (by omega : i+1 ≤ d+1)
    exact (adjacent lo (by omega)).mpr (by omega)

/-- A formulation using only adjacent populations n ≥ 3d and unrestricted
    trees. The statement uses all increments, not one arbitrary subsequence. -/
theorem sparse_iff :
    (∀ n i, 1 ≤ i → i < n → n < 3*i → IndividualOptimal n i) ↔
    (∀ i, 9 ≤ i → M (3*i+1) i = M (3*i) i+1) := by
  constructor
  · intro all i hi
    have last := ((B_spec (by omega : 1 ≤ i+1)).iff
      (by omega : i+1 < 3*(i+1)-1)).mp (all _ _ (by omega) (by omega) (by omega))
    exact (sparse_prefix hi).mpr last _ hi (Nat.le_refl _)
  · intro all n i hi lt strict
    let d := i+9
    have last := (sparse_prefix (by omega : 9 ≤ d)).mp (fun j lo _ => all j lo)
    exact finite (by omega : 2 ≤ d) ((four (by omega)).mp last)
      hi lt strict (.inl (by omega))

/-- The three-item variant would fail at n=27,d=9 if the independent
    thirty-item lower bound is used. Its premise is explicit. -/
theorem three_of_check (check : 26 < M 30 9) :
    M 27 9+3 ≤ M (27+3) 9+1 ∧ ¬ IndividualOptimal (27+3+1) (9+1) := by
  constructor
  · rw [M_27_9]
    change 25+3 ≤ M 30 9+1
    omega
  · exact fun opt => (individual_iff (by decide)).mp opt
      (failure_region (by decide) (by decide) (by decide))

#print axioms preceding
#print axioms threshold
#print axioms recover
#print axioms four
#print axioms finite
#print axioms cofinal
#print axioms sparse_prefix
#print axioms sparse_iff
#print axioms three_of_check

end HHW.Window
