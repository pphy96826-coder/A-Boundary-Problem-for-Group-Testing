import Budget.ExtraSquare
import Budget.Nine
import Budget.Eight

/-!
# A pointwise form of the square-height reduction

The obstruction for eight large tests and the strategy for nine determine
the first positive stabilized deficit. This makes it possible to detect
the second increase pointwise using a single sparse test at each count.
-/

namespace HHW.Budget.Square

open Equal

variable {d n i : Nat}

private theorem gamma_nine : gamma 9 = 0 := by
  obtain ⟨k,t⟩ := exists_last 8 9 (by decide)
  have no : ¬ Solvable 8 27 9 25 := by
    intro s
    obtain ⟨h,eq,u⟩ := shortStep (by decide : 8+1 < 26+1) (by decide : 25 < 26) s
    exact eight (u.lift (by omega))
  have := (t.iff (by decide : 9 < 27)).mp no
  rw [gamma_eq t]
  omega

theorem gamma_ten : 1 ≤ gamma 10 := by
  obtain ⟨k,s⟩ := exists_last 9 9 (by decide)
  obtain ⟨m,t⟩ := exists_last 9 10 (by decide)
  have before : k < 27 := by
    by_cases high : 27 ≤ k
    · exact False.elim ((s.iff (by decide : 9 < 27)).mpr high nine27)
    omega
  have := s.growth t (by decide) (by decide)
  rw [gamma_eq t]
  omega

private theorem total_low (hd : 9 ≤ d) : d ≤ total gamma d + 9 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd' : 9 ≤ d
    · have := ih hd'
      have := Nat.le_trans gamma_ten (gamma_mono (by decide) (by omega : 10 ≤ d+1))
      rw [total]
      omega
    omega

private theorem total_high (hd : 9 ≤ d)
    (cap : gamma d ≤ 1) : total gamma d+9 ≤ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd' : 9 ≤ d
    · have := ih hd' (Nat.le_trans (gamma_mono (by omega) (by omega : d ≤ d+1)) cap)
      rw [total]
      omega
    have eq : d=8 := by omega
    subst d
    rw [total, (zero_through_eight (by decide : 8 ≤ 8)).1, gamma_nine]
    decide

/-- A sparse saving occurs exactly when the current deficit reaches two. -/
theorem point_threshold (hd : 9 ≤ d) :
    Solvable d (2*d*d+3*d+12) d ((d+1)^2+3) ↔ 2 ≤ gamma d := by
  rw [critical_iff (by omega) (by omega),target_le]
  have eq : 0+d*(2*d*d+3*d+12+0+3*d+1)+8 = 2*(d+1)*((d+1)^2+3)+d := by
    rw [Nat.pow_two]
    grind
  constructor
  · intro hit
    by_cases cap : gamma d ≤ 1
    · have := total_high hd cap
      omega
    omega
  · intro high
    have ten : 10 ≤ d := by
      by_cases first : d=9
      · rw [first, gamma_nine] at high
        omega
      omega
    cases d with
    | zero => omega
    | succ d =>
      have := total_low (by omega : 9 ≤ d)
      rw [total]
      omega

/-- Near the unrestricted boundary, one fewer large test suffices
    precisely when the sparse instance beats the stated upper bound. -/
theorem point_iff (hd : 9 ≤ d) :
    Solvable d (2*d*d+3*d+12) d ((d+1)^2+3) ↔
    Solvable (d-1) (3*d-1) d (3*d-3) := by
  obtain ⟨k,t⟩ := exists_last (d-1) d (by omega)
  rw [point_threshold hd, gamma_eq t]
  have key := t.iff (by omega : d < 3*d-1)
  rw [show 3*d-1-2 = 3*d-3 by omega] at key
  constructor
  · intro high
    apply Classical.byContradiction
    intro no
    have := key.mp no
    omega
  · intro s
    have : ¬ 3*d-1 ≤ k := fun le => key.mpr le s
    omega

/-- The shifted population always admits the square height plus four. -/
theorem point_upper (hd : 9 ≤ d) : Solvable d (2*d*d+3*d+12) d ((d+1)^2+4) := by
  rw [critical_iff (by omega) (by omega),target_le]
  have eq : 0+d*(2*d*d+3*d+12+0+3*d+1)+(d+10) = 2*(d+1)*((d+1)^2+4) := by
    rw [Nat.pow_two]
    grind
  omega

/-- A first pair followed by a singleton in the positive case is always
    possible for a one-test saving. Shrink the last two queries of the
    remaining positive subtree as well. -/
theorem repack (hi : 1 ≤ i) (lt : i < n) (s : HHW.Solvable n i (n-2)) :
    Solvable (n-6) n i (n-2) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    obtain ⟨u,eq,t⟩ := shortStep (n := k+1) lt (by omega) (of_plain s)
    have fit : Solvable (k+2-6) (k+1) i u := (of_plain t.forget).weaken (by omega)
    exact (pair_step (individual (k+2-6) k (i+1)) fit).lift (by omega)

/-- The unrestricted boundary at i is already attained with at most
    B(i)−5 large tests per path, with subtraction truncated at zero. -/
theorem boundary {b : Nat} (hi : 1 ≤ i) (room : B i ≤ b+5) : Last b (B i) i := by
  have cur := B_spec hi
  have gt := cur.1
  refine ⟨gt, fun t => cur.2.1.2 _ (by omega) t.forget, ?_⟩
  have u : HHW.Solvable (B i+1) i (B i+1-2) := cur.after.1.weaken_height (by omega)
  exact ((repack hi (by omega) u).weaken (by omega : B i+1-6 ≤ b)).lift (by omega)

/-- The unrestricted deficit is bounded by the stabilized one whenever
    its boundary lies at most four items above the new defect count. -/
theorem gamma_covers (hd : 1 ≤ d) (hi : 1 ≤ i) (bound : B i ≤ d+4) :
    3*i-B i ≤ gamma d := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨k,t⟩ := exists_last d (d+1) (by omega)
    rw [gamma_eq t]
    have cur := boundary (b := d) hi (by omega)
    have gt := cur.1
    have v : Solvable d (B i+1) i (B i+1-2) := cur.2.2.lift (by omega)
    by_cases large : B i+1+(3*(d+1)-k) ≤ 3*i
    · exact False.elim ((t.offset_iff (3*(d+1)-k)).mpr (Nat.le_refl _) hi (by omega) large v)
    omega

/-- Compare the unrestricted and budgeted deficits at two explicit counts. -/
theorem bracket (hd : 9 ≤ d) :
    3*(d/3+2)-B (d/3+2) ≤ gamma d ∧ gamma d ≤ 3*d-B d := by
  constructor
  · by_cases small : B (d/3+2) ≤ d+4
    · exact gamma_covers (by omega) (by omega) small
    by_cases first : d=9
    · subst d
      rw [B_through_eight _ (by decide) (by decide)]
      omega
    have := Nat.le_trans gamma_ten (gamma_mono (by decide) (by omega : 10 ≤ d))
    omega
  · obtain ⟨k,t⟩ := exists_last (d-1) d (by omega)
    rw [gamma_eq t]
    have := t.unrestricted_le
    omega

/-- A single sparse comparison controls every unrestricted population
    through d+5. -/
theorem point_finite (hd : 9 ≤ d)
    (no : ¬ Solvable d (2*d*d+3*d+12) d ((d+1)^2+3)) (hi : 1 ≤ i)
    (lt : i < n) (bound : n < 3*i) (small : n ≤ d+5) :
    HHW.IndividualOptimal n i := by
  rw [(B_spec hi).iff lt]
  by_cases eq : n ≤ B i
  · exact eq
  have := gamma_covers (by omega : 1 ≤ d) hi (by omega)
  exact False.elim (no ((point_threshold hd).mpr (by omega)))

/-- Two direct comparisons with the unrestricted optimum. -/
theorem point_unrestricted (hd : 9 ≤ d) :
    let j := d/3+2
    let hit := Solvable d (2*d*d+3*d+12) d ((d+1)^2+3)
    (M (3*j-1) j ≤ 3*j-3 → hit) ∧ (hit → M (3*d-1) d ≤ 3*d-3) := by
  dsimp only
  constructor
  · intro s
    by_cases ok : Solvable d (2*d*d+3*d+12) d ((d+1)^2+3)
    · exact ok
    have fail := point_finite hd ok (by omega : 1 ≤ d/3+2)
      (by omega : d/3+2 < 3*(d/3+2)-1) (by omega) (by omega)
    exact False.elim (fail.2 (3*(d/3+2)-3) (by omega) (M_le_iff.mp s))
  · exact fun hit => M_le_iff.mpr ((point_iff hd).mp hit).forget

/-- Rounding to the nearest possible first strict counterexample
    extends the finite implication by up to two items. -/
theorem point_rounded (hd : 9 ≤ d)
    (no : ¬ Solvable d (2*d*d+3*d+12) d ((d+1)^2+3)) (hi : 1 ≤ i)
    (lt : i < n) (bound : n < 3*i) (small : n ≤ 3*(d/3)+7) :
    HHW.IndividualOptimal n i := by
  let j := d/3+2
  have hj : 1 ≤ j := by omega
  have safe := point_finite hd no hj (by omega : j < 3*j-1) (by omega) (by omega)
  have low := ((B_spec hj).iff (by omega : j < 3*j-1)).mp safe
  rw [(B_spec hi).iff lt]
  by_cases first : i ≤ j
  · have := B_growth hi first
    omega
  · have := B_growth hj (by omega : j ≤ i)
    omega

/-- Compare the first failure of unrestricted strict one-third
    optimality with the first saving on the shifted sparse family. -/
theorem first_indices {s t : Nat} (ht : 1 ≤ t)
    (bad : M (3*t-1) t ≤ 3*t-3)
    (early : ∀ i, 1 ≤ i → i < t → ¬ M (3*i-1) i ≤ 3*i-3)
    (hs : 9 ≤ s) (hit : Solvable s (2*s*s+3*s+12) s ((s+1)^2+3))
    (before : ∀ d, 9 ≤ d → d < s → ¬ Solvable d (2*d*d+3*d+12) d ((d+1)^2+3)) :
    t ≤ s ∧ s ≤ 3*t-6 := by
  have ht' : 9 ≤ t := by
    by_cases small : t ≤ 8
    · have low := B_through_eight t ht small
      have eq := (B_iff ht (by omega : t < 3*t-1)).mpr (by omega)
      omega
    omega
  constructor
  · by_cases fail : s < t
    · exact False.elim (early s (by omega) fail ((point_unrestricted hs).2 hit))
    omega
  · by_cases fail : 3*t-6 < s
    · have no := before (3*t-6) (by omega) fail
      have yes := point_finite (by omega) no ht (by omega : t < 3*t-1) (by omega) (by omega)
      have := M_individual.mpr yes
      omega
    omega

#print axioms point_iff
#print axioms point_upper
#print axioms repack
#print axioms boundary
#print axioms bracket
#print axioms point_finite
#print axioms point_unrestricted
#print axioms point_rounded
#print axioms first_indices

end HHW.Budget.Square
