import Budget.Equal
import Budget.Offset

/-!
# The strict one-third question at square heights

An unrestricted saving when more than one third of the items are defective
propagates to all sufficiently large points of an explicit sparse family with
as many allowed large tests as defectives. A saving at any point of this
family also yields an unrestricted violation at the same defective count.
The proof works for every fixed positive integer offset.
-/

namespace HHW.Budget.Square

open Equal

variable {c i d n r : Nat}

/-- The stabilized deficit increases weakly with the number of defectives. -/
theorem gamma_mono (hi : 1 ≤ i) (le : i ≤ d) : gamma i ≤ gamma d := by
  obtain ⟨k,s⟩ := exists_last (i-1) i hi
  obtain ⟨m,t⟩ := exists_last (i-1) d (by omega)
  obtain ⟨j,u⟩ := exists_last (d-1) d (by omega)
  have cmp := t.more_budget u (by omega)
  have grow := s.growth t hi le
  rw [gamma_eq s, gamma_eq u]
  omega

/-- Specializing the critical-budget formula gives an integer comparison
    with the mean of the first d stabilized deficits. -/
theorem threshold (hd : 1 ≤ d) (c : Nat) :
    Solvable d (2*d*d+3*d+3+c) d (d*d+2*d) ↔ c*d ≤ total gamma d := by
  rw [critical_iff hd (by omega),target_le]
  have eq : 0+d*(2*d*d+3*d+3+c+0+3*d+1) = 2*(d+1)*(d*d+2*d)+c*d := by grind
  rw [eq]
  omega

private theorem small (hd : 1 ≤ d) (hc : 1 ≤ c) (cap : gamma d ≤ c) :
    total gamma d < c*d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [total,Nat.mul_succ]
    by_cases zero : d = 0
    · subst d
      rw [total, gamma_eq (last_one 0)]
      omega
    · have := ih (by omega) (Nat.le_trans (gamma_mono (by omega) (by omega : d ≤ d+1)) cap)
      omega

private theorem large (hi : 1 ≤ i) (le : i ≤ d) (high : c+1 ≤ gamma i) :
    (c+1)*(d+1-i) ≤ total gamma d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show i+k+1-i = k+1 by omega]
  clear le
  induction k with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rw [Nat.add_zero,total,Nat.mul_one]; omega
  | succ k ih =>
    have := Nat.le_trans high (gamma_mono hi (by omega : i ≤ i+k+1))
    rw [←Nat.add_assoc,total,Nat.mul_succ (c+1) (k+1)]
    omega

/-- Once the mean reaches a positive integer, the last deficit exceeds it. -/
theorem crosses (hd : 1 ≤ d) (hc : 1 ≤ c)
    (s : Solvable d (2*d*d+3*d+3+c) d (d*d+2*d)) : c < gamma d := by
  have hit := (threshold hd c).mp s
  by_cases cap : gamma d ≤ c
  · exact False.elim (Nat.not_le_of_gt (small hd hc cap) hit)
  omega

/-- A sparse saving gives a dense saving at exactly the same defect count,
    even with only d−1 large pools available. -/
theorem to_dense (hd : 1 ≤ d) (hc : 1 ≤ c)
    (s : Solvable d (2*d*d+3*d+3+c) d (d*d+2*d)) :
    d < 3*d-c ∧ Solvable (d-1) (3*d-c) d (3*d-c-2) := by
  obtain ⟨k,t⟩ := exists_last (d-1) d hd
  have low := t.1
  have high := crosses hd hc s
  rw [gamma_eq t] at high
  have live : d < 3*d-c := by omega
  refine ⟨live,Classical.byContradiction fun no => ?_⟩
  have := (t.iff live).mp no
  omega

/-- Any unrestricted saving with n+c ≤ 3i gives a sparse saving at every
    count d ≥ (c+1)(n−4). The bound depends on sample size, so one sparse
    lower bound suffices to rule out a finite interval of dense savings. -/
theorem from_dense (hc : 1 ≤ c) (hi : 1 ≤ i) (lt : i < n) (bound : n+c ≤ 3*i)
    (s : HHW.Solvable n i (n-2)) (hd : 1 ≤ d) (far : (c+1)*(n-4) ≤ d) :
    Solvable d (2*d*d+3*d+3+c) d (d*d+2*d) := by
  have move := shifted_counterexample hi lt bound s
  dsimp only at move
  obtain ⟨k,t⟩ := exists_last (n-4) (n-4+1) (by omega)
  have high : c+1 ≤ gamma (n-4+1) := by
    rw [gamma_eq t]
    have z : ¬ 3*(n-4+1)-c ≤ k := fun le => (t.iff move.2.2.1).mpr le move.2.2.2
    omega
  have eq : (c+1)*(n-4) = c*(n-4)+(n-4) := by grind
  have le : n-4+1 ≤ d := by
    have : n-4 ≤ c*(n-4) := by simpa using Nat.mul_le_mul_right (n-4) hc
    omega
  have many := large (by omega) le high
  have sum : (c+1)*(d+1-(n-4+1))+(c+1)*(n-4) = c*d+d := by
    rw [← Nat.mul_add,show d+1-(n-4+1)+(n-4) = d by omega]
    grind
  exact (threshold hd c).mpr (by omega)

/-- Once a sparse saving occurs it occurs at every larger defect count. -/
theorem persistent (hd : 1 ≤ d) (hc : 1 ≤ c)
    (s : Solvable d (2*d*d+3*d+3+c) d (d*d+2*d)) (le : d ≤ r) :
    Solvable r (2*r*r+3*r+3+c) r (r*r+2*r) := by
  have high := crosses hd hc s
  have base := (threshold hd c).mp s
  rw [threshold (by omega) c]
  clear s
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [← Nat.add_assoc,total,Nat.mul_succ]
    have := gamma_mono hd (by omega : d ≤ d+k+1)
    omega

/-- All dense instances at a fixed positive offset reduce to one sparse
    family, with no unknown constants in its parameters. -/
theorem offset_all (hc : 1 ≤ c) :
    (∀ n i, 1 ≤ i → i < n → n+c ≤ 3*i → HHW.IndividualOptimal n i) ↔
    (∀ d, 1 ≤ d → ¬Solvable d (2*d*d+3*d+3+c) d (d*d+2*d)) := by
  constructor
  · intro all d hd s
    obtain ⟨lt,t⟩ := to_dense hd hc s
    exact (all _ _ hd lt (by omega)).2 _ (by omega) t.forget
  · intro all n i hi lt bound
    apply (HHW.individual_iff (by omega)).mpr
    intro s
    let d := (c+1)*(n-4)+1
    exact all d (by omega) (from_dense hc hi lt bound s (by omega) (by omega))

/-- For a fixed positive offset, arbitrarily large sparse lower bounds
    suffice. -/
theorem offset_cofinal (hc : 1 ≤ c) :
    (∀ n i, 1 ≤ i → i < n → n+c ≤ 3*i → HHW.IndividualOptimal n i) ↔
    (∀ m, ∃ d, m < d ∧ ¬Solvable d (2*d*d+3*d+3+c) d (d*d+2*d)) := by
  rw [offset_all hc]
  constructor
  · exact fun all m => ⟨m+1, by omega, all _ (by omega)⟩
  · intro often d hd s
    obtain ⟨r,lt,no⟩ := often d
    exact no (persistent hd hc s (by omega))

/-- The unconditional upper bound on the strict family is a square. -/
theorem upper (hd : 1 ≤ d) :
    Solvable d (2*d*d+3*d+4) d ((d+1)^2) := by
  rw [critical_iff hd (by omega),target_le]
  have eq : 0+d*(2*d*d+3*d+4+0+3*d+1)+(d+2) = 2*(d+1)*((d+1)^2) := by
    rw [Nat.pow_two]
    grind
  omega

/-- Exact height for the sparse family with at most d large tests. -/
def Tight (d : Nat) : Prop :=
  ∀ h, Solvable d (2*d*d+3*d+4) d h ↔ (d+1)^2 ≤ h

theorem tight_iff (hd : 1 ≤ d) :
    Tight d ↔ ¬Solvable d (2*d*d+3*d+4) d (d*d+2*d) := by
  have eq : (d+1)^2 = d*d+2*d+1 := by rw [Nat.pow_two]; grind
  constructor
  · intro tight s
    have := (tight _).mp s
    omega
  · intro no h
    refine ⟨fun s => ?_,(upper hd).lift⟩
    by_cases yes : (d+1)^2 ≤ h
    · exact yes
    · exact False.elim (no (s.lift (by omega)))

/-- A single sparse lower bound implies the unrestricted assertion for
    every population of at most d/2+4 items. -/
theorem finite (hd : 1 ≤ d) (tight : Tight d) (hi : 1 ≤ i) (lt : i < n)
    (bound : n < 3*i) (small : n ≤ d/2+4) : HHW.IndividualOptimal n i := by
  apply (HHW.individual_iff (by omega)).mpr
  intro s
  exact (tight_iff hd).mp tight (from_dense (by decide : 1 ≤ 1) hi lt bound s hd (by omega))

/-- The unrestricted strict one-third assertion is equivalent to square
    optimal heights along the entire sparse family. -/
theorem strict_all :
    (∀ n i, 1 ≤ i → i < n → n < 3*i → HHW.IndividualOptimal n i) ↔
    (∀ d, 1 ≤ d → Tight d) := by
  change (∀ n i, 1 ≤ i → i < n → n+1 ≤ 3*i → HHW.IndividualOptimal n i) ↔ _
  rw [offset_all (by decide : 1 ≤ 1)]
  exact ⟨fun all d hd => (tight_iff hd).mpr (all d hd),
         fun all d hd => (tight_iff hd).mp (all d hd)⟩

/-- The same assertion is equivalent to arbitrarily large instances where
    the square upper bound is tight. -/
theorem strict_cofinal :
    (∀ n i, 1 ≤ i → i < n → n < 3*i → HHW.IndividualOptimal n i) ↔
    (∀ m, ∃ d, m < d ∧ Tight d) := by
  change (∀ n i, 1 ≤ i → i < n → n+1 ≤ 3*i → HHW.IndividualOptimal n i) ↔ _
  rw [offset_cofinal (by decide : 1 ≤ 1)]
  constructor
  · intro often m
    obtain ⟨d,lt,no⟩ := often m
    exact ⟨d,lt,(tight_iff (by omega)).mpr no⟩
  · intro often m
    obtain ⟨d,lt,tight⟩ := often m
    exact ⟨d,lt,(tight_iff (by omega)).mp tight⟩

#print axioms to_dense
#print axioms from_dense
#print axioms offset_cofinal
#print axioms finite
#print axioms strict_all
#print axioms strict_cofinal

end HHW.Budget.Square
