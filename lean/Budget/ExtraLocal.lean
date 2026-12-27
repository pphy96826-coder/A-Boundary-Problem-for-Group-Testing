import Budget.ExtraLocalCost

/-!
# Counting changes of an adjacent increment

The unshifted pair starts at 2d²+3d+3, with d starting at one. Shifting
both populations by eight and starting at d=9 gives the same supremum.
In the shifted version the first zero increment also identifies the
first count where the stabilized deficit reaches two.
-/

namespace HHW.Budget.Square

open Equal

variable {d i c n r s : Nat}

private theorem below (ok : Fit r s) (le : s ≤ d) (hc : 1 ≤ c) (cap : gamma d ≤ c) :
    total gamma d + 2*r < c*d := by
  have hs := ok.positive
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero =>
    have := Nat.mul_le_mul_right s hc
    unfold Fit at ok
    rw [Nat.add_zero]
    omega
  | succ k ih =>
    have prior := ih (Nat.le_trans (gamma_mono (by omega) (by omega : s+k ≤ s+k.succ)) cap)
    change gamma (s+k+1) ≤ c at cap
    rw [← Nat.add_assoc,total,Nat.mul_succ]
    omega

private theorem excess (ok : Fit r s) (le : s ≤ d) (hc : 1 ≤ c)
    (hit : c < score r d) : c < gamma d := by
  have key := score_iff (r := r) (Nat.le_trans ok.positive le) c
  by_cases cap : gamma d ≤ c
  · have bound := below ok le hc cap
    omega
  omega

/-- Each new defective increases the score by at most one. -/
theorem step (ok : Fit r s) (le : s ≤ d) :
    score r d ≤ score r (d+1) ∧ score r (d+1) ≤ score r d+1 := by
  have hd := Nat.le_trans ok.positive le
  have next : 1 ≤ d+1 := by omega
  constructor
  · by_cases done : score r d ≤ score r (d+1)
    · exact done
    have high := excess ok le (positive next r) (by omega : score r (d+1) < score r d)
    have mono := gamma_mono hd (by omega : d ≤ d+1)
    have lo := score_iff (r := r) hd (score r (d+1))
    have hi := (score_iff (r := r) next _).mp (Nat.le_refl _)
    rw [total,Nat.mul_succ] at hi
    omega
  · have hi := (score_iff (r := r) hd _).mp (Nat.le_refl _)
    have cap := gamma_le_eta next
    rw [score_iff next,total,Nat.mul_succ,Nat.succ_mul (score r d) d]
    omega

/-- Each change of the adjacent increment records exactly one step. -/
theorem tally (ok : Fit r s) (k : Nat) : score r (s+k) = 1+changes r s k := by
  have hs := ok.positive
  induction k with
  | zero => exact ok.first_score
  | succ k ih =>
    have bound := step ok (by omega : s ≤ s+k)
    have a := parity (by omega : 1 ≤ s+k) r
    have b := parity (by omega : 1 ≤ s+k+1) r
    rw [← Nat.add_assoc,changes]
    split <;> omega

private theorem tail (hi : 1 ≤ i) (le : i ≤ d) (hc : c ≤ gamma i) :
    total gamma i + c*(d-i) ≤ total gamma d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  clear le
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.le_trans hc (gamma_mono hi (by omega : i ≤ i+k+1))
    rw [← Nat.add_assoc,total,Nat.mul_succ]
    omega

/-- A local count is already an unrestricted lower bound at the same
    index once the unrestricted deficit has reached one. -/
theorem changes_lower (ok : Fit r s) (le : s ≤ d) (hd : 9 ≤ d) :
    1+changes r s (d-s) ≤ 3*d-B d := by
  have eq := tally ok (d-s)
  rw [Nat.add_sub_of_le le] at eq
  have low := B_strict hd
  have top := (bracket hd).2
  by_cases done : score r d ≤ 3*d-B d
  · omega
  have := excess ok le (by omega) (by omega : 3*d-B d < score r d)
  omega

/-- Each positive unrestricted deficit is eventually attained or exceeded
    by the score. The threshold is explicit. -/
theorem catches (r : Nat) (hi : 1 ≤ i) (hit : c < 3*i-B i) (hd : 1 ≤ d)
    (far : (c+1)*max 1 (B i-4) ≤ d+1) : c < score r d := by
  by_cases zero : c=0
  · have := positive hd r
    omega
  let j := max 1 (B i-4)
  change (c+1)*j ≤ d+1 at far
  have hj : 1 ≤ j := by omega
  have ord : j ≤ d := by
    have le := Nat.mul_le_mul_right j (by omega : 2 ≤ c+1)
    omega
  have high : c+1 ≤ gamma j :=
    Nat.le_trans hit (gamma_covers hj hi (by omega))
  have many := tail hj ord high
  have lower : c+1 ≤ total gamma j := by
    have eq : j-1+1 = j := by omega
    have e : total gamma j = total gamma (j-1)+gamma j := by
      conv => lhs; rw [←eq,total,eq]
    omega
  have eq : (c+1)*(d-j)+(c+1)*j = c*d+d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ord, Nat.succ_mul]
  have := score_iff (r := r) hd c
  omega

/-- Equality of the two suprema, including the unbounded case. -/
theorem global (ok : Fit r s) (c : Nat) :
    (∀ i, 1 ≤ i → 3*i-B i ≤ c) ↔ (∀ k, 1+changes r s k ≤ c) := by
  have hs := ok.positive
  constructor
  · intro cap k
    rw [←tally ok]
    have one : 1 ≤ c := by
      have := cap 9 (by decide)
      have low := B_strict (by decide : 9 ≤ 9)
      omega
    by_cases yes : score r (s+k) ≤ c
    · exact yes
    have high := excess ok (by omega) one (by omega : c < score r (s+k))
    obtain ⟨m,t⟩ := exists_last (s+k-1) (s+k) (by omega)
    rw [gamma_eq t] at high
    have := t.unrestricted_le
    have now := cap (s+k) (by omega)
    omega
  · intro cap i hi
    by_cases yes : 3*i-B i ≤ c
    · exact yes
    let k := (c+1)*max 1 (B i-4)
    have high := catches r hi (by omega : c < 3*i-B i) (by omega : 1 ≤ s+k) (by omega)
    have := cap k
    rw [tally ok] at high
    omega

/-- Every increment in a finite initial interval is one if and only
    if the score at its endpoint is still one. -/
theorem no_plateau (ok : Fit r s) (le : s ≤ d) :
    (∀ j, s ≤ j → j ≤ d → bit r j = 1) ↔ score r d = 1 := by
  have hs := ok.positive
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero =>
    have eq := ok.first_score
    have one := parity hs r
    constructor
    · exact fun _ => eq
    intro _ j lo hi
    rw [show j=s by omega]
    omega
  | succ k ih =>
    rw [← Nat.add_assoc]
    have now := parity (by omega : 1 ≤ s+k+1) r
    have ord := step ok (by omega : s ≤ s+k)
    have low := positive (by omega : 1 ≤ s+k) r
    constructor
    · intro all
      have prior := ih.mp (fun j lo hi => all j lo (by omega))
      have one := all (s+k+1) (by omega) (by omega)
      omega
    · intro last j lo hi
      by_cases done : j ≤ s+k
      · exact ih.mpr (by omega) j lo done
      rw [show j=s+k+1 by omega]
      omega

/-- The strict one-third assertion holds exactly when each adjacent
    increment from the starting count onwards is one. -/
theorem strict_local (ok : Fit r s) :
    (∀ n i, 1 ≤ i → i < n → n < 3*i → HHW.IndividualOptimal n i) ↔
    (∀ d, s ≤ d → bit r d = 1) := by
  have hs := ok.positive
  constructor
  · intro all d le
    have cap : ∀ i, 1 ≤ i → 3*i-B i ≤ 1 := by
      intro i hi
      have := ((B_spec hi).iff (by omega : i < 3*i-1)).mp (all _ _ hi (by omega) (by omega))
      omega
    have one := (global ok 1).mp cap (d-s)
    rw [←tally ok,Nat.add_sub_of_le le] at one
    have := positive (by omega : 1 ≤ d) r
    have par := parity (by omega : 1 ≤ d) r
    omega
  · intro all n i hi lt bound
    have cap : ∀ k, 1+changes r s k ≤ 1 := by
      intro k
      rw [← tally ok, (no_plateau ok (by omega : s ≤ s+k)).mp (fun j hj _ => all j hj)]
      exact Nat.le_refl _
    have := (global ok 1).mpr cap i hi
    exact ((B_spec hi).iff lt).mpr (by omega)

/-- A single local plateau witnesses failure at that very count. -/
theorem plateau (ok : Fit r s) (le : s ≤ d) (flat : bit r d = 0) :
    M (3*d-1) d ≤ 3*d-3 := by
  have hd := Nat.le_trans ok.positive le
  have pos := positive hd r
  have par := parity hd r
  have high := excess ok le (by decide : 1 ≤ 1) (by omega : 1 < score r d)
  obtain ⟨k,t⟩ := exists_last (d-1) d hd
  rw [gamma_eq t] at high
  have := t.unrestricted_le
  have live := t.1
  have after := (B_spec hd).1
  by_cases yes : M (3*d-1) d ≤ 3*d-3
  · exact yes
  have up := M_le_iff.mpr (HHW.individual (3*d-1) d)
  have eq := (B_iff hd (by omega : d < 3*d-1)).mp (by omega)
  omega

/-- In the shifted pair, an initial run of unit increments tests the
    current stabilized deficit directly. -/
theorem shifted_prefix (hd : 9 ≤ d) :
    (∀ j, 9 ≤ j → j ≤ d → bit 4 j = 1) ↔ gamma d ≤ 1 := by
  rw [no_plateau shifted hd]
  have pos := positive (by omega : 1 ≤ d) 4
  have key := score_iff (r := 4) (by omega : 1 ≤ d) 1
  have eq : 0+d*(2*d*d+3*d+12+0+3*d+1)+8 = 2*(d+1)*((d+1)^2+3)+d := by
    rw [Nat.pow_two]
    grind
  have target := point_threshold hd
  rw [critical_iff (by omega) (by omega), target_le] at target
  omega

/-- A run ending with count d is equivalent to one comparison on the
    dense side, with budget d−1. -/
theorem shifted_dense (hd : 9 ≤ d) :
    (∀ j, 9 ≤ j → j ≤ d → bit 4 j = 1) ↔ ¬ Solvable (d-1) (3*d-1) d (3*d-3) := by
  rw [shifted_prefix hd,← point_iff hd,point_threshold hd]
  omega

/-- The sharper finite implication from the shifted adjacent pair. -/
theorem local_finite (hd : 9 ≤ d) (jumps : ∀ j, 9 ≤ j → j ≤ d → bit 4 j = 1)
    (hi : 1 ≤ i) (lt : i < n) (bound : n < 3*i) (small : n ≤ 3*(d/3)+7) :
    HHW.IndividualOptimal n i := by
  apply point_rounded hd _ hi lt bound small
  rw [point_iff hd]
  exact (shifted_dense hd).mp jumps

#print axioms cost_spec
#print axioms increment
#print axioms score_iff
#print axioms step
#print axioms tally
#print axioms global
#print axioms changes_lower
#print axioms strict_local
#print axioms plateau
#print axioms shifted_prefix
#print axioms shifted_dense
#print axioms local_finite

end HHW.Budget.Square
