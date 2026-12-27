import Budget.ExtraSquarePoint

/-!
# Recovering the unrestricted boundary deficit from local increments

Look only at the critical budget and two adjacent populations at each
count. The optimal cost rises by zero or one between the two. Starting
at one, each change of that binary increment adds one to a lower bound
on the worst unrestricted deficit. The lower bounds have exactly the
same upper bounds as the unrestricted deficits, even if unbounded.
-/

namespace HHW.Budget.Square

open Equal

variable {d i c n h r s : Nat}

/-- The first population in the adjacent pair. -/
def base (d : Nat) := 2*d*d+3*d+3

/-- Critical cost at an offset from the first population. -/
noncomputable def cost (d q : Nat) := target (base d + q) 0 d 0 (total gamma d)

theorem cost_spec (hd : 1 ≤ d) (q : Nat) :
    Solvable d (base d + q) d h ↔ cost d q ≤ h :=
  critical_iff hd (by unfold base; omega)

/-- The local increase for the pair beginning at offset 2r. -/
noncomputable def bit (r d : Nat) := cost d (2*r+1) - cost d (2*r)

/-- Number of changes in k+1 local increases starting at count s. -/
noncomputable def changes (r s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => changes r s k + if bit r (s+k) = bit r (s+k+1) then 0 else 1

noncomputable def gap (r d q : Nat) := (d+1)^2+r - cost d (2*r+q)
noncomputable def score (r d : Nat) := gap r d 0 + gap r d 1

/-- At the starting count the score equals one. -/
def Fit (r s : Nat) : Prop := total gamma s + 2*r < s

theorem Fit.positive (ok : Fit r s) : 1 ≤ s := by unfold Fit at ok; omega

theorem initial : Fit 0 1 := by
  unfold Fit
  rw [total, gamma_eq (last_one 0),total]
  decide

theorem shifted : Fit 4 9 := by
  obtain ⟨k,t⟩ := exists_last 8 9 (by decide)
  have no : ¬ Solvable 8 27 9 25 := by
    intro s
    obtain ⟨h,eq,u⟩ := shortStep (by decide : 8+1 < 26+1) (by decide : 25 < 26) s
    exact eight (u.lift (by omega))
  have := (t.iff (by decide : 9 < 27)).mp no
  unfold Fit
  rw [show 9 = 8+1 by decide,total,gamma_eq t, (zero_through_eight (by decide : 8 ≤ 8)).1]
  omega

private theorem costs (hd : 1 ≤ d) (r : Nat) :
    cost d (2*r) ≤ cost d (2*r+1) ∧ cost d (2*r+1) ≤ cost d (2*r)+1 ∧
    cost d (2*r+1) ≤ (d+1)^2+r := by
  have a : Solvable d (base d+2*r) d (cost d (2*r)) :=
    (cost_spec hd _).mpr (Nat.le_refl _)
  have b : Solvable d (base d+2*r+1) d (cost d (2*r+1)) :=
    (cost_spec hd _).mpr (Nat.le_refl _)
  refine ⟨(cost_spec hd _).mp (down_n b),
    (cost_spec hd _).mp (add_one (by unfold base; omega : d < base d+2*r) a),?_⟩
  unfold cost
  rw [target_le]
  have eq : 0+d*(base d+(2*r+1)+0+3*d+1)+(d+2*r+2) = 2*(d+1)*((d+1)^2+r) := by
    unfold base
    rw [Nat.pow_two]
    grind
  omega

theorem increment (hd : 1 ≤ d) (r : Nat) :
    cost d (2*r+1) = cost d (2*r)+bit r d ∧ bit r d ≤ 1 := by
  have := costs hd r
  unfold bit
  omega

theorem parity (hd : 1 ≤ d) (r : Nat) : score r d % 2 = bit r d := by
  have := costs hd r
  unfold score gap bit
  simp only [Nat.add_zero (2*r)]
  omega

theorem gaps (hd : 1 ≤ d) (r : Nat) :
    gap r d 0 = (score r d + 1)/2 ∧ gap r d 1 = score r d/2 := by
  have := costs hd r
  unfold score gap
  simp only [Nat.add_zero (2*r)]
  omega

private theorem gap_iff (hd : 1 ≤ d) (q k : Nat) :
    gap r d q ≤ k ↔ total gamma d + 2*r < 2*(d+1)*k + q*d := by
  let m := 2*(d+1)
  have nonzero : 1 ≤ cost d (2*r+q) := by
    have t := (cost_spec hd (2*r+q)).mpr (Nat.le_refl _)
    by_cases short : cost d (2*r+q) + 2 ≤ base d + (2*r+q)
    · have := twice_bad (by unfold base; omega : d < base d+(2*r+q)) short t
      omega
    unfold base at short
    omega
  have key (h : Nat) : cost d (2*r+q) ≤ h ↔
      d*(base d+(2*r+q)+3*d+1) ≤ m*h + total gamma d := by
    unfold cost
    rw [target_le]
    simp [m]
  have up := (key _).mp (Nat.le_refl _)
  have low : m*(cost d (2*r+q)-1) + total gamma d < d*(base d+(2*r+q)+3*d+1) := by
    have := key (cost d (2*r+q)-1)
    omega
  have eq : d*(base d+(2*r+q)+3*d+1) + m + 2*r = m*((d+1)^2+r) + q*d := by
    unfold base m
    rw [Nat.pow_two]
    grind
  have prev : m*(cost d (2*r+q)-1) + m = m*cost d (2*r+q) := by
    rw [← Nat.mul_succ, show (cost d (2*r+q)-1).succ=cost d (2*r+q) by omega]
  unfold gap
  change _ ↔ total gamma d + 2*r < m*k + q*d
  constructor
  · intro small
    have le := Nat.mul_le_mul_left m (by omega : (d+1)^2+r ≤ cost d (2*r+q)+k)
    rw [Nat.mul_add m (cost d (2*r+q)) k] at le
    omega
  · intro good
    by_cases ok : (d+1)^2+r ≤ cost d (2*r+q)+k
    · omega
    have le := Nat.mul_le_mul_left m (by omega : cost d (2*r+q)+k+1 ≤ (d+1)^2+r)
    rw [Nat.mul_succ,Nat.mul_add] at le
    omega

/-- The sum of the two gaps compares the accumulated deficits with
    an explicit threshold, including the integer parity correction. -/
theorem score_iff (hd : 1 ≤ d) (c : Nat) :
    score r d ≤ c ↔ total gamma d + 2*r < c*d + 2*(c/2) := by
  let k := c/2
  have near : gap r d 1 ≤ gap r d 0 ∧ gap r d 0 ≤ gap r d 1+1 := by
    have := costs hd r
    unfold gap
    simp only [Nat.add_zero (2*r)]
    omega
  unfold score
  rcases (show c=2*k ∨ c=2*k+1 by omega) with even | odd
  · have eq : c*d+2*(c/2) = 2*(d+1)*k+0*d := by
      change c*d+2*k = _
      grind
    rw [eq,←gap_iff hd]
    omega
  · have eq : c*d+2*(c/2) = 2*(d+1)*k+1*d := by
      change c*d+2*k = _
      grind
    rw [eq,←gap_iff hd]
    omega

theorem positive (hd : 1 ≤ d) (r : Nat) : 1 ≤ score r d := by
  have := score_iff (r := r) hd 0
  omega

theorem Fit.first_score (ok : Fit r s) : score r s = 1 := by
  have pos := Square.positive ok.positive r
  have key := score_iff (r := r) ok.positive 1
  unfold Fit at ok
  omega

end HHW.Budget.Square
