import Profile

namespace HHW.Profile

theorem envelope {d n : Nat} (hd : 1 ≤ d) (lt : d < n) :
    2*M n d + 2 ≤ n + B d := by
  by_cases high : B d < n
  · have bound := upper hd high
    have gap := (jump hd).1
    omega
  have cost := (B_iff hd lt).mpr (by omega)
  omega

/-- A defect-count threshold can also be read off from the upper
    envelope of the whole minimax profile, attained at n = B d. -/
theorem sharp_envelope {d : Nat} (hd : 1 ≤ d) (r : Nat) :
    B d ≤ r ↔ ∀ n, d < n → 2*M n d + 2 ≤ n + r := by
  constructor
  · exact fun h n lt => Nat.le_trans (envelope hd lt) (Nat.add_le_add_left h n)
  · intro h
    have lt := (B_spec hd).1
    have hard := h (B d) lt
    have val := M_individual.mpr (B_spec hd).2.1
    omega

/-- Lift an arbitrary finite lower bound for as many steps as the
    known number of saved tests permits. -/
theorem lift_budget {n d h t : Nat} (lt : d < n) (ht : h+t+2 ≤ n)
    (hard : ¬ Solvable n d h) : ¬ Solvable (n+t) (d+t) (h+2*t) := by
  induction t with
  | zero => simpa using hard
  | succ t ih =>
    intro s
    rw [show h+2*t.succ = h+2*t+2 by omega] at s
    exact ih (by omega) (hhw_step (by omega) (by omega) s)

theorem projected_lower {n d h t : Nat} (hd : 1 ≤ d) (lt : d < n)
    (ht : h+t+2 ≤ n) (hard : ¬ Solvable n d h) :
    2*h + 4 + 3*t ≤ n + B (d+t) := by
  have lo : ¬ M (n+t) (d+t) ≤ h+2*t :=
    fun bound => lift_budget lt ht hard (M_le_iff.mp bound)
  have bound := envelope (d := d+t) (n := n+t) (by omega) (by omega)
  omega

/-- A single sufficiently large binomial coefficient gives an
    unconditional lower bound on the individual-testing threshold. -/
theorem by_count {n d t : Nat} (hd : 1 ≤ d) (lt : d < n)
    (ht : t+2 ≤ n) (big : 2^(n-t-2) < Lower.binom n d) :
    n+t ≤ B (d+t) := by
  have hard : ¬ Solvable n d (n-t-2) := by
    intro s
    have le := Lower.count_le List.nodup_range (Lower.ofSolvable s)
    have eq : Lower.count (List.range n) d [] = Lower.binom (List.range n).length d := rfl
    rw [eq, List.length_range] at le
    exact Nat.not_le_of_gt big le
  have bound := projected_lower (t := t) hd lt (by omega) hard
  omega

theorem one_count (n : Nat) : Lower.binom n 1 = n := by
  induction n with
  | zero => exact Lower.binom_zero_succ 0
  | succ n ih =>
    rw [Lower.binom_succ n 0, ih, Lower.binom_zero]

theorem one_projection {d j : Nat} (hd : 1 ≤ d) (pow : 2^j < d+j+1) :
    2*d+j ≤ B d := by
  have large : 2^(d+j+1-(d-1)-2) < Lower.binom (d+j+1) 1 := by
    rw [show d+j+1-(d-1)-2 = j by omega, one_count]
    exact pow
  have bound := by_count (n := d+j+1) (t := d-1) (d := 1)
    (by decide) (by omega) (by omega) large
  rw [show 1+(d-1) = d by omega] at bound
  omega

#print axioms sharp_envelope
#print axioms projected_lower
#print axioms by_count
#print axioms one_projection

end HHW.Profile
