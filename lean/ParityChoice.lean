import Synchronization
import Choice

/-!
Choosing the best layer for a synchronized counting argument.
When g good items are held fixed, the parity sum at k defectives
is the prefix of row g+k−1 of Pascal's triangle through index k.
Its successive ratios cross 4 at the same integer cutoff as for
the simpler bound using one binomial coefficient.
-/

namespace HHW.ParityChoice
open Lower Synchronization

/-- Sum over the first k+1 entries in Pascal row n. -/
def prefixSum (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prefixSum n k + binom n (k+1)

/-- The sum of (k−i) times binom(n,i) for i from 0 through k. -/
private def lag (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => lag n k + prefixSum n k

private theorem levels_step (d : Nat) : levels (d+2) = levels d ++ [d+2] := by
  have ne : (d+1)%2 ≠ d%2 := by omega
  unfold levels
  rw [List.range_succ, List.range_succ (n := d+1), Nat.add_mod_right]
  simp [List.filter_append,ne]

theorem prefix_identity (n d : Nat) :
    ((levels d).map (binom (n+1))).sum = prefixSum n d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      rw [show levels 0 = [0] by decide]
      simp [prefixSum]
    | 1 =>
      rw [show levels 1 = [1] by decide]
      simp [prefixSum,Profile.one_count,Nat.add_comm]
    | k+2 =>
      rw [levels_step,List.map_append,List.sum_append,ih k (by omega)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.add_zero,prefixSum,binom_succ n (k+1)]
      omega

private theorem adjacent (n k : Nat) :
    (k+1)*binom n (k+1) + k*binom n k = n*binom n k := by
  have prod := Profile.binom_product n k
  rw [binom_succ,Nat.mul_add,Nat.succ_mul k (binom n k),
    Nat.succ_mul n (binom n k)] at prod
  omega

private theorem telescoping (n k : Nat) :
    (k+1)*binom n (k+1) + 2*(k*prefixSum n k) =
    n*prefixSum n k + 2*lag n k := by
  induction k with
  | zero => simp [lag,prefixSum,Profile.one_count]
  | succ k ih =>
    have edge := adjacent n (k+1)
    rw [prefixSum,lag,Nat.mul_add (k+1),Nat.mul_add n,Nat.succ_mul k (prefixSum n k)]
    omega

private theorem lag_bound (n k : Nat) :
    (n+1)*lag n k ≤ 2*(k*lag n k) + k*prefixSum n k := by
  induction k with
  | zero => simp [lag]
  | succ k ih =>
    have edge := telescoping n k
    rw [prefixSum,lag,Nat.mul_add (n+1),Nat.mul_add (k+1),Nat.mul_add (k+1),
      Nat.succ_mul k (lag n k),Nat.succ_mul k (prefixSum n k),
      Nat.succ_mul n (prefixSum n k)]
    omega

private theorem lag_simple (n k : Nat) : lag n k ≤ k*prefixSum n k := by
  induction k with
  | zero => simp [lag]
  | succ k ih =>
    rw [lag,prefixSum,Nat.mul_add,Nat.succ_mul k (prefixSum n k)]
    omega

private theorem upper_tail {n k : Nat} (short : n < 4*k+2) :
    binom n (k+1) ≤ 2 * prefixSum n k := by
  have e := telescoping n k
  have slack : 2 * lag n k + n * prefixSum n k ≤ (4*k+2)*prefixSum n k := by
    by_cases small : n ≤ 2*k
    · have a := lag_simple n k
      have b := Nat.mul_le_mul_right (prefixSum n k) small
      rw [Nat.mul_assoc] at b
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 2*k ≤ n)
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ 2*k+1)
    have a : (r+1)*lag n k ≤ k*prefixSum n k := by
      have b := lag_bound n k
      rw [show n+1 = 2*k+(r+1) by omega,Nat.add_mul,Nat.mul_assoc] at b
      omega
    have b : 2*k ≤ (r+1)*(s+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    have c : 2*lag n k ≤ (s+1)*prefixSum n k := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
      rw [Nat.mul_left_comm (r+1) 2, ← Nat.mul_assoc (r+1) (s+1)]
      have a' := Nat.mul_le_mul_left 2 a
      have b' := Nat.mul_le_mul_right (prefixSum n k) b
      rw [Nat.mul_assoc 2] at b'
      omega
    rw [show 4*k+2 = s+1+n by omega,Nat.add_mul]
    exact Nat.add_le_add_right c _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+1)
  rw [Nat.mul_left_comm (k+1) 2,Nat.succ_mul k (prefixSum n k)]
  rw [Nat.add_mul,Nat.mul_assoc 4] at slack
  omega

private theorem lower_tail {n k : Nat} (long : 4*k+2 ≤ n) :
    2 * prefixSum n k ≤ binom n (k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+1)
  rw [Nat.mul_left_comm (k+1) 2,Nat.succ_mul k (prefixSum n k)]
  have e := telescoping n k
  have f := Nat.mul_le_mul_right (prefixSum n k) long
  rw [Nat.add_mul,Nat.mul_assoc 4] at f
  omega

private theorem next_prefix (n k : Nat) :
    prefixSum (n+1) (k+1) = 2*prefixSum n k + binom n (k+1) := by
  induction k with
  | zero => simp [prefixSum, Profile.one_count]; omega
  | succ k ih =>
    rw [prefixSum,ih,binom_succ n (k+1),show prefixSum n (k+1) = _ + _ by rw [prefixSum]]
    omega

/-- Synchronized count at g good and k defective items. -/
def mass (g k : Nat) : Nat := ((levels k).map (binom (g+k))).sum

theorem ratio_up {g k : Nat} (small : 3*(k+1) ≤ g) :
    4*mass g k ≤ mass g (k+1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ g)
  unfold mass
  rw [show 1+r+k = r+k+1 by omega, show 1+r+(k+1) = r+k+1+1 by omega,
    prefix_identity,prefix_identity,next_prefix]
  have := lower_tail (n := r+k) (k := k) (by omega)
  omega

theorem ratio_down {g k : Nat} (pos : 1 ≤ g) (large : g < 3*(k+1)) :
    mass g (k+1) ≤ 4*mass g k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le pos
  unfold mass
  rw [show 1+r+k = r+k+1 by omega, show 1+r+(k+1) = r+k+1+1 by omega,
    prefix_identity,prefix_identity,next_prefix]
  have := upper_tail (n := r+k) (k := k) (by omega)
  omega

def sufficient (g d k : Nat) : Prop :=
  2^(g+2*k-d-2) < mass g k

private theorem twice {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k) :
    2^(g+2*(k+1)-d-2) = 4 * 2^(g+2*k-d-2) := by
  rw [show g+2*(k+1)-d-2 = 2+(g+2*k-d-2) by omega, Nat.pow_add]

private theorem up {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k)
    (small : 3*(k+1) ≤ g) (pass : sufficient g d k) : sufficient g d (k+1) := by
  unfold sufficient at *
  rw [twice dg hk]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pass (by decide)) (ratio_up small)

private theorem down {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (large : g < 3*(k+1)) (pass : sufficient g d (k+1)) : sufficient g d k := by
  unfold sufficient at *
  rw [twice dg hk] at pass
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le pass (ratio_down hg large))

/-- The same starting size as for single-layer counting is optimal
    even when all parity-compatible layers contribute to the bound. -/
theorem optimize {g d : Nat} (hd : 1 ≤ d) (dg : d ≤ g) :
    (∃ k, 1 ≤ k ∧ k ≤ d ∧ sufficient g d k) ↔
      sufficient g d (Profile.choice g d) := by
  let c := Profile.choice g d
  have upper : c ≤ d := Nat.min_le_left _ _
  have lower : 1 ≤ c := by unfold c Profile.choice; omega
  have increasing (k : Nat) (hk : 1 ≤ k) (h : sufficient g d k) :
      ∀ t, k ≤ t → t ≤ c → sufficient g d t := by
    intro t le
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction a with
    | zero => exact fun _ => h
    | succ a ih =>
      intro ub
      apply up (k := k+a) dg (by omega)
      · unfold c Profile.choice at ub
        omega
      · exact ih (by omega)
  have decreasing (t : Nat) (ht : 1 ≤ t) (mid : g/3 ≤ t) :
      ∀ a, sufficient g d (t+a) → sufficient g d t := by
    intro a
    induction a with
    | zero => exact id
    | succ a ih =>
      intro h
      exact ih (down (k := t+a) dg (by omega) (by omega) (by omega) h)
  constructor
  · rintro ⟨k, hk, kd, pass⟩
    by_cases low : k ≤ c
    · exact increasing k hk pass _ low (Nat.le_refl _)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge low)
    exact decreasing _ lower (by unfold c Profile.choice at *; omega) a pass
  · exact fun pass => ⟨_, lower, upper, pass⟩

theorem individual_of_choice {g d : Nat} (hd : 1 ≤ d) (dg : d ≤ g)
    (pass : sufficient g d (Profile.choice g d)) : IndividualOptimal (g+d) d := by
  obtain ⟨k,hk,kd,h⟩ := (optimize hd dg).mpr pass
  have hard : ¬ Solvable (g+k) k (g+2*k-d-2) := by
    intro s
    exact Nat.not_le_of_gt h (binomial_sum_le (by omega) s)
  have bound := Profile.projected_lower (t := d-k) hk (by omega) (by omega) hard
  rw [show k+(d-k)=d by omega] at bound
  exact ((B_spec hd).iff (by omega)).mpr (by omega)

/-- At 15 good and 9 defective items, no single-layer count lifted
    this way suffices. The synchronized count at k=5 does suffice. -/
theorem strict_example :
    (¬ ∃ k, 1 ≤ k ∧ k ≤ 9 ∧ Profile.sufficient 15 9 k) ∧
    sufficient 15 9 (Profile.choice 15 9) ∧ IndividualOptimal 24 9 := by
  have good : sufficient 15 9 (Profile.choice 15 9) := by
    change 2^14 < ((levels 5).map (binom 20)).sum
    decide +kernel
  refine ⟨?_,good,individual_of_choice (by decide) (by decide) good⟩
  intro witness
  have bad := (Profile.optimize (by decide : 1 ≤ 9) (by decide : 9 ≤ 15)).mp witness
  have le : binom 20 5 ≤ 2^14 := by decide +kernel
  exact Nat.not_le_of_gt bad le

#print axioms strict_example

#print axioms prefix_identity
#print axioms ratio_up
#print axioms ratio_down
#print axioms optimize
#print axioms individual_of_choice

end HHW.ParityChoice
