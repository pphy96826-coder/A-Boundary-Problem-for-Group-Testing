import Lower.KernelCount

namespace HHW.Scale
open HHW.Lower.Kernel

/-!
Guarded parallel subtraction in 35 columns of 32 bits each.  In every
column, bit 31 of the minuend is set and that of the subtrahend is clear.
The corresponding remainder comparison prevents a borrow into any column.
-/

def H : Nat := 0x80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000_80000000

def L : Nat := 0x7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF_7FFFFFFF

def packedDiff (t s : Nat) : Nat :=
  ((H ||| (L &&& t)) - (L &&& s)) &&& L

def step (t k : Nat) : Nat := packedDiff t (t <<< (32 * k))

private theorem masks_ok :
    (List.range 35).all (fun i => decide (
      choose H i = 2^31 ∧ choose L i = 2^31 - 1 ∧
      L % 2^(i*32) ≤ H % 2^(i*32))) = true := by
  decide +kernel

private theorem masks_at {i : Nat} (hi : i ≤ 34) :
    choose H i = 2^31 ∧ choose L i = 2^31 - 1 ∧
    L % 2^(i*32) ≤ H % 2^(i*32) :=
  of_decide_eq_true (List.all_eq_true.mp masks_ok i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem le_left_or (x y : Nat) : x ≤ x ||| y :=
  Nat.le_of_testBit fun j hj => by simp [hj]

private theorem choose_and (x y i : Nat) :
    choose (x &&& y) i = choose x i &&& choose y i := by
  change ((x &&& y) >>> (i*32)) % 2^32 =
    ((x >>> (i*32)) % 2^32) &&& ((y >>> (i*32)) % 2^32)
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem choose_or (x y i : Nat) :
    choose (x ||| y) i = choose x i ||| choose y i := by
  change ((x ||| y) >>> (i*32)) % 2^32 =
    ((x >>> (i*32)) % 2^32) ||| ((y >>> (i*32)) % 2^32)
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

private theorem div_sub_no_borrow {n m b : Nat} (pos : 0 < b) (le : m ≤ n)
    (rem : m % b ≤ n % b) : (n - m) / b = n / b - m / b := by
  have decomp : n - m = n % b - m % b + b * (n / b - m / b) := by
    have divs := Nat.mul_le_mul_left b (Nat.div_le_div_right (c := b) le)
    rw [Nat.mul_sub_left_distrib]
    have dn := Nat.mod_add_div n b
    have dm := Nat.mod_add_div m b
    omega
  rw [decomp, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt, Nat.zero_add]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt n pos)

private theorem choose_sub {n m i : Nat} (le : m ≤ n)
    (rem : m % 2^(i*32) ≤ n % 2^(i*32))
    (col : choose m i ≤ choose n i) :
    choose (n - m) i = choose n i - choose m i := by
  unfold choose at *
  simp only [Nat.shiftRight_eq_div_pow] at *
  rw [div_sub_no_borrow (Nat.two_pow_pos _) le rem]
  have divs := Nat.div_le_div_right (c := 2^(i*32)) le
  omega

variable {i k t s : Nat}

/-- Each output is a 31-bit column, regardless of the input columns. -/
theorem choose_packedDiff_lt (hi : i ≤ 34) :
    choose (packedDiff t s) i < 2^31 := by
  rw [packedDiff, choose_and, (masks_at hi).2.1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A single column depends only on the corresponding input columns.
    No ordering or size hypothesis is required of any other column. -/
theorem choose_packedDiff (hi : i ≤ 34)
    (le : choose s i ≤ choose t i) (lt : choose t i < 2^31) :
    choose (packedDiff t s) i = choose t i - choose s i := by
  obtain ⟨high, low, mask_rem⟩ := masks_at hi
  have global_le : L &&& s ≤ H ||| (L &&& t) :=
    Nat.le_trans Nat.and_le_left (Nat.le_trans (show L ≤ H by decide +kernel) (le_left_or _ _))
  have local_le :
      (L &&& s) % 2^(i*32) ≤ (H ||| (L &&& t)) % 2^(i*32) := by
    rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow]
    exact Nat.le_trans Nat.and_le_left (Nat.le_trans mask_rem (le_left_or _ _))
  have lhs : choose (H ||| (L &&& t)) i = choose t i + 2^31 := by
    rw [choose_or, choose_and, high, low, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt lt]
  have rhs : choose (L &&& s) i = choose s i := by
    rw [choose_and, low, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt)]
  have col : choose (L &&& s) i ≤ choose (H ||| (L &&& t)) i := by
    rw [lhs, rhs]
    omega
  rw [packedDiff, choose_and, low, Nat.and_two_pow_sub_one_eq_mod,
    choose_sub global_le local_le col, lhs, rhs]
  omega

theorem choose_shift (hk : k ≤ i) :
    choose (t <<< (32*k)) i = choose t (i-k) := by
  unfold choose
  rw [show i*32 = 32*k + (i-k)*32 by omega, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

theorem choose_step (hi : i ≤ 34) (hk : k ≤ i)
    (le : choose t (i-k) ≤ choose t i) (lt : choose t i < 2^31) :
    choose (step t k) i = choose t i - choose t (i-k) := by
  rw [step, choose_packedDiff hi _ lt, choose_shift hk]
  rwa [choose_shift hk]

theorem choose_step_lt (hi : i ≤ 34) : choose (step t k) i < 2^31 :=
  choose_packedDiff_lt hi

theorem choose_shift_under (hk : i < k) :
    choose (t <<< (32*k)) i = 0 := by
  unfold choose
  rw [show 32*k = 32*(k-i) + i*32 by omega, Nat.shiftLeft_add,
    Nat.shiftLeft_shiftRight, Nat.shiftLeft_eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (show 32 ≤ 32*(k-i) by omega)) (Nat.dvd_mul_left _ _))

theorem choose_step_under (hi : i ≤ 34) (hk : i < k) (lt : choose t i < 2^31) :
    choose (step t k) i = choose t i := by
  rw [step, choose_packedDiff hi _ lt, choose_shift_under hk, Nat.sub_zero]
  rw [choose_shift_under hk]
  exact Nat.zero_le _

end HHW.Scale
