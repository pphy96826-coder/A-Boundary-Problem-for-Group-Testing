import Upper.Base

namespace HHW.Upper

@[simp] theorem bit_diff (u q j : Nat) :
    (diff u q).testBit j = (u.testBit j && !q.testBit j) := by
  rw [diff, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit j <;> cases q.testBit j <;> rfl

theorem sub_bits {x u : Nat} :
    sub x u ↔ ∀ i, x.testBit i = true → u.testBit i = true := by
  unfold sub
  rw [Nat.eq_iff_testBit_eq]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    cases hi : x.testBit i with
    | false => simp [hi]
    | true => simp [hi, h i hi]

/-- The numeric weight counts precisely the true coordinates of the input. -/
theorem wt_eq_count (b x : Nat) : wt b x = (bits b x).count true := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [wt, bits, ih, Nat.add_comm]
    rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he]
    · exact (List.count_cons_of_ne (by decide : false ≠ true)).symm
    · exact List.count_cons_self.symm

theorem wt_zero {b x : Nat} (hx : x < 2^b) (h : wt b x = 0) : x = 0 := by
  rw [wt_eq_count, List.count_eq_zero, ← encode_eq_zero_iff, encode_bits_of_lt hx] at h
  exact h

/-- A query partitions the set bits into those outside and inside the pool. -/
theorem wt_diff_add_and (b u q : Nat) :
    wt b (diff u q) + wt b (u &&& q) = wt b u := by
  induction b generalizing u q with
  | zero => rfl
  | succ b ih =>
    have low : diff u q % 2 + (u &&& q) % 2 = u % 2 := by
      have rem (x : Nat) : x % 2 = (x.testBit 0).toNat := by
        rw [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
      rw [rem, rem, rem, bit_diff, Nat.testBit_and]
      cases u.testBit 0 <;> cases q.testBit 0 <;> rfl
    have high : diff u q / 2 = diff (u / 2) (q / 2) := by
      rw [diff, Nat.xor_div_two, Nat.and_div_two, diff]
    rw [wt, wt, wt, high, Nat.and_div_two, Nat.add_add_add_comm, low, ih]

/-- A subset of a bounded mask with equal weight is the whole mask. -/
theorem sub_eq {b x y : Nat} (hy : y < 2^b) (hs : sub x y)
    (he : wt b x = wt b y) : x = y := by
  have inter : y &&& x = x := (Nat.and_comm y x).trans hs
  have rest := wt_diff_add_and b y x
  rw [inter, he] at rest
  have empty : wt b (diff y x) = 0 :=
    Nat.add_right_cancel (rest.trans (Nat.zero_add _).symm)
  have bound : diff y x < 2^b :=
    Nat.xor_lt_two_pow hy (Nat.lt_of_le_of_lt Nat.and_le_left hy)
  have hd := wt_zero bound empty
  rw [diff, inter] at hd
  calc
    x = y ^^^ (y ^^^ x) := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    _ = y := by rw [hd, Nat.xor_zero]

private theorem wt_singleton {b j : Nat} (hj : j < b) : wt b (2^j) = 1 := by
  induction b generalizing j with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ b ih =>
    rw [wt]
    cases j with
    | zero =>
      have empty : wt b 0 = 0 := by
        clear ih hj
        induction b <;> simp [wt, *]
      change 1 + wt b 0 = 1
      rw [empty]
    | succ j =>
      rw [Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 2),
          Nat.zero_add, ih (Nat.lt_of_succ_lt_succ hj)]

/-- Removing one present item within the b-bit mask lowers its weight by one. -/
theorem wt_erase {b x j : Nat} (hx : x < 2^b) (hj : x.testBit j = true) :
    wt b (diff x (2^j)) + 1 = wt b x := by
  have lt : j < b := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (Nat.ge_two_pow_of_testBit hj)
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  have singleton : sub (2^j) x := by
    apply sub_bits.mpr
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    exact hi ▸ hj
  have split := wt_diff_add_and b x (2^j)
  rw [Nat.and_comm x (2^j), show 2^j &&& x = 2^j from singleton, wt_singleton lt] at split
  exact split

end HHW.Upper
