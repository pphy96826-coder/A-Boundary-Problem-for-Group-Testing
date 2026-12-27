import Budget.WidthGreedy
import Lower.Count

/-!
# An explicit binomial formula for the width gap

The two-budget capacity for an unrestricted pool is a finite binomial
sum. Capping the width simply clips each possible positive branch.
-/

namespace HHW.Budget.WidthSharp.Greedy

open HHW.Lower (binom binom_succ binom_zero binom_zero_succ)

variable {s a h b z w k : Nat}

def sumTo (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem sum_step (n : Nat) (f : Nat → Nat) :
    sumTo (n+1) f = f 0 + sumTo n (fun j => f (j+1)) := by
  simp only [sumTo,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  rfl

private theorem sum_last (n : Nat) (f : Nat → Nat) : sumTo (n+1) f = sumTo n f + f n := by
  simp [sumTo,List.range_succ]

private theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun j => f j + g j) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_last,sum_last n f,sum_last n g,ih]
    omega

private theorem sum_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_last,ih]

private theorem sum_eq {f g : Nat → Nat} {n : Nat} (p : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  unfold sumTo
  exact congrArg List.sum (List.map_congr_left (fun i hi => p i (List.mem_range.mp hi)))

/-- Number of binary words of length j containing fewer than z ones. -/
def words (j z : Nat) := sumTo z (binom j)

theorem words_zero (j : Nat) : words j 0 = 0 := rfl

theorem words_initial (z : Nat) : words 0 (z+1) = 1 := by
  unfold words
  rw [sum_step,binom_zero]
  simp only [binom_zero_succ,sum_zero,Nat.add_zero]

theorem words_pascal (j z : Nat) :
    words (j+1) (z+1) = words j (z+1) + words j z := by
  unfold words
  rw [sum_step,sum_step z (binom j)]
  simp only [binom_succ,binom_zero,sum_add]
  omega

/-- Exact unrestricted capacity for a list of B candidates. -/
def binomial (h b z : Nat) :=
  max 1 (2*h) + sumTo b (fun j => 2*(h-j-2) * words j z)

theorem binomial_drop : binomial h 0 z = max 1 (2*h) := rfl

theorem binomial_stop : binomial h b 0 = max 1 (2*h) := by
  simp only [binomial,words_zero,Nat.mul_zero,sum_zero,Nat.add_zero]

theorem binomial_leaf : binomial 0 b z = 1 := by
  simp only [binomial,Nat.zero_sub,Nat.mul_zero,Nat.zero_mul,sum_zero,Nat.add_zero]
  rfl

theorem binomial_step (h b z : Nat) :
    binomial (h+1) (b+1) (z+1) = binomial h b (z+1) + binomial h b z := by
  unfold binomial
  rw [sum_step,words_initial,Nat.mul_one]
  have split : sumTo b (fun j => 2*(h+1-(j+1)-2) * words (j+1) (z+1)) =
      sumTo b (fun j => 2*(h-j-2) * words j (z+1)) +
      sumTo b (fun j => 2*(h-j-2) * words j z) := by
    rw [← sum_add]
    apply sum_eq
    intro j _
    rw [Nat.add_sub_add_right,words_pascal,Nat.mul_add]
  rw [split]
  omega

/-- Width-free size of the first positive block in a tree of height h+1. -/
def positive (h b z : Nat) : Nat :=
  if b = 0 ∨ z = 0 then min 2 (h+1) else binomial h (b-1) (z-1)

theorem binomial_next (h b z : Nat) :
    binomial (h+1) b z = binomial h (b-1) z + positive h b z := by
  unfold positive
  cases b with
  | zero =>
    rw [if_pos (by omega),Nat.zero_sub,binomial_drop,binomial_drop]
    omega
  | succ b =>
    cases z with
    | zero =>
      rw [if_pos (by omega),binomial_stop,binomial_stop]
      omega
    | succ z =>
      rw [if_neg (by omega),Nat.succ_sub_one,Nat.succ_sub_one,binomial_step]

private theorem under_cap (upper : pure w h (b-1) (z-1) ≤ binomial h (b-1) (z-1))
    (lower : min w (binomial h (b-1) (z-1)) ≤ pure w h (b-1) (z-1)) :
    block w h b z = min w (positive h b z) := by
  unfold block limit positive
  split
  · rename_i small
    have eq : binomial h (b-1) (z-1) = max 1 (2*h) := by
      rcases small with eq|eq
      · rw [eq,Nat.zero_sub,binomial_drop]
      · rw [eq,Nat.zero_sub,binomial_stop]
    omega
  · omega

/-- The explicit expression bounds the width-w capacity. When clipped
at w the two values agree, which suffices for every positive child. -/
theorem sandwich (w h b z : Nat) :
    pure w h b z ≤ binomial h b z ∧ min w (binomial h b z) ≤ pure w h b z := by
  induction h generalizing b z with
  | zero =>
    rw [pure,binomial_leaf]
    omega
  | succ h ih =>
    have left := ih (b-1) z
    have right := ih (b-1) (z-1)
    have eq : pure w (h+1) b z = pure w h (b-1) z + block w h b z := rfl
    rw [eq,under_cap right.1 right.2,binomial_next]
    omega

theorem pure_unrestricted (large : binomial h b z ≤ w) : pure w h b z = binomial h b z := by
  have := sandwich w h b z
  omega

theorem block_formula (w h b z : Nat) : block w h b z = min w (positive h b z) := by
  have both := sandwich w h (b-1) (z-1)
  exact under_cap both.1 both.2

/-- Eliminate all search recurrences for a nonempty private row. -/
theorem capacity_sum (ha : 1 ≤ a) :
    capacity w a h b z = sumTo (h+1-a) (fun j => min w (positive (h-1-j) (b-j) z)) := by
  induction h generalizing b with
  | zero =>
    rw [capacity,if_neg (by omega),show 0+1-a = 0 by omega]
    rfl
  | succ h ih =>
    by_cases few : a ≤ h+1
    · rw [capacity,if_pos few,block_formula,ih,
        show h+1+1-a = h+1-a+1 by omega,sum_step,Nat.succ_sub_one,Nat.sub_zero,Nat.sub_zero]
      rw [Nat.add_comm]
      congr 1
      apply sum_eq
      intro j _
      rw [show h-1-j = h-(j+1) by omega,show b-1-j = b-(j+1) by omega]
    · rw [full_private (by omega : h+1+1 ≤ a),show h+1+1-a = 0 by omega]
      rfl

theorem explicit_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : 1 ≤ a) :
    JointTree w b z h (family s a) ↔
    s ≤ sumTo (h+1-a) (fun j => min w (positive (h-1-j) (b-j) z)) := by
  rw [exact_iff hw hs,capacity_sum ha]
  by_cases ok : a ≤ h+1
  · exact and_iff_right ok
  · rw [show h+1-a = 0 by omega]
    have eq (f : Nat → Nat) : sumTo 0 f = 0 := rfl
    rw [eq]
    omega

theorem capacity_zero (w h b z : Nat) :
    capacity w 0 h b z = 1+capacity w 1 h b z := by
  induction h generalizing b z with
  | zero => rfl
  | succ h ih =>
    rw [capacity,capacity,if_pos (by omega : 0 ≤ h+1),if_pos (by omega : 1 ≤ h+1),ih]
    omega

/-- One formula for all private lengths, including the pure B case a=0. -/
theorem uniform_iff (hw : 1 ≤ w) (hs : 2 ≤ s) :
    JointTree w b z h (family s a) ↔
      s ≤ (if a = 0 then 1 else 0) +
        sumTo (h+1-max 1 a) (fun j => min w (positive (h-1-j) (b-j) z)) := by
  cases a with
  | zero =>
    rw [exact_iff hw hs,and_iff_right (Nat.zero_le _),capacity_zero,
      capacity_sum (Nat.le_refl 1),Nat.max_eq_left (by omega : 0 ≤ 1),if_pos rfl]
  | succ a =>
    rw [explicit_iff hw hs (by omega),if_neg (by omega),Nat.zero_add,
      Nat.max_eq_right (by omega : 1 ≤ a+1)]

theorem explicit_gap (hs : 2 ≤ s) (ha : 1 ≤ a) :
    ((∃ w, JointTree w b z h (family s a)) ∧
      ¬ JointTree (s-1) b z h (family s a)) ↔
      h = a ∧ s ≤ positive (a-1) b z := by
  rw [gap_iff hs ha,block_formula]
  omega

theorem binomial_gap (hs : 3 ≤ s) (ha : 1 ≤ a) :
    ((∃ w, JointTree w b z h (family s a)) ∧
      ¬ JointTree (s-1) b z h (family s a)) ↔
      h = a ∧ 1 ≤ b ∧ 1 ≤ z ∧ s ≤ binomial (a-1) (b-1) (z-1) := by
  rw [explicit_gap (by omega) ha]
  unfold positive
  split <;> omega

theorem one_positive_iff (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((∃ w, JointTree w b 1 h (family s a)) ∧
      ¬ JointTree (s-1) b 1 h (family s a)) ↔ h = a ∧ s ≤ 2*(a-1) := by
  rw [explicit_gap hs ha]
  unfold positive
  rw [if_neg (by omega),Nat.sub_self,binomial_stop]
  omega

#print axioms pure_unrestricted
#print axioms capacity_sum
#print axioms explicit_iff
#print axioms uniform_iff
#print axioms explicit_gap
#print axioms binomial_gap
#print axioms one_positive_iff

end HHW.Budget.WidthSharp.Greedy
