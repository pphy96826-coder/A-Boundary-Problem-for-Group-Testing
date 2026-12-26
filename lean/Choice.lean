import Fan

namespace HHW.Profile
open Lower

/-- The budget obtained by lifting the counting lower bound from
    k defective items while keeping g good items fixed. -/
def sufficient (g d k : Nat) : Prop :=
  2^(g+2*k-d-2) < binom (g+k) k

/-- The best starting layer for this particular family of certificates. -/
def choice (g d : Nat) : Nat := min d (max 1 (g/3))

theorem binom_product (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [one_count]
    | succ k =>
      rw [binom_succ 0 (k+1)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp [one_count]
    | succ k =>
      rw [binom_succ (n+1) (k+1), Nat.mul_add, ih (k+1)]
      have e := ih k
      have sum := congrArg (fun z => (n+1)*z) (binom_succ n k)
      simp only [Nat.mul_add] at sum
      rw [Nat.succ_mul (k+1), Nat.succ_mul (n+1)]
      omega

private theorem twice {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k) :
    2^(g+2*(k+1)-d-2) = 4 * 2^(g+2*k-d-2) := by
  rw [show g+2*(k+1)-d-2 = 2+(g+2*k-d-2) by omega, Nat.pow_add]

private theorem up {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k)
    (small : 3*(k+1) ≤ g) (pass : sufficient g d k) : sufficient g d (k+1) := by
  unfold sufficient at *
  rw [twice dg hk, ← Nat.add_assoc g k 1]
  have le : 4 * binom (g+k) k ≤ binom (g+k+1) (k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [binom_product, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pass (by decide)) le

private theorem down {g d k : Nat} (dg : d ≤ g) (hk : 1 ≤ k)
    (large : g ≤ 3*(k+1)) (pass : sufficient g d (k+1)) : sufficient g d k := by
  unfold sufficient at *
  rw [twice dg hk, ← Nat.add_assoc g k 1] at pass
  have le : binom (g+k+1) (k+1) ≤ 4 * binom (g+k) k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [binom_product, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le pass le)

theorem optimize {g d : Nat} (hd : 1 ≤ d) (dg : d ≤ g) :
    (∃ k, 1 ≤ k ∧ k ≤ d ∧ sufficient g d k) ↔ sufficient g d (choice g d) := by
  have upper : choice g d ≤ d := Nat.min_le_left _ _
  have lower : 1 ≤ choice g d := by unfold choice; omega
  have increasing (k : Nat) (hk : 1 ≤ k) (h : sufficient g d k) :
      ∀ t, k ≤ t → t ≤ choice g d → sufficient g d t := by
    intro t le
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction a with
    | zero => exact fun _ => h
    | succ a ih =>
      intro ub
      apply up (k := k+a) dg (by omega)
      · unfold choice at ub
        omega
      · exact ih (by omega)
  have decreasing (t : Nat) (ht : 1 ≤ t) (mid : g/3 ≤ t) :
      ∀ a, sufficient g d (t+a) → sufficient g d t := by
    intro a
    induction a with
    | zero => exact id
    | succ a ih =>
      intro h
      exact ih (down (k := t+a) dg (by omega) (by omega) h)
  constructor
  · rintro ⟨k, hk, kd, pass⟩
    by_cases low : k ≤ choice g d
    · exact increasing k hk pass _ low (Nat.le_refl _)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge low)
    exact decreasing _ lower (by unfold choice at *; omega) a pass
  · exact fun pass => ⟨_, lower, upper, pass⟩

theorem individual_of_choice {g d : Nat} (hd : 1 ≤ d) (dg : d ≤ g)
    (pass : sufficient g d (choice g d)) : IndividualOptimal (g+d) d := by
  obtain ⟨k, hk, kd, h⟩ := (optimize hd dg).mpr pass
  have lb : g+k+(d-k) ≤ B (k+(d-k)) := by
    apply by_count hk (by omega) (by omega)
    rw [show g+k-(d-k)-2 = g+2*k-d-2 by omega]
    exact h
  rw [show k+(d-k)=d by omega, show g+k+(d-k)=g+d by omega] at lb
  exact ((B_spec hd).iff (by omega)).mpr lb

#print axioms optimize
#print axioms individual_of_choice
end HHW.Profile
