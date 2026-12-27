import Scale43.KMath

namespace HHW.Scale.Weighted

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem conv_ordinary (k : Nat) (f : SeqN) :
    conv (ordinary k) f = Nat.repeat A k f := by
  unfold ordinary
  induction k with
  | zero => rw [Nat.repeat.eq_1,Nat.repeat.eq_1,conv_unit]
  | succ k ih => rw [Nat.repeat.eq_2,Nat.repeat.eq_2,conv_A_l,ih]

private theorem weight_A (k n : Nat) :
    weight (k+1) n ≤ 43 * A (weight k) n := by
  rw [weight]; dsimp only
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  · exact Nat.min_le_left _ _

private theorem weight_B (k n : Nat) :
    weight (k+1) n ≤ B (weight k) n := by
  rw [weight]; dsimp only
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  · exact Nat.min_le_right _ _

private theorem weight_small (k n : Nat) (few : ordinary k n ≤ 2) :
    weight k n ≤ 40^k * ordinary k n := by
  cases k with
  | zero => simp [weight,ordinary,Nat.repeat.eq_1]
  | succ k =>
    rw [weight]; dsimp only
    rw [if_pos few]
    exact Nat.min_le_right _ _

private theorem tiny {a b x c : Nat} (h : a ≤ 2 → b ≤ c*a) (u : a*x ≤ 2) :
    b*x ≤ c*(a*x) := by
  by_cases e : x = 0
  · simp [e]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) u))

theorem conv_tiny {a b : SeqN} {c : Nat} (f : SeqN) (n : Nat)
    (h : ∀ j, a j ≤ 2 → b j ≤ c*a j) (few : conv a f n ≤ 2) :
    conv b f n ≤ c * conv a f n := by
  induction n generalizing a b with
  | zero => exact tiny (h 0) few
  | succ n ih =>
    rw [conv] at few
    rw [conv,conv,Nat.mul_add]
    exact Nat.add_le_add (tiny (h 0) (by omega))
      (ih (a := fun i => a (i+1)) (b := fun i => b (i+1))
          (fun i => h (i+1)) (by omega))

theorem score_small (k : Nat) (f : SeqN) (n : Nat) (few : Nat.repeat A k f n ≤ 2) :
    score k f n ≤ 40^k * Nat.repeat A k f n := by
  rw [← conv_ordinary] at few ⊢
  exact conv_tiny f n (weight_small k) few

theorem score_zero (f : SeqN) : score 0 f = f := conv_unit f

theorem score_no_items (k : Nat) (f : SeqN) : score (k+1) f 0 = 0 := by
  have t := weight_B k 0
  simp only [B,X,Nat.mul_zero,Nat.add_zero,Nat.le_zero] at t
  simp only [score,conv,t,Nat.zero_mul]

private theorem via_A (k : Nat) (f : SeqN) (n : Nat) :
    score (k+1) f n ≤ 43 * score k (A f) n := by
  simpa only [score,conv_mul_l,conv_A_l,conv_A_r] using conv_le_l (weight_A k) f n

private theorem via_B (k : Nat) (f : SeqN) (n : Nat) :
    score (k+1) f n ≤ score k (B f) n := by
  simpa only [score,conv_B_l,conv_B_r] using conv_le_l (weight_B k) f n

theorem score_add (k : Nat) (f g : SeqN) :
    score k (fun i => f i + g i) = fun i => score k f i + score k g i := by
  exact conv_add_r _ _ _

private theorem conv_hit_r (a f : SeqN) : conv a (Hit f) = Hit (conv a f) := by
  unfold Hit
  simp only [conv_add_r,conv_mul_r,conv_X_r]

theorem score_single (k : Nat) (f g : SeqN) (n : Nat) :
    score (k+1) (fun i => f i + g i) (n+1) ≤
      43 * score k (fun i => A g i + Hit f i) (n+1) +
      74 * score k (fun i => f i + X f i) n := by
  simp only [score_add]
  have l := via_B k f (n+1)
  have r := via_A k g (n+1)
  simp only [score,conv_B_r,conv_hit_r,conv_X_r] at l r ⊢
  simp only [B,Hit,X] at l ⊢
  omega

theorem score_pair (k : Nat) (f : SeqN) (n : Nat) :
    score (k+1) f n ≤ 80 * score k (Two f) n := by
  apply Nat.le_trans (via_B k f n)
  unfold score
  have p : ∀ j, B f j ≤ 80 * Two f j := by
    intro j; simp only [B,Two]; omega
  simpa only [conv_mul_r] using conv_le_r p (weight k) n

private theorem X_add (f g : SeqN) :
    X (fun i => f i + g i) = fun i => X f i + X g i := by
  funext n; cases n <;> rfl

private theorem X_mul (f : SeqN) (c : Nat) :
    X (fun i => c * f i) = fun i => c * X f i := by
  funext n; cases n <;> simp [X]

theorem score_cross (k : Nat) (f : SeqN) (n : Nat) :
    score (k+2) f n ≤ 3200 * score k (Cross f) n := by
  apply Nat.le_trans (via_B (k+1) f n)
  apply Nat.le_trans (via_B k (B f) n)
  unfold score
  have p : ∀ j, B (B f) j ≤ 3200 * Cross f j := by
    intro j
    unfold B Cross
    simp only [X_add,X_mul]
    omega
  simpa only [conv_mul_r] using conv_le_r p (weight k) n

end HHW.Scale.Weighted
