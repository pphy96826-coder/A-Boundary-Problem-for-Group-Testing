import Scale43.KBase

namespace HHW.Scale.Weighted

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Coefficient of the product at the requested cardinality. -/
def conv (a f : SeqN) : SeqN
  | 0 => a 0 * f 0
  | n+1 => a 0 * f (n+1) + conv (fun i => a (i+1)) f n

def unitF : SeqN
  | 0 => 1
  | _+1 => 0

def B (f : SeqN) : SeqN := fun n =>
  117 * X f n + 160 * X (X f) n + 43 * X (X (X f)) n

def ordinary (k : Nat) : SeqN := Nat.repeat A k unitF

/-- Weights with denominator 40^k. Clipping small ordinary coefficients
    ensures the estimate is valid at heights zero and one. -/
def weight : Nat → SeqN
  | 0 => unitF
  | k+1 => fun i =>
    let p := weight k
    let v := min (43 * A p i) (B p i)
    let c := ordinary (k+1) i
    if c ≤ 2 then min v (40^(k+1) * c) else v

def score (k : Nat) (f : SeqN) := conv (weight k) f

private theorem conv_zero (f : SeqN) : conv (fun _ => 0) f = fun _ => 0 := by
  funext n
  induction n with
  | zero => simp [conv]
  | succ n ih => simp [conv, ih]

theorem conv_unit (f : SeqN) : conv unitF f = f := by
  funext n
  cases n <;> simp [conv,unitF,conv_zero]

theorem conv_add_l (a b f : SeqN) :
    conv (fun i => a i + b i) f = fun i => conv a f i + conv b f i := by
  funext n
  induction n generalizing a b with
  | zero => simp only [conv,Nat.add_mul]
  | succ n ih =>
    simp only [conv,Nat.add_mul]
    rw [ih (fun i => a (i+1)) (fun i => b (i+1))]
    omega

theorem conv_add_r (a f g : SeqN) :
    conv a (fun i => f i + g i) = fun i => conv a f i + conv a g i := by
  funext n
  induction n generalizing a with
  | zero => simp only [conv,Nat.mul_add]
  | succ n ih =>
    simp only [conv,Nat.mul_add,ih]
    omega

theorem conv_mul_l (a f : SeqN) (c : Nat) :
    conv (fun i => c * a i) f = fun i => c * conv a f i := by
  funext n
  induction n generalizing a with
  | zero => simp only [conv,Nat.mul_assoc]
  | succ n ih =>
    simp only [conv,Nat.mul_add,Nat.mul_assoc]
    rw [ih (fun i => a (i+1))]

theorem conv_mul_r (a f : SeqN) (c : Nat) :
    conv a (fun i => c * f i) = fun i => c * conv a f i := by
  funext n
  induction n generalizing a with
  | zero => exact Nat.mul_left_comm _ _ _
  | succ n ih =>
    simp only [conv,Nat.mul_add,ih]
    rw [Nat.mul_left_comm (a 0) c]

theorem conv_X_l (a f : SeqN) : conv (X a) f = X (conv a f) := by
  funext n
  cases n <;> simp [conv,X]

theorem conv_X_r (a f : SeqN) : conv a (X f) = X (conv a f) := by
  funext n
  induction n generalizing a with
  | zero => simp [conv,X]
  | succ n ih =>
    rw [conv,ih,X,X]
    cases n <;> simp [conv,X]

theorem conv_le_l {a b : SeqN} (hab : ∀ j, a j ≤ b j) (f : SeqN) (n : Nat) :
    conv a f n ≤ conv b f n := by
  induction n generalizing a b with
  | zero => exact Nat.mul_le_mul_right _ (hab _)
  | succ n ih =>
    rw [conv,conv]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hab _))
      (ih (a := fun i => a (i+1)) (b := fun i => b (i+1)) (fun i => hab (i+1)))

theorem conv_le_r {f g : SeqN} (hfg : ∀ j, f j ≤ g j) (a : SeqN) (n : Nat) :
    conv a f n ≤ conv a g n := by
  induction n generalizing a with
  | zero => exact Nat.mul_le_mul_left _ (hfg _)
  | succ n ih =>
    rw [conv,conv]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hfg _)) (ih _)

theorem conv_A_l (a f : SeqN) : conv (A a) f = A (conv a f) := by
  unfold A; simp only [conv_add_l,conv_mul_l,conv_X_l]

theorem conv_A_r (a f : SeqN) : conv a (A f) = A (conv a f) := by
  unfold A; simp only [conv_add_r,conv_mul_r,conv_X_r]

theorem conv_B_l (a f : SeqN) : conv (B a) f = B (conv a f) := by
  unfold B; simp only [conv_add_l,conv_mul_l,conv_X_l]

theorem conv_B_r (a f : SeqN) : conv a (B f) = B (conv a f) := by
  unfold B; simp only [conv_add_r,conv_mul_r,conv_X_r]

end HHW.Scale.Weighted
