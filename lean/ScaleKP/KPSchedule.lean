import ScaleKP.KPExact

/-!
An integer price for each number of isolated triples, with the parity
prefix already present before the coefficientwise comparisons. Every
stage uses denominator 40. In the schedule the first stage occupies the
least significant six bits.
-/

namespace HHW.Scale.Weighted.Level

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def price (code j : Nat) : Nat := (code >>> (6*j)) % 64

def Prices (code k : Nat) : Prop := ∀ j, j < k → price code j ≤ 40

def checkPrices (code k : Nat) : Bool :=
  (code >>> (6*k)) == 0 && (List.range k).all (fun j => decide (price code j ≤ 40))

theorem prices_valid {code k : Nat} (v : checkPrices code k = true) : Prices code k := by
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 j
    (List.mem_range.mpr hj))

theorem Prices.drop {code k j : Nat} (ok : Prices code k) (le : j ≤ k) : Prices code j :=
  fun i h => ok i (Nat.lt_of_lt_of_le h le)

/-- The previous unused part of the leading coefficient is carried
    forward by one degree. The subtraction is exact by weight_lead. -/
def step (e : Nat) (p : SeqN) (n prev : Nat) : Nat :=
  let lead := fun i => (40+e) * A p i
  let plain := mixing 40 80 p n
  let y := mixing (40+e) (80-2*e) p n
  min (lead n) (min plain (y + X lead n - prev))

def row (e : Nat) (p : SeqN) : SeqN
  | 0 => step e p 0 0
  | n+1 => step e p (n+1) (row e p n)

def weights (code : Nat) : Nat → SeqN
  | 0 => even
  | k+1 => row (price code k) (weights code k)

/-- The ordinary coefficients include the parity prefix. -/
def standard (k : Nat) : SeqN := Nat.repeat A k even

theorem standard_eq (U : List Nat) (R : Pools) (k : Nat) :
    conv (standard k) (C U R) = Nat.repeat A k (F U R) := by
  unfold standard
  induction k with
  | zero => exact even_C _ _
  | succ k ih => rw [Nat.repeat.eq_2,Nat.repeat.eq_2,conv_A_l,ih]

theorem weights_step (code k n : Nat) :
    weights code (k+1) n =
      step (price code k) (weights code k) n (X (weights code (k+1)) n) := by
  cases n <;> rfl

theorem weight_lead (code k n : Nat) :
    weights code (k+1) n ≤ (40+price code k) * A (weights code k) n := by
  rw [weights_step]
  exact Nat.min_le_left _ _

theorem weight_plain (code k n : Nat) :
    weights code (k+1) n ≤ mixing 40 80 (weights code k) n := by
  rw [weights_step]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem weight_carry (code k n : Nat) :
    weights code (k+1) n + X (weights code (k+1)) n ≤
      mixing (40+price code k) (80-2*price code k) (weights code k) n +
      X (fun i => (40+price code k) * A (weights code k) i) n := by
  have spent : X (weights code (k+1)) n ≤
      X (fun i => (40+price code k) * A (weights code k) i) n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ i => exact weight_lead code k i
  rw [weights_step]
  unfold step
  dsimp only
  omega

private theorem shift_small {a b : SeqN} {m : Nat}
    (bound : ∀ i, a i ≤ 2 → b i ≤ m * a i) (n : Nat)
    (small : X a n ≤ 2) : X b n ≤ m * X a n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ i => exact bound i small

/-- The ordinary cap at coefficients at most two need not be included
    in the evaluator. At those degrees the first two shifts vanish,
    leaving at most 40 times the third shift of the preceding row. -/
theorem weight_small (code k n : Nat) (few : standard k n ≤ 2) :
    weights code k n ≤ 40^k * standard k n := by
  induction k generalizing n with
  | zero => simp [standard,weights,Nat.repeat.eq_1]
  | succ k ih =>
    have cur : standard (k+1) = A (standard k) := Nat.repeat.eq_2 ..
    rw [cur] at few ⊢
    unfold A at few ⊢
    have u : X (standard k) n = 0 := by omega
    have v : X (X (standard k)) n = 0 := by omega
    have u' := shift_small ih n (by omega)
    have v' := shift_small (shift_small ih) n (by omega)
    have w' := shift_small (shift_small (shift_small ih)) n (by omega)
    rw [u,Nat.mul_zero] at u'
    rw [v,Nat.mul_zero] at v'
    apply Nat.le_trans (weight_plain code k n)
    unfold mixing Hit
    rw [Nat.pow_succ, Nat.mul_comm (40^k) 40, Nat.mul_assoc]
    rw [u,v,Nat.le_zero.mp u',Nat.le_zero.mp v']
    simpa using Nat.mul_le_mul_left 40 w'

theorem weight_zero (code k : Nat) (f : SeqN) :
    conv (weights code (k+1)) f 0 = 0 := by
  have t := weight_plain code k 0
  simp only [mixing,Hit,X,Nat.mul_zero,Nat.add_zero,Nat.le_zero] at t
  simp only [conv,t,Nat.zero_mul]

#print axioms weight_small

private theorem plain_conv (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+1)) f n ≤ conv (weights code k) (mixing 40 80 f) n := by
  apply Nat.le_trans (conv_le_l (weight_plain code k) f n)
  unfold mixing Hit
  simp only [conv_add_l,conv_add_r,conv_mul_l,conv_mul_r,conv_X_l,conv_X_r]
  exact Nat.le_refl _

/-- The positive child with a pair in one triple costs a single
    reduction of the distinguished triple count. -/
theorem weight_pair (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+1)) f n ≤ 80 * conv (weights code k) (Two f) n := by
  apply Nat.le_trans (plain_conv code k f n)
  have p : ∀ j, mixing 40 80 f j ≤ 80 * Two f j := by
    intro j
    simp only [mixing,Hit,Two]
    omega
  simpa only [conv_mul_r] using conv_le_r p (weights code k) n

private theorem shift_add (f g : SeqN) :
    X (fun i => f i + g i) = fun i => X f i + X g i := by
  funext n
  cases n <;> rfl

private theorem shift_mul (f : SeqN) (c : Nat) :
    X (fun i => c * f i) = fun i => c * X f i := by
  funext n
  cases n <;> simp [X]

/-- Two applications of the plain bound suffice for a query crossing
    two triples. The two prices need not agree. -/
theorem weight_cross (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+2)) f n ≤ 3200 * conv (weights code k) (Cross f) n := by
  apply Nat.le_trans (plain_conv code (k+1) f n)
  apply Nat.le_trans (plain_conv code k (mixing 40 80 f) n)
  have p : ∀ j, mixing 40 80 (mixing 40 80 f) j ≤ 3200 * Cross f j := by
    intro j
    unfold mixing Hit Cross
    simp only [shift_add,shift_mul]
    omega
  simpa only [conv_mul_r] using conv_le_r p (weights code k) n

private theorem excess (j r h : Nat) :
    2 * 40^r * (40^j * 2^(h+1)) = 40^(j+r) * 2^(h+2) := by
  rw [Nat.pow_add 40 j r,Nat.pow_succ 2 (h+1)]
  ac_rfl

/-- A different pair of branch prices is allowed at every stage.
    The root bound applies to any admissible list of prices. -/
theorem bound {code h k d : Nat} {U : List Nat} {R : Pools}
    (ok : Prices code k) (t : State h k d U R) :
    conv (weights code k) (C U R) d ≤ 40^k * 2^h := by
  induction h using Nat.strongRecOn generalizing k d U R with
  | ind h ih =>
    by_cases low : h ≤ 1
    · have b := initial_bound t
      have u : 2^h ≤ 2 := by
        have m := Nat.pow_le_pow_right (by decide : 0 < 2) low
        simpa using m
      rw [← standard_eq] at b
      exact Nat.le_trans (conv_tiny _ _ (weight_small code k) (Nat.le_trans b u))
        (Nat.mul_le_mul_left _ b)
    obtain ⟨h,rfl⟩ : ∃ j, h = j+2 := ⟨h-2,by omega⟩
    cases d with
    | zero =>
      cases k with
      | zero =>
        simpa only [weights,even_C,Nat.repeat.eq_1,Nat.pow_zero,Nat.one_mul]
          using initial_bound t
      | succ k => rw [weight_zero]; exact Nat.zero_le _
    | succ d =>
      cases next_step t with
      | external q no yes =>
        have l := ih _ (by omega) ok no
        have r := ih _ (by omega) ok yes
        rw [C_split U R q,conv_add_r,Nat.pow_succ 2 (h+1),← Nat.mul_assoc]
        rw [Nat.mul_two]
        exact Nat.add_le_add l r
      | single j a b c q size nd sep no yes =>
        subst k
        have sub : Prices code j := ok.drop (by omega)
        have at_j := ok j (by omega)
        have l := ih _ (by omega) sub no
        have r := ih _ (by omega) sub yes
        have away : Apart [c] R :=
          fun p hp x hx => sep p (.tail _ hp) x (.tail _ (.tail _ hx))
        rw [C_free (state_nd no) away] at l
        rw [C_single nd sep] at r
        rw [C_split U R q]
        exact single_budget (weight_plain code j) (weight_lead code j)
          (weight_carry code j) (by omega) (C_inject U q R) l r
      | pair j a b c size nd sep yes =>
        subst k
        have r := ih _ (by omega) (ok.drop (Nat.le_succ j)) yes
        rw [C_pair nd sep] at r
        rw [← excess j 1 h]
        exact Nat.le_trans (weight_pair _ _ _ _) (Nat.mul_le_mul_left _ r)
      | cross j a b c x y z size nd sep yes =>
        subst k
        have r := ih _ (by omega) (ok.drop (Nat.le_add_right j 2)) yes
        rw [C_cross nd sep] at r
        rw [← excess j 2 h]
        exact Nat.le_trans (weight_cross _ _ _ _) (Nat.mul_le_mul_left _ r)

#print axioms bound
end HHW.Scale.Weighted.Level
