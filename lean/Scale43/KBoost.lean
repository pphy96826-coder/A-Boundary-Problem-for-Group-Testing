import Scale43.KInject
import Scale43.KProof

/-!
Weighted capacity with an exterior injection. All coefficients are integers.
At step k+1, the denominator grows by a factor of 40. The prices of a
positive branch and a compressed negative branch are 40+e and 80-2e.
When the exterior query is empty, the prices revert to 40 and 80.
-/
namespace HHW.Scale.Weighted
open HHW.Lower

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The unspent part of the previous positive coefficient is available
    at the current degree by the injection into the exterior hit family. -/
def boostStep (e k : Nat) (p : SeqN) (n prev : Nat) : Nat :=
  let lead := fun i => (40+e) * A p i
  let z := mixing 40 80 p n
  let y := mixing (40+e) (80-2*e) p n
  let v := min (lead n) (min z (y + X lead n - prev))
  let c := ordinary (k+1) n
  if c ≤ 2 then min v (40^(k+1) * c) else v

def boostRow (e k : Nat) (p : SeqN) : SeqN
  | 0 => boostStep e k p 0 0
  | n+1 => boostStep e k p (n+1) (boostRow e k p n)

def boosted (e : Nat) : Nat → SeqN
  | 0 => unitF
  | k+1 => boostRow e k (boosted e k)

private theorem row_eq (e k n : Nat) :
    boosted e (k+1) n = boostStep e k (boosted e k) n (X (boosted e (k+1)) n) := by
  cases n <;> rfl

theorem boosted_lead (e k n : Nat) :
    boosted e (k+1) n ≤ (40+e) * A (boosted e k) n := by
  rw [row_eq]
  unfold boostStep
  dsimp only
  split <;> omega

theorem boosted_plain (e k n : Nat) :
    boosted e (k+1) n ≤ mixing 40 80 (boosted e k) n := by
  rw [row_eq]
  unfold boostStep
  dsimp only
  split <;> omega

theorem boosted_carry (e k n : Nat) :
    boosted e (k+1) n + X (boosted e (k+1)) n ≤
      mixing (40+e) (80-2*e) (boosted e k) n +
      X (fun i => (40+e) * A (boosted e k) i) n := by
  have last : X (boosted e (k+1)) n ≤ X (fun i => (40+e) * A (boosted e k) i) n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ i => exact boosted_lead e k i
  rw [row_eq]
  unfold boostStep
  dsimp only
  split <;> omega

private theorem clipped (e k n : Nat) (few : ordinary k n ≤ 2) :
    boosted e k n ≤ 40^k * ordinary k n := by
  cases k with
  | zero => simp [boosted,ordinary,Nat.repeat.eq_1]
  | succ k =>
    rw [row_eq]
    unfold boostStep
    dsimp only
    rw [if_pos few]
    exact Nat.min_le_right _ _

private theorem via_plain (e k : Nat) (f : SeqN) (n : Nat) :
    conv (boosted e (k+1)) f n ≤ conv (boosted e k) (mixing 40 80 f) n := by
  apply Nat.le_trans (conv_le_l (boosted_plain e k) f n)
  unfold mixing Hit
  simp only [conv_add_l,conv_add_r,conv_mul_l,conv_mul_r,conv_X_l,conv_X_r]
  exact Nat.le_refl _

theorem boosted_pair (e k : Nat) (f : SeqN) (n : Nat) :
    conv (boosted e (k+1)) f n ≤ 80 * conv (boosted e k) (Two f) n := by
  apply Nat.le_trans (via_plain e k f n)
  have p : ∀ j, mixing 40 80 f j ≤ 80 * Two f j := by
    intro j
    simp only [mixing,Hit,Two]
    omega
  simpa only [conv_mul_r] using conv_le_r p (boosted e k) n

private theorem shift_add (f g : SeqN) :
    X (fun i => f i + g i) = fun i => X f i + X g i := by
  funext n; cases n <;> rfl

private theorem shift_mul (f : SeqN) (c : Nat) :
    X (fun i => c * f i) = fun i => c * X f i := by
  funext n; cases n <;> simp [X]

theorem boosted_cross (e k : Nat) (f : SeqN) (n : Nat) :
    conv (boosted e (k+2)) f n ≤ 3200 * conv (boosted e k) (Cross f) n := by
  apply Nat.le_trans (via_plain e (k+1) f n)
  apply Nat.le_trans (via_plain e k (mixing 40 80 f) n)
  have p : ∀ j, mixing 40 80 (mixing 40 80 f) j ≤ 3200 * Cross f j := by
    intro j
    unfold mixing Hit Cross
    simp only [shift_add,shift_mul]
    omega
  simpa only [conv_mul_r] using conv_le_r p (boosted e k) n

private theorem boosted_nothing (e k : Nat) (f : SeqN) :
    conv (boosted e (k+1)) f 0 = 0 := by
  have t := boosted_plain e k 0
  simp only [mixing,Hit,X,Nat.mul_zero,Nat.add_zero,Nat.le_zero] at t
  simp only [conv,t,Nat.zero_mul]

private theorem twice (j h : Nat) :
    80 * (40^j * 2^(h+1)) = 40^(j+1) * 2^(h+2) := by
  rw [Nat.pow_succ 40, Nat.pow_succ 2 (h+1)]
  change (40*2) * _ = _
  ac_rfl

private theorem twiceSquared (j h : Nat) :
    3200 * (40^j * 2^(h+1)) = 40^(j+2) * 2^(h+2) := by
  rw [Nat.pow_succ 40 (j+1), Nat.pow_succ 40 j, Nat.pow_succ 2 (h+1)]
  change (40*40*2) * _ = _
  ac_rfl

/-- Weighted capacity, obtained without assuming that a tree knows the
    exterior outcome in advance. The parameter e may be chosen freely. -/
theorem boosted_bound {e h k d : Nat} {U : List Nat} {R : Pools}
    (he : e ≤ 40) (t : State h k d U R) :
    conv (boosted e k) (F U R) d ≤ 40^k * 2^h := by
  induction h using Nat.strongRecOn generalizing k d U R with
  | ind h ih =>
    by_cases low : h ≤ 1
    · have b := initial_bound t
      have u : 2^h ≤ 2 := by
        have m := Nat.pow_le_pow_right (by decide : 0 < 2) low
        simpa using m
      rw [← conv_ordinary] at b
      exact Nat.le_trans (conv_tiny _ _ (clipped e k) (Nat.le_trans b u))
        (Nat.mul_le_mul_left _ b)
    obtain ⟨h,rfl⟩ : ∃ j, h = j+2 := ⟨h-2,by omega⟩
    cases d with
    | zero =>
      cases k with
      | zero =>
        simpa only [boosted,conv_unit,Nat.repeat.eq_1,Nat.pow_zero,Nat.one_mul]
          using initial_bound t
      | succ k => rw [boosted_nothing]; exact Nat.zero_le _
    | succ d =>
      cases next_step t with
      | external q no yes =>
        have l := ih _ (by omega) no
        have r := ih _ (by omega) yes
        rw [F_split U R q,conv_add_r,Nat.pow_succ 2 (h+1),← Nat.mul_assoc]
        rw [Nat.mul_two]
        exact Nat.add_le_add l r
      | single j a b c q size nd sep no yes =>
        subst k
        have l := ih _ (by omega) no
        have r := ih _ (by omega) yes
        have away : Apart [c] R :=
          fun p hp x hx => sep p (.tail _ hp) x (.tail _ (.tail _ hx))
        rw [F_free (state_nd no) away] at l
        rw [F_single nd sep] at r
        rw [F_split U R q]
        exact single_budget (boosted_plain e j) (boosted_lead e j)
          (boosted_carry e j) (by omega) (F_inject U q R) l r
      | pair j a b c size nd sep yes =>
        subst k
        have r := ih _ (by omega) yes
        rw [F_pair nd sep] at r
        rw [← twice j h]
        exact Nat.le_trans (boosted_pair _ _ _ _) (Nat.mul_le_mul_left _ r)
      | cross j a b c x y z size nd sep yes =>
        subst k
        have r := ih _ (by omega) yes
        rw [F_cross nd sep] at r
        rw [← twiceSquared j h]
        exact Nat.le_trans (boosted_cross _ _ _ _) (Nat.mul_le_mul_left _ r)

#print axioms boosted_bound
end HHW.Scale.Weighted
