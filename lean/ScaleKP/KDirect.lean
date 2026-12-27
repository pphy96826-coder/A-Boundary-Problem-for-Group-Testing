import ScaleKP.KPSchedule

/-!
When the sole touched triple meets the query in one label and the query
contains no exterior labels, retain only the compressed negative branch.
This yields the upper factor 160 x (1+x). A query involving two different
triples is checked separately, directly against the row two stages back.
-/

namespace HHW.Scale.Weighted.Direct
open Level (C even Prices price standard standard_eq even_C C_split C_free C_single
  C_pair C_cross C_inject)

set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def step (e : Nat) (p cap : SeqN) (n prev : Nat) : Nat :=
  let lead := fun i => (40+e) * A p i
  let sparse := mixing 0 160 p n
  let y := mixing (40+e) (80-2*e) p n
  min (lead n) (min sparse (min (cap n) (y + X lead n - prev)))

def row (e : Nat) (p cap : SeqN) : SeqN
  | 0 => step e p cap 0 0
  | n+1 => step e p cap (n+1) (row e p cap n)

def weights (code : Nat) : Nat → SeqN
  | 0 => even
  | 1 => row (price code 0) even (mixing 0 160 even)
  | k+2 => row (price code (k+1)) (weights code (k+1))
      (fun i => 3200 * Cross (weights code k) i)

def cutoff (code : Nat) : Nat → SeqN
  | 0 => mixing 0 160 even
  | k+1 => fun i => 3200 * Cross (weights code k) i

theorem weights_step (code k n : Nat) :
    weights code (k+1) n =
      step (price code k) (weights code k) (cutoff code k) n (X (weights code (k+1)) n) := by
  cases k <;> cases n <;> rfl

theorem weight_lead (code k n : Nat) :
    weights code (k+1) n ≤ (40+price code k) * A (weights code k) n := by
  rw [weights_step]
  exact Nat.min_le_left _ _

theorem weight_plain (code k n : Nat) :
    weights code (k+1) n ≤ mixing 0 160 (weights code k) n := by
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
    so the compressed negative bound vanishes. -/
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
    have up := weight_plain code k n
    rw [u,Nat.mul_zero] at u'
    rw [v,Nat.mul_zero] at v'
    simp only [mixing,Nat.zero_mul,Nat.le_zero.mp u',Nat.le_zero.mp v'] at up
    omega

theorem weight_zero (code k : Nat) (f : SeqN) :
    conv (weights code (k+1)) f 0 = 0 := by
  have t := weight_plain code k 0
  simp only [mixing,Hit,X,Nat.mul_zero,Nat.add_zero,Nat.le_zero] at t
  simp only [conv,t,Nat.zero_mul]

#print axioms weight_small

private theorem plain_conv (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+1)) f n ≤ conv (weights code k) (mixing 0 160 f) n := by
  apply Nat.le_trans (conv_le_l (weight_plain code k) f n)
  unfold mixing Hit
  simp only [conv_add_l,conv_add_r,conv_mul_l,conv_mul_r,conv_X_l,conv_X_r]
  exact Nat.le_refl _

/-- The positive child with a pair in one triple costs a single
    reduction of the distinguished triple count. -/
theorem weight_pair (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+1)) f n ≤ 80 * conv (weights code k) (Two f) n := by
  apply Nat.le_trans (plain_conv code k f n)
  have p : ∀ j, mixing 0 160 f j ≤ 80 * Two f j := by
    intro j
    simp only [mixing,Hit,Two]
    omega
  simpa only [conv_mul_r] using conv_le_r p (weights code k) n

theorem cross_limit (code k n : Nat) :
    weights code (k+2) n ≤ 3200 * Cross (weights code k) n := by
  rw [weights_step]
  exact Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))

theorem weight_cross (code k : Nat) (f : SeqN) (n : Nat) :
    conv (weights code (k+2)) f n ≤ 3200 * conv (weights code k) (Cross f) n := by
  apply Nat.le_trans (conv_le_l (cross_limit code k) f n)
  unfold Cross
  simp only [conv_add_l,conv_add_r,conv_mul_l,conv_mul_r,conv_X_l,conv_X_r]
  exact Nat.le_refl _

private theorem exact_price {m a b : Nat} (price : a*2+b = m*2*2) (j h : Nat) :
    a * (m^j * 2^(h+1)) + b * (m^j * 2^h) = m^(j+1) * 2^(h+2) := by
  have left : a * (m^j * 2^(h+1)) = a*2*(m^j * 2^h) := by
    rw [Nat.pow_succ]; ac_rfl
  rw [left,← Nat.add_mul,price,Nat.pow_succ m,Nat.pow_succ 2 (h+1), Nat.pow_succ 2 h]
  ac_rfl

/-- The single-label step for an arbitrary common denominator m. -/
theorem sparse_budget {w p f g : SeqN} {a b m j h n : Nat}
    (plain : ∀ i, w i ≤ mixing 0 (m*2*2) p i)
    (lead : ∀ i, w i ≤ a * A p i)
    (carry : ∀ i, w i + X w i ≤ mixing a b p i + X (fun t => a * A p t) i)
    (price : a*2+b = m*2*2)
    (casesF : g = (fun _ => 0) ∨ ∀ i, X f i ≤ g i)
    (no : conv p (fun i => f i + X f i) n ≤ m^j*2^h)
    (yes : conv p (fun i => A g i + Hit f i) (n+1) ≤ m^j*2^(h+1)) :
    conv w (fun i => f i + g i) (n+1) ≤ m^(j+1)*2^(h+2) := by
  rcases casesF with empty | embed
  · rw [← exact_price (show 0*2 + m*2*2 = m*2*2 by omega) j h]
    exact Nat.le_trans (single_empty plain empty n)
      (Nat.add_le_add (Nat.mul_le_mul_left _ yes) (Nat.mul_le_mul_left _ no))
  · rw [← exact_price price j h]
    exact Nat.le_trans (single_inject lead carry embed n)
      (Nat.add_le_add (Nat.mul_le_mul_left _ yes) (Nat.mul_le_mul_left _ no))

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
        exact sparse_budget (weight_plain code j) (weight_lead code j)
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
end HHW.Scale.Weighted.Direct
