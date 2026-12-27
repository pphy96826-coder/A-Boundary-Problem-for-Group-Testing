import Budget.TimingLower

/-!
# Additive fees with arbitrary forced outcomes

The full and restricted lower bounds are stated for nonnegative
integer prices. Clearing denominators gives the rational case.
-/

namespace HHW.Budget.FirstNegative.Timing

def charges (f : Nat → Nat) : List Bool → Nat
  | [] => 0
  | true :: xs => charges f xs
  | false :: xs => charges f xs + f (xs.count true)

def price (a : Nat) (f : Nat → Nat) (w : List Bool) : Nat :=
  w.count true * a + charges f w

def upper (a : Nat) (f : Nat → Nat) : Nat :=
  max (9*a+f 1) (8*a+2*f 0)

def lower (a : Nat) (f : Nat → Nat) : Nat :=
  max (9*a+f 1) (min (8*a+2*f 0) (9*a+2*f 1))

variable {n d h a cap : Nat} {f : Nat → Nat} {v w : List Bool}

private theorem padded {g : Nat → Nat} {k : Nat} (sub : v.Sublist w)
    (more : w.count true ≤ v.count true + k)
    (good : ∀ i j, i ≤ j → j ≤ i+k → g i ≤ f j) :
    charges g v ≤ charges f w := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons b t ih =>
    cases b <;> simp [charges] at * <;> exact Nat.le_trans (ih (by omega)) (by omega)
  | cons_cons b t ih =>
    cases b with
    | false =>
      simp [charges] at *
      exact Nat.add_le_add (ih more) (good _ _ (t.count_le true) more)
    | true =>
      simp [charges] at *
      exact ih (by omega)

private theorem same (sub : v.Sublist w) (eq : w.count true = v.count true) :
    charges f v ≤ charges f w :=
  padded (k := 0) sub (by omega) (fun i j a b => by rw [show i=j by omega]; omega)

private theorem enough (fair : ∀ k, f k ≤ a) (many : 10 ≤ w.count true) :
    upper a f ≤ price a f w := by
  have h := Nat.mul_le_mul_right a many
  have h0 := fair 0
  have h1 := fair 1
  unfold upper price
  omega

private theorem first_fee (sub : pattern.Sublist w) (le : w.count true ≤ 9) :
    9*a+f 1 ≤ price a f w := by
  have hi := sub.count_le true
  have cnt : pattern.count true = 9 := rfl
  have cost : charges f pattern = f 1 := by change 0+f 1 = _; omega
  have v := same (f := f) sub (by omega)
  rw [price,show w.count true = 9 by omega]
  omega

private theorem second_fee (sub : second.Sublist w) (le : w.count true ≤ 9) :
    min (8*a+2*f 0) (9*a+2*f 1) ≤ price a f w ∧
    (w.count true = 8 → 8*a+2*f 0 ≤ price a f w) := by
  have hi := sub.count_le true
  have cnt : second.count true = 8 := rfl
  by_cases eq : w.count true = 8
  · have cost : charges f second = f 0 + f 0 := by change 0+f 0+f 0 = _; omega
    have v := same (f := f) sub (by omega)
    rw [price,eq]
    omega
  · let g := fun i => min (f i) (f (i+1))
    have cost : charges g second = min (f 0) (f 1) + min (f 0) (f 1) := by
      change 0 + min (f 0) (f 1) + min (f 0) (f 1) = _
      omega
    have v : charges g second ≤ charges f w := by
      apply padded (k := 1) sub (by omega)
      intro i j a b
      rcases (by omega : j = i ∨ j = i+1) with rfl | rfl <;> unfold g <;> omega
    rw [price,show w.count true = 9 by omega]
    omega

/-- No invariance of the additive charge under deletion is assumed. -/
theorem price_lower (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (short : h < min (n-1) ((n+3*d)/2-1)) (u : ORTree n)
    (ok : ∀ x, layer n d x →
      u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4)
    (fair : ∀ k, f k ≤ a)
    (bill : ∀ x, layer n d x → price a f (largeAnswers u x) ≤ cap) :
    lower a f ≤ cap ∧ (restricted u d → upper a f ≤ cap) := by
  classical
  by_cases large : ∃ x, layer n d x ∧ 10 ≤ positives 3 u x
  · obtain ⟨x,hx,hp⟩ := large
    have all := Nat.le_trans (enough fair (by rw [(answer_counts u x).1]; exact hp)) (bill x hx)
    unfold lower upper at *
    omega
  have few : ∀ x, layer n d x → positives 3 u x ≤ 9 :=
    fun x hx => Nat.le_of_not_gt fun many => large ⟨x,hx,many⟩
  obtain ⟨x,hn,hd,one⟩ := ten_or_pattern check range dn short u (fun x hx dx => ok x ⟨hx,dx⟩)
  have no := few x ⟨hn,hd⟩
  have oneCost := Nat.le_trans (first_fee (one.resolve_left (by omega))
    (by rw [(answer_counts u x).1]; exact no)) (bill x ⟨hn,hd⟩)
  obtain ⟨y,mem,sub,count⟩ := second_input check range dn short u ok few
  obtain ⟨two,strong⟩ := second_fee (a := a) (f := f) sub
    (by rw [(answer_counts u y).1]; exact few y mem)
  exact ⟨Nat.max_le.mpr ⟨oneCost,Nat.le_trans two (bill y mem)⟩,
    fun cond => Nat.max_le.mpr ⟨oneCost,Nat.le_trans (strong (count cond)) (bill y mem)⟩⟩

theorem lower_eq_upper (moderate : 2*f 0 ≤ a + 2*f 1) :
    lower a f = upper a f := by
  unfold lower upper
  omega

end HHW.Budget.FirstNegative.Timing
