import Budget.TimingExact

/-!
# The minimum height under an additive price cap

Throughout the band, the price cap forces fewer positive large answers
than both the defective count and the verified unrestricted endpoint.
-/

namespace HHW.Budget.FirstNegative.Timing

variable {n d h a cap : Nat} {f : Nat → Nat} {mode : ORTree n → Prop}

def baseline (n d : Nat) := min (n-1) ((n+3*d)/2-1)
def improved (n d : Nat) := min (n-1) ((n+3*d-1)/2-1)

def affordable (n d h cap a : Nat) (f : Nat → Nat) (mode : ORTree n → Prop) :=
  ∃ u : ORTree n, mode u ∧ ∀ x, layer n d x →
    u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4 ∧ price a f (largeAnswers u x) ≤ cap

/-- A mode may impose pruning, a limit of ten large tests, or neither. -/
def accepts (mode : ORTree n → Prop) (d : Nat) :=
  ∀ u, ORTree.Pruned u (layer n d) → (∀ x, layer n d x → large u x ≤ 10) → mode u

private theorem ordinary (accept : accepts mode d) (hd : 10 ≤ d) (dn : d < n)
    (hi : baseline n d ≤ h) : affordable n d h cap a f mode := by
  have s : Timed 4 0 n d h :=
    ClockTree.pair_only (by decide) ((Budget.pair_upper 0 (by omega) dn).lift hi)
  obtain ⟨u,ht,hw,pr,ok⟩ := s.exists_tree
  have zero : ∀ x, layer n d x → (largeAnswers u x).length = 0 := by
    intro x hx
    have bound := (ok x hx.1 hx.2).2
    cases e : largeAnswers u x with
    | nil => rfl
    | cons b w =>
      rw [e] at bound
      cases b <;> simp [clock] at bound
      split at bound <;> omega
  have small : ∀ x, layer n d x → large u x ≤ 10 := by
    intro x hx
    rw [← (answer_counts u x).2, zero x hx]
    decide
  refine ⟨u,accept u pr small,?_⟩
  intro x hx
  refine ⟨(ok x hx.1 hx.2).1,Nat.le_trans (tests_le_height u x) ht,
    Nat.le_trans (path_width_le u x) hw,?_⟩
  rw [List.length_eq_zero_iff.mp (zero x hx)]
  simp [price,charges]

theorem affordable_upper (accept : accepts mode d) (hd : 10 ≤ d) (dn : d < n)
    (fair : ∀ k, f k ≤ a) (hi : improved n d ≤ h)
    (enough : upper a f ≤ cap ∨ baseline n d ≤ h) :
    affordable n d h cap a f mode := by
  by_cases long : baseline n d ≤ h
  · exact ordinary accept hd dn long
  have limit := enough.resolve_right long
  unfold baseline at long
  unfold improved at hi
  obtain ⟨u,pr,proof⟩ := price_upper (n := n) (d := d) (.inl hd) (by omega) (by omega)
  refine ⟨u, accept u pr (fun x hx => (proof x hx).2.2.2.1),?_⟩
  intro x hx
  obtain ⟨eq,test,width,_,bill⟩ := proof x hx
  exact ⟨eq,by omega,width,Nat.le_trans (bill _ _ fair) limit⟩

theorem affordable_minimum (dn : d < n) (band : cap < min d 14 * a)
    (s : affordable n d h cap a f mode) : improved n d ≤ h := by
  obtain ⟨u,_,ok⟩ := s
  have pos : 0 < min d 14 := by
    apply Nat.lt_of_not_ge
    intro bad
    rw [show min d 14 = 0 by omega, Nat.zero_mul] at band
    omega
  apply Budget.positive_lower (z := min d 14-1) (r := 14)
    (by rw [B_fourteen]; decide) (by omega) (by omega) dn u
  intro x hx dx
  obtain ⟨eq,test,_,bill⟩ := ok x ⟨hx,dx⟩
  refine ⟨eq,test,?_⟩
  apply Nat.le_of_not_gt
  intro large
  have many : min d 14 ≤ (largeAnswers u x).count true := by
    rw [(answer_counts u x).1]
    omega
  have high := Nat.mul_le_mul_right a many
  unfold price at bill
  omega

/-- Above the upper price, both models have the same exact height. -/
theorem height_above (accept : accepts mode d) (hd : 10 ≤ d) (dn : d < n)
    (fair : ∀ k, f k ≤ a) (band : cap < min d 14 * a) (enough : upper a f ≤ cap) :
    affordable n d h cap a f mode ↔ improved n d ≤ h :=
  ⟨affordable_minimum dn band, fun hi => affordable_upper accept hd dn fair hi (.inl enough)⟩

/-- Below the lower price, even padded strategies cannot improve the baseline. -/
theorem height_below (check : LastEndpoint) (accept : accepts mode d)
    (hd : 10 ≤ d) (dn : d < n) (fair : ∀ k, f k ≤ a) (few : cap < lower a f) :
    affordable n d h cap a f mode ↔ baseline n d ≤ h := by
  refine ⟨?_,ordinary accept hd dn⟩
  rintro ⟨u,_,ok⟩
  apply Nat.le_of_not_gt
  intro short
  have low := price_lower check (.inl hd) dn short u
    (fun x hx => by obtain ⟨eq,ht,hw,_⟩ := ok x hx; exact ⟨eq,ht,hw⟩)
    fair (fun x hx => (ok x hx).2.2.2)
  exact Nat.not_le_of_gt few low.1

/-- If the mode enforces either restriction or the prices are moderate,
    the unique switch is at the upper price. -/
theorem height_exact (check : LastEndpoint) (accept : accepts mode d)
    (hd : 10 ≤ d) (dn : d < n) (fair : ∀ k, f k ≤ a) (band : cap < min d 14*a)
    (condition : (∀ u, mode u → restricted u d) ∨ 2*f 0 ≤ a+2*f 1) :
    affordable n d h cap a f mode ↔
      (if cap < upper a f then baseline n d else improved n d) ≤ h := by
  split
  · next few =>
      rcases condition with pure | moderate
      · refine ⟨?_,ordinary accept hd dn⟩
        rintro ⟨u,valid,ok⟩
        apply Nat.le_of_not_gt
        intro short
        have low := price_lower check (.inl hd) dn short u
          (fun x hx => by obtain ⟨eq,ht,hw,_⟩ := ok x hx; exact ⟨eq,ht,hw⟩)
          fair (fun x hx => (ok x hx).2.2.2)
        exact Nat.not_le_of_gt few (low.2 (pure u valid))
      · exact height_below check accept hd dn fair (by rwa [lower_eq_upper moderate])
  · next enough => exact height_above accept hd dn fair band (by omega)

end HHW.Budget.FirstNegative.Timing
