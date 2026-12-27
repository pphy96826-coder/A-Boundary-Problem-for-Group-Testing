import Budget.FirstNegativeExact

/-!
# A negative followed by one final positive

Large answers are recorded in chronological order. The finite hypothesis
is checked separately. The order and all propagation statements below
follow in the kernel.
-/

namespace HHW.Budget.FirstNegative

variable {n d h : Nat}

/-- The chronological list of answers on pools with at least three items. -/
def largeAnswers : ORTree n → List Bool → List Bool
  | .leaf .., _ => []
  | .ask p no yes, x =>
    if poolOr p.items x then
      if 3 ≤ p.items.count true then true :: largeAnswers yes x else largeAnswers yes x
    else
      if 3 ≤ p.items.count true then false :: largeAnswers no x else largeAnswers no x

theorem answer_counts (u : ORTree n) (x : List Bool) :
    (largeAnswers u x).count true = positives 3 u x ∧
    (largeAnswers u x).length = large u x := by
  induction u with
  | leaf => exact ⟨rfl,rfl⟩
  | ask p no yes hn hy =>
    have ht : charge p = tick 3 (p.items.count true) := by
      unfold charge tick
      split <;> split <;> omega
    cases e : poolOr p.items x <;> by_cases h : 3 ≤ p.items.count true <;>
      simp [largeAnswers, positives, large, e, ht, tick, h, hn, hy] <;> omega

private theorem selected_split (fee : Nat → Bool) (u : ORTree n) (x : List Bool)
    (positive : 0 < selected fee u x) :
    ∃ a b, largeAnswers u x = a ++ false :: b ∧ fee (b.count true) = true := by
  induction u with
  | leaf => simp [selected] at positive
  | ask p no yes hn hy =>
    cases e : poolOr p.items x with
    | true =>
      simp only [selected, e, if_true] at positive
      obtain ⟨a,b,t,hb⟩ := hy positive
      by_cases h : 3 ≤ p.items.count true
      · exact ⟨true :: a,b,by simp [largeAnswers, e, h, t],hb⟩
      · exact ⟨a,b,by simp [largeAnswers, e, h, t],hb⟩
    | false =>
      by_cases paid : 3 ≤ p.items.count true ∧ fee (positives 3 no x)
      · refine ⟨[],largeAnswers no x,by simp [largeAnswers, e, paid.1],?_⟩
        rw [(answer_counts no x).1]
        exact paid.2
      simp [selected, e, paid] at positive
      obtain ⟨a,b,t,hb⟩ := hn positive
      by_cases h : 3 ≤ p.items.count true
      · exact ⟨false :: a,b,by simp [largeAnswers, e, h, t],hb⟩
      · exact ⟨a,b,by simp [largeAnswers, e, h, t],hb⟩

/-- The scalar obstruction charged only at allowance two. -/
def LastEndpoint : Prop :=
  ¬ ∃ t : ORTree 29, ∀ x, x.length = 29 → x.count true = 9 →
    t.eval x = x ∧ tests t x ≤ 26 ∧ SamePath.width t x ≤ 4 ∧ rating lastFee t x ≤ 18

theorem last_iff : LastEndpoint ↔ ¬ Metered lastFee 4 18 29 9 26 := by
  rw [Metered.iff_exists_tree]
  rfl

/-- The late-negative obstruction covers all fee schedules charging
    the position with exactly one positive still to come. -/
theorem LastEndpoint.excludes {fee : Nat → Bool} (check : LastEndpoint)
    (active : fee 1 = true) : ¬ Metered fee 4 18 29 9 26 := by
  intro s
  apply last_iff.mp check
  apply s.discount
  intro i paid
  simp [lastFee] at paid
  exact paid.symm ▸ active

theorem LastEndpoint.imp (check : LastEndpoint) : Endpoint :=
  endpoint_iff.mpr (check.excludes rfl)

theorem last_exact {fee : Nat → Bool} {b : Nat} (check : LastEndpoint)
    (active : fee 1 = true) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Metered fee 4 b n d (min (n-1) ((n+3*d)/2-1) - 1) ↔ 19 ≤ b :=
  Metered.exact_even (check.excludes active) range dn size even

def pattern : List Bool := List.replicate 8 true ++ [false,true]

/-- The dichotomy needs no positive-count assumption. -/
theorem ten_or_pattern (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (short : h < min (n-1) ((n+3*d)/2-1)) (u : ORTree n)
    (ok : ∀ x, x.length = n → x.count true = d →
      u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4) :
    ∃ x, x.length = n ∧ x.count true = d ∧
      (10 ≤ positives 3 u x ∨ pattern.Sublist (largeAnswers u x)) := by
  classical
  have hit : ∃ x, x.length = n ∧ x.count true = d ∧ 18 < rating lastFee u x := by
    apply Classical.byContradiction
    intro neg
    apply Nat.not_le_of_gt short
    apply lower_of_check (last_iff.mp check) range dn
    refine Metered.iff_exists_tree.mpr ⟨u,?_⟩
    intro x hn hd
    obtain ⟨eq, ht, hw⟩ := ok x hn hd
    exact ⟨eq,ht,hw,Nat.le_of_not_gt fun a => neg ⟨x,hn,hd,a⟩⟩
  obtain ⟨x,hn,hd,big⟩ := hit
  refine ⟨x,hn,hd,?_⟩
  by_cases many : 10 ≤ positives 3 u x
  · exact .inl many
  right
  unfold rating at big
  obtain ⟨a,b,split,flag⟩ := selected_split lastFee u x (by omega)
  simp [lastFee] at flag
  have count := (answer_counts u x).1
  rw [split,List.count_append,List.count_cons_of_ne (by decide : false ≠ true)] at count
  have front : (List.replicate 8 true).Sublist a := List.replicate_sublist_iff.mpr (by omega)
  have back : (List.replicate 1 true).Sublist b := List.replicate_sublist_iff.mpr (by omega)
  rw [split]
  exact front.append (List.Sublist.cons_cons false back)

/-- At the simultaneous caps, the ten large answers on this input
    have a unique chronological order. -/
theorem last_pair (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (short : h < min (n-1) ((n+3*d)/2-1)) (u : ORTree n)
    (ok : ∀ x, x.length = n → x.count true = d →
      u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4 ∧
      positives 3 u x ≤ 9 ∧ large u x ≤ 10) :
    ∃ x, x.length = n ∧ x.count true = d ∧ largeAnswers u x = pattern := by
  obtain ⟨x,hn,hd,choice⟩ := ten_or_pattern check range dn short u
    (fun x hn hd => by
      obtain ⟨eq,ht,hw,_⟩ := ok x hn hd
      exact ⟨eq,ht,hw⟩)
  obtain ⟨_,_,_,hp,hq⟩ := ok x hn hd
  have sub := choice.resolve_left (by omega)
  have lo := sub.length_le
  have len : pattern.length = 10 := rfl
  have size := (answer_counts u x).2
  exact ⟨x,hn,hd,(sub.eq_of_length (by omega)).symm⟩

end HHW.Budget.FirstNegative
