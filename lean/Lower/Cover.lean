import Lower.Base

namespace HHW.Lower

/-- Once a canonical query omits a label, it must also omit every larger label
    belonging to the same positive pools. -/
private def excludeClass (R : List (List Nat)) (a : Nat) (hi : List Nat) : List Nat :=
  hi.filter (fun b => decide (¬ (a ≤ b ∧ ∀ p ∈ R, a ∈ p ↔ b ∈ p)))

private theorem excludeClass_subset {U q hi : List Nat} {R : List (List Nat)}
    {a : Nat} (sub : q ⊆ U) (hq : Canon U R q) (ha : a ∈ U) (out : a ∉ q)
    (upper : q ⊆ hi) : q ⊆ excludeClass R a hi := by
  intro b hb
  apply List.mem_filter.mpr
  refine ⟨upper hb, decide_eq_true ?_⟩
  rintro ⟨le, same⟩
  have ne : a ≠ b := by
    intro eq
    exact out (eq.symm ▸ hb)
  exact out (hq a ha b (sub hb) (Nat.lt_of_le_of_ne le ne) same hb)

/-- Search intervals of queries, stopping as soon as an entire interval is
    ruled out. Skipping already excluded labels keeps the search small. -/
private def coverAux (R : List (List Nat)) (accept : List Nat → List Nat → Bool) :
    List Nat → List Nat → List Nat → Bool
  | [], lo, hi => accept lo hi
  | a :: rest, lo, hi =>
    if a ∈ hi then
      accept lo hi ||
        (coverAux R accept rest (a :: lo) hi &&
         coverAux R accept rest lo (excludeClass R a hi))
    else coverAux R accept rest lo hi

def cover (U : List Nat) (R : List (List Nat)) (accept : List Nat → List Nat → Bool) : Bool :=
  coverAux R accept U [] U

private theorem coverAux_sound {U q : List Nat} {R : List (List Nat)}
    {accept : List Nat → List Nat → Bool} (sub : q ⊆ U) (hq : Canon U R q)
    {todo lo hi : List Nat} (rem : todo ⊆ U) (lower : lo ⊆ q) (upper : q ⊆ hi)
    (c : coverAux R accept todo lo hi = true) :
    ∃ l u, l ⊆ q ∧ q ⊆ u ∧ accept l u = true := by
  induction todo generalizing lo hi with
  | nil => exact ⟨lo, hi, lower, upper, c⟩
  | cons a rest ih =>
    have rem' : rest ⊆ U := fun _ hx => rem (List.mem_cons_of_mem a hx)
    rw [coverAux] at c
    split at c
    · rcases Bool.or_eq_true_iff.mp c with ok | both
      · exact ⟨lo, hi, lower, upper, ok⟩
      obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp both
      by_cases ha : a ∈ q
      · exact ih rem' (List.cons_subset.mpr ⟨ha, lower⟩) upper yes
      · have inU : a ∈ U := rem (List.mem_cons_self ..)
        exact ih rem' lower (excludeClass_subset sub hq inU ha upper) no
    · exact ih rem' lower upper c

theorem cover_sound {U : List Nat} {R : List (List Nat)}
    {accept : List Nat → List Nat → Bool} (c : cover U R accept = true)
    {q : List Nat} (sub : q ⊆ U) (hq : Canon U R q) :
    ∃ lo hi, lo ⊆ q ∧ q ⊆ hi ∧ accept lo hi = true :=
  coverAux_sound sub hq (List.Subset.refl U) (List.nil_subset _) sub c

end HHW.Lower
