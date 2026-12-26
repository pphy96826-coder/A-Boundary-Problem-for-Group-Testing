import Lower.KernelPack

namespace HHW.Lower.Kernel

/-- Omitting a label from a canonical query rules out all later labels with
    the same pool memberships. This mask is independent of the query interval. -/
private def classMask (u a : Nat) : List (List Nat) → Nat
  | [] => diff u (one a - 1)
  | p :: ps =>
    let m := classMask u a ps
    if pack p &&& one a == 0 then diff m (pack p) else m &&& pack p

private theorem pack_clear (hi : List Nat) (m : Nat) :
    pack (hi.filter (fun b => !(m.testBit (6*b)))) = diff (pack hi) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, bit_diff, bit_pack_iff, bit_pack_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨ha, hn⟩ := List.mem_filter.mp h
    exact ⟨⟨a, ha, rfl⟩, by simpa using hn⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hn⟩, rfl⟩

private theorem classMask_prop {u a b : Nat} {R : List (List Nat)}
    (h : (classMask u a R).testBit (6*b) = true) :
    a ≤ b ∧ ∀ p ∈ R, a ∈ p ↔ b ∈ p := by
  induction R with
  | nil =>
    simp only [classMask, bit_diff, one, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    exact ⟨by omega, by simp⟩
  | cons p ps ih =>
    rw [classMask] at h
    split at h <;> rename_i test
    · rw [bit_diff, bit_pack] at h
      obtain ⟨le, agree⟩ := ih h.1
      have ha : a ∉ p := fun ha => mem_pack.mp ha (eq_of_beq test)
      exact ⟨le, List.forall_mem_cons.mpr ⟨by simp [ha, h.2], agree⟩⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, bit_pack] at h
      obtain ⟨le, agree⟩ := ih h.1
      have ha : a ∈ p := mem_pack.mpr (fun he => test (by simp [he]))
      exact ⟨le, List.forall_mem_cons.mpr ⟨by simp [ha, h.2], agree⟩⟩

private theorem clear_subset {U q hi : List Nat} {R : List (List Nat)}
    {a u : Nat} (sub : q ⊆ U) (hq : Canon U R q) (ha : a ∈ U)
    (out : a ∉ q) (upper : q ⊆ hi) :
    q ⊆ hi.filter (fun b => !((classMask u a R).testBit (6*b))) := by
  intro b hb
  apply List.mem_filter.mpr
  refine ⟨upper hb, ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro h
  obtain ⟨le, same⟩ := classMask_prop h
  have ne : a ≠ b := fun eq => out (eq.symm ▸ hb)
  exact out (hq a ha b (sub hb) (Nat.lt_of_le_of_ne le ne) same hb)

/-- Depth-first search among packed intervals. Test each interval before
    expanding it; labels already absent from the upper bound are skipped. -/
private def coverAux (u : Nat) (R : List (List Nat)) (accept : Nat → Nat → Bool) :
    List Nat → Nat → Nat → Bool
  | [], lo, hi => accept lo hi
  | a :: rest, lo, hi =>
    if hi &&& one a == 0 then coverAux u R accept rest lo hi
    else
      accept lo hi ||
        (coverAux u R accept rest (one a ||| lo) hi &&
         coverAux u R accept rest lo (diff hi (classMask u a R)))

def cover (U : List Nat) (R : List (List Nat)) (accept : Nat → Nat → Bool) : Bool :=
  coverAux (pack U) R accept U 0 (pack U)

private theorem coverAux_sound {U q : List Nat} {R : List (List Nat)}
    {u : Nat} {accept : Nat → Nat → Bool} (sub : q ⊆ U) (hq : Canon U R q)
    {todo lo hi : List Nat} (rem : todo ⊆ U) (lower : lo ⊆ q) (upper : q ⊆ hi)
    (c : coverAux u R accept todo (pack lo) (pack hi) = true) :
    ∃ l v, l ⊆ q ∧ q ⊆ v ∧ accept (pack l) (pack v) = true := by
  induction todo generalizing lo hi with
  | nil => exact ⟨lo, hi, lower, upper, c⟩
  | cons a rest ih =>
    have rem' : rest ⊆ U := fun _ hx => rem (List.mem_cons_of_mem a hx)
    rw [coverAux] at c
    split at c
    · exact ih rem' lower upper c
    · rcases Bool.or_eq_true_iff.mp c with ok | both
      · exact ⟨lo, hi, lower, upper, ok⟩
      obtain ⟨yes, no⟩ := Bool.and_eq_true_iff.mp both
      by_cases ha : a ∈ q
      · rw [← pack_cons] at yes
        exact ih rem' (List.cons_subset.mpr ⟨ha, lower⟩) upper yes
      · have inU : a ∈ U := rem (List.mem_cons_self ..)
        rw [← pack_clear] at no
        exact ih rem' lower (clear_subset sub hq inU ha upper) no

theorem cover_sound {U : List Nat} {R : List (List Nat)} {accept : Nat → Nat → Bool}
    (c : cover U R accept = true) {q : List Nat} (sub : q ⊆ U) (hq : Canon U R q) :
    ∃ lo hi, lo ⊆ q ∧ q ⊆ hi ∧ accept (pack lo) (pack hi) = true :=
  coverAux_sound (u := pack U) sub hq (List.Subset.refl U) (List.nil_subset _) sub c

end HHW.Lower.Kernel
