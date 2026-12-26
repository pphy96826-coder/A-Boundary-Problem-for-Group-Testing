import Single.Lift

namespace HHW.Single

variable {s r n m d : Nat}

/-- An initial segment of the naturals with a least admissible index
    and a known excluded point has a last element. -/
theorem cutoff {a b : Nat} {P : Nat → Prop} (start : P a) (ab : a ≤ b)
    (stop : ¬ P b) (initial : ∀ {m n}, a ≤ m → m ≤ n → P n → P m) :
    ∃ c, a ≤ c ∧ ∀ i, a ≤ i → (P i ↔ i ≤ c) := by
  suffices ∃ c, a ≤ c ∧ P c ∧ ¬ P (c+1) by
    obtain ⟨c,lo,yes,no⟩ := this
    exact ⟨c,lo,fun i hi => ⟨fun y => Nat.le_of_not_gt fun gt =>
      no (initial (by omega) gt y),fun le => initial hi le yes⟩⟩
  induction b with
  | zero =>
    have := Nat.eq_zero_of_le_zero ab
    subst a
    contradiction
  | succ b ih =>
    by_cases yes : P b
    · have ne : a ≠ b+1 := fun e => stop (e ▸ start)
      exact ⟨b,by omega,yes,stop⟩
    · exact ih (by have ne : a ≠ b+1 := fun e => stop (e ▸ start); omega) yes

theorem initial (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < m) (le : m ≤ n)
    (opt : H s n d = n-1) : H s m d = m-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact opt
  | succ k ih =>
    apply ih
    change H s (m+k+1) d = m+k+1-1 at opt
    have := add_item hs hd (by omega : d < m+k)
    have := H_upper s (m+k) d
    omega

theorem one_good_opt (hs : 2 ≤ s) (hd : 1 ≤ d) : H s (d+1) d = d := by
  rw [H_auto hd (by omega)]
  exact Nat.le_antisymm (M_le_iff.mpr (individual _ _)) (one_good (minimax _ _).1)

private theorem exists_C (hs : 2 ≤ s) (hd : 1 ≤ d) :
    ∃ c, d < c ∧ ∀ n, d < n → (H s n d = n-1 ↔ n ≤ c) := by
  have bd := (B_spec hd).1
  apply cutoff (a := d+1) (b := B d+1) (P := fun n => H s n d = n-1)
    (one_good_opt hs hd) (by omega) _ (fun hm le => initial hs hd hm le)
  intro h
  have := H_le_M s (B d+1) d
  have := M_le_iff.mpr (individual (B d+1) d)
  have eq : M (B d+1) d = B d+1-1 := by omega
  have := (B_iff hd (by omega : d < B d+1)).mp eq
  omega

/-- Last nontrivial size where individual testing is optimal after being
    told that a specified s-item pool contains a defective. -/
noncomputable def C (s d : Nat) :=
  if h : 2 ≤ s ∧ 1 ≤ d then Classical.choose (exists_C h.1 h.2) else 0

theorem C_spec (hs : 2 ≤ s) (hd : 1 ≤ d) :
    d < C s d ∧ ∀ n, d < n → (H s n d = n-1 ↔ n ≤ C s d) := by
  rw [C,dif_pos ⟨hs,hd⟩]
  exact Classical.choose_spec (exists_C hs hd)

theorem C_iff (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n) :
    H s n d = n-1 ↔ n ≤ C s d := (C_spec hs hd).2 n lt

theorem at_C (hs : 2 ≤ s) (hd : 1 ≤ d) : H s (C s d) d = C s d-1 :=
  (C_iff hs hd (C_spec hs hd).1).mpr (Nat.le_refl _)

theorem C_le_B (hs : 2 ≤ s) (hd : 1 ≤ d) : C s d ≤ B d := by
  have := at_C hs hd
  have := H_le_M s (C s d) d
  have := M_le_iff.mpr (individual (C s d) d)
  exact (B_iff hd (C_spec hs hd).1).mp (by omega)

theorem C_mono (hr : 2 ≤ r) (rs : r ≤ s) (hd : 1 ≤ d) : C r d ≤ C s d := by
  have := at_C hr hd
  have := H_s_mono (C r d) d rs
  have := H_upper s (C r d) d
  exact (C_iff (by omega) hd (C_spec hr hd).1).mp (by omega)

theorem next1 (hs : 2 ≤ s) (hd : 1 ≤ d) : H s (C s d+1) d = C s d-1 := by
  have dc := (C_spec hs hd).1
  have := at_C hs hd
  have := H_n_mono s d (by omega : C s d ≤ C s d+1)
  have := C_iff hs hd (by omega : d < C s d+1)
  have := H_upper s (C s d+1) d
  omega

theorem interlace (hs : 2 ≤ s) (hd : 1 ≤ d) :
    C s d ≤ C (s+1) d ∧ C (s+1) d ≤ C s d+1 := by
  refine ⟨C_mono hs (Nat.le_succ _) hd,?_⟩
  have dc := (C_spec hs hd).1
  have := next1 hs hd
  have := expand hs hd (by omega : d < C s d+1)
  have := C_iff (by omega : 2 ≤ s+1) hd (by omega : d < C s d+1+1)
  omega

theorem C_one (hs : 2 ≤ s) : C s 1 = min s 3 := by
  have ub := C_le_B hs (by decide : 1 ≤ 1)
  rw [B_one] at ub
  have lo := (C_spec hs (by decide : 1 ≤ 1)).1
  have test := C_iff hs (by decide : 1 ≤ 1) (by decide : 1 < 3)
  by_cases two : s = 2
  · subst s
    rw [H_one_bad (by decide)] at test
    have := M_le_iff.mpr (individual 2 1)
    omega
  · rw [H_auto (by decide) (by omega)] at test
    have : M 3 1 = 2 := M_individual.mpr last_one.2.1
    omega

theorem C_two (hd : 1 ≤ d) : C 2 (d+1) = B d+1 := by
  have dc := (B_spec hd).1
  have iff (n : Nat) (lt : d < n) : n+1 ≤ C 2 (d+1) ↔ n ≤ B d := by
    rw [← C_iff (by decide) (by omega) (by omega), H_two lt, ← B_iff hd lt]
    omega
  have := iff (B d) dc
  have := iff (B d+1) (by omega)
  omega

theorem next2_bounds (hs : 2 ≤ s) (hd : 1 ≤ d) :
    C s d-1 ≤ H s (C s d+2) d ∧ H s (C s d+2) d ≤ C s d := by
  have dc := (C_spec hs hd).1
  have one := next1 hs hd
  rw [show C s d+2 = C s d+1+1 by omega]
  have := H_n_mono s d (by omega : C s d+1 ≤ C s d+1+1)
  have := add_item hs hd (by omega : d < C s d+1)
  omega

theorem next3_upper (hs : 2 ≤ s) (hd : 1 ≤ d) : H s (C s d+3) d ≤ C s d := by
  have dc := (C_spec hs hd).1
  have := next1 hs hd
  have := add_two_items hs hd (by omega : d < C s d+1) (by omega)
  rw [show C s d+3 = C s d+1+2 by omega]
  omega

theorem step_iff (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d+1 < n) :
    n+1 ≤ C s (d+1) ↔ n ≤ H s n d+2 := by
  rw [← C_iff hs (by omega) (by omega), Nat.add_sub_cancel, individual_succ hs hd lt]

theorem C_step (hs : 2 ≤ s) (hd : 1 ≤ d) :
    C s (d+1) = H s (C s d+2) d+3 := by
  have dc := (C_spec hs hd).1
  have := next1 hs hd
  have := next2_bounds hs hd
  have := next3_upper hs hd
  have := step_iff hs hd (by omega : d+1 < C s d+1)
  have := step_iff hs hd (by omega : d+1 < C s d+2)
  have := step_iff hs hd (by omega : d+1 < C s d+3)
  omega

theorem C_jump (hs : 2 ≤ s) (hd : 1 ≤ d) :
    C s (d+1) = C s d+2 ∨ C s (d+1) = C s d+3 := by
  have := C_step hs hd
  have := next2_bounds hs hd
  have := (C_spec hs hd).1
  omega

#print axioms C_one
#print axioms C_two
#print axioms C_step
#print axioms C_jump
#print axioms interlace

end HHW.Single
