import Single.First

namespace HHW.Single

variable {s n d : Nat}

/-- The three-item pool always stops individual optimality at least
    one item before the unconstrained instance, from two defects on. -/
theorem C_three_strict (hd : 2 ≤ d) : C 3 d < B d := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have hk : 1 ≤ k := by omega
  by_cases small : q k = none
  · have := (p_iff hk (by decide : 2 ≤ 3)).mp (p_three hk small)
    have := (q_infinite hk).mp small
    omega
  · have inter := interlace (by decide : 2 ≤ 2) (by omega : 1 ≤ k+1)
    rw [show 2+1 = 3 by decide] at inter
    have := C_two hk
    have := (Profile.jump hk).1
    have bad := mt (q_infinite hk).mpr small
    omega

private theorem two_at (hd : 2 ≤ d) : H 2 (B d) d = B d-2 := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have hk : 1 ≤ k := by omega
  have bound := (B_bounds hk).1
  rcases (Profile.jump hk).1 with small | large
  · rw [small,show B k+2 = B k+1+1 by omega,H_two (by omega),Profile.next1 hk]
    omega
  · rw [large,show B k+3 = B k+2+1 by omega,H_two (by omega),
        (Profile.jump hk).2.mp large]
    omega

/-- At the unconstrained boundary, a designated positive triple saves
    exactly one query for every d at least two. -/
theorem three_at (hd : 2 ≤ d) : H 3 (B d) d = B d-2 := by
  have hd' : 1 ≤ d := by omega
  have := two_at hd
  have := H_s_mono (B d) d (by decide : 2 ≤ 3)
  have := H_upper 3 (B d) d
  have := C_three_strict hd
  have := C_iff (by decide : 2 ≤ 3) hd' (B_spec hd').1
  omega

theorem cost_at (hd : 2 ≤ d) (hs : 2 ≤ s) :
    H s (B d) d = if B d ≤ C s d then B d-1 else B d-2 := by
  have hd' : 1 ≤ d := by omega
  have := two_at hd
  have := H_s_mono (B d) d hs
  have := H_upper s (B d) d
  have := C_iff hs hd' (B_spec hd').1
  split <;> omega

/-- At the next size the entire cost profile is encoded by p. -/
theorem cost_after (hd : 1 ≤ d) (hs : 2 ≤ s) :
    H s (B d+1) d = if s ≤ p d then B d-2 else B d-1 := by
  have ub := H_le_M s (B d+1) d
  rw [Profile.next1 hd] at ub
  have cutoff := (p_spec hd).2 s hs
  unfold P at cutoff
  have low : B d-2 ≤ H s (B d+1) d := by
    by_cases one : d = 1
    · subst d
      rw [B_one]
      exact H_pos hs (by decide) (by decide)
    have := two_at (by omega : 2 ≤ d)
    have := H_s_mono (B d) d hs
    have := H_n_mono s d (by omega : B d ≤ B d+1)
    omega
  split <;> omega

/-- If an optimal strategy beats individual testing, then a positive
    triple on one fewer item saves at least one further test. -/
theorem triple_neighbor (hn : 5 ≤ n) (hd : 1 ≤ d) (lt : d < n)
    (short : M n d ≤ n-2) : H 3 (n-1) d + 1 ≤ M n d := by
  have lb := one_good (down_n_le (by omega : d+1 ≤ n) (minimax n d).1)
  by_cases tight : M n d = n-2
  · have boundary : C 3 d < n-1 := by
      by_cases one : d = 1
      · subst d
        rw [C_one (by decide)]
        omega
      have := C_three_strict (by omega : 2 ≤ d)
      have := B_iff hd lt
      omega
    have := C_iff (by decide : 2 ≤ 3) hd (by omega : d < n-1)
    have := H_upper 3 (n-1) d
    omega
  obtain ⟨s,f⟩ := exists_first hd lt
  obtain ⟨sn,neg,pos⟩ := first_iff.mp f
  by_cases large : 3 ≤ s
  · have := H_s_mono n d large
    have := H_n_mono 3 d (by omega : n-1 ≤ n)
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1+1 := ⟨n-3,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
  have := M_sub (k+1) (by omega : m+1 ≤ m+1+1+1-s)
  have := M_lift (by omega : k < m) (by omega)
  have ex := expand (by decide : 2 ≤ 2) hd (by omega : k+1 < m+1)
  rw [H_two (by omega),show 2+1 = 3 by decide] at ex
  rw [Nat.add_sub_cancel]
  omega

#print axioms C_three_strict
#print axioms three_at
#print axioms cost_at
#print axioms cost_after
#print axioms triple_neighbor

end HHW.Single
