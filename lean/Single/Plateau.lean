import Single.Reduction

/-! A drop from a three-item to a two-item increment forces these
    plateaux, irrespective of the first-query maximum at B(d)+1. -/
namespace HHW.Single

variable {d n : Nat}

private theorem three_upper (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) : H 3 (B d+4) d ≤ B d-1 := by
  have mono := H_s_mono (B d+4) d (by decide : 3 ≤ 4)
  rcases (local_iff hd large).mp small with cross | four | ⟨_,three⟩
  · exact Nat.le_trans mono (cross_bound hd cross)
  · exact Nat.le_trans mono (outside_bound hd (by decide) (by decide) four)
  · exact outside_bound hd (by decide) (by decide) three

theorem three_plateau (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) (lo : B d+2 ≤ n) (hi : n ≤ B d+4) :
    H 3 n d = B d-1 := by
  have := three_upper hd large small
  have := H_n_mono 3 d lo
  have := H_n_mono 3 d hi
  have := three_second hd
  have := (Profile.jump hd).2.mp large
  omega

/-- A large jump followed by a small jump requires an optimal strategy
    at the second size after the boundary with at least four items in
    its first query. -/
theorem q_four (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) : ∃ k, q d = some k ∧ 4 ≤ k := by
  cases fin : q d with
  | none =>
    have := (q_infinite hd).mp fin
    omega
  | some k =>
    refine ⟨k,rfl,?_⟩
    by_cases big : 3 ≤ p d
    · have fits := p_lt_q hd
      rw [fin] at fits
      change p d+1 ≤ k at fits
      omega
    · have := (p_spec hd).1
      rw [← (q_finite hd fin).2.2 4 (by decide)]
      exact Nat.le_trans (H_n_mono _ _ (by omega : B d+2 ≤ B d+4))
        (four_bound hd large small (by omega))

theorem four_second (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) : H 4 (B d+2) d = B d-1 := by
  obtain ⟨k,fin,lo⟩ := q_four hd large small
  have upper := ((q_finite hd fin).2.2 4 (by decide)).mpr lo
  unfold Q at upper
  have := H_s_mono (B d+2) d (by decide : 3 ≤ 4)
  have := three_plateau hd large small (Nat.le_refl _) (by omega)
  omega

/-- Either one of these single-pool lower bounds suffices to force
    another increment by three. -/
theorem continue_large (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (hard : B d ≤ H 3 (B d+4) d ∨ B d ≤ H 4 (B d+2) d) : B (d+2) = B d+6 := by
  have next := (Profile.jump (by omega : 1 ≤ d+1)).1
  rw [show d+1+1 = d+2 by omega,large] at next
  have := (B_bounds hd).1
  by_cases small : B (d+2) = B d+5
  · have := three_upper hd large small
    have := four_second hd large small
    omega
  · omega

#print axioms three_plateau
#print axioms q_four
#print axioms four_second
#print axioms continue_large

end HHW.Single
