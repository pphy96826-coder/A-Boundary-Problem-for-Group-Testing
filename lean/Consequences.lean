import Theory
import BoundaryRule

namespace HHW

/-! Consequences of just two finite premises. The derivation in this file
    never inspects a strategy certificate or a lower-bound certificate. -/
namespace TwoFacts

theorem last8 (small : ¬ Solvable 23 7 20) : Last 24 8 := by
  refine ⟨by decide, (individual_pair_iff (by decide) (by decide)).mpr small, ?_⟩
  intro opt
  obtain ⟨n, cur⟩ := exists_last 8 (by decide)
  have high := (cur.bounds (by decide)).2
  have low := (cur.iff (m := 25) (by decide)).mp opt
  omega

theorem first_eight (small : ¬ Solvable 23 7 20)
    (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 8) : ¬ Solvable (3*d) d (3*d-2) :=
  fun s => (last8 small).2.1.2 22 (by decide) (diagonal_of_single lo hi s)

theorem last9 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23) : Last 26 9 :=
  (next_last_cases (by decide) (last8 small)).2 (fun ex => ex.2 23 (by decide) seed)

theorem exact7 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23)
    (n : Nat) (lo : 23 ≤ n) (hi : n ≤ 25) : Exact n 7 21 :=
  exact_of_adjacent (down_n_le hi (seeds_of_one seed 7 (by decide) (by decide)))
    (fun s => small (down_n_le lo s))

theorem exact8 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23)
    (n : Nat) (lo : 24 ≤ n) (hi : n ≤ 26) : Exact n 8 23 :=
  exact_of_adjacent (down_n_le hi seed)
    (fun s => (last8 small).2.1.2 22 (by decide) (down_n_le lo s))

theorem exact27 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23) :
    Exact 27 9 25 := (last9 small seed).after

theorem threshold27 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23) :
    Threshold 27 10 := by
  apply threshold_of_neighbors (by decide) (by decide) (upper27_of_seed8 seed)
  intro s
  exact (last9 small seed).2.1.2 23 (by decide)
    (hhw_step (by decide) (by decide) s)

theorem before27 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23)
    (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 26) : Threshold n ((n+2)/3) := by
  refine ⟨by omega, by omega, ?_⟩
  intro k hk kl
  obtain ⟨m, last⟩ := exists_last k hk
  rw [last.iff kl]
  constructor
  · have := (last.bounds hk).2
    omega
  · intro big
    by_cases h : k ≤ 8
    · have diag := (individual_iff (by omega : 2 ≤ 3*k)).mpr (first_eight small k hk h)
      have := (last.iff (m := 3*k) (by omega)).mp diag
      omega
    · have := (last9 small seed).growth last (by decide) (by omega)
      omega

theorem up_to_28 (small : ¬ Solvable 23 7 20) (seed : Solvable 26 8 23)
    (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 28) :
    Threshold n (if n < 27 then (n+2)/3 else n/3+1) := by
  split
  · exact before27 small seed n lo (by omega)
  · obtain ⟨k, th⟩ := Threshold.exists_for n lo
    have need := th.above_third (d₀ := 9) (by decide) (by omega) (upper27_of_seed8 seed)
    obtain ⟨m, last⟩ := exists_last 10 (by decide)
    have high := (last9 small seed).growth last (by decide) (by decide)
    have opt := (last.iff (m := n) (by omega)).mpr (by omega)
    have := (th.2.2 10 (by decide) (by omega)).mp opt
    rw [show n/3+1 = k by omega]
    exact th

end TwoFacts
end HHW
