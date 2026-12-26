import Budget.Comparison
import Choice

/-!
# The budget equal to the defective count

The proof uses the boundary deficits at budgets j−1 and j. We first
record an elementary lower bound for the size of the (4j,j) layer and
two numerical criteria governing the subsequent marked-set argument.
-/

namespace HHW.Budget.Equal

open Lower (binom binom_succ)

variable {a b c d h j k m n r : Nat}

private theorem pascal3 (n k : Nat) :
    binom (n+3) (k+3) =
      binom n (k+3) + 3*binom n (k+2) + 3*binom n (k+1) + binom n k := by
  rw [binom_succ (n+2) (k+2), binom_succ (n+1) (k+2), binom_succ (n+1) (k+1),
    binom_succ n (k+2), binom_succ n (k+1), binom_succ n k]
  rw [show k+2+1 = k+3 by omega, show k+1+1 = k+2 by omega]
  omega

private theorem adjacent (n k : Nat) :
    (k+1)*binom n (k+1) = (n-k)*binom n k := by
  have prod := Profile.binom_product n k
  rw [binom_succ, Nat.mul_add, Nat.succ_mul k (binom n k),
    Nat.succ_mul n (binom n k)] at prod
  rw [Nat.sub_mul]
  omega

private theorem ratio (le : a*(n-k) ≤ b*(k+1)) :
    a*binom n (k+1) ≤ b*binom n k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  rw [Nat.mul_left_comm (k+1) a, adjacent, Nat.mul_left_comm (k+1) b,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

private theorem four_step (hd : 3 ≤ d) : 8*binom (4*d) d ≤ binom (4*(d+1)) (d+1) := by
  have grow : 2*binom (4*d) d ≤ binom (4*d+3) d := by
    obtain ⟨k,rfl⟩ : ∃ k, d = k+3 := ⟨d-3, by omega⟩
    rw [pascal3]
    have x := ratio (n := 4*(k+3)) (k := k+2) (a := 2) (b := 7) (by omega)
    have y := ratio (n := 4*(k+3)) (k := k+1) (a := 1) (b := 6) (by omega)
    rw [show k+2+1 = k+3 by omega] at x
    rw [show k+1+1 = k+2 by omega] at y
    omega
  have step : binom (4*(d+1)) (d+1) = 4*binom (4*d+3) d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
    rw [show 4*(d+1) = 4*d+3+1 by omega, Profile.binom_product, ← Nat.mul_assoc]
    rw [show 4*d+3+1 = (d+1)*4 by omega]
  omega

/-- A block of four more items multiplies the critical layer by at
    least eight from the third block onward. -/
theorem four_count (hd : 1 ≤ d) : 2^(3*d-2) < binom (4*d) d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases base : d ≤ 3
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;> decide +kernel
    cases d with
    | zero => omega
    | succ d =>
      have prior := ih d (by omega) (by omega)
      have step := four_step (by omega : 3 ≤ d)
      rw [show 3*(d+1)-2 = 3+(3*d-2) by omega, Nat.pow_add]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left prior (by decide)) step

theorem four_height (hd : 1 ≤ d) (wide : 4*d ≤ n) (s : Solvable b n d h) :
    3*d ≤ h+1 := by
  have small := HHW.down_n_le wide s.forget
  have cap := Lower.count_le List.nodup_range (Lower.ofSolvable small)
  change binom (List.range (4*d)).length d ≤ 2^h at cap
  rw [List.length_range] at cap
  apply Nat.le_of_not_gt
  intro bad
  exact Nat.not_lt_of_le (Nat.le_trans cap
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) (four_count hd)

/-- The deficit 3d − B_b(d) under budget b, extended by zero at d=0. -/
noncomputable def deficit (b d : Nat) : Nat :=
  if hd : 1 ≤ d then 3*d - Classical.choose (exists_last b d hd) else 0

noncomputable def gamma (d : Nat) : Nat := deficit (d-1) d
noncomputable def eta (d : Nat) : Nat := deficit d d

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f (i+1)

theorem deficit_eq (s : Last b k d) : deficit b d = 3*d - k := by
  rw [deficit, dif_pos s.positive]
  exact congrArg (3*d-·) ((Classical.choose_spec (exists_last b d s.positive)).unique s)

theorem gamma_eq (s : Last (d-1) k d) : gamma d = 3*d-k := deficit_eq s

theorem eta_eq (s : Last d k d) : eta d = 3*d-k := deficit_eq s

theorem gamma_le_eta (hd : 1 ≤ d) : gamma d ≤ eta d ∧ eta d < d := by
  obtain ⟨k,s⟩ := exists_last (d-1) d hd
  obtain ⟨m,t⟩ := exists_last d d hd
  have cmp := s.more_budget t (by omega)
  have bnd := t.bounds hd
  rw [gamma_eq s, eta_eq t]
  omega

theorem eta_mono (hd : 1 ≤ d) (le : d ≤ r) : eta d ≤ eta r := by
  obtain ⟨k,s⟩ := exists_last d d hd
  obtain ⟨m,t⟩ := exists_last d r (by omega)
  obtain ⟨n,u⟩ := exists_last r r (by omega)
  have cmp := t.more_budget u le
  have grow := s.growth t hd le
  rw [eta_eq s, eta_eq u]
  omega

/-- Numerical hypotheses needed at any state with positive residual
    count d. The score j is a fixed lower bound for n+3d−2h. -/
def Criterion (f : Nat → Nat) (j r : Nat) : Prop :=
  ∀ {d n h : Nat}, 1 ≤ d → d ≤ r → d < n → h+2 ≤ n → j+2*h ≤ n+3*d →
    Solvable d n d h →
    gamma d ≤ f d ∧ f d+4 ≤ j ∧ 3*d ≤ h+f d+1 ∧ h+3 ≤ n

theorem sparse (large : 3*r+1 ≤ j) : Criterion gamma j r := by
  intro d n h hd dr dn sn score s
  have low := twice_bad dn sn s
  have high := four_height hd (by omega : 4*d ≤ n) s
  have bound := gamma_le_eta hd
  omega

private theorem decrease (mn : m ≤ n) (s : Solvable b n d h) : Solvable b m d h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le mn
  clear mn
  induction k with
  | zero => exact s
  | succ k ih => exact ih (down_n s)

theorem general (large : eta r + 4 ≤ j) : Criterion eta j r := by
  intro d n h hd dr dn sn score s
  obtain ⟨k,t⟩ := exists_last d d hd
  have cmp := gamma_le_eta hd
  have mono := eta_mono hd dr
  have left : k < n := Nat.lt_of_not_ge (fun bad =>
    (t.iff dn).mpr bad (s.lift (by omega)))
  have height : k ≤ h+1 := by
    apply Nat.le_of_not_gt
    intro bad
    exact t.2.1 ((decrease (Nat.le_of_lt left) s).lift (by omega))
  have spec := eta_eq t
  omega

/-- The known formula just beyond the budget. -/
theorem previous (bd : b < d) (dn : d < n) (s : Solvable b n d h) :
    min (n-1) ((n+3*d-gamma d)/2-1) ≤ h := by
  obtain ⟨k,t⟩ := exists_last (d-1) d (by omega)
  rw [gamma_eq t]
  exact t.lower (by omega) bd bd dn s

end HHW.Budget.Equal
