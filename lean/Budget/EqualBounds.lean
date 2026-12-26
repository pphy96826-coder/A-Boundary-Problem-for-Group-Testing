import Budget.EqualLower

/-! Uniform deficit estimates and a quadratic lower-bound threshold. -/

namespace HHW.Budget.Equal

open Lower (binom binom_succ)

variable {a b d h j n r : Nat} {U : List Nat} {R : List (List Nat)}

private theorem vertical (n d : Nat) :
    (n+1-d)*binom (n+1) d = (n+1)*binom n d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.sub_mul,Profile.binom_product,binom_succ,Nat.mul_add]
    omega

private theorem lift_row (le : a*(n+1-d) ≤ b*(n+1)) :
    a*binom n d ≤ b*binom (n+1) d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [Nat.mul_left_comm (n+1) a, ←vertical, Nat.mul_left_comm (n+1) b,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

/-- Three horizontal steps grow the layer by at least 9/7, 5/4 and
    5/4 successively. The last diagonal step contributes at least four. -/
private theorem shifted_step (hd : 4 ≤ d) :
    8*binom (4*d+1) d ≤ binom (4*(d+1)+1) (d+1) := by
  have p := lift_row (n := 4*d+1) (d := d) (a := 9) (b := 7) (by omega)
  have q := lift_row (n := 4*d+2) (d := d) (a := 5) (b := 4) (by omega)
  have r := lift_row (n := 4*d+3) (d := d) (a := 5) (b := 4) (by omega)
  rw [show 4*d+1+1 = 4*d+2 by omega] at p
  rw [show 4*d+2+1 = 4*d+3 by omega] at q
  rw [show 4*d+3+1 = 4*d+4 by omega] at r
  have z : 4*binom (4*d+4) d ≤ binom (4*(d+1)+1) (d+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    rw [Profile.binom_product,←Nat.mul_assoc,show 4*(d+1) = 4*d+4 by omega]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem shifted_count (hd : 1 ≤ d) : 2^(3*d-1) < binom (4*d+1) d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases base : d ≤ 4
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with
        rfl | rfl | rfl | rfl <;> decide +kernel
    cases d with
    | zero => omega
    | succ d =>
      have prior := ih d (by omega) (by omega)
      have step := shifted_step (by omega : 4 ≤ d)
      rw [show 3*(d+1)-1 = 3+(3*d-1) by omega, Nat.pow_add]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left prior (by decide)) step

private theorem even_boundary (hd : 1 ≤ d) : 5*d+1 ≤ B (2*d) := by
  have bound := Profile.by_count (n := 4*d+1) (t := d) hd (by omega) (by omega)
    (by rw [show 4*d+1-d-2 = 3*d-1 by omega]; exact shifted_count hd)
  rw [show d+d = 2*d by omega] at bound
  omega

theorem boundary (hd : 1 ≤ d) : 5*d+1 ≤ 2*B d := by
  by_cases one : d = 1
  · subst d
    rw [B_one]
    decide
  have bound := even_boundary (by omega : 1 ≤ d/2)
  have growth := B_growth (by omega : 1 ≤ 2*(d/2)) (by omega : 2*(d/2) ≤ d)
  omega

theorem gamma_bound (hd : 1 ≤ d) : 2*gamma d+1 ≤ d := by
  obtain ⟨k,s⟩ := exists_last (d-1) d hd
  have := s.unrestricted_le
  have := boundary hd
  rw [gamma_eq s]
  omega

theorem gamma_zero (hd : 1 ≤ d) (small : d ≤ 8) : gamma d = 0 := by
  obtain ⟨k,s⟩ := exists_last (d-1) d hd
  have cmp := s.unrestricted_le
  rw [B_through_eight _ hd small] at cmp
  rw [gamma_eq s]
  omega

theorem total_bound (d : Nat) : 4*total gamma d + d ≤ d*d := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    have := gamma_bound (by omega : 1 ≤ d+1)
    rw [total,Nat.succ_mul d (d+1),Nat.mul_succ]
    omega

/-- The offset estimates make the critical lower-bound argument work
    already for scores ≥ 2r+1, with the additional base requirement 4. -/
theorem sharper (large : 2*r+1 ≤ j) (first : 4 ≤ j) : Criterion gamma j r := by
  intro d n h hd dr dn short score s
  have lo := twice_bad dn short s
  have before : B d < n := by
    apply Nat.lt_of_not_ge
    intro le
    exact (M_individual.mp ((B_iff hd dn).mpr le)).2 _ (by omega) s.forget
  have bound : B d ≤ h+1 := by
    apply Nat.le_of_not_gt
    intro neg
    exact (B_spec hd).2.1.2 _ (by omega) (HHW.down_n_le (Nat.le_of_lt before) s.forget)
  have high := boundary hd
  have ht := four_height hd (by omega : 4*d ≤ n) s
  have pay := gamma_bound hd
  omega

private theorem tall_enough (hd : 1 ≤ d) (size : d+2 ≤ n) (s : Solvable d n d h) :
    d+1 ≤ h := by
  by_cases short : h+2 ≤ n
  · have := twice_bad (by omega) short s
    omega
  omega

/-- The lower bound at the unmarked root holds with the smaller
    quadratic threshold 2d²−G_d for d ≥ 2. -/
theorem quadratic_lower (hd : 2 ≤ d) (space : 2*d*d ≤ n + total gamma d)
    (s : Solvable d n d h) : target n 0 d 0 (total gamma d) ≤ h := by
  have g := total_bound d
  have sq := Nat.mul_le_mul_left d hd
  have size : d+2 ≤ n := by
    rw [Nat.mul_assoc] at space
    omega
  have ht := tall_enough (by omega) size s
  by_cases tall : n+3*d ≤ 2*h+2*d
  · have le := Nat.mul_le_mul_left (d+1) (by omega : n+d ≤ 2*h)
    rw [target_le]
    have eq : d*(n+0+3*d+1)+n = (d+1)*(n+d)+2*d*d := by grind
    have eq' : (d+1)*(2*h) = 2*(d+1)*h := by grind
    omega
  let j := n+3*d-2*h
  have cr : Criterion gamma j d := sharper (r := d) (j := j) (by unfold j; omega) (by unfold j; omega)
  have w : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  have bound := account cr w (Nat.le_refl _) (.inr (by
    simp only [List.length_range,List.length_nil]
    unfold j
    omega)) s
  simp only [List.flatten_nil,List.length_nil] at bound
  have eq : d*(n+0+3*d+1) = d*(j+1)+d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by unfold j; omega)
  have prod : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  rw [target_le,eq,prod]
  omega

end HHW.Budget.Equal
