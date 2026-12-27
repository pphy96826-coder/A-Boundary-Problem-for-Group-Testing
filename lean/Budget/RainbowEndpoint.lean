import Budget.RainbowNearFormula

/-!
# Arithmetic at the ends of the terminal criterion

Use the positive remainder convention d = (g-1)q + r, 1 ≤ r ≤ g-1.
The only graph-theoretic input to the final corollary beyond the known
lower bounds is the necessity direction of the terminal criterion.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Balance (first second)

variable {m d g h q ρ : Nat}

/-- The two largest groups in the interval open at the left endpoint. -/
private theorem largest_sizes (hm : 2 ≤ m) (lo : m*q < d) (hi : d ≤ m*(q+1))
    (hr : ρ ≤ 1) (one : ρ = 1 ↔ d = m*q+1) :
    first d m = q+1 ∧ second d m + ρ = q+1 := by
  unfold first second
  rcases Nat.eq_or_lt_of_le hi with eq | lt
  · rw [eq,Nat.mul_div_cancel_left _ (by omega),Nat.mul_mod_right]
    rw [Nat.mul_succ] at eq
    rw [if_pos rfl,if_pos (by decide : 0 ≤ 1)]
    omega
  have div : d/m = q :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
  have rem := Nat.div_add_mod d m
  rw [div] at rem ⊢
  split <;> split <;> omega

private theorem twice_tri (q : Nat) : 2*Group.tri (q+1) = q*(q+1) := by
  rw [Group.tri_twice,Nat.add_sub_cancel,Nat.mul_comm]

private theorem scaled_tri (m q : Nat) : 2*(m*Group.tri (q+1)) = m*(q*(q+1)) := by
  rw [Nat.mul_left_comm,twice_tri]

/-- Splitting the largest part saves the complement of S(q+1,2)
    inside its triangular number. -/
private theorem credit_identity (hg : 4 ≤ g) (hq : 1 ≤ q)
    (lo : (g-1)*q < d) (hi : d ≤ (g-1)*(q+1))
    (hr : ρ ≤ 1) (one : ρ = 1 ↔ d = (g-1)*q+1) :
    2*graphCredit g d + 2*S (q+1) 2 + 2*ρ = q*(q+3) := by
  obtain ⟨fst,snd⟩ := largest_sizes (by omega : 2 ≤ g-1) lo hi hr one
  have split := Balance.tri_sum ((q+1)/2) ((q+1+1)/2)
  rw [show (q+1)/2+(q+1+1)/2=q+1 by omega,Balance.halved] at split
  have twice := twice_tri q
  dsimp only [graphCredit]
  rw [fst,show q+3=q+1+2 by omega,Nat.mul_add q (q+1)]
  omega

/-- A counterexample to necessity has q ≥ 2. The omission bound also
    rules out the first point of the q = 2 interval. -/
theorem prepare (hg : 4 ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d (2*d + S d (g-1))) (bad : graphCredit g d < g/2-1) :
    ∃ q ρ : Nat, 2 ≤ q ∧ ρ ≤ 1 ∧ (g-1)*q < d ∧ d ≤ (g-1)*(q+1) ∧
      (ρ = 1 ↔ d = (g-1)*q+1) ∧ (q = 2 → ρ = 0) ∧
      2*S d (g-1) + (g-1)*(q*(q+1)) = 2*d*q ∧
      q*(q+3)+2 ≤ 2*(g/2-1) + 2*S (q+1) 2 + 2*ρ := by
  have shadow := shadow_bound (by omega) hd s
  have hm : 1 ≤ g-1 := by omega
  have large : g ≤ d := by
    apply Nat.le_of_not_lt
    intro lt
    have := S_interval (q:=0) (d:=d) hm (by omega) (by omega)
    omega
  obtain ⟨q,hq,lo,hi⟩ : ∃ q, 1 ≤ q ∧ (g-1)*q < d ∧ d ≤ (g-1)*(q+1) := by
    obtain ⟨lower,upper⟩ := Balance.bounds hm (d-1)
    refine ⟨(d-1)/(g-1),?_,by omega,?_⟩
    · exact (Nat.le_div_iff_mul_le hm).2 (by omega)
    rw [Nat.mul_succ]
    omega
  obtain ⟨ρ,hr,one⟩ : ∃ ρ, ρ ≤ 1 ∧ (ρ = 1 ↔ d = (g-1)*q+1) := by
    exact ⟨if d = (g-1)*q+1 then 1 else 0,by split <;> omega,by split <;> omega⟩
  have eq := S_interval hm (Nat.le_of_lt lo) hi
  rw [Nat.mul_assoc (g-1)] at eq
  have cap := credit_identity hg hq lo hi hr one
  have slope := S_support (by omega : 1 ≤ g) (d-1) 1
  refine ⟨q,ρ,?_,hr,lo,hi,one,?_,eq,by omega⟩
  · by_cases e : q = 1
    · subst q
      rw [show S (1+1) 2 = 0 by decide] at cap
      omega
    omega
  intro e
  subst q
  rw [show S (2+1) 2 = 1 by decide] at cap
  omega

private theorem split_square (x : Nat) : (x/2)*((x+1)/2) = x^2/4 := by
  rw [Nat.pow_two]
  obtain ⟨k,e⟩ : ∃ k, x = 2*k ∨ x = 2*k+1 := ⟨x/2,by omega⟩
  rcases e with rfl | rfl
  · rw [show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,
      Nat.mul_assoc 2 k,Nat.mul_left_comm k 2]
    omega
  rw [show (2*k+1)/2 = k by omega,show (2*k+1+1)/2 = k+1 by omega]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_left_comm k 2]
  omega

private theorem credit_upper (hg : 4 ≤ g) (hi : d ≤ (g-1)*(q+1)) :
    graphCredit g d ≤ q+(q+1)^2/4 := by
  have bounds : first d (g-1) ≤ q+1 ∧ second d (g-1) ≤ q+1 := by
    unfold first second
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · rw [eq,Nat.mul_div_cancel_left _ (by omega),Nat.mul_mod_right,
        if_pos rfl,if_pos (by decide : 0 ≤ 1)]
      omega
    have := Nat.div_lt_of_lt_mul lt
    split <;> split <;> omega
  have prod := Nat.mul_le_mul (by omega : first d (g-1)/2 ≤ (q+1)/2)
    (by omega : (first d (g-1)+1)/2 ≤ (q+1+1)/2)
  rw [split_square (q+1)] at prod
  dsimp only [graphCredit]
  omega

/-- The supporting line of slope q+2 improves by one. Equality in the
    unraised line forces d ≤ (g-1)(q+1) by comparison with slope q+3.
    In that entire range, necessity contradicts the credit upper bound. -/
theorem strict_line_of_necessary
    (necessary : ∀ {g d : Nat}, 4 ≤ g → 1 ≤ d →
      Solvable (g+d) d (2*d + S d (g-1)) → g/2-1 ≤ graphCredit g d)
    (hq : 1 ≤ q) (gap : q + (q+1)^2/4 < g/2-1) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    (q+2)*d+1 ≤ h + (g-1)*Group.tri (q+1) := by
  have hg : 4 ≤ g := by omega
  have hm : 1 ≤ g-1 := by omega
  have lower := graph_bound (by omega) s
  have base := S_support hm d q
  have above := S_support hm d (q+1)
  have shift : (g-1)*(q+1)*(q+1+1) = (g-1)*q*(q+1) + 2*((g-1)*(q+1)) := by
    rw [show q+1+1=q+2 by omega,Nat.mul_add,Nat.mul_right_comm (g-1) (q+1) q,
      Nat.mul_comm _ 2]
  have even := scaled_tri (g-1) q
  rw [← Nat.mul_assoc (g-1)] at even
  rw [Nat.mul_assoc 2 d q] at base
  rw [Nat.mul_add (2*d),Nat.mul_assoc 2 d q,shift] at above
  apply Nat.le_of_not_gt
  intro miss
  rw [Nat.add_mul,Nat.mul_comm q d] at miss
  have hi : d ≤ (g-1)*(q+1) := by omega
  have cap := credit_upper hg hi
  have need := necessary hg hd (s.lift (by omega : h ≤ 2*d + S d (g-1)))
  omega

/-- The same corollary with the normalization used by near_line. -/
theorem strict_line_twice_of_necessary
    (necessary : ∀ {g d : Nat}, 4 ≤ g → 1 ≤ d →
      Solvable (g+d) d (2*d + S d (g-1)) → g/2-1 ≤ graphCredit g d)
    (hq : 1 ≤ q) (gap : q + (q+1)^2/4 < g/2-1) (hd : 1 ≤ d)
    (s : Solvable (g+d) d h) :
    2*(d*(q+2)+1) ≤ 2*h + (g-1)*(q*(q+1)) := by
  rw [← scaled_tri,← Nat.mul_add,Nat.mul_comm d]
  exact Nat.mul_le_mul_left _ (strict_line_of_necessary necessary hq gap hd s)

#print axioms prepare
#print axioms strict_line_of_necessary
#print axioms strict_line_twice_of_necessary

end HHW.ExactPairs.Rainbow.Terminal
