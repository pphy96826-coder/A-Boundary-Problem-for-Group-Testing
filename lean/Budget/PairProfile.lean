import Budget.PairLex
import Budget.PairShadow

/-!
# Balancing the group sizes

For positive m, S(d,m) is the sum of the binomial coefficients choose(u,2)
for m parts u of total size d, all equal to floor(d/m) or ceil(d/m).
We use a supporting-line identity to check this without real arithmetic.
-/

namespace HHW.ExactPairs
open Group (tri tri_twice tri_step mass)

variable {g m d k q s h : Nat}

/-- Number of internal pairs in a balanced m-partition of d items. -/
def S (d m : Nat) : Nat :=
  let q := d/m
  (2*d*q - m*q*(q+1))/2

namespace Balance

def Near (q : Nat) (xs : List Nat) : Prop := ∀ k ∈ xs, k = q ∨ k = q+1

private theorem single (hk : k = q ∨ k = q+1) :
    2*tri k + q*(q+1) = 2*k*q := by
  rw [tri_twice]
  rcases hk with rfl | rfl
  · cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel,Nat.mul_assoc 2]
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
      omega
  · rw [Nat.add_sub_cancel,Nat.mul_comm q (q+1),Nat.mul_assoc 2]
    omega

theorem identity {xs : List Nat} (near : Near q xs) :
    2*mass xs + xs.length*q*(q+1) = 2*xs.sum*q := by
  induction xs with
  | nil => simp [mass]
  | cons k xs ih =>
    have first := single (near _ (.head _))
    have tail := ih (fun i m => near i (.tail _ m))
    rw [show mass (k :: xs) = tri k + mass xs from rfl,List.length_cons,
      Nat.succ_mul xs.length q,List.sum_cons,Nat.mul_add 2,Nat.add_mul _ _ (q+1),
      Nat.mul_add 2,Nat.add_mul (2*k)]
    omega

theorem mass_eq {xs : List Nat} (len : xs.length = m) (sum : xs.sum = d)
    (near : Near (d/m) xs) : mass xs = S d m := by
  have e := identity near
  rw [len,sum] at e
  dsimp only [S]
  omega

/-- Any number of large parts from zero up to the full length is possible. -/
theorem pieces (m q s : Nat) (lo : m*q ≤ s) (hi : s ≤ m*q+m) :
    ∃ xs : List Nat, xs.length = m ∧ xs.sum = s ∧ Near q xs := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.zero_mul] at hi
    exact ⟨[],rfl,by simp; omega,by simp [Near]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at lo hi
    by_cases same : s = m*q+q
    · obtain ⟨xs,len,sum,near⟩ := ih (m*q) (by omega) (by omega)
      refine ⟨q :: xs,by simp [len],by rw [List.sum_cons,sum]; omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact .inl rfl
      · exact near i mem
    · obtain ⟨xs,len,sum,near⟩ := ih (s-(q+1)) (by omega) (by omega)
      refine ⟨(q+1) :: xs,by simp [len],by rw [List.sum_cons,sum]; omega,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · exact .inr rfl
      · exact near i mem

theorem bounds (hm : 1 ≤ m) (d : Nat) : m*(d/m) ≤ d ∧ d < m*(d/m)+m := by
  have lo := Nat.div_add_mod d m
  have hi := Nat.mod_lt d (by omega : 0 < m)
  omega

theorem S_twice (hm : 1 ≤ m) (d : Nat) :
    2*S d m + m*(d/m)*(d/m+1) = 2*d*(d/m) := by
  obtain ⟨lo,hi⟩ := bounds hm d
  obtain ⟨xs,len,sum,near⟩ := pieces m (d/m) d lo (Nat.le_of_lt hi)
  have e := identity near
  rwa [mass_eq len sum near,len,sum] at e

/-- Largest and second largest entries of a balanced list. -/
def first (d m : Nat) := d/m + if d%m = 0 then 0 else 1
def second (d m : Nat) := d/m + if d%m ≤ 1 then 0 else 1

/-- Keeping the two largest entries separately will allow the first
    entry to split into two cross-tested groups. -/
theorem largest (hm : 2 ≤ m) (d : Nat) :
    ∃ xs : List Nat, xs.length+2 = m ∧ first d m + xs.sum + second d m = d ∧
      tri (first d m) + mass xs + tri (second d m) = S d m := by
  let q := d/m
  have eq : m*q + d%m = d := Nat.div_add_mod _ _
  have rem := Nat.mod_lt d (by omega : 0 < m)
  have diff : (m-2)*q + (q+q) = m*q := by
    rw [← Nat.two_mul q,← Nat.add_mul,Nat.sub_add_cancel hm]
  have two : (first d m = q ∨ first d m = q+1) ∧ (second d m = q ∨ second d m = q+1) := by
    unfold first second
    dsimp [q]
    split <;> split <;> omega
  have limits :
      (m-2)*q + first d m + second d m ≤ d ∧
      d ≤ (m-2)*q + (m-2) + first d m + second d m := by
    unfold first second
    change m*(d/m)+d%m = d at eq
    unfold q at *
    split <;> split <;> omega
  obtain ⟨xs,len,sum,near⟩ := pieces (m-2) q (d-first d m-second d m) (by omega) (by omega)
  have tight : Near q (first d m :: second d m :: xs) := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact two.1
    rcases List.mem_cons.mp rest with rfl | inside
    · exact two.2
    · exact near i inside
  have val := mass_eq (m := m) (d := d)
    (by simp only [List.length_cons]; omega)
    (by simp only [List.sum_cons]; omega) tight
  rw [show mass (first d m :: second d m :: xs) =
    tri (first d m) + (tri (second d m)+mass xs) from rfl] at val
  exact ⟨xs,by omega,by omega,by omega⟩

/-- The three smallest entries in a balanced list of length at least three. -/
def smallA (s m : Nat) := s/m
def smallB (s m : Nat) := s/m + if s%m + 1 < m then 0 else 1
def smallC (s m : Nat) := s/m + if s%m + 2 < m then 0 else 1

theorem smallest (hm : 3 ≤ m) (s : Nat) :
    ∃ xs : List Nat, xs.length+3 = m ∧
      smallA s m + smallB s m + xs.sum + smallC s m = s ∧
      tri (smallA s m) + tri (smallB s m) + mass xs + tri (smallC s m) = S s m := by
  let q := s/m
  have eq : m*q + s%m = s := Nat.div_add_mod _ _
  have rem := Nat.mod_lt s (by omega : 0 < m)
  have diff : (m-3)*q + 3*q = m*q := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  have limits :
      (m-3)*q + smallA s m + smallB s m + smallC s m ≤ s ∧
      s ≤ (m-3)*q + (m-3) + smallA s m + smallB s m + smallC s m := by
    unfold smallA smallB smallC
    unfold q at *
    split <;> split <;> omega
  obtain ⟨xs,len,sum,near⟩ := pieces (m-3) q (s-smallA s m-smallB s m-smallC s m)
    (by omega) (by omega)
  have tight : Near q (smallA s m :: smallB s m :: smallC s m :: xs) := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl rfl
    rcases List.mem_cons.mp rest with rfl | rest
    · unfold smallB q
      split <;> omega
    rcases List.mem_cons.mp rest with rfl | inside
    · unfold smallC q
      split <;> omega
    · exact near i inside
  have val := mass_eq (m := m) (d := s)
    (by simp only [List.length_cons]; omega)
    (by simp only [List.sum_cons]; omega) tight
  rw [show mass (smallA s m :: smallB s m :: smallC s m :: xs) =
    tri (smallA s m) + (tri (smallB s m) + (tri (smallC s m)+mass xs)) from rfl] at val
  exact ⟨xs,by omega,by omega,by omega⟩

theorem tri_sum (a b : Nat) : tri (a+b) = tri a + tri b + a*b := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [Nat.add_succ,tri,ih,tri,Nat.mul_succ]
    omega

end Balance

/-- The graph inequality evaluated at the balanced slope. -/
theorem graph_bound (hg : 2 ≤ g) (s : Solvable (g+d) d h) :
    2*d + S d (g-1) ≤ h := by
  have t := turan_lower (by omega) s (d/(g-1))
  rw [Nat.add_sub_cancel] at t
  have v := Balance.S_twice (by omega : 1 ≤ g-1) d
  omega

/-- The second obstruction uses the balanced partition of d-1 into g parts. -/
theorem shadow_bound (hg : 2 ≤ g) (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    2*d + (g/2-1) + S (d-1) g ≤ h := by
  have t := shadow_lower hd (by omega) s ((d-1)/g)
  rw [Nat.add_sub_cancel,Nat.mul_assoc 2 ((d-1)/g),
    Nat.mul_comm ((d-1)/g) (d-1),← Nat.mul_assoc 2 (d-1)] at t
  have v := Balance.S_twice (by omega : 1 ≤ g) (d-1)
  omega

/-- Both graph bounds with the optimal integral slope. -/
theorem joint_bound (hg : 2 ≤ g) (hd : 1 ≤ d) (s : Solvable (g+d) d h) :
    2*d + max (S d (g-1)) (g/2-1 + S (d-1) g) ≤ h := by
  have := graph_bound hg s
  have := shadow_bound hg hd s
  omega

#print axioms Balance.largest
#print axioms Balance.smallest
#print axioms joint_bound
#print axioms graph_bound

end HHW.ExactPairs
