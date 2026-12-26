import Budget.PairProfile
import Budget.PairBalance

/-!
# Exact regions for tests on two distinct items

The two lower bounds come with different balanced constructions. Each
criterion below is sufficient. Both are independent of a bound on n.
-/

namespace HHW.ExactPairs

open Group (tri tri_step mass grouped_sizes)
open Balance (first second smallA smallB smallC)

variable {g d h m k : Nat}

/-- Common lower bound with the two slopes evaluated. -/
def envelope (g d : Nat) := 2*d + max (S d (g-1)) (g/2-1 + S (d-1) g)

/-- Savings in the negative branch obtained by dividing the largest
    of g-1 groups and keeping the second largest for last. -/
def graphCredit (g d : Nat) : Nat :=
  let x := first d (g-1)
  (x/2)*((x+1)/2) + (second d (g-1)-1)

/-- Extra cost for the positive branch when the three smallest of g
    groups of total size d-1 are used for the two initial groups and
    the augmented final group. -/
def shadowCost (g d : Nat) : Nat :=
  smallA (d-1) g * smallB (d-1) g + smallC (d-1) g

theorem graph_strategy (hg : 3 ≤ g) (d : Nat) :
    Solvable (g+d) d (2*d + S d (g-1) + ((g/2-1)-graphCredit g d)) := by
  obtain ⟨xs,len,sum,v⟩ := Balance.largest (by omega : 2 ≤ g-1) d
  let x := first d (g-1)
  let z := second d (g-1)
  let a := x/2
  let b := (x+1)/2
  have split : a+b = x := by unfold a b; omega
  change tri x + mass xs + tri z = _ at v
  have eq : tri x = tri a + tri b + a*b := by rw [← Balance.tri_sum,split]
  have total : a+b+xs.sum+z = d := by rw [split]; exact sum
  have up := grouped_sizes total (by omega : g+d=d+xs.length+3)
  have half := tri_step z
  change Solvable (g+d) d (2*d + S d (g-1) + ((g/2-1)-(a*b+(z-1))))
  exact up.lift (by omega)

theorem shadow_strategy (hg : 3 ≤ g) (hd : 1 ≤ d) :
    Solvable (g+d) d (2*d + S (d-1) g + max (g/2-1) (shadowCost g d)) := by
  obtain ⟨xs,len,sum,v⟩ := Balance.smallest hg (d-1)
  let a := smallA (d-1) g
  let b := smallB (d-1) g
  let c := smallC (d-1) g
  change tri a + tri b + mass xs + tri c = _ at v
  change a+b+xs.sum+c = d-1 at sum
  have up := grouped_sizes (by omega : a+b+xs.sum+(c+1)=d)
    (by omega : g+d=d+xs.length+3)
  rw [Nat.add_sub_cancel,show tri (c+1) = tri c + c from rfl] at up
  change Solvable (g+d) d (2*d + S (d-1) g + max (g/2-1) (a*b+c))
  exact up.lift (by omega)

theorem graph_exact (hg : 3 ≤ g) (ok : g/2-1 ≤ graphCredit g d) :
    Exact (g+d) d (2*d + S d (g-1)) := by
  have up := graph_strategy hg d
  rw [Nat.sub_eq_zero_of_le ok,Nat.add_zero] at up
  exact ⟨up,fun t lt s => Nat.not_le_of_gt lt (graph_bound (by omega) s)⟩

theorem shadow_exact (hg : 3 ≤ g) (hd : 1 ≤ d) (ok : shadowCost g d ≤ g/2-1) :
    Exact (g+d) d (2*d + (g/2-1) + S (d-1) g) := by
  have up := shadow_strategy hg hd
  rw [Nat.max_eq_left ok] at up
  exact ⟨up.lift (by omega),fun t lt s =>
    Nat.not_le_of_gt lt (shadow_bound (by omega) hd s)⟩

/-- A convenient form of the dense criterion. -/
theorem dense (hg : 3 ≤ g) (large : (g-1)*(g/2-1) < d) :
    Exact (g+d) d (2*d + S d (g-1)) := by
  apply graph_exact hg
  let m := g-1
  have hm : 1 ≤ m := by omega
  have eq := Nat.div_add_mod d m
  have rem := Nat.mod_lt d (by omega : 0 < m)
  have lo : g/2 ≤ first d m := by
    by_cases exactCase : d%m = 0
    · have low : g/2-1 < d/m := Nat.lt_of_mul_lt_mul_left (by
        change m*(g/2-1) < m*(d/m)
        change m*(g/2-1) < d at large
        omega)
      unfold first
      omega
    · have low : g/2-1 < d/m+1 := Nat.lt_of_mul_lt_mul_left (by
        change m*(g/2-1) < m*(d/m+1)
        rw [Nat.mul_add,Nat.mul_one]
        change m*(g/2-1) < d at large
        omega)
      rw [first,if_neg exactCase]
      omega
  have diff : first d m ≤ second d m + 1 := by
    unfold first second
    split <;> split <;> omega
  change g/2-1 ≤ first d m/2 * ((first d m + 1)/2) + (second d m-1)
  by_cases small : first d m ≤ 1
  · omega
  have pos := Nat.mul_pos (by omega : 0 < first d m/2) (by omega : 0 < (first d m+1)/2)
  omega

/-- A convenient form of the shadow criterion. -/
theorem sparse (hg : 3 ≤ g) (hd : 1 ≤ d)
    (small : ((d-1)/g+1)*((d-1)/g+1) ≤ g/2-1) :
    Exact (g+d) d (2*d + (g/2-1) + S (d-1) g) := by
  apply shadow_exact hg hd
  let q := (d-1)/g
  have b : smallB (d-1) g ≤ q+1 := by unfold smallB q; split <;> omega
  have c : smallC (d-1) g ≤ q+1 := by unfold smallC q; split <;> omega
  have mul := Nat.mul_le_mul_left q b
  change (q+1)*(q+1) ≤ g/2-1 at small
  rw [Nat.add_mul,Nat.one_mul] at small
  change q*smallB (d-1) g + smallC (d-1) g ≤ _
  omega

private theorem line (k q : Nat) : 2*k*q ≤ 2*tri k + q*(q+1) := by
  rw [Group.tri_twice,Nat.mul_assoc 2 k q]
  have e : k*(k-1)+k = k*k := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel,← Nat.mul_succ]
  have tangent : k*q + k*q + k ≤ k*k + q*(q+1) := by
    by_cases le : k ≤ q
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z k]
      omega
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q+1 ≤ k)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z q]
      omega
  omega

/-- Any other integral slope gives at most the balanced value. -/
theorem S_support (hm : 1 ≤ m) (d q : Nat) :
    2*d*q ≤ 2*S d m + m*q*(q+1) := by
  have aux (xs : List Nat) : 2*xs.sum*q ≤ 2*mass xs + xs.length*q*(q+1) := by
    induction xs with
    | nil => simp
    | cons k xs ih =>
      have h := line k q
      rw [show mass (k :: xs) = tri k + mass xs from rfl,List.length_cons,
        Nat.succ_mul xs.length q,List.sum_cons,Nat.mul_add 2,Nat.add_mul _ _ (q+1),
        Nat.mul_add 2,Nat.add_mul (2*k)]
      omega
  obtain ⟨lo,hi⟩ := Balance.bounds hm d
  obtain ⟨xs,len,sum,near⟩ := Balance.pieces m (d/m) d lo (Nat.le_of_lt hi)
  have h := aux xs
  rwa [sum,len,Balance.mass_eq len sum near] at h

/-- Above half density up to d = 2g-1 the expression uses no division
    except parity rounding. -/
theorem through_two_explicit (hg : 3 ≤ g) (hd : g+1 ≤ d) (hi : d ≤ 2*g-1) :
    Exact (g+d) d (max ((g+d+3*d)/2-1+(d-g-1))
      (2*d+(d-g)+1+(if d=2*g-1 then 1 else 0))) := by
  refine ⟨through_two_upper hg hd hi, ?_⟩
  intro h lt s
  have a := graph_bound (by omega) s
  have b := shadow_bound (by omega) (by omega) s
  have c := S_support (by omega : 1 ≤ g-1) d 1
  have e := S_support (by omega : 1 ≤ g-1) d 2
  have f := S_support (by omega : 1 ≤ g) (d-1) 1
  split at lt <;> omega

theorem two_good_graph (d : Nat) :
    Exact (2+d) d (2*d + S d (2-1)) := by
  have e := Balance.S_twice (by decide : 1 ≤ 1) d
  simp only [Nat.div_one,Nat.one_mul,Nat.mul_succ,Nat.mul_assoc 2 d d] at e
  rw [Nat.add_comm 2 d,show 2-1 = 1 by decide]
  rw [show 2*d + S d 1 = (d+2)*(d+1)/2-1 by
    rw [Nat.mul_succ,Nat.add_mul,Nat.two_mul d]
    omega]
  exact two_good d

/-- A uniform expression including the exceptional very small counts. -/
theorem through_two (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : d ≤ 2*g-1) :
    Exact (g+d) d (envelope g d) := by
  refine ⟨?_,fun h lt s => Nat.not_le_of_gt lt (joint_bound hg hd s)⟩
  unfold envelope
  have first := S_support (by omega : 1 ≤ g-1) d 1
  by_cases two : g = 2
  · subst g
    exact (two_good_graph d).1.lift (by omega)
  by_cases low : d ≤ g
  · have old := half hd (by omega : 3 ≤ g+d) (by omega)
    exact old.1.lift (by split <;> omega)
  have c := S_support (by omega : 1 ≤ g-1) d 2
  have e := S_support (by omega : 1 ≤ g) (d-1) 1
  exact (through_two_upper (by omega) (by omega) hi).lift (by split <;> omega)

#print axioms graph_exact
#print axioms shadow_exact
#print axioms dense
#print axioms sparse
#print axioms through_two
#print axioms through_two_explicit

end HHW.ExactPairs
