import Budget.EqualBounds
import Budget.EqualAux

/-!
# Smaller critical problems as terminal strategies

If a scan encounters a second positive pair, the residual count is
strictly smaller. Calling the critical strategy at this smaller count
reduces the required free supply in the auxiliary branch.
-/

namespace HHW.Budget.Equal

variable {d n r u z : Nat}

def Root (d : Nat) : Prop :=
  ∀ {v : Nat}, 2*d*d+2*d+3 ≤ v + total gamma d →
    Solvable d v d (target v 0 d 0 (total gamma d))

def Below (d : Nat) : Prop := ∀ {z : Nat}, 1 ≤ z → z < d → Root z

noncomputable def need (d : Nat) : Nat :=
  2*d*d+2-(d+total gamma (d-1))

theorem need_eq (hd : 1 ≤ d) :
    need d + d + total gamma (d-1) = 2*d*d+2 ∧ d+gamma d+2 ≤ need d := by
  obtain ⟨d,rfl⟩ : ∃ d', d = d'+1 := ⟨d-1,by omega⟩
  have cap := total_bound d
  have pay := gamma_bound hd
  have sq : 2*(d+1)*(d+1) = 2*(d*d)+4*d+2 := by grind
  unfold need
  rw [Nat.add_sub_cancel, sq]
  omega

private theorem threshold (le : z ≤ d) :
    2*z*z+2*z+total gamma d ≤ 2*d*d+2*d+total gamma z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc z k 1,total]
    have pay := gamma_bound (by omega : 1 ≤ z+k+1)
    have eq : 2*(z+k+1)*(z+k+1) = 2*(z+k)*(z+k)+4*(z+k)+2 := by grind
    rw [eq]
    omega

private theorem smaller_root (cnt : z+r = d) (hit : 1 ≤ r) (space : need d+r ≤ u) :
    2*z*z+2*z+3 ≤ u+total gamma z := by
  have eq := (need_eq (by omega : 1 ≤ d)).1
  have le := threshold (by omega : z ≤ d-1)
  have pred : 2*(d-1)*(d-1)+4*d = 2*d*d+2 := by
    obtain ⟨d,rfl⟩ : ∃ d', d = d'+1 := ⟨d-1,by omega⟩
    rw [Nat.add_sub_cancel]
    grind
  omega

private theorem square_sum (a b : Nat) : 4*a*b ≤ (a+b)*(a+b) := by
  have lower (x y : Nat) (le : x ≤ y) : 4*x*y ≤ (x+y)*(x+y) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    have eq : (x+(x+k))*(x+(x+k)) = 4*x*(x+k)+k*k := by grind
    rw [eq]
    omega
  by_cases le : a ≤ b
  · exact lower a b le
  rw [Nat.mul_assoc,Nat.mul_comm a b,←Nat.mul_assoc,Nat.add_comm]
  exact lower b a (by omega)

private theorem enough_results (cnt : z+r = d) (hit : 1 ≤ r) (pos : 1 ≤ z)
    (space : need d+r ≤ u) :
    (z+1)*(gamma d+3+2*r) ≤ u+2*z+total gamma z := by
  have eq := (need_eq (by omega : 1 ≤ d)).1
  by_cases low : d ≤ 3
  · have hz := gamma_zero (by omega : 1 ≤ d) (by omega)
    have sums := (zero_through_eight (by omega : d-1 ≤ 8)).1
    rw [hz]
    rcases (by omega : (d = 2 ∧ z = 1) ∨ (d = 3 ∧ z = 1) ∨ (d = 3 ∧ z = 2)) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have pay := gamma_bound (by omega : 1 ≤ d)
  let A := z+1
  let C := gamma d+3+2*r
  have top : 4*A+2*C ≤ 5*d+9 := by unfold A C; omega
  have first : 32*(A*C) ≤ (5*d+9)*(5*d+9) := by
    have eq' : 32*(A*C) = 4*(4*A)*(2*C) := by grind
    rw [eq']
    exact Nat.le_trans (square_sum _ _) (Nat.mul_le_mul top top)
  have second : (5*d+9)*(5*d+9) ≤ 56*(d*d)+64 := by
    have low' := Nat.mul_le_mul_left d (by omega : 4 ≤ d)
    have eq' : (5*d+9)*(5*d+9) = 25*(d*d)+90*d+81 := by grind
    omega
  have sq := total_bound (d-1)
  have prev : (d-1)*(d-1) ≤ d*d := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc] at eq
  change A*C ≤ _
  omega

private theorem price (enough : (z+1)*(gamma d+3+2*r) ≤ u+2*z+total gamma z)
    (supply : gamma d+2*r+2 ≤ u+3*z) :
    2*target u 0 z 0 (total gamma z)+(gamma d+2*r+2) ≤ u+3*z := by
  let t := (u+3*z-(gamma d+2*r+2))/2
  have le : u+3*z ≤ 2*t+(gamma d+3+2*r) := by unfold t; omega
  have scale := Nat.mul_le_mul_left (z+1) le
  rw [Nat.mul_add (z+1) (2*t)] at scale
  have eq : (z+1)*(u+3*z) = z*(u+0+3*z+1)+u+2*z := by grind
  have eq' : (z+1)*(2*t) = 2*(z+1)*t := by grind
  have small : target u 0 z 0 (total gamma z) ≤ t := target_le.mpr (by omega)
  unfold t at *
  omega

theorem ready (hd : 1 ≤ d) (prev : Below d) : Ready d (need d) := by
  have supply := (need_eq hd).2
  refine ⟨supply,?_⟩
  intro U z r cnt nd space
  by_cases empty : z = 0
  · subst z
    exact ⟨0,(full_iff nd).mpr (emptyBad _ _ _),by omega⟩
  by_cases clean : r = 0
  · have eq : z = d := by omega
    subst z
    obtain ⟨m,t⟩ := exists_last (d-1) d hd
    have s := t.upper hd (Nat.le_refl _) (by omega : d < U.length)
    rw [← gamma_eq t] at s
    exact ⟨_,(full_iff nd).mpr s,by omega⟩
  have sol := prev (by omega : 1 ≤ z) (by omega) (smaller_root cnt (by omega) space)
  have ok := enough_results cnt (by omega) (by omega) space
  exact ⟨_,(full_iff nd).mpr (sol.weaken (by omega)),price ok (by omega)⟩

end HHW.Budget.Equal
