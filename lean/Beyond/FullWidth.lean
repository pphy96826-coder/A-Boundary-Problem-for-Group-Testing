import Budget.WidthThree
import Budget.WidthSparseCost
import Budget.WidthEven
import Budget.CompactTriples

/-!
# Removing the finite hypothesis on the maximum pool size

The common finite input is the impossibility of height 23 on 26 items
with eight defectives when every query has size at most three. It is
checked in Budget.WidthThree for every allowance of large tests.
-/

namespace HHW.Budget

variable {w n d b z h r : Nat}

theorem small_width_exclusion : ¬ WidthOnly 3 26 8 23 :=
  fun s => no_width_three _ (WidthOnly.iff_capped.mp s)

theorem even_width_iff (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    WidthOnly w n d (WidthEven.pairCost n d-1) ↔
      3 ≤ w ∧ (3*d+4 ≤ n ∨ d+20 ≤ n ∨ (4 ≤ w ∧ d+18 ≤ n)) :=
  WidthEven.width_iff_of_checks compact29.toCapped.width_only small_width_exclusion
    hd region even

theorem first_width_iff :
    (WidthOnly w 26 8 23 ↔ 4 ≤ w) ∧ (WidthOnly w 27 9 25 ↔ 4 ≤ w) := by
  have a := even_width_iff (w := w) (n := 26) (d := 8) (by decide) (by decide) (by decide)
  have b := even_width_iff (w := w) (n := 27) (d := 9) (by decide) (by decide) (by decide)
  change (WidthOnly w 26 8 23 ↔ _) at a
  change (WidthOnly w 27 9 25 ↔ _) at b
  rw [a,b]
  omega

theorem width_diagonal (hd : 9 ≤ d) :
    WidthOnly w (3*d) d (3*d-2) ↔ (if d = 9 then 4 else 3) ≤ w := by
  have eq := even_width_iff (w := w) (n := 3*d) (by omega : 1 ≤ d) (Nat.le_refl _) (by omega)
  unfold WidthEven.pairCost at eq
  rw [show min (3*d-1) ((3*d+3*d)/2-1)-1 = 3*d-2 by omega] at eq
  rw [eq]
  split <;> omega

namespace WidthSparse

theorem joint_eight (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    Joint 3 b z n d h ↔ bill n d b z ≤ h :=
  joint_iff (fun _ => no_width_three) hd hi dn

theorem first_eight (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    Joint 3 b z n d (pair n d-1) ↔ beats n d ∧ d+(n-d)%2 ≤ b ∧ d ≤ z :=
  first_saving (fun _ => no_width_three) hd hi dn

theorem best_eight (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) (improves : beats n d) :
    Joint 3 b z n d (tripleCost n d) ↔
      max d (n+4*d-4-2*tripleCost n d) ≤ b ∧ d ≤ z :=
  optimal_charge (fun _ => no_width_three) hd hi dn improves

theorem ninth (dn : 9 < n) :
    WidthOnly 3 n 9 h ↔ min (n-1) (17+n/3) ≤ h :=
  nine_iff no_width_three dn

theorem ninth_prefix (s : Joint 3 b z (29+3*r) 9 (26+r)) :
    r ≤ b ∧ Joint 3 (b-r) z 29 9 26 :=
  forced_prefix no_width_three s

end WidthSparse

#print axioms small_width_exclusion
#print axioms even_width_iff
#print axioms first_width_iff
#print axioms width_diagonal
#print axioms WidthSparse.joint_eight
#print axioms WidthSparse.first_eight
#print axioms WidthSparse.best_eight
#print axioms WidthSparse.ninth
#print axioms WidthSparse.ninth_prefix
end HHW.Budget
