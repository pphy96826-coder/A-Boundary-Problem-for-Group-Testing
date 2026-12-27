import Budget.TightLink06
import Budget.JointFour

/-!
# Two sharp profiles for the positive triple and path states

For k from 1 to 5 and m=0, take the two already certified positive
continuations. Each of the remaining 51 states has a single width-four
strategy achieving both required budgets.
-/

namespace HHW.Budget.PathSeed

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def tight (k m : Nat) : Prop :=
  let P := Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))
  JointTree 4 (10-k) (9-k) (23-k-m) P ∧ JointTree 5 (9-k) (9-k) (23-k-m) P

private theorem pair_of_goals {k m : Nat} {ps : List Nat}
    (t : Joint.goal 26 67108863 8 (23-k-m) (10-k) (9-k) 4 ps)
    (u : Joint.goal 26 67108863 8 (23-k-m) (9-k) (9-k) 5 ps)
    (eq : maskList k m = ps) : tight k m := by
  have labels : Nine.labels 26 67108863 = List.range 26 := by decide +kernel
  unfold tight
  rw [eq,← labels]
  exact ⟨t,u⟩

private theorem common_goal {k m b z : Nat} {ps : List Nat}
    (t : Joint.goal 26 67108863 8 (23-k-m) b z 4 ps)
    (total : b ≤ 9-k) (positive : z ≤ 9-k)
    (eq : maskList k m = ps) : tight k m :=
  pair_of_goals (Joint.expand t (by omega) positive (Nat.le_refl _))
    (Joint.expand t total positive (by decide)) eq

theorem pair_1_0 : tight 1 0 :=
  pair_of_goals Joint.Witness.c92
    (Joint.reuse Nine.Certificate.c558 (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem pair_1_1 : tight 1 1 :=
  common_goal Joint.TightProof.c413 (by decide) (by decide) (by decide +kernel)

theorem pair_1_2 : tight 1 2 :=
  common_goal Joint.TightProof.c842 (by decide) (by decide) (by decide +kernel)

theorem pair_1_3 : tight 1 3 :=
  common_goal Joint.TightProof.c1102 (by decide) (by decide) (by decide +kernel)

theorem pair_1_4 : tight 1 4 :=
  common_goal Joint.TightProof.c1175 (by decide) (by decide) (by decide +kernel)

theorem pair_1_5 : tight 1 5 :=
  common_goal Joint.TightProof.c1200 (by decide) (by decide) (by decide +kernel)

theorem pair_1_6 : tight 1 6 :=
  common_goal Joint.TightProof.c1199 (by decide) (by decide) (by decide +kernel)

theorem pair_1_7 : tight 1 7 :=
  common_goal Joint.TightProof.c1198 (by decide) (by decide) (by decide +kernel)

theorem pair_1_8 : tight 1 8 :=
  common_goal Joint.TightProof.c1229 (by decide) (by decide) (by decide +kernel)

theorem pair_1_9 : tight 1 9 :=
  common_goal Joint.TightProof.c1246 (by decide) (by decide) (by decide +kernel)

theorem pair_1_10 : tight 1 10 :=
  common_goal Joint.TightProof.c1253 (by decide) (by decide) (by decide +kernel)

theorem pair_1_11 : tight 1 11 :=
  common_goal Joint.TightProof.c1256 (by decide) (by decide) (by decide +kernel)

theorem pair_1_12 : tight 1 12 :=
  common_goal Joint.TightProof.p759 (by decide) (by decide) (by decide +kernel)

theorem pair_1_13 : tight 1 13 :=
  common_goal Joint.TightProof.p760 (by decide) (by decide) (by decide +kernel)

private theorem tight_1 {m : Nat} (bound : m+2*1 < 16) : tight 1 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_1_0
  · exact pair_1_1
  · exact pair_1_2
  · exact pair_1_3
  · exact pair_1_4
  · exact pair_1_5
  · exact pair_1_6
  · exact pair_1_7
  · exact pair_1_8
  · exact pair_1_9
  · exact pair_1_10
  · exact pair_1_11
  · exact pair_1_12
  · exact pair_1_13

theorem pair_2_0 : tight 2 0 :=
  pair_of_goals Joint.Witness.c91
    (Joint.reuse Nine.Certificate.c557 (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem pair_2_1 : tight 2 1 :=
  common_goal Joint.TightProof.c1631 (by decide) (by decide) (by decide +kernel)

theorem pair_2_2 : tight 2 2 :=
  common_goal Joint.TightProof.c2014 (by decide) (by decide) (by decide +kernel)

theorem pair_2_3 : tight 2 3 :=
  common_goal Joint.TightProof.c2282 (by decide) (by decide) (by decide +kernel)

theorem pair_2_4 : tight 2 4 :=
  common_goal Joint.TightProof.c2379 (by decide) (by decide) (by decide +kernel)

theorem pair_2_5 : tight 2 5 :=
  common_goal Joint.TightProof.c2411 (by decide) (by decide) (by decide +kernel)

theorem pair_2_6 : tight 2 6 :=
  common_goal Joint.TightProof.c2435 (by decide) (by decide) (by decide +kernel)

theorem pair_2_7 : tight 2 7 :=
  common_goal Joint.TightProof.c2458 (by decide) (by decide) (by decide +kernel)

theorem pair_2_8 : tight 2 8 :=
  common_goal Joint.TightProof.c2471 (by decide) (by decide) (by decide +kernel)

theorem pair_2_9 : tight 2 9 :=
  common_goal Joint.TightProof.c2479 (by decide) (by decide) (by decide +kernel)

theorem pair_2_10 : tight 2 10 :=
  common_goal Joint.TightProof.c2480 (by decide) (by decide) (by decide +kernel)

theorem pair_2_11 : tight 2 11 :=
  common_goal Joint.TightProof.p1516 (by decide) (by decide) (by decide +kernel)

private theorem tight_2 {m : Nat} (bound : m+2*2 < 16) : tight 2 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_2_0
  · exact pair_2_1
  · exact pair_2_2
  · exact pair_2_3
  · exact pair_2_4
  · exact pair_2_5
  · exact pair_2_6
  · exact pair_2_7
  · exact pair_2_8
  · exact pair_2_9
  · exact pair_2_10
  · exact pair_2_11

theorem pair_3_0 : tight 3 0 :=
  pair_of_goals Joint.Witness.c90
    (Joint.reuse Nine.Certificate.c556 (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem pair_3_1 : tight 3 1 :=
  common_goal Joint.TightProof.c2798 (by decide) (by decide) (by decide +kernel)

theorem pair_3_2 : tight 3 2 :=
  common_goal Joint.TightProof.c3008 (by decide) (by decide) (by decide +kernel)

theorem pair_3_3 : tight 3 3 :=
  common_goal Joint.TightProof.c3161 (by decide) (by decide) (by decide +kernel)

theorem pair_3_4 : tight 3 4 :=
  common_goal Joint.TightProof.c3167 (by decide) (by decide) (by decide +kernel)

theorem pair_3_5 : tight 3 5 :=
  common_goal Joint.TightProof.c3205 (by decide) (by decide) (by decide +kernel)

theorem pair_3_6 : tight 3 6 :=
  common_goal Joint.TightProof.c3223 (by decide) (by decide) (by decide +kernel)

theorem pair_3_7 : tight 3 7 :=
  common_goal Joint.TightProof.c3230 (by decide) (by decide) (by decide +kernel)

theorem pair_3_8 : tight 3 8 :=
  common_goal Joint.TightProof.c3233 (by decide) (by decide) (by decide +kernel)

theorem pair_3_9 : tight 3 9 :=
  common_goal Joint.TightProof.p1997 (by decide) (by decide) (by decide +kernel)

private theorem tight_3 {m : Nat} (bound : m+2*3 < 16) : tight 3 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_3_0
  · exact pair_3_1
  · exact pair_3_2
  · exact pair_3_3
  · exact pair_3_4
  · exact pair_3_5
  · exact pair_3_6
  · exact pair_3_7
  · exact pair_3_8
  · exact pair_3_9

theorem pair_4_0 : tight 4 0 :=
  pair_of_goals Joint.Witness.c89
    (Joint.reuse Nine.Certificate.c555 (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem pair_4_1 : tight 4 1 :=
  common_goal Joint.TightProof.c3427 (by decide) (by decide) (by decide +kernel)

theorem pair_4_2 : tight 4 2 :=
  common_goal Joint.TightProof.c3570 (by decide) (by decide) (by decide +kernel)

theorem pair_4_3 : tight 4 3 :=
  common_goal Joint.TightProof.c3623 (by decide) (by decide) (by decide +kernel)

theorem pair_4_4 : tight 4 4 :=
  common_goal Joint.TightProof.c3655 (by decide) (by decide) (by decide +kernel)

theorem pair_4_5 : tight 4 5 :=
  common_goal Joint.TightProof.c3675 (by decide) (by decide) (by decide +kernel)

theorem pair_4_6 : tight 4 6 :=
  common_goal Joint.TightProof.c3686 (by decide) (by decide) (by decide +kernel)

theorem pair_4_7 : tight 4 7 :=
  common_goal Joint.TightProof.c3687 (by decide) (by decide) (by decide +kernel)

private theorem tight_4 {m : Nat} (bound : m+2*4 < 16) : tight 4 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_4_0
  · exact pair_4_1
  · exact pair_4_2
  · exact pair_4_3
  · exact pair_4_4
  · exact pair_4_5
  · exact pair_4_6
  · exact pair_4_7

theorem pair_5_0 : tight 5 0 :=
  pair_of_goals Joint.Witness.c88
    (Joint.reuse Nine.Certificate.c554 (by decide) (by decide) (by decide))
    (by decide +kernel)

theorem pair_5_1 : tight 5 1 :=
  common_goal Joint.TightProof.c3805 (by decide) (by decide) (by decide +kernel)

theorem pair_5_2 : tight 5 2 :=
  common_goal Joint.TightProof.c3876 (by decide) (by decide) (by decide +kernel)

theorem pair_5_3 : tight 5 3 :=
  common_goal Joint.TightProof.c3905 (by decide) (by decide) (by decide +kernel)

theorem pair_5_4 : tight 5 4 :=
  common_goal Joint.TightProof.c3917 (by decide) (by decide) (by decide +kernel)

theorem pair_5_5 : tight 5 5 :=
  common_goal Joint.TightProof.c3920 (by decide) (by decide) (by decide +kernel)

private theorem tight_5 {m : Nat} (bound : m+2*5 < 16) : tight 5 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_5_0
  · exact pair_5_1
  · exact pair_5_2
  · exact pair_5_3
  · exact pair_5_4
  · exact pair_5_5

theorem pair_6_0 : tight 6 0 :=
  common_goal Joint.TightProof.c4011 (by decide) (by decide) (by decide +kernel)

theorem pair_6_1 : tight 6 1 :=
  common_goal Joint.TightProof.c4062 (by decide) (by decide) (by decide +kernel)

theorem pair_6_2 : tight 6 2 :=
  common_goal Joint.TightProof.c4079 (by decide) (by decide) (by decide +kernel)

theorem pair_6_3 : tight 6 3 :=
  common_goal Joint.TightProof.c4089 (by decide) (by decide) (by decide +kernel)

private theorem tight_6 {m : Nat} (bound : m+2*6 < 16) : tight 6 m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · exact pair_6_0
  · exact pair_6_1
  · exact pair_6_2
  · exact pair_6_3

theorem pair_7_0 : tight 7 0 :=
  common_goal Joint.TightProof.c4120 (by decide) (by decide) (by decide +kernel)

theorem pair_7_1 : tight 7 1 :=
  common_goal Joint.TightProof.c4140 (by decide) (by decide) (by decide +kernel)

private theorem tight_7 {m : Nat} (bound : m+2*7 < 16) : tight 7 m := by
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact pair_7_0
  · exact pair_7_1

theorem both {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) : tight k m := by
  rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tight_1 bound
  · exact tight_2 bound
  · exact tight_3 bound
  · exact tight_4 bound
  · exact tight_5 bound
  · exact tight_6 bound
  · exact tight_7 bound

theorem row_four {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) :
    JointTree 4 (10-k) (9-k) (3*8-1-k-m)
      (Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))) :=
  (both hk le bound).1

theorem row_five {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) :
    JointTree 5 (9-k) (9-k) (3*8-1-k-m)
      (Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))) :=
  (both hk le bound).2

#print axioms both
#print axioms row_four
#print axioms row_five

end HHW.Budget.PathSeed
