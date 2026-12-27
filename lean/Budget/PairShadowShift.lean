import Budget.PairShadowCycles
import Leu

/-!
# Exact heights for five-cycles on the shifted diagonal

Using the established ordinary equality at 3k+2 items and k defectives
gives a family of exact costs for every large-query budget.
-/

namespace HHW.Budget.Shadow.Cycles

variable {b h k : Nat} {U : List Nat} {cs : List Cycle}

/-- At the first seven shifted indices the projected instance costs
    exactly m-2. This determines the height even at budget zero. -/
theorem shifted_iff (f : Fits U cs) (size : U.length = 3*k+2+2*cs.length)
    (pos : 1 ≤ k) (small : k ≤ 7) :
    Can b h U (k+2*cs.length) cs ↔ 3*k+2*cs.length ≤ h := by
  constructor
  · intro t
    have sol := (lower f (by omega) (by omega) t).2
    rw [show U.length-2*cs.length = 3*k+2 by omega,Nat.add_sub_cancel] at sol
    have cost := M_le_iff.mpr sol.forget
    rw [(Leu.shifted_iff k pos).mpr small] at cost
    omega
  · intro le
    have sol : Solvable 0 (U.length-2*cs.length) (k+2*cs.length-2*cs.length) (3*k) := by
      apply ((last_one 0).exact_iff (by omega) (by omega)).mpr
      omega
    have t := near_top f (by omega) (by omega) (by omega) (sol.weaken (Nat.zero_le b))
    exact Tree.lift t (by omega)

/-- Labels zero through four in cyclic order. -/
def pentagon : Cycle := ⟨0,1,2,3,4⟩

private theorem fit_ten : Fits (List.range 10) [pentagon] :=
  ⟨List.nodup_range,by decide,by decide⟩

private theorem triple_iff {d : Nat} :
    Solve b h (List.range 10) d pentagon.triples ↔ Can b h (List.range 10) d [pentagon] := by
  constructor
  · intro t
    apply Tree.mono t
    rintro X ⟨val,hit⟩
    exact ⟨val.1,val.2.1,val.2.2.1,Cycle.hit_iff.mp (hit _ (.head _))⟩
  · intro t
    apply Tree.mono t
    rintro X ⟨nd,sub,len,all⟩
    refine ⟨⟨nd,sub,len,by simp⟩,?_⟩
    intro C m
    have eq := List.mem_singleton.mp m
    subst C
    exact Cycle.hit_iff.mpr all

theorem ten_four :
    Solve b h (List.range 10) 4 pentagon.triples ↔ 8 ≤ h :=
  triple_iff.trans (shifted_iff (k := 2) fit_ten rfl (by decide) (by decide))

theorem ten_four_plain :
    Lower.Solve h (List.range 10) 4 pentagon.triples ↔ 8 ≤ h :=
  ⟨fun t => ten_four.mp (Tree.of_plain t),fun le => Tree.forget ((ten_four (b:=0)).mpr le)⟩

theorem ten_counts :
    Lower.count (List.range 10) 4 pentagon.triples = 105 ∧
    Lower.count (List.range 10) 2 pentagon.triples = 5 ∧
    Lower.count (List.range 10) 3 pentagon.triples = 35 := by
  decide

theorem ten_three :
    Solve b h (List.range 10) 3 pentagon.triples ↔ 6 ≤ h := by
  constructor
  · intro t
    apply Nat.le_of_not_gt
    intro short
    have count := Lower.count_le List.nodup_range (Tree.forget (Tree.lift t (show h ≤ 5 by omega)))
    rw [ten_counts.2.2] at count
    exact (by decide : ¬ 35 ≤ 2^5) count
  · intro le
    apply triple_iff.mpr
    apply Tree.weaken _ (Nat.zero_le b)
    apply (exact_iff fit_ten (last_one 0) (by decide) (by decide)).mpr
    change 6 ≤ h
    exact le

#print axioms shifted_iff
#print axioms ten_four_plain
#print axioms ten_counts
#print axioms ten_three

end HHW.Budget.Shadow.Cycles
