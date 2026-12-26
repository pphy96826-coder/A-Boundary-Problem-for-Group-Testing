import Budget.PairGroup

/-!
# The balanced construction for g < d ≤ 2g−1

There are g groups, of which d−g have three labels and all others two.
Keep a three-label group last. If there are two groups of size two, put
both first. Otherwise the first two group sizes are two and three.
-/

namespace HHW.ExactPairs

open Group

theorem through_two_upper {g d : Nat} (hg : 3 ≤ g) (hd : g+1 ≤ d) (hi : d ≤ 2*g-1) :
    Solvable (g+d) d (max ((g+d+3*d)/2-1+(d-g-1))
      (2*d+(d-g)+1+(if d=2*g-1 then 1 else 0))) := by
  by_cases last : d = 2*g-1
  · let xs := List.replicate (g-3) 2
    have s := grouped_sizes (a := 1) (b := 2) (z := 2) (xs := xs) (n := g+d) (d := d)
      (by unfold xs; rw [List.sum_replicate_nat]; omega)
      (by unfold xs; rw [List.length_replicate]; omega)
    have cost : mass xs = g-3 := by
      simp [mass,xs,List.map_replicate,List.sum_replicate_nat,tri]
    rw [cost,show tri 1 = 0 by rfl,show tri 2 = 1 by rfl] at s
    rw [if_pos last]
    exact s.lift (by omega)
  · let xs := List.replicate (2*g-d-2) 1 ++ List.replicate (d-g-1) 2
    have s := grouped_sizes (a := 1) (b := 1) (z := 2) (xs := xs) (n := g+d) (d := d)
      (by unfold xs; rw [List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat]; omega)
      (by unfold xs; rw [List.length_append,List.length_replicate,List.length_replicate]; omega)
    have cost : mass xs = d-g-1 := by
      simp [mass,xs,List.map_replicate,List.sum_append,List.sum_replicate_nat,tri]
    rw [cost,show tri 1 = 0 by rfl,show tri 2 = 1 by rfl] at s
    rw [if_neg last]
    exact s.lift (by omega)

#print axioms through_two_upper

end HHW.ExactPairs
