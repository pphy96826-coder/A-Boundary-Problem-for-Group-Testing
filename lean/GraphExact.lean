import PairGraph
import TwoGood
import ParityGraph

/-!
# Actual adaptive height of the thirteen-label separation example

The independence bound gives seven tests. A complete tripartite
subgraph on twelve labels forces eleven. The two roots 0 and 12
already span the positive graph, giving a matching strategy.
-/

namespace HHW.ParityGraph
open Lower

private theorem positive_pairs : PairGraph.PairsOn (List.range 13) nonedges := by
  intro p hp
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have ab := List.mem_range.mp (List.mem_filter.mp ha).1
  exact ⟨a,List.mem_range.mpr (Nat.lt_trans ab (List.mem_range.mp hb)),
    b,hb,Nat.ne_of_lt ab,rfl⟩

private theorem span : PairGraph.Spans (List.range 13) (PairGraph.edges nonedges) [0,12] := by
  intro x hx
  by_cases zero : x = 0
  · subst x
    exact ⟨0,by simp,.refl _⟩
  by_cases last : x = 12
  · subst x
    exact ⟨12,by simp,.refl _⟩
  have lim := List.mem_range.mp hx
  have pos : [x,12] ∈ nonedges := by
    apply List.mem_flatMap.mpr
    refine ⟨12,by decide,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
    have lt : x < 12 := by omega
    simp [lt,edge,zero]
  exact ⟨12,by simp,.step (.refl _) (by decide) hx (.inr pos)⟩

theorem eleven : Solve 11 (List.range 13) 11 nonedges := by
  apply (PairGraph.pools_iff positive_pairs (by decide :
    11 + 2 = (List.range 13).length)).mpr
  apply PairGraph.upper_from_roots List.nodup_range (by decide : [0,12].Nodup)
    (by decide) span (by decide)
  apply Tree.leaf
  rintro X Y ⟨_,_,lx,_⟩ ⟨_,_,ly,_⟩
  simp only [List.length_cons,List.length_nil] at lx ly
  rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : Y.length = 0)]

private theorem size : ∀ i ∈ List.range 12, ∀ j ∈ List.range 12, i ≠ j →
    (TwoGood.bad (List.range 13) i j).length = 11 := by decide +kernel

private theorem cross :
    TwoGood.Covers (List.range 13) (List.range 12) (fun i => i / 4)
      (Valid (List.range 13) 11 nonedges) := by
  intro i hi j hj diff
  change i / 4 ≠ j / 4 at diff
  have lt := List.mem_range.mp hi
  have lt' := List.mem_range.mp hj
  have nd : (TwoGood.bad (List.range 13) i j).Nodup := List.Pairwise.filter _ List.nodup_range
  refine ⟨nd,fun _ m => (TwoGood.mem_bad.mp m).1,size i hi j hj (by omega),?_⟩
  intro p hp
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ab,miss⟩ := List.mem_filter.mp ha
  have less := List.mem_range.mp ab
  have au := List.mem_range.mpr (Nat.lt_trans less (List.mem_range.mp hb))
  by_cases ax : a = i ∨ a = j
  · have bx : b ≠ i ∧ b ≠ j := by
      have no : ¬ (b < 12 ∧ a / 4 ≠ b / 4) := by
        rintro ⟨small,ne⟩
        simp [edge,small,ne] at miss
      omega
    exact ⟨b,TwoGood.mem_bad.mpr ⟨hb,bx⟩,by simp⟩
  · exact ⟨a,TwoGood.mem_bad.mpr ⟨au,by omega⟩,by simp⟩

theorem eleven_lower {h : Nat} (t : Solve h (List.range 13) 11 nonedges) : 11 ≤ h := by
  have three : TwoGood.ThreeColors (List.range 12) (fun i => i / 4) :=
    ⟨0,by decide,4,by decide,8,by decide,by decide⟩
  have b := TwoGood.lower_three t List.nodup_range (by decide) three cross
  simp only [List.length_range] at b
  omega

theorem exact_height :
    Solve 11 (List.range 13) 11 nonedges ∧
    (∀ h < 11, ¬ Solve h (List.range 13) 11 nonedges) :=
  ⟨eleven,fun _ small t => Nat.not_le_of_gt small (eleven_lower t)⟩

#print axioms exact_height

end HHW.ParityGraph
