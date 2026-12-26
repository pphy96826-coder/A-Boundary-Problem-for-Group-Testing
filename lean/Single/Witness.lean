import Single.Local
import Single.Delete

namespace HHW.Single
open Lower

variable {d n s : Nat}

private theorem in_rest (hd : 1 ≤ d) {A : List Nat}
    (ok : ∀ i ∈ A, 1 ≤ i ∧ i ≤ 6) :
    A ⊆ (List.range (B d+5)).erase 0 := by
  have bd := (B_bounds hd).1
  intro i hi
  have := ok i hi
  exact List.nodup_range.mem_erase_iff.mpr ⟨by omega,List.mem_range.mpr (by omega)⟩

private theorem remaining (hd : 1 ≤ d) {A : List Nat}
    (nd : A.Nodup) (ok : ∀ i ∈ A, 1 ≤ i ∧ i ≤ 6)
    (tree : Solve (B d-1) ((List.range (B d+5)).erase 0) d [A]) :
    H A.length (B d+4) d ≤ B d-1 := by
  have t := (H_labels (List.nodup_range.erase _) nd (in_rest hd ok)).mpr tree
  rw [List.length_erase_of_mem (List.mem_range.mpr (by omega : 0 < B d+5)),
      List.length_range,show B d+5-1 = B d+4 by omega] at t
  exact t

theorem cross_bound (hd : 1 ≤ d) (cross : Prefix d [0,3,4]) :
    H 4 (B d+4) d ≤ B d-1 := by
  have t := Delete.two_pools (x := 0) (A := [3,4]) (B := [1,2]) (F := [])
    List.nodup_range (List.mem_range.mpr (by omega : 0 < B d+5))
    (in_rest hd (by decide)) (in_rest hd (by decide))
    ⟨3,by decide⟩ ⟨1,by decide⟩ cross
  exact remaining hd (by decide) (by decide) t

theorem outside_bound (hd : 1 ≤ d) {A : List Nat}
    (nd : A.Nodup) (ok : ∀ i ∈ A, 1 ≤ i ∧ i ≤ 6) (four : Prefix d A) :
    H A.length (B d+4) d ≤ B d-1 := by
  have yes : Solve (B d) (List.range (B d+5)) (d+1) [[0,1], A] := by
    apply weakenSolve (List.Subset.refl _) _ four
    intro p hp
    rcases List.mem_cons.mp hp with rfl | tail
    · exact ⟨_,.tail _ List.mem_cons_self,List.Subset.refl _⟩
    · rw [List.mem_singleton.mp tail]
      exact ⟨[0,1],List.mem_cons_self,by decide⟩
  exact remaining hd nd ok (delete_pair List.nodup_range
    (List.mem_range.mpr (by omega : 0 < B d+5))
    (List.mem_range.mpr (by omega : 1 < B d+5)) (by decide) yes)

/-- A two-item maximum first query at the preceding boundary rules
    out the third witness. The two others force a four-item bound. -/
theorem four_bound (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) (two : p d = 2) :
    H 4 (B d+4) d ≤ B d-1 := by
  rcases (local_iff hd large).mp small with cross | four | ⟨three,_⟩
  · exact cross_bound hd cross
  · exact outside_bound hd (by decide) (by decide) four
  · omega

/-- Consequently both the three- and four-item profiles are constant
    for four consecutive sizes. -/
theorem four_plateau (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (small : B (d+2) = B d+5) (two : p d = 2)
    (slo : 3 ≤ s) (shi : s ≤ 4) (lo : B d+1 ≤ n) (hi : n ≤ B d+4) :
    H s n d = B d-1 := by
  have lower := cost_after hd (by omega : 2 ≤ s)
  rw [if_neg (by omega)] at lower
  have := H_n_mono s d lo
  have := H_n_mono s d hi
  have := H_s_mono (B d+4) d shi
  have := four_bound hd large small two
  omega

#print axioms cross_bound
#print axioms outside_bound
#print axioms four_bound
#print axioms four_plateau

end HHW.Single
