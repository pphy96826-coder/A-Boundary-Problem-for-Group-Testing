import Scale43.KBase

/-!
Verify that the designated initial pools form isolated positive triples.
This check does not require any conditions on the order of labels inside
a pool or on the incidence structure of the remaining pools.
-/

namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

def exterior (n : Nat) (K : Pools) : List Nat :=
  avoid (List.range n) K.flatten

def checkK (n k d : Nat) (P : Pools) : Bool :=
  let K := P.take k
  let C := K.flatten
  decide (d < n) &&
  decide (k ≤ P.length) &&
  K.all (fun p => p.length == 3) &&
  C.all (fun x => decide (x < n)) &&
  decide C.Nodup &&
  (P.drop k).all (fun p => p.all (fun x => !(C.contains x)))

theorem lift_checked {n k d h : Nat} {P : Pools} (v : checkK n k d P = true)
    (s : Solve h (List.range n) d P) :
    State h k d (exterior n (P.take k)) (P.drop k) := by
  simp only [checkK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at v
  obtain ⟨⟨⟨⟨⟨dn,kp⟩,three⟩,bound⟩,nd⟩,dis⟩ := v
  let K := P.take k
  have sub : (exterior n K).Sublist (List.range n) := List.filter_sublist ..
  refine ⟨K,by simp [K,List.length_take,Nat.min_eq_left kp],
    List.nodup_append.mpr ⟨nd,List.nodup_range.sublist sub,?_⟩,three,?_,?_⟩
  · intro x xc y yo e
    have out : y ∉ K.flatten := of_decide_eq_true (List.mem_filter.mp yo).2
    exact out (e ▸ xc)
  · intro p hp x xc xp
    have good := List.contains_iff_mem.mpr xc
    exact Bool.false_ne_true ((dis p hp x xp).symm.trans good)
  · rw [show K ++ P.drop k = P from List.take_append_drop k P]
    have t := (parity_iff List.nodup_range (by simpa only [List.length_range] using dn : d < (List.range n).length)).mp s
    apply t.mono
    rintro Y ⟨ny,sy,ly,meet,par⟩
    refine ⟨ny,?_,ly,meet,par⟩
    intro i iy
    rcases List.mem_append.mp (sy iy) with m | m
    · exact List.mem_range.mpr (bound i m)
    · exact sub.subset m

#print axioms lift_checked
end HHW.Scale.Weighted
