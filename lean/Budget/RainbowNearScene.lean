import Budget.RainbowNearPartition
import Budget.RainbowBroadScene

/-!
# Near equality in the incidence and mark counts

The excess budget can cover at most one vertex with three or more
contacts. Spending the entire budget inside the complement leaves
exactly the original one-or-two contact rule.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (degree total)

variable {n r q : Nat} {G : Graph.Edges} {L X T : Labels} {N : Neighbors} {C : Groups}

private theorem contact_excess (live : ∀ x ∈ X, 1 ≤ (N x).length) :
    2*X.length + (X.filter (fun y => decide (2 < (N y).length))).length ≤
      total X (fun x => (N x).length) + (priv N X).length := by
  induction X with
  | nil => simp [total,priv]
  | cons x X ih =>
    have low := ih (fun y m => live _ (.tail _ m))
    have pos := live x (.head _)
    have sum : total (x::X) (fun y => (N y).length) =
        (N x).length + total X (fun y => (N y).length) := rfl
    rw [sum,List.length_cons]
    by_cases one : (N x).length=1 <;> by_cases big : 2 < (N x).length <;>
      simp [priv,big,one] at low ⊢ <;> omega

theorem Isolated.nearby (s : Isolated n r G L X T)
    (cap : 2*G.length + 2*T.length + r*(q*(q+1)) ≤ 2*(X.length*(q+2))+2) :
    Near.NearBy G X r q ∧
    (∀ u ∈ X, ∀ v ∈ X, 2 < (contacts G L u).length →
      2 < (contacts G L v).length → u=v) ∧
    (Near.Spent G X r q →
      (∀ y ∈ X, (contacts G L y).length ≤ 2) ∧
      (priv (contacts G L) X).length = T.length ∧ T ⊆ priv (contacts G L) X ∧
      2*G.length + 2*T.length + r*(q*(q+1)) = 2*(X.length*(q+2))+2) := by
  obtain ⟨_,nx,dis⟩ := s.nd
  have pnd : (priv (contacts G L) X).Nodup := List.Pairwise.filter _ nx
  have short := pnd.length_le_of_subset s.marked
  have tur := Graph.turan s.loopless nx s.inside q
  have inc := Graph.incidence s.loopless nx dis.symm
  let Y := X.filter (fun y => decide (2 < (contacts G L y).length))
  have low : 2*X.length + Y.length ≤
      total X (degree G L) + (priv (contacts G L) X).length :=
    contact_excess (N:=contacts G L) (fun _ m => s.live m)
  have mem (y : Nat) (m : y ∈ X) (hi : 2 < (contacts G L y).length) : y ∈ Y :=
    List.mem_filter.mpr ⟨m,decide_eq_true hi⟩
  rw [Nat.mul_add X.length q 2] at cap ⊢
  refine ⟨by unfold Near.NearBy; omega,?_,?_⟩
  · intro u um v vm big big'
    apply Classical.byContradiction
    intro ne
    have := Near.two_distinct (mem _ um big) (mem _ vm big') ne
    omega
  intro spent
  unfold Near.Spent at spent
  refine ⟨?_,by omega,filled pnd s.marked (by omega),by omega⟩
  intro y m
  apply Nat.le_of_not_gt
  intro hi
  have := List.length_pos_of_mem (mem _ m hi)
  omega

theorem Isolated.scene_of_contacts (s : Isolated n r G L X T)
    (flat : C.flatten.Perm X) (many : ∀ I ∈ C, 2 ≤ I.length)
    (apart : Near.Between G C) (upper : ∀ y ∈ X, (contacts G L y).length ≤ 2) :
    Scene G (contacts G L) L C := by
  have part := (List.Perm.append_left L flat).trans s.partition
  refine ⟨⟨part.nodup_iff.mpr List.nodup_range,many,?_⟩,s.loopless,s.labels,?_,?_,apart⟩
  · intro y m
    have lo := s.live (flat.subset m)
    have hi := upper _ (flat.subset m)
    cases eq : contacts G L y with
    | nil => simp [eq] at lo
    | cons u l =>
      cases l with
      | nil => exact .inl ⟨u,rfl⟩
      | cons v l =>
        rw [eq,List.length_cons,List.length_cons] at hi
        have := List.length_eq_zero_iff.mp (show l.length=0 by omega)
        exact .inr ⟨u,v,by rw [this]⟩
  · exact fun _ _ _ m => (mem_contacts.mp m).2
  exact fun _ _ _ m h => mem_contacts.mpr ⟨h,m⟩

#print axioms Isolated.nearby
#print axioms Isolated.scene_of_contacts

end HHW.ExactPairs.Rainbow
