import Budget.RainbowTuranGeneral
import Budget.RainbowExtract

/-!
# Equality for any integer supporting line of slope at least four

The initial and terminal graphs can use different supporting lines.
All incidence counts below concern the neighbors in the distinguished
independent set, as opposed to edges within its complement.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (degree total)

variable {n r q : Nat} {G : Graph.Edges} {L X T : Labels} {N : Neighbors}

private theorem contact_count (live : ∀ x ∈ X, 1 ≤ (N x).length) :
    2*X.length ≤ total X (fun x => (N x).length) + (priv N X).length ∧
    (total X (fun x => (N x).length) + (priv N X).length ≤ 2*X.length →
      ∀ x ∈ X, (N x).length ≤ 2) := by
  induction X with
  | nil => simp [total,priv]
  | cons x X ih =>
    obtain ⟨low,eq⟩ := ih (fun y ym => live y (.tail _ ym))
    have pos := live x (.head _)
    have sum : total (x::X) (fun y => (N y).length) =
        (N x).length + total X (fun y => (N y).length) := rfl
    rw [sum,List.length_cons]
    have cnt : (priv N (x::X)).length =
        (priv N X).length + (if (N x).length = 1 then 1 else 0) := by
      by_cases one : (N x).length = 1 <;> simp [priv,one]
    rw [cnt]
    constructor
    · split <;> omega
    · intro small y m
      rcases List.mem_cons.mp m with rfl | ym
      · split at small <;> omega
      · exact eq (by split at small <;> omega) _ ym

theorem Isolated.tight_at (s : Isolated n r G L X T)
    (cap : 2*G.length + 2*T.length + r*(q*(q+1)) ≤ 2*(X.length*(q+2))) :
    total X (degree G X) + r*(q*(q+1)) = X.length*q+X.length*q ∧
    (∀ y ∈ X, (contacts G L y).length ≤ 2) ∧
    (priv (contacts G L) X).length = T.length ∧
    T ⊆ priv (contacts G L) X ∧
    2*G.length + 2*T.length + r*(q*(q+1)) = 2*(X.length*(q+2)) := by
  obtain ⟨_,nx,dis⟩ := s.nd
  have pnd : (priv (contacts G L) X).Nodup := List.Pairwise.filter _ nx
  have short := pnd.length_le_of_subset s.marked
  have tur := Graph.turan s.loopless nx s.inside q
  have inc := Graph.incidence s.loopless nx dis.symm
  obtain ⟨low,eq⟩ := contact_count (N := contacts G L) (fun _ m => s.live m)
  change 2*X.length ≤ total X (degree G L) + _ at low
  rw [Nat.mul_add X.length q 2] at cap ⊢
  exact ⟨by omega,eq (by change total X (degree G L) + _ ≤ _; omega),by omega,
    filled pnd s.marked (by omega),by omega⟩

private theorem classify {A : Labels} (pos : 1 ≤ A.length) (le : A.length ≤ 2) :
    (∃ u, A=[u]) ∨ ∃ u v, A=[u,v] := by
  cases A with
  | nil => simp at pos
  | cons u A =>
    cases A with
    | nil => exact .inl ⟨u,rfl⟩
    | cons v A =>
      rw [List.length_cons,List.length_cons] at le
      have := List.length_eq_zero_iff.mp (show A.length = 0 by omega)
      exact .inr ⟨u,v,by rw [this]⟩

theorem Isolated.scene_at (s : Isolated n r G L X T)
    (simple : ∀ u, (Graph.neighbours u G).Nodup) (hq : 2 ≤ q)
    (cap : 2*G.length + 2*T.length + r*(q*(q+1)) ≤ 2*(X.length*(q+2))) :
    ∃ C, Scene G (contacts G L) L C ∧ (L++C.flatten).Perm (List.range n) ∧
      C.length = r ∧ (∀ H ∈ C, q ≤ H.length ∧ H.length ≤ q+1) ∧
      (∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u G) ∧
      count (contacts G L) C = T.length ∧ T ⊆ priv (contacts G L) C.flatten ∧
      2*G.length + 2*T.length + r*(q*(q+1)) = 2*(X.length*(q+2)) := by
  obtain ⟨tight,upper,num,all,full⟩ := s.tight_at cap
  obtain ⟨C,flat,len,many,complete,apart⟩ :=
    turan_general hq s.loopless simple s.nd.2.1 s.inside tight
  have part := (List.Perm.append_left L flat).trans s.partition
  have pv : (priv (contacts G L) C.flatten).Perm (priv (contacts G L) X) :=
    List.Perm.filter _ flat
  refine ⟨C,?_,part,len,many,complete,pv.length_eq.trans num,
    all.trans pv.symm.subset,full⟩
  refine ⟨⟨part.nodup_iff.mpr List.nodup_range,fun _ m => Nat.le_trans hq (many _ m).1,?_⟩,
    s.loopless,s.labels,?_,?_,apart⟩
  · exact fun _ m => classify (s.live (flat.subset m)) (upper _ (flat.subset m))
  · exact fun _ _ _ m => (mem_contacts.mp m).2
  · exact fun _ _ _ m h => mem_contacts.mpr ⟨h,m⟩

#print axioms Isolated.scene_at

end HHW.ExactPairs.Rainbow
