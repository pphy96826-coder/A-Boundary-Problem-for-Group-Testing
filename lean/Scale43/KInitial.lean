import Scale43.KCount

namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

private theorem three_labels {p : List Nat} (len : p.length = 3) : ∃ a b c, p = [a,b,c] := by
  cases p with
  | nil => simp at len
  | cons a p =>
    cases p with
    | nil => simp at len
    | cons b p =>
      cases p with
      | nil => simp at len
      | cons c p =>
        have : p.length = 0 := by simpa using len
        exact ⟨a,b,c,by rw [List.length_eq_zero_iff.mp this]⟩

/-- Disjoint positive triples multiply the exterior counting series
    by 3X + 3X² + X³ each. -/
theorem F_triples {K : Pools} {U : List Nat} {R : Pools}
    (nd : (K.flatten ++ U).Nodup)
    (sizes : ∀ p ∈ K, p.length = 3) (sep : Apart K.flatten R) :
    F (K.flatten ++ U) (K ++ R) = Nat.repeat A K.length (F U R) := by
  induction K with
  | nil => simp only [List.flatten_nil, List.nil_append, List.length_nil, Nat.repeat.eq_1]
  | cons p K ih =>
    obtain ⟨a,b,c,rfl⟩ := three_labels (sizes p List.mem_cons_self)
    rw [List.flatten_cons,List.append_assoc] at nd
    rw [List.flatten_cons] at sep
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    have smaller := ih tail (fun p hp => sizes p (.tail _ hp))
      (fun p hp x hx => sep p hp x (List.mem_append.mpr (.inr hx)))
    have fresh : Apart [a,b,c] (K ++ R) := by
      intro q hq x hx
      rcases List.mem_append.mp hq with qk | qr
      · intro xq
        exact apart x hx x (List.mem_append.mpr (.inl (List.mem_flatten.mpr ⟨q,qk,xq⟩))) rfl
      · exact sep q qr x (List.mem_append.mpr (.inl hx))
    rw [List.flatten_cons,List.append_assoc,List.cons_append,List.length_cons,
      Nat.repeat.eq_2,← smaller]
    exact F_triple nd fresh

/-- Initial synchronized capacity at every height, without requiring
    the exact top layer to contain a negative answer. -/
theorem initial_bound {h k d : Nat} {U : List Nat} {R : Pools} (t : State h k d U R) :
    Nat.repeat A k (F U R) d ≤ 2^h := by
  obtain ⟨K,rfl,nd,sizes,sep,tree⟩ := t
  rw [← F_triples nd sizes sep]
  unfold F Components.joint
  apply total_le nd (List.Pairwise.filter _ List.nodup_range) tree
  intro j hj Y hy
  obtain ⟨le,parity⟩ := mem_levels.mp hj
  exact ⟨hy.1,hy.2.1,by rw [hy.2.2.1]; exact le,hy.2.2.2,
    by unfold Parity; rw [hy.2.2.1]; exact parity⟩

#print axioms initial_bound
end HHW.Scale.Weighted
