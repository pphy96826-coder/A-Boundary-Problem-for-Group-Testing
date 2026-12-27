import Budget.RainbowBudget

/-!
# Equality in the incidence and independence bounds

The list T isolates one maximum independent set L by deletion.
A vertex outside L either has at least two neighbors in L, or
has just one and must occur in T. At equality T consists exactly
of those latter vertices, and all contact counts are one or two.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent Loopless neighbours degree total)

variable {n r x u v : Nat} {G : Graph.Edges} {L X T W : Labels} {N : Neighbors}

/-- A maximum independent set, its complement and an isolating list.
    The second independence bound applies to the complement alone. -/
structure Isolated (n r : Nat) (G : Graph.Edges) (L X T : Labels) : Prop where
  partition : (L++X).Perm (List.range n)
  size : L.length = r+1
  loopless : Loopless G
  labels : Independent G L
  marks : T ⊆ X
  maximum : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Independent G W → W.length ≤ r+1
  inside : ∀ W : Labels, W.Nodup → W ⊆ X → Independent G W → W.length ≤ r
  unique : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Independent G W →
    r+1 ≤ W.length → Avoid W T → W ⊆ L

/-- Actual neighbors of an outside vertex among the labels. -/
def contacts (G : Graph.Edges) (L : Labels) (y : Nat) :=
  (neighbours y G).filter (fun u => decide (u ∈ L))

theorem mem_contacts : u ∈ contacts G L v ↔ u ∈ neighbours v G ∧ u ∈ L := by
  simp [contacts]

theorem Isolated.nd (s : Isolated n r G L X T) : L.Nodup ∧ X.Nodup ∧ Avoid L X :=
  nodup_split (s.partition.nodup_iff.mpr List.nodup_range)

theorem Isolated.left (s : Isolated n r G L X T) : L ⊆ List.range n :=
  fun _ m => s.partition.subset (List.mem_append_left _ m)

theorem Isolated.right (s : Isolated n r G L X T) : X ⊆ List.range n :=
  fun _ m => s.partition.subset (List.mem_append_right _ m)

theorem Isolated.live (s : Isolated n r G L X T) (m : x ∈ X) :
    1 ≤ (contacts G L x).length := by
  obtain ⟨nl,_,dis⟩ := s.nd
  apply Nat.le_of_not_gt
  intro short
  have empty := List.length_eq_zero_iff.mp (show (contacts G L x).length=0 by omega)
  have free : ∀ i ∈ L, i ∉ neighbours x G := by
    intro i il ix
    have into : i ∈ contacts G L x := mem_contacts.mpr ⟨ix,il⟩
    rw [empty] at into
    contradiction
  have big := s.maximum (x::L) (List.nodup_cons.mpr ⟨dis.symm x m,nl⟩)
    (List.cons_subset.mpr ⟨s.right m,s.left⟩) (s.labels.cons s.loopless free)
  rw [List.length_cons,s.size] at big
  omega

theorem Isolated.marked (s : Isolated n r G L X T) :
    priv (contacts G L) X ⊆ T := by
  intro x m
  obtain ⟨xm,v,eq⟩ := mem_priv.mp m
  have vl := (mem_contacts.mp (show v ∈ contacts G L x by simp [eq])).2
  obtain ⟨nl,_,dis⟩ := s.nd
  have xl : x ∉ L := dis.symm x xm
  have sub : L.erase v ⊆ L := List.erase_subset
  have free : ∀ i ∈ L.erase v, i ∉ neighbours x G := by
    intro i im ix
    have hit : i ∈ contacts G L x := mem_contacts.mpr ⟨ix,sub im⟩
    rw [eq] at hit
    exact (nl.mem_erase_iff.mp im).1 (List.mem_singleton.mp hit)
  have ind := (s.labels.subset sub).cons s.loopless free
  have nd : (x :: L.erase v).Nodup :=
    List.nodup_cons.mpr ⟨fun m => xl (sub m),nl.erase _⟩
  have len : r+1 ≤ (x :: L.erase v).length := by
    rw [List.length_cons,List.length_erase_of_mem vl,s.size]
    omega
  apply Classical.byContradiction
  intro out
  have avoid : Avoid (x :: L.erase v) T := by
    intro y ym yt
    rcases List.mem_cons.mp ym with rfl | my
    · exact out yt
    · exact dis _ (sub my) (s.marks yt)
  exact xl (s.unique _ nd (List.cons_subset.mpr ⟨s.right xm,sub.trans s.left⟩)
    ind len avoid (.head _))

private theorem count_min (live : ∀ x ∈ X, 1 ≤ (N x).length) :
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

/-- If a sublist in the set sense is duplicate-free and as large as
    the host list, then the two have the same underlying labels. -/
theorem filled (nd : X.Nodup) (sub : X ⊆ T) (le : T.length ≤ X.length) : T ⊆ X := by
  intro y yt
  apply Classical.byContradiction
  intro out
  have too := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨yt,sub⟩)
  rw [List.length_cons] at too
  omega

/-- Equality in the combined bound forces equality separately in
    the induced Turán bound, the incidence count and the mark count. -/
theorem Isolated.tight (s : Isolated n r G L X T)
    (cap : 2*G.length + 2*T.length + 6*r ≤ 8*X.length) :
    total X (degree G X) + 6*r = 4*X.length ∧
    (∀ y ∈ X, (contacts G L y).length ≤ 2) ∧
    (priv (contacts G L) X).length = T.length ∧
    T ⊆ priv (contacts G L) X ∧ 2*G.length + 2*T.length + 6*r = 8*X.length := by
  obtain ⟨_,nx,dis⟩ := s.nd
  have pnd : (priv (contacts G L) X).Nodup := List.Pairwise.filter _ nx
  have short := pnd.length_le_of_subset s.marked
  have tur := Graph.turan s.loopless nx s.inside 2
  have inc := Graph.incidence s.loopless nx dis.symm
  obtain ⟨low,eq⟩ := count_min (N := contacts G L) (fun _ m => s.live m)
  change 2*X.length ≤ total X (degree G L) + _ at low
  exact ⟨by omega,eq (by change total X (degree G L) + _ ≤ _; omega),by omega,
    filled pnd s.marked (by omega),by omega⟩

#print axioms Isolated.tight

end HHW.ExactPairs.Rainbow
