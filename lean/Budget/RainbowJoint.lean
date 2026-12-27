import Budget.RainbowJointSeats
import Budget.RainbowSaturation
import Budget.RainbowPath

/-!
# Simultaneous slack in the early and terminal supporting lines

For common slope q+2, the two excesses cannot sum to at most q-3.
If the first excess is zero, regularity improves this to q-2.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours Independent)

variable {n d g h q p a b k : Nat} {L A F X : Labels} {C B : Groups}

theorem Critical.joint (s : Critical n d h) (hg : 1 ≤ g) (sz : n=d+g)
    (room : a+b+2 ≤ q) (width : p+a+b+3 ≤ 2*q ∨ (a=0 ∧ p+b+2 ≤ 2*q))
    (f : Start s.G n g q a L A C) (l : Isolated n (g-1) s.K A X [])
    (t : EndGroups s.K A X C.flatten F B (g-1) p b k) : False := by
  have stable : Independent s.G A := fun _ m _ u e => l.labels _ m _ u (s.old _ _ e)
  have paid := t.paid
  have width' := f.width.more (nodup_split f.early.clean).2.1 F
  have inc : L++(dropSet F C).flatten ⊆ L++C.flatten :=
    fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun k => dropSet_sub _ _ k))
  have retain : A ⊆ L++(dropSet F C).flatten := by
    intro v vm
    rcases List.mem_append.mp (f.retain vm) with u | u
    · exact List.mem_append_left _ u
    exact List.mem_append_right _ (dropSet_mem.mpr ⟨u,fun vf => l.nd.2.2 _ vm (t.outside vf)⟩)
  have cover : L++(dropSet F C).flatten ⊆ A++B.flatten := by
    intro v m
    have no : v ∉ F := by
      rcases List.mem_append.mp m with u | u
      · exact fun vf => (nodup_split f.early.clean).2.2 _ u (t.chosen vf)
      exact (dropSet_mem.mp u).2
    rcases List.mem_append.mp (l.partition.symm.subset (f.first (inc m))) with u | u
    · exact List.mem_append_left _ u
    exact List.mem_append_right _ (t.retain (mem_minus.mpr ⟨u,no⟩))
  have early : Initial s.G L (dropSet F C) := by
    refine ⟨dropSet_clean f.early.clean F,?_,f.early.loopless,f.early.labels,
      dropSet_apart (fun _ i _ j ne _ u _ _ v _ => f.early.apart _ i _ j ne _ u _ v)⟩
    intro I m
    have := width'.lower _ m
    omega
  have complete := dropSet_complete f.complete F
  have live : ∀ y ∈ (dropSet F C).flatten, 1 ≤ (contacts s.G L y).length :=
    fun _ m => f.live _ (dropSet_sub _ _ m)
  by_cases spare : Spare F k b
  · unfold Spare at spare
    have seats : Seats s.G L A (dropSet F C) B := by
      refine ⟨early,s.simpleG,complete,live,stable,cover,
        (l.nd.2.2.subset (List.Subset.refl _) t.flat).nd l.nd.1 t.nodup,?_,?_,?_,?_⟩
      · intro H h v vh ve u m edge
        rcases List.mem_append.mp (cover m) with x | y
        · exact .inl x
        obtain ⟨J,j,uj⟩ := List.mem_flatten.mp y
        by_cases eq : H=J
        · exact .inr (eq.symm ▸ uj)
        exact False.elim ((t.apart _ h _ j eq _ vh _ uj (s.old _ _ edge)).1 (dropSet_sub _ _ ve))
      · intro v vm ve
        have nd : (contacts s.G A v).Nodup := List.Pairwise.filter _ (s.simpleG v)
        have sub : contacts s.G A v ⊆ contacts s.K A v := fun _ m =>
          mem_contacts.mpr ⟨s.old _ _ (mem_contacts.mp m).1,(mem_contacts.mp m).2⟩
        exact Nat.le_trans (nd.length_le_of_subset sub) (Nat.le_of_not_gt
          (fun high => (t.upper _ vm high).1 (dropSet_sub _ _ ve)))
      · intro I i J j ne H m
        have := width'.sum _ i _ j ne
        have := t.small _ m
        omega
      intro I i J j ne H m eq
      have := width'.sum _ i _ j ne
      have := t.small _ m
      exact dropSet_personal (f.regular (by omega)) F _ i
    have le := seats.length
    rw [dropSet_length,f.size,t.length] at le
    omega
  have late := t.scene l spare
  have align := Alignment.of_late early late s.simpleG complete live cover s.old
  have merge : ∀ H ∈ B, Merge s.G L A (dropSet F C) H := by
    intro H m
    have small := t.small _ m
    apply align.merge m
    · intro I i J j ne
      have := width'.sum _ i _ j ne
      omega
    intro I i J j ne eq
    have := width'.sum _ i _ j ne
    exact dropSet_personal (f.regular (by omega)) F _ j
  obtain ⟨data⟩ := s.bridge hg sz l early late (inc.trans f.first) retain cover t.flat f.len
    ((dropSet_length F C).trans f.size) t.length complete merge
  exact data.impossible

theorem no_joint (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (_hp : 3 ≤ p) (eq : a+b+2 ≤ q) (ep : b+2 ≤ p)
    (width : p+a+b+3 ≤ 2*q ∨ (a=0 ∧ p+b+2 ≤ 2*q))
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2+a))
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2)+b))
    (s : Solvable n d h) : False := by
  obtain ⟨path⟩ := critical hd (by omega) s
  obtain ⟨A,X,l,len⟩ := path.late_isolated hg sz
  have stable : Independent path.G A :=
    fun _ m _ u e => l.labels _ m _ u (path.old _ _ e)
  obtain ⟨L,C,f⟩ := path.start hd hg sz hq (by omega : a+2 ≤ q) ecap l.left stable
  have late := path.late
  obtain ⟨F,B,k,t⟩ := l.finish path.simpleK ep (by rw [len]; omega) C.flatten
  exact path.joint hg sz eq width f l t

#print axioms no_joint

end HHW.ExactPairs.Rainbow
