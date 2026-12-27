import Budget.CapStep

/-!
# Shrinking a pool as large as the number of good items

The candidate predicate can be arbitrary on a fixed layer. Suppose q
contains g distinct items where g ≥ 2 is the good count. If the positive
branch of testing q is solvable in h tests, then all but at most one
i ∈ q can be removed from q while keeping both branches solvable in h
tests. The new negative branch uses singleton tests only.

No closure property of the predicate is needed, even under reordering
its list representation.
-/

namespace HHW.ShrinkPool
open Lower (Touch avoid)

variable {U W A B q p X Y : List Nat} {P : List Nat → Prop}
  {i j x y d h : Nat}

/-! ## Two disjoint rows of candidates -/

/-- All of W is defective except x. The only defective outside W is i. -/
private def Marks (W : List Nat) (i x : Nat) (X : List Nat) : Prop :=
  ∀ z, z ∈ X ↔ z = i ∨ (z ∈ W ∧ z ≠ x)

/-- Every label of A can be the unique good item of W with i defective. -/
private structure Row (P : List Nat → Prop) (W : List Nat) (i : Nat) (A : List Nat) :
    Prop where
  nodup : A.Nodup
  subset : A ⊆ W
  witness : ∀ x ∈ A, ∃ X, P X ∧ Marks W i x X

/-- A row either survives intact on the negative branch or loses
    at most one possible good label on the positive branch. -/
private theorem branch (row : Row P W i A) (p : List Nat) :
    Row (fun X => P X ∧ ¬ Touch p X) W i A ∨
    ∃ B, Row (fun X => P X ∧ Touch p X) W i B ∧ A.length ≤ B.length + 1 := by
  by_cases ip : i ∈ p
  · refine .inr ⟨A,⟨row.nodup,row.subset,?_⟩,by omega⟩
    intro x hx
    obtain ⟨X,px,m⟩ := row.witness x hx
    exact ⟨X,⟨px,i,(m i).mpr (.inl rfl),ip⟩,m⟩
  by_cases hit : Touch p W
  · obtain ⟨y,yw,yp⟩ := hit
    refine .inr ⟨A.erase y,⟨row.nodup.erase y,List.erase_subset.trans row.subset,?_⟩,?_⟩
    · intro x hx
      obtain ⟨xy,xa⟩ := row.nodup.mem_erase_iff.mp hx
      obtain ⟨X,px,m⟩ := row.witness x xa
      exact ⟨X,⟨px,y,(m y).mpr (.inr ⟨yw,xy.symm⟩),yp⟩,m⟩
    · by_cases ya : y ∈ A
      · rw [List.length_erase_of_mem ya]
        omega
      · rw [List.erase_of_not_mem ya]
        omega
  · refine .inl ⟨row.nodup,row.subset,?_⟩
    intro x hx
    obtain ⟨X,px,m⟩ := row.witness x hx
    refine ⟨X,⟨px,?_⟩,m⟩
    rintro ⟨z,zx,zp⟩
    rcases (m z).mp zx with rfl | ⟨zw,_⟩
    · contradiction
    · exact hit ⟨z,zw,zp⟩

/-- One row with k possible good labels needs k−1 tests. -/
private theorem single (t : Lower.Tree h P) (out : i ∉ W) (row : Row P W i A) :
    A.length ≤ h + 1 := by
  induction t generalizing A with
  | leaf one =>
    by_cases empty : A = []
    · simp [empty]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A empty
    obtain ⟨X,px,m⟩ := row.witness x hx
    have sub : A ⊆ [x] := by
      intro y hy
      by_cases yx : y = x
      · simp [yx]
      obtain ⟨Y,py,n⟩ := row.witness y hy
      have iy : y ∈ X := (m y).mpr (.inr ⟨row.subset hy,yx⟩)
      have yi := ((n y).mp ((one _ _ px py).mem_iff.mp iy)).resolve_right
        (fun u => u.2 rfl)
      exact False.elim (out (yi ▸ row.subset hy))
    have le : A.length ≤ 1 := row.nodup.length_le_of_subset sub
    omega
  | ask p _ _ no yes =>
    rcases branch row p with r | ⟨B,r,le⟩
    · have := no r
      omega
    · have := yes r
      omega

/-- Two rows with different outside defectives require at least the
    smaller of their sizes. Their positive branches can be followed
    simultaneously until a query is negative throughout one row. -/
private theorem joint (t : Lower.Tree h P) (out : i ∉ W) (out' : j ∉ W) (ne : i ≠ j)
    (ra : Row P W i A) (rb : Row P W j B) : A.length ≤ h ∨ B.length ≤ h := by
  induction t generalizing A B with
  | leaf one =>
    by_cases na : A = []
    · exact .inl (by simp [na])
    by_cases nb : B = []
    · exact .inr (by simp [nb])
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A na
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B nb
    obtain ⟨X,px,m⟩ := ra.witness x hx
    obtain ⟨Y,py,n⟩ := rb.witness y hy
    have iy := (one _ _ px py).mem_iff.mp ((m i).mpr (.inl rfl))
    exact False.elim (out (((n i).mp iy).resolve_left ne).1)
  | ask p no _ _ yes =>
    rcases branch ra p with r | ⟨A',r,le⟩
    · exact .inl (single no out r)
    rcases branch rb p with s | ⟨B',s,le'⟩
    · exact .inr (single no out' s)
    have := yes r s
    omega

/-! ## Elementary facts about the labels outside q -/

private theorem contained (nx : X.Nodup) (ny : Y.Nodup)
    (len : X.length = Y.length) (sub : X ⊆ Y) : X.Perm Y := by
  apply (List.perm_ext_iff_of_nodup nx ny).mpr
  intro z
  refine ⟨fun m => sub m,?_⟩
  intro zy
  by_cases zx : z ∈ X
  · exact zx
  · have le := (List.nodup_cons.mpr ⟨zx,nx⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨zy,sub⟩)
    rw [List.length_cons] at le
    omega

private theorem outside_mem : x ∈ avoid U q ↔ x ∈ U ∧ x ∉ q := by simp [avoid]

private theorem outside_len (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length+d = U.length) : (avoid U q).length = d := by
  have na : (q ++ avoid U q).Nodup :=
    List.nodup_append.mpr ⟨nq,List.Pairwise.filter _ nd,by
      rintro i iq j hj rfl
      exact (outside_mem.mp hj).2 iq⟩
  have per : (q ++ avoid U q).Perm U := by
    apply (List.perm_ext_iff_of_nodup na nd).mpr
    intro z
    rw [List.mem_append,outside_mem]
    exact ⟨fun h => h.elim (fun m => sub m) And.left,fun m =>
      if k : z ∈ q then .inl k else .inr ⟨m,k⟩⟩
  have len := per.length_eq
  rw [List.length_append] at len
  omega

private theorem marks_of_hole (nw : W.Nodup) (out : i ∉ W) (nx : X.Nodup)
    (len : X.length = W.length) (sub : X ⊆ i :: W) (xw : x ∈ W) (hole : x ∉ X) :
    Marks W i x X := by
  have per := contained (List.nodup_cons.mpr ⟨hole,nx⟩) (List.nodup_cons.mpr ⟨out,nw⟩)
    (by simp [len]) (List.cons_subset.mpr ⟨.tail _ xw,sub⟩)
  intro z
  by_cases zx : z = x
  · have xi : x ≠ i := fun e => out (e ▸ xw)
    simp [zx,hole,xi]
  · simpa [zx] using per.mem_iff (a := z)

private theorem neg_sub (nq : q.Nodup) (sub : X ⊆ U) (miss : ¬ Touch (q.erase i) X) :
    X ⊆ i :: avoid U q := by
  intro z zx
  by_cases zi : z = i
  · simp [zi]
  exact .tail _ (outside_mem.mpr ⟨sub zx,fun zq =>
    miss ⟨z,zx,nq.mem_erase_iff.mpr ⟨zi,zq⟩⟩⟩)

/-! ## A singleton scan for the new negative branch -/

/-- The same fixed singleton schedule works for every input. -/
private theorem scan (A : List Nat)
    (inj : ∀ X Y, P X → P Y → (∀ z ∈ A, z ∈ X ↔ z ∈ Y) → X.Perm Y) :
    Budget.CappedTree 1 0 A.length P := by
  induction A generalizing P with
  | nil => exact .leaf (fun X Y px py => inj X Y px py (by simp))
  | cons z A ih =>
    apply Budget.CappedTree.ask [z] (by simp) (Nat.le_refl 0) (.inl (by simp))
    · apply ih
      rintro X Y ⟨px,nx⟩ ⟨py,ny⟩ eq
      apply inj X Y px py
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ia
      · exact iff_of_false (by simpa [Touch] using nx) (by simpa [Touch] using ny)
      · exact eq i ia
    · apply ih
      rintro X Y ⟨px,nx⟩ ⟨py,ny⟩ eq
      apply inj X Y px py
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ia
      · exact iff_of_true (by simpa [Touch] using nx) (by simpa [Touch] using ny)
      · exact eq i ia

open scoped Classical in
private noncomputable def holes (P : List Nat → Prop) (W : List Nat) :=
  W.filter (fun x => decide (∃ X, P X ∧ x ∉ X))

private theorem mem_holes : x ∈ holes P W ↔ x ∈ W ∧ ∃ X, P X ∧ x ∉ X := by
  simp [holes]

private theorem scan_holes (nw : W.Nodup) (out : i ∉ W)
    (valid : ∀ X, P X → X.Nodup ∧ X ⊆ i :: W ∧ X.length = W.length)
    (short : (holes P W).length ≤ h) : Budget.CappedTree 1 0 h P := by
  apply Budget.CappedTree.lift _ short
  apply scan
  intro X Y px py eq
  obtain ⟨nx,sx,lx⟩ := valid X px
  obtain ⟨ny,sy,ly⟩ := valid Y py
  by_cases all : W ⊆ X
  · have all' : W ⊆ Y := by
      intro y yw
      apply Classical.byContradiction
      intro miss
      have hy := mem_holes.mpr ⟨yw,Y,py,miss⟩
      exact miss ((eq y hy).mp (all yw))
    exact (contained nw nx lx.symm all).symm.trans (contained nw ny ly.symm all')
  · have some : ∃ x ∈ W, x ∉ X := by
      apply Classical.byContradiction
      intro none
      exact all (fun x xw => Classical.byContradiction (fun miss => none ⟨x,xw,miss⟩))
    obtain ⟨x,xw,miss⟩ := some
    have hx := mem_holes.mpr ⟨xw,X,px,miss⟩
    have miss' : x ∉ Y := mt (eq x hx).mpr miss
    have m := marks_of_hole nw out nx lx sx xw miss
    have n := marks_of_hole nw out ny ly sy xw miss'
    exact (List.perm_ext_iff_of_nodup nx ny).mpr (fun z => (m z).trans (n z).symm)

private def neg (P : List Nat → Prop) (q : List Nat) (i : Nat) (X : List Nat) :=
  P X ∧ ¬ Touch (q.erase i) X

private theorem make_row (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d) (hi : i ∈ q) :
    Row (fun X => P X ∧ Touch q X) (avoid U q) i (holes (neg P q i) (avoid U q)) := by
  have nw : (avoid U q).Nodup := List.Pairwise.filter _ nd
  have out : i ∉ avoid U q := fun iw => (outside_mem.mp iw).2 hi
  refine ⟨List.Pairwise.filter _ nw,fun _ m => (mem_holes.mp m).1,?_⟩
  intro x hx
  obtain ⟨xw,X,⟨px,miss⟩,hole⟩ := mem_holes.mp hx
  obtain ⟨nx,sx,len⟩ := uniform X px
  have m := marks_of_hole nw out nx (len.trans (outside_len nd nq sub size).symm)
    (neg_sub nq sx miss) xw hole
  exact ⟨X,⟨px,i,(m i).mpr (.inl rfl),hi⟩,m⟩

private theorem from_short_row (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d) (hi : i ∈ q)
    (short : (holes (neg P q i) (avoid U q)).length ≤ h) :
    Budget.CappedTree 1 0 h (neg P q i) := by
  apply scan_holes (i := i) (List.Pairwise.filter _ nd)
    (fun iw => (outside_mem.mp iw).2 hi) _ short
  rintro X ⟨px,miss⟩
  obtain ⟨nx,sx,len⟩ := uniform X px
  exact ⟨nx,neg_sub nq sx miss,len.trans (outside_len nd nq sub size).symm⟩

/-- Of any two distinct proposed deletions, at least one works.
    The new negative branch uses only singletons. -/
theorem shrink_either_capped (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d)
    (yes : Lower.Tree h (fun X => P X ∧ Touch q X))
    (hi : i ∈ q) (hj : j ∈ q) (ne : i ≠ j) :
    Budget.CappedTree 1 0 h (fun X => P X ∧ ¬ Touch (q.erase i) X) ∨
    Budget.CappedTree 1 0 h (fun X => P X ∧ ¬ Touch (q.erase j) X) := by
  have li := make_row nd nq sub size uniform hi
  have lj := make_row nd nq sub size uniform hj
  have cases := joint yes (fun iw => (outside_mem.mp iw).2 hi)
    (fun jw => (outside_mem.mp jw).2 hj) ne li lj
  exact cases.imp (from_short_row nd nq sub size uniform hi)
    (from_short_row nd nq sub size uniform hj)

/-- A pool as large as the number of good items can be shortened. -/
theorem shrink_capped (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length) (wide : 2 ≤ q.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d)
    (yes : Lower.Tree h (fun X => P X ∧ Touch q X)) :
    ∃ i ∈ q, Budget.CappedTree 1 0 h (fun X => P X ∧ ¬ Touch (q.erase i) X) := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil q (List.ne_nil_of_length_pos (by omega))
  have len := List.length_erase_of_mem hi
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil (q.erase i) (List.ne_nil_of_length_pos (by omega))
  obtain ⟨ji,hj⟩ := nq.mem_erase_iff.mp m
  rcases shrink_either_capped nd nq sub size uniform yes hi hj ji.symm with t | t
  · exact ⟨i,hi,t⟩
  · exact ⟨j,hj,t⟩

/-- Of any two distinct proposed deletions, at least one works.
    The new negative branch uses only singletons. -/
theorem shrink_either (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d)
    (yes : Lower.Tree h (fun X => P X ∧ Touch q X))
    (hi : i ∈ q) (hj : j ∈ q) (ne : i ≠ j) :
    Budget.Tree 0 h (fun X => P X ∧ ¬ Touch (q.erase i) X) ∨
    Budget.Tree 0 h (fun X => P X ∧ ¬ Touch (q.erase j) X) :=
  (shrink_either_capped nd nq sub size uniform yes hi hj ne).imp
    Budget.CappedTree.forget Budget.CappedTree.forget

/-- A pool as large as the number of good items can be shortened. -/
theorem shrink (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length) (wide : 2 ≤ q.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d)
    (yes : Lower.Tree h (fun X => P X ∧ Touch q X)) :
    ∃ i ∈ q, Budget.Tree 0 h (fun X => P X ∧ ¬ Touch (q.erase i) X) := by
  obtain ⟨i,hi,t⟩ := shrink_capped nd nq sub size wide uniform yes
  exact ⟨i,hi,t.forget⟩

/-- The shortened first query preserves the original budget on the
    positive branch and needs no large tests on the negative branch. -/
theorem both {b : Nat} (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U)
    (size : q.length + d = U.length) (wide : 2 ≤ q.length)
    (uniform : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d)
    (yes : Budget.Tree b h (fun X => P X ∧ Touch q X)) :
    ∃ i ∈ q, Budget.Tree 0 h (fun X => P X ∧ ¬ Touch (q.erase i) X) ∧
      Budget.Tree b h (fun X => P X ∧ Touch (q.erase i) X) := by
  obtain ⟨i,hi,no⟩ := shrink nd nq sub size wide uniform yes.forget
  refine ⟨i,hi,no,yes.mono ?_⟩
  rintro X ⟨px,x,ix,m⟩
  exact ⟨px,x,ix,List.erase_subset m⟩

#print axioms shrink_either_capped
#print axioms shrink_capped
#print axioms shrink_either
#print axioms shrink
#print axioms both

end HHW.ShrinkPool
