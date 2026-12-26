import Clique.Uniform

/-!
How large do the positive pools have to be to specify a disjoint union
of full layers? Each support contributes its own unavoidable number of
items to every valid positive pool. The sum is attained exactly.
-/

namespace HHW.Clique.Width

open Lower

variable {d k : Nat} {U W q X Y : List Nat} {S : List (List Nat)}

/-- The nonnegative contribution of a support of size s is s + 1 − d. -/
def cost (d : Nat) : List (List Nat) → Nat
  | [] => 0
  | W :: S => W.length + 1 - d + cost d S

def InOne (S : List (List Nat)) (X : List Nat) : Prop := ∃ W ∈ S, X ⊆ W

def Layer (U : List Nat) (d : Nat) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length = d

/-- A pool that every d-subset of any one support must meet. -/
def Forced (d : Nat) (S : List (List Nat)) (q : List Nat) : Prop :=
  ∀ W ∈ S, ∀ X, Layer W d X → Touch q X

/-- Some finite list of positive pools of size at most k specifies this
    family within the exact layer on U. -/
def Realizable (d k : Nat) (U : List Nat) (S : List (List Nat)) : Prop :=
  ∃ R : List (List Nat),
    (∀ q ∈ R, q.Nodup ∧ q ⊆ U ∧ 1 ≤ q.length ∧ q.length ≤ k) ∧
    ∀ X, Layer U d X → (InOne S X ↔ ∀ q ∈ R, Touch q X)

private def inside (W q : List Nat) := W.filter (fun i => decide (i ∈ q))
private def outside (W q : List Nat) := W.filter (fun i => decide (i ∉ q))

private theorem in_mem {i : Nat} : i ∈ inside W q ↔ i ∈ W ∧ i ∈ q := by
  simp [inside]

private theorem out_mem {i : Nat} : i ∈ outside W q ↔ i ∈ W ∧ i ∉ q := by
  simp [outside]

private theorem split_size (W q : List Nat) :
    (inside W q).length + (outside W q).length = W.length := by
  induction W with
  | nil => rfl
  | cons i W ih =>
    unfold inside outside at *
    by_cases m : i ∈ q <;> simp [m] at * <;> omega

/-- Each support contributes at least its prescribed share to a forced pool. -/
private theorem contribution (nw : W.Nodup) (all : ∀ X, Layer W d X → Touch q X) :
    W.length + 1 - d ≤ (inside W q).length := by
  have small : (outside W q).length < d := by
    apply Nat.lt_of_not_ge
    intro le
    have sub : (outside W q).take d ⊆ W :=
      fun _ m => (out_mem.mp (List.take_subset _ _ m)).1
    have nd : ((outside W q).take d).Nodup :=
      (List.Pairwise.filter _ nw).sublist (List.take_sublist _ _)
    obtain ⟨i, im, iq⟩ := all _ ⟨nd, sub, List.length_take_of_le le⟩
    exact (out_mem.mp (List.take_subset _ _ im)).2 iq
  have := split_size W q
  omega

private theorem total (nd : S.flatten.Nodup) (forced : Forced d S q) :
    cost d S ≤ (inside S.flatten q).length := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons W S ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨nw, ns, _⟩ := List.nodup_append.mp nd
    have a := contribution nw (forced W (.head _))
    have b := ih ns (fun V hv => forced V (.tail _ hv))
    rw [cost, List.flatten_cons, inside, List.filter_append, List.length_append]
    exact Nat.add_le_add a b

/-- Every valid positive pool has size at least the sum over all supports. -/
theorem lower (nd : S.flatten.Nodup) (forced : Forced d S q) :
    cost d S ≤ q.length := by
  have sub : inside S.flatten q ⊆ q := fun _ m => (in_mem.mp m).2
  have nw : (inside S.flatten q).Nodup := List.Pairwise.filter _ nd
  exact Nat.le_trans (total nd forced) (nw.length_le_of_subset sub)

private theorem select (nd : W.Nodup) (nx : X.Nodup) (lx : X.length = d)
    (out : ¬ X ⊆ W) :
    ∃ q : List Nat, q.Nodup ∧ q ⊆ W ∧ q.length = W.length + 1 - d ∧
      ¬ Touch q X ∧ (∀ Y, Layer W d Y → Touch q Y) := by
  have inside_small : (inside W X).length < d := by
    have sub : inside W X ⊆ X := fun _ m => (in_mem.mp m).2
    have ni : (inside W X).Nodup := List.Pairwise.filter _ nd
    have le := ni.length_le_of_subset sub
    apply Nat.lt_of_not_ge
    intro h
    have e := perm_of_contained ni nx (by omega) sub
    exact out (fun _ m => (in_mem.mp (e.mem_iff.mpr m)).1)
  let t := W.length + 1 - d
  let B := (outside W X).take t
  have enough : t ≤ (outside W X).length := by
    have := split_size W X
    unfold t
    omega
  have nb : B.Nodup := (List.Pairwise.filter _ nd).sublist (List.take_sublist _ _)
  have sub : B ⊆ W := fun _ m => (out_mem.mp (List.take_subset _ _ m)).1
  have len : B.length = t := List.length_take_of_le enough
  refine ⟨B, nb, sub, len, ?_, ?_⟩
  · rintro ⟨i, ix, ib⟩
    exact (out_mem.mp (List.take_subset _ _ ib)).2 ix
  · rintro Y ⟨ny, sy, ly⟩
    apply Classical.byContradiction
    intro miss
    have dis : (Y ++ B).Nodup := List.nodup_append.mpr ⟨ny, nb,
      fun i iy j jb e => miss ⟨i, iy, e.symm ▸ jb⟩⟩
    have small := dis.length_le_of_subset (show Y ++ B ⊆ W from
      fun _ m => (List.mem_append.mp m).elim (fun h => sy h) (fun h => sub h))
    rw [List.length_append, ly, len] at small
    unfold t at small
    omega

/-- Every outsider misses a forced pool of exactly the lower-bound size. -/
theorem witness (nd : S.flatten.Nodup) (nx : X.Nodup) (lx : X.length = d)
    (out : ¬ InOne S X) :
    ∃ q : List Nat, q.Nodup ∧ q ⊆ S.flatten ∧ q.length = cost d S ∧
      ¬ Touch q X ∧ Forced d S q := by
  induction S with
  | nil =>
    exact ⟨[], by simp, by simp, rfl, by simp [Touch], by simp [Forced]⟩
  | cons W S ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨nw, ns, dis⟩ := List.nodup_append.mp nd
    obtain ⟨A, na, sa, la, ma, fa⟩ :=
      select nw nx lx (fun h => out ⟨W,.head _,h⟩)
    obtain ⟨B, nb, sb, lb, mb, fb⟩ := ih ns (by
      rintro ⟨Z,zs,xz⟩
      exact out ⟨Z,.tail _ zs,xz⟩)
    refine ⟨A ++ B, List.nodup_append.mpr ⟨na, nb,
      fun i ia j jb => dis i (sa ia) j (sb jb)⟩, ?_, ?_, ?_, ?_⟩
    · intro i im
      rw [List.flatten_cons]
      rcases List.mem_append.mp im with h | h
      · exact List.mem_append.mpr (.inl (sa h))
      · exact List.mem_append.mpr (.inr (sb h))
    · rw [List.length_append, la, lb, cost]
    · rintro ⟨i, ix, iq⟩
      rcases List.mem_append.mp iq with h | h
      · exact ma ⟨i, ix, h⟩
      · exact mb ⟨i, ix, h⟩
    · intro V vm Y sy
      rcases List.mem_cons.mp vm with rfl | vs
      · obtain ⟨i, iy, ia⟩ := fa Y sy
        exact ⟨i, iy, List.mem_append.mpr (.inl ia)⟩
      · obtain ⟨i, iy, ib⟩ := fb V vs Y sy
        exact ⟨i, iy, List.mem_append.mpr (.inr ib)⟩


private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i :: U => subsets U ++ (subsets U).map (i :: ·)

private theorem filter_present (U : List Nat) (p : Nat → Bool) :
    U.filter p ∈ subsets U := by
  induction U with
  | nil => exact .head _
  | cons i U ih =>
    rw [subsets]
    apply List.mem_append.mpr
    by_cases m : p i = true
    · rw [List.filter_cons_of_pos m]
      exact .inr (List.mem_map_of_mem ih)
    · rw [List.filter_cons_of_neg m]
      exact .inl ih

private theorem cost_pos (good : ∃ W ∈ S, d ≤ W.length) : 1 ≤ cost d S := by
  induction S with
  | nil => simp at good
  | cons W S ih =>
    obtain ⟨V,m,le⟩ := good
    rw [cost]
    rcases List.mem_cons.mp m with rfl | vs
    · omega
    · have := ih ⟨V,vs,le⟩
      omega

private theorem force_of_valid (su : S.flatten ⊆ U)
    (valid : ∀ X, Layer U d X → InOne S X → Touch q X) : Forced d S q := by
  rintro W ws X ⟨nx, sx, lx⟩
  have wu : W ⊆ U := fun _ m => su (List.mem_flatten.mpr ⟨W, ws, m⟩)
  exact valid X ⟨nx, sx.trans wu, lx⟩ ⟨W,ws,sx⟩

/-- The minimum possible upper limit on the sizes of prescribed positive
    tests is exactly the stated cost. The hypotheses exclude the empty
    family and the entire layer, either of which would make a bound
    dependent on the convention for degenerate instances. -/
theorem realizable_iff (nu : U.Nodup) (nd : S.flatten.Nodup) (su : S.flatten ⊆ U)
    (good : ∃ W ∈ S, d ≤ W.length)
    (proper : ∃ X, Layer U d X ∧ ¬ InOne S X) :
    Realizable d k U S ↔ cost d S ≤ k := by
  constructor
  · rintro ⟨R, valid, eq⟩
    obtain ⟨X, sx, out⟩ := proper
    apply Classical.byContradiction
    intro bad
    apply out
    apply (eq X sx).mpr
    intro q hq
    have forced := force_of_valid (q := q) su
      (fun Y sy yes => (eq Y sy).mp yes q hq)
    exact False.elim (bad (Nat.le_trans (lower nd forced) (valid q hq).2.2.2))
  · intro le
    classical
    let OK : List Nat → Prop :=
      fun q => q.Nodup ∧ q ⊆ U ∧ q.length = cost d S ∧ Forced d S q
    let R := (subsets U).filter (fun q => decide (OK q))
    have inR : ∀ q ∈ R, OK q :=
      fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2
    refine ⟨R, ?_, ?_⟩
    · intro q hq
      obtain ⟨nq, sq, lq, _⟩ := inR q hq
      exact ⟨nq, sq, lq.symm ▸ cost_pos good, lq.symm ▸ le⟩
    · rintro X ⟨nx, _, lx⟩
      constructor
      · rintro ⟨W, ws, sx⟩ q hq
        exact (inR q hq).2.2.2 W ws X ⟨nx,sx,lx⟩
      · intro yes
        apply Classical.byContradiction
        intro out
        obtain ⟨q, nq, sq, lq, miss, forced⟩ := witness nd nx lx out
        let q' := inside U q
        have n' : q'.Nodup := List.Pairwise.filter _ nu
        have perm : q'.Perm q := by
          apply (List.perm_ext_iff_of_nodup n' nq).mpr
          exact fun i => ⟨fun m => (in_mem.mp m).2,
            fun iq => in_mem.mpr ⟨su (sq iq),iq⟩⟩
        have forced' : Forced d S q' := by
          intro W ws Y sy
          obtain ⟨i, iy, iq⟩ := forced W ws Y sy
          exact ⟨i, iy, perm.mem_iff.mpr iq⟩
        have ok : OK q' :=
          ⟨n', perm.subset.trans (sq.trans su), perm.length_eq.trans lq, forced'⟩
        have hq : q' ∈ R := List.mem_filter.mpr ⟨filter_present _ _, decide_eq_true ok⟩
        obtain ⟨i, ix, iq⟩ := yes q' hq
        exact miss ⟨i, ix, perm.subset iq⟩

#print axioms lower
#print axioms witness
#print axioms realizable_iff

end HHW.Clique.Width
