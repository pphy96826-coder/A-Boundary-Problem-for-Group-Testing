import Clique.Lower
import Clique.Upper

/-!
Replacing a free label by a nonempty block constrained to contain at most
one good item adds exactly one test for each additional block member.
The outside condition may be any upward-closed family on the other items.
-/

namespace HHW.Clique

open Lower

variable {x c d h : Nat} {C V U X Y : List Nat} {P : List Nat → Prop}
  {R : List (List Nat)}

/-- A condition on the outside items that is preserved by adding defectives.
    Dependence on labels outside V is excluded by the same condition. -/
def UpOn (V : List Nat) (P : List Nat → Prop) : Prop :=
  ∀ X Y, (∀ i ∈ V, i ∈ X → i ∈ Y) → P X → P Y

def State (U : List Nat) (d : Nat) (P : List Nat → Prop) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length = d ∧ P X

def Block (C V : List Nat) (d : Nat) (P : List Nat → Prop) (Y : List Nat) : Prop :=
  State (C ++ V) (d + (C.length - 1)) P Y ∧ OneGood C Y

private theorem disjoint (nd : (C ++ V).Nodup) {i : Nat} (ic : i ∈ C) (iv : i ∈ V) :
    False := (List.nodup_append.mp nd).2.2 i ic i iv rfl

private theorem clean_state (nd : (C ++ V).Nodup) (s : State (x :: V) d P X) :
    Clean x C X := by
  refine ⟨s.1, ?_⟩
  intro i ic ix
  rcases List.mem_cons.mp (s.2.1 ix) with e | iv
  · exact e
  · exact False.elim (disjoint nd ic iv)

/-- The compressed state has the exchange property needed in the simulation. -/
theorem closed (xv : x ∉ V) (up : UpOn V P) : Pair.Closed x (State (x :: V) d P) := by
  intro X Y T j sx sy e jy jx
  have sub : T ⊆ X := fun _ m => e.symm.subset (.tail _ m)
  refine ⟨List.nodup_cons.mpr ⟨fun m => jx (sub m), (List.nodup_cons.mp (sx.1.perm e)).2⟩,
    ?_, e.length_eq.symm.trans sx.2.2.1, up X _ ?_ sx.2.2.2⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | im
    · exact sy.2.1 jy
    · exact sx.2.1 (sub im)
  · intro i iv ix
    rcases List.mem_cons.mp (e.subset ix) with rfl | it
    · contradiction
    · exact .tail _ it

theorem lifts (nd : (C ++ V).Nodup) (xv : x ∉ V) (up : UpOn V P) :
    Lifts C x (State (x :: V) d P) (Block C V d P) := by
  intro X sx c hc Y r
  have len := r.length (List.nodup_append.mp nd).1 (clean_state nd sx) hc
  refine ⟨⟨r.1, ?_, by rw [len, sx.2.2.1], up X _ ?_ sx.2.2.2⟩, ?_⟩
  · intro i iy
    apply List.mem_append.mpr
    rcases (r.2 i).mp iy with ⟨ix, ne⟩ | ⟨ic, _⟩
    · exact .inr ((List.mem_cons.mp (sx.2.1 ix)).resolve_left ne)
    · exact .inl ic
  · intro i iv ix
    exact (r.2 i).mpr (.inl ⟨ix, fun e => xv (e ▸ iv)⟩)
  · intro i ic j jc ne
    by_cases e : i = c
    · exact .inr ((r.2 j).mpr (.inr ⟨jc, .inl (e ▸ ne.symm)⟩))
    · exact .inl ((r.2 i).mpr (.inr ⟨ic, .inl e⟩))

private theorem block_free (xv : x ∉ V) (s : Block C V d P Y) (xy : x ∈ Y) :
    x ∈ C := (List.mem_append.mp (s.1.2.1 xy)).resolve_right xv

theorem project_state (nd : (C ++ V).Nodup) (xv : x ∉ V) (up : UpOn V P)
    (s : Block C V d P Y) (hc : c ∈ C) (rest : ∀ i ∈ C, i ≠ c → i ∈ Y) :
    State (x :: V) d P (project C x c Y) := by
  have clean := clean_project C x c s.1.1
  have r := realizes_project s.1.1 (block_free xv s) rest
  have len := r.length (List.nodup_append.mp nd).1 clean hc
  refine ⟨clean.1, ?_, ?_, up Y _ ?_ s.1.2.2.2⟩
  · intro i hi
    rcases mem_project.mp hi with ⟨_, ix⟩ | ⟨iy, ic, _⟩
    · exact List.mem_cons.mpr (.inl ix)
    · exact .tail _ ((List.mem_append.mp (s.1.2.1 iy)).resolve_left ic)
  · exact Nat.add_right_cancel (len.symm.trans s.1.2.2.1)
  · intro i iv iy
    exact mem_project.mpr (.inr ⟨iy, fun ic => disjoint nd ic iv, fun e => xv (e ▸ iv)⟩)

/-- Exact height transfer at every budget above the cost of the block.
    This form does not require feasibility of the compressed family. -/
theorem block_iff (nd : (C ++ V).Nodup) (xv : x ∉ V) (pos : 1 ≤ C.length)
    (up : UpOn V P) :
    Tree (h + (C.length - 1)) (Block C V d P) ↔ Tree h (State (x :: V) d P) := by
  constructor
  · intro t
    have res := (compress t (List.nodup_append.mp nd).1 pos (fun _ => clean_state nd)
      (closed xv up) (lifts nd xv up)).1
    simpa using res
  · intro t
    exact expand_tree t (List.nodup_append.mp nd).1 pos
      (fun _ sy => ⟨sy.1.1, block_free xv sy, sy.2⟩)
      (fun _ sy _ hc => project_state nd xv up sy hc)

/-- If a good item exists, the free label can be made good. -/
theorem good_label (nv : V.Nodup) (xv : x ∉ V) (up : UpOn V P) (room : d ≤ V.length)
    (nonempty : ∃ X, State (x :: V) d P X) :
    ∃ X, State (x :: V) d P X ∧ x ∉ X := by
  obtain ⟨X, sx⟩ := nonempty
  by_cases ix : x ∈ X
  · obtain ⟨j, jv, out⟩ : ∃ j ∈ V, j ∉ X := by
      apply Classical.byContradiction
      intro bad
      have sub : x :: V ⊆ X := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | iv
        · exact ix
        · by_cases m : i ∈ X
          · exact m
          · exact False.elim (bad ⟨i, iv, m⟩)
      have low := (List.nodup_cons.mpr ⟨xv, nv⟩).length_le_of_subset sub
      rw [List.length_cons, sx.2.2.1] at low
      omega
    have e := List.perm_cons_erase ix
    have sub : X.erase x ⊆ X := List.erase_subset
    refine ⟨j :: X.erase x, ⟨List.nodup_cons.mpr ⟨fun m => out (sub m), sx.1.erase _⟩,
      ?_, e.length_eq.symm.trans sx.2.2.1, up X _ ?_ sx.2.2.2⟩, ?_⟩
    · intro i m
      rcases List.mem_cons.mp m with rfl | im
      · exact .tail _ jv
      · exact sx.2.1 (sub im)
    · intro i iv m
      exact .tail _ (sx.1.mem_erase_iff.mpr ⟨fun ei => xv (ei ▸ iv), m⟩)
    · intro m
      rcases List.mem_cons.mp m with e' | xm
      · exact out (e' ▸ ix)
      · exact sx.1.not_mem_erase xm
  · exact ⟨X, sx, ix⟩

/-- The full equality in the nondegenerate case. For m nonempty clique
    labels the price is exactly m−1 tests in addition to the optimum on
    the compressed family. This equivalence also rules out smaller budgets. -/
theorem exact_height (nd : (C ++ V).Nodup) (xv : x ∉ V) (pos : 1 ≤ C.length)
    (up : UpOn V P) (room : d ≤ V.length) (nonempty : ∃ X, State (x :: V) d P X) :
    Tree h (Block C V d P) ↔ C.length - 1 ≤ h ∧
      Tree (h - (C.length - 1)) (State (x :: V) d P) := by
  constructor
  · intro t
    obtain ⟨X, sx, out⟩ := good_label (List.nodup_append.mp nd).2.1 xv up room nonempty
    obtain ⟨tr, le⟩ := compress t (List.nodup_append.mp nd).1 pos (fun _ => clean_state nd)
      (closed xv up) (lifts nd xv up)
    exact ⟨le X sx out, tr⟩
  · rintro ⟨le, t⟩
    have tr := (block_iff nd xv pos up).mpr t
    rwa [Nat.sub_add_cancel le] at tr

private theorem upward_pools (sub : ∀ q ∈ R, q ⊆ V) :
    UpOn V (fun X => ∀ q ∈ R, Touch q X) := by
  intro X Y incl meets q hq
  obtain ⟨i, ix, iq⟩ := meets q hq
  exact ⟨i, incl i (sub q hq iq) ix, iq⟩

/-- Isolated clique compression with any collection of outside positive pools. -/
theorem pools_iff (nd : (C ++ V).Nodup) (xv : x ∉ V) (pos : 1 ≤ C.length)
    (sub : ∀ q ∈ R, q ⊆ V) :
    Tree (h + (C.length - 1)) (fun Y =>
      Valid (C ++ V) (d + (C.length - 1)) R Y ∧ OneGood C Y) ↔
      Solve h (x :: V) d R :=
  block_iff nd xv pos (upward_pools sub)

theorem pools_exact (nd : (C ++ V).Nodup) (xv : x ∉ V) (pos : 1 ≤ C.length)
    (sub : ∀ q ∈ R, q ⊆ V) (room : d ≤ V.length)
    (nonempty : ∃ X, Valid (x :: V) d R X) :
    Tree h (fun Y => Valid (C ++ V) (d + (C.length - 1)) R Y ∧ OneGood C Y) ↔
      C.length - 1 ≤ h ∧ Solve (h - (C.length - 1)) (x :: V) d R :=
  exact_height nd xv pos (upward_pools sub) room nonempty

#print axioms block_iff
#print axioms exact_height
#print axioms pools_iff
#print axioms pools_exact

end HHW.Clique
