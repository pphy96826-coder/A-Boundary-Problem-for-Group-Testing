import Clique.Criterion

namespace HHW.Clique

open Lower

variable {x d : Nat} {C U X Y Z : List Nat} {P : List Nat → Prop}

/-- The input family is a family of d-sets. -/
def Uniform (d : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X, P X → X.Nodup ∧ X.length = d

/-- The list order does not affect membership. -/
def Invariant (P : List Nat → Prop) : Prop :=
  ∀ X Y, P X → X.Perm Y → P Y

/-- A single replacement of x by an element of Y outside X. -/
def Swap (x : Nat) (X Y Z : List Nat) : Prop :=
  ∃ j ∈ Y, j ∉ X ∧ Z.Perm (j :: X.erase x)

/-- At least one of the two directions admits a swap. -/
def OneSwap (x : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X Y, P X → P Y → x ∈ X → x ∈ Y → ¬ X.Perm Y →
    ∃ Z, P Z ∧ (Swap x X Y Z ∨ Swap x Y X Z)

theorem perm_of_contained (nx : X.Nodup) (ny : Y.Nodup)
    (len : X.length = Y.length) (sub : X ⊆ Y) : X.Perm Y := by
  apply (List.perm_ext_iff_of_nodup nx ny).mpr
  intro i
  refine ⟨fun m => sub m, ?_⟩
  intro iy
  by_cases ix : i ∈ X
  · exact ix
  · have low := (List.nodup_cons.mpr ⟨ix, nx⟩).length_le_of_subset
      (show i :: X ⊆ Y from fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ iy)
        (fun h => sub h))
    rw [List.length_cons] at low
    omega

theorem outside_of_ne (nx : X.Nodup) (ny : Y.Nodup)
    (len : X.length = Y.length) (ne : ¬ X.Perm Y) : ∃ i ∈ X, i ∉ Y := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply perm_of_contained nx ny len
  exact fun i ix => Classical.byContradiction (fun out => none ⟨i, ix, out⟩)

private theorem make_swap (nx : X.Nodup) (nz : Z.Nodup) (ix : x ∈ X) (out : x ∉ Z)
    (len : X.length = Z.length) (small : Z ⊆ X ++ Y) (big : X.erase x ⊆ Z) :
    Swap x X Y Z := by
  have ne : ¬ Z.Perm X := fun e => out (e.mem_iff.mpr ix)
  obtain ⟨j, jz, jx⟩ := outside_of_ne nz nx len.symm ne
  have jy := (List.mem_append.mp (small jz)).resolve_left jx
  refine ⟨j, jy, jx, List.Perm.symm ?_⟩
  have nd : (j :: X.erase x).Nodup :=
    List.nodup_cons.mpr ⟨fun m => jx (List.erase_subset m), nx.erase _⟩
  refine perm_of_contained nd nz ((List.perm_cons_erase ix).length_eq.symm.trans len) ?_
  intro i im
  rcases List.mem_cons.mp im with rfl | h
  · exact jz
  · exact big h

private theorem swap_between (nx : X.Nodup) (ix : x ∈ X) (e : Swap x X Y Z) :
    x ∉ Z ∧ Z ⊆ X ++ Y ∧ X.erase x ⊆ Z := by
  obtain ⟨j, jy, out, perm⟩ := e
  refine ⟨?_, ?_, fun _ m => perm.mem_iff.mpr (.tail _ m)⟩
  · intro xz
    rcases List.mem_cons.mp (perm.subset xz) with eq | xm
    · exact out (eq ▸ ix)
    · exact nx.not_mem_erase xm
  · intro i iz
    rcases List.mem_cons.mp (perm.subset iz) with rfl | im
    · exact List.mem_append.mpr (.inr jy)
    · exact List.mem_append.mpr (.inl (List.erase_subset im))

/-- On uniform families the unrestricted exchange condition asks for
    just a single successful replacement in either direction. -/
theorem exchange_iff_one_swap (u : Uniform d P) : Exchange x P ↔ OneSwap x P := by
  constructor
  · intro e X Y px py ix iy ne
    obtain ⟨Z, pz, out, small, big⟩ := e X Y px py ix iy ne
    obtain ⟨nz, lz⟩ := u Z pz
    refine ⟨Z, pz, ?_⟩
    rcases big with a | b
    · exact .inl (make_swap (u X px).1 nz ix out ((u X px).2.trans lz.symm) small a)
    · exact .inr (make_swap (u Y py).1 nz iy out ((u Y py).2.trans lz.symm)
        (small.trans List.perm_append_comm.subset) b)
  · intro s X Y px py ix iy ne
    obtain ⟨Z, pz, a | b⟩ := s X Y px py ix iy ne
    · obtain ⟨out, small, big⟩ := swap_between (u X px).1 ix a
      exact ⟨Z, pz, out, small, .inl big⟩
    · obtain ⟨out, small, big⟩ := swap_between (u Y py).1 iy b
      exact ⟨Z, pz, out, small.trans List.perm_append_comm.subset, .inr big⟩

theorem universal_iff_one_swap (nd : C.Nodup) (many : 2 ≤ C.length) (fresh : Clean x C U)
    (u : Uniform d P) (sub : ∀ X, P X → X ⊆ U) :
    Universal U C x P ↔ OneSwap x P :=
  (universal_iff nd many fresh (fun X px => ⟨(u X px).1, sub X px⟩)).trans
    (exchange_iff_one_swap u)

#print axioms universal_iff_one_swap

end HHW.Clique
