import Clique.Uniform

/-!
Assume every label has the exchange property in a uniform family.
A possible one-item replacement then works at every position in a set.
This property propagates between intersecting sets.
-/

namespace HHW.Clique

variable {d i j k : Nat} {X Y Z S : List Nat} {P : List Nat → Prop}

/-- A label is either already present or can replace any member. -/
def Available (P : List Nat → Prop) (X : List Nat) (j : Nat) : Prop :=
  j ∈ X ∨ ∀ i ∈ X, P (j :: X.erase i)

theorem replaced (u : Uniform d P) (px : P X) (ix : i ∈ X) (out : j ∉ X) :
    (j :: X.erase i).Nodup ∧ (j :: X.erase i).length = d := by
  obtain ⟨nx, lx⟩ := u X px
  exact ⟨List.nodup_cons.mpr ⟨fun m => out (List.erase_subset m), nx.erase _⟩,
    (List.perm_cons_erase ix).length_eq.symm.trans lx⟩

/-- An adjacent pair forces every d-subset of its union. -/
theorem available_of_one (u : Uniform d P) (inv : Invariant P)
    (e : ∀ a, Exchange a P) (px : P X) (_ix : i ∈ X) (py : P (j :: X.erase i)) :
    Available P X j := by
  by_cases jx : j ∈ X
  · exact .inl jx
  right
  intro k kx
  by_cases ki : k = i
  · exact ki.symm ▸ py
  obtain ⟨nx, _⟩ := u X px
  have ky : k ∈ j :: X.erase i := .tail _ (nx.mem_erase_iff.mpr ⟨ki, kx⟩)
  have ne : ¬ X.Perm (j :: X.erase i) := fun p => jx (p.mem_iff.mpr (.head _))
  obtain ⟨Z, pz, out, small, _⟩ := e k X _ px py kx ky ne
  obtain ⟨nz, lz⟩ := u Z pz
  obtain ⟨nd, len⟩ := replaced u px kx jx
  apply inv Z _ pz
  apply perm_of_contained nz nd (lz.trans len.symm)
  intro a az
  have ak : a ≠ k := fun r => out (r ▸ az)
  rcases List.mem_append.mp (small az) with ax | ay
  · exact .tail _ (nx.mem_erase_iff.mpr ⟨ak, ax⟩)
  · rcases List.mem_cons.mp ay with rfl | am
    · exact .head _
    · exact .tail _ (nx.mem_erase_iff.mpr ⟨ak, List.erase_subset am⟩)

private theorem send_available (u : Uniform d P) (inv : Invariant P)
    (e : ∀ a, Exchange a P) (px : P X) (py : P Y)
    (ix : i ∈ X) (jy : j ∈ Y) (common : (X.erase i).Perm (Y.erase j))
    (a : Available P X k) : Available P Y k := by
  by_cases ky : k ∈ Y
  · exact .inl ky
  apply available_of_one u inv e py jy
  rcases a with kx | all
  · have eq : k = i := by
      apply Classical.byContradiction
      intro ne
      exact ky (List.erase_subset (common.subset ((List.mem_erase_of_ne ne).mpr kx)))
    subst k
    exact inv X _ px ((List.perm_cons_erase ix).trans (common.cons i))
  · exact inv _ _ (all i ix) (common.cons k)

theorem adjacent_available (u : Uniform d P) (inv : Invariant P)
    (e : ∀ a, Exchange a P) (px : P X) (py : P Y)
    (ix : i ∈ X) (jy : j ∈ Y) (common : (X.erase i).Perm (Y.erase j)) (k : Nat) :
    Available P X k ↔ Available P Y k :=
  ⟨send_available u inv e px py ix jy common, send_available u inv e py px jy ix common.symm⟩

private theorem inside_erase (ex : i ∈ X) (out : i ∉ Y) (sx : X ⊆ S) (sy : Y ⊆ S)
    (nx : X.Nodup) (jy : j ∈ Y) :
    (S.erase i).length < S.length ∧ j :: X.erase i ⊆ S.erase i ∧ Y ⊆ S.erase i := by
  have si := sx ex
  have shr : (S.erase i).length < S.length := by
    rw [List.length_erase_of_mem si]
    have := List.length_pos_of_mem si
    omega
  have ys : Y ⊆ S.erase i := by
    intro a ay
    exact (List.mem_erase_of_ne (fun e : a = i => out (e ▸ ay))).mpr (sy ay)
  refine ⟨shr, ?_, ys⟩
  intro a am
  rcases List.mem_cons.mp am with rfl | im
  · exact ys jy
  · obtain ⟨ne, ax⟩ := nx.mem_erase_iff.mp im
    exact (List.mem_erase_of_ne ne).mpr (sx ax)

/-- Intersecting sets have the same available labels. Induct on the size
    of a containing list. Replacing an exclusive label by one from the
    other set preserves the intersection and removes a label from the union. -/
theorem intersecting_available (u : Uniform d P) (inv : Invariant P)
    (e : ∀ a, Exchange a P) (px : P X) (py : P Y)
    (kx : k ∈ X) (ky : k ∈ Y) (a : Nat) : Available P X a ↔ Available P Y a := by
  suffices go : ∀ n, ∀ S A B : List Nat, S.length = n → P A → P B → k ∈ A → k ∈ B →
      A ⊆ S → B ⊆ S → (Available P A a ↔ Available P B a) by
    exact go _ (X ++ Y) X Y rfl px py kx ky
      (fun _ m => List.mem_append.mpr (.inl m)) (fun _ m => List.mem_append.mpr (.inr m))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S A B len pa pb ka kb sa sb
    by_cases same : A.Perm B
    · exact adjacent_available u inv e pa pb ka kb (same.erase k) a
    have step : ∀ L M : List Nat, P L → P M → k ∈ L → k ∈ M → L ⊆ S → M ⊆ S →
        ¬ L.Perm M → ∀ Z, P Z → Swap k L M Z → (Available P L a ↔ Available P M a) := by
      intro L M pl pm kl km sl sm ne Z pz sw
      obtain ⟨j, jm, out, eq⟩ := sw
      have move := available_of_one u inv e pl kl (inv Z _ pz eq)
      obtain ⟨nl, ll⟩ := u L pl
      obtain ⟨nm, lm⟩ := u M pm
      obtain ⟨i, il, im⟩ := outside_of_ne nl nm (ll.trans lm.symm) ne
      obtain ⟨small, sub, ms⟩ := inside_erase il im sl sm nl jm
      have pn : P (j :: L.erase i) := move.resolve_left out i il
      have kn : k ∈ j :: L.erase i :=
        .tail _ (nl.mem_erase_iff.mpr ⟨fun he => im (he ▸ km), kl⟩)
      have adj := adjacent_available u inv e pl pn il (.head _)
        (by rw [List.erase_cons_head]) a
      exact adj.trans (ih _ (by omega) _ _ _ rfl pn pm kn km sub ms)
    obtain ⟨Z, pz, l | r⟩ := (exchange_iff_one_swap u).mp (e k) A B pa pb ka kb same
    · exact step A B pa pb ka kb sa sb same Z pz l
    · exact (step B A pb pa kb ka sb sa (fun eq => same eq.symm) Z pz r).symm

/-- Every d-set of labels available at one member of the family belongs
    to the family. At each step insert a missing target label and discard
    an element outside the target. -/
theorem fill_available (u : Uniform d P) (inv : Invariant P)
    (e : ∀ a, Exchange a P) (px : P X) (ny : Y.Nodup) (ly : Y.length = d)
    (av : ∀ a ∈ Y, Available P X a) : P Y := by
  suffices go : ∀ n, ∀ S A : List Nat, S.length = n → P A →
      A ⊆ S → Y ⊆ S → (∀ a ∈ Y, Available P A a) → P Y by
    exact go _ (X ++ Y) X rfl px (fun _ m => List.mem_append.mpr (.inl m))
      (fun _ m => List.mem_append.mpr (.inr m)) av
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S A len pa sa sy available
    by_cases eq : A.Perm Y
    · exact inv A Y pa eq
    obtain ⟨na, la⟩ := u A pa
    obtain ⟨i, ia, out⟩ := outside_of_ne na ny (la.trans ly.symm) eq
    obtain ⟨j, jy, ja⟩ := outside_of_ne ny na (ly.trans la.symm) (fun h => eq h.symm)
    obtain ⟨small, sub, ys⟩ := inside_erase ia out sa sy na jy
    have pn := (available j jy).resolve_left ja i ia
    refine ih _ (by omega) _ _ rfl pn sub ys ?_
    intro a ay
    exact (adjacent_available u inv e pa pn ia (.head _)
      (by rw [List.erase_cons_head]) a).mp (available a ay)

#print axioms intersecting_available
#print axioms fill_available

end HHW.Clique
