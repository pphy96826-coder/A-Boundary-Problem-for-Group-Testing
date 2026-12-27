import Budget.RainbowPick

/-!
# Prescribed leaves for the marked classes

Keeping all but one representative fixed forces the new representative
of a marked class to meet its old leaf. At the merged class one can
change the pair simultaneously, retaining all ordinary choices.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (degree neighbours)

variable {n g d q ρ w x y z i j : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M H : Labels} {R : Groups}

private theorem one_leaf (one : degree t.G t.Z i = 1) :
    ∃ z ∈ t.Z, z ∈ neighbours i t.G := by
  obtain ⟨z,eq⟩ := List.length_eq_one_iff.mp
    (show (contacts t.G t.Z i).length = 1 from one)
  obtain ⟨e,m⟩ := mem_contacts.mp (show z ∈ contacts t.G t.Z i by simp [eq])
  exact ⟨z,m,e⟩

private theorem singleton_leaf (one : degree t.G t.Z i = 1)
    (hz : z ∈ t.Z) (adj : z ∈ neighbours i t.G) :
    contacts t.G t.Z i = [z] := by
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp
    (show (contacts t.G t.Z i).length = 1 from one)
  have mem := mem_contacts.mpr ⟨adj,hz⟩
  rw [eq] at mem
  rw [List.mem_singleton.mp mem,eq]

namespace Certified

/-- Every vertex of a marked ordinary class meets the prescribed leaf,
    even if the vertex has other contacts and will be discarded. -/
theorem ordinary_forced (c : Certified s M R w)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w)
    (h : H ∈ R) (marked : mark t.G t.Y t.Z H = 1) :
    ∃ z ∈ t.Z, ∀ i ∈ t.inside H, z ∈ neighbours i t.G := by
  obtain ⟨a,choose⟩ := c.ordinary_choice
  obtain ⟨p,pe,unique⟩ := c.pick_using a choose ix iy ne free sum
  obtain ⟨am,ad⟩ := mem_good.mp (choose H h)
  obtain ⟨z,hz,za⟩ := one_leaf (t:=t) (ad.trans marked)
  obtain ⟨_,_,_,only⟩ := unique z hz
  have aw : a H ∈ p.W := by
    rw [pe]
    exact .tail _ (.tail _ (List.mem_map_of_mem h))
  refine ⟨z,hz,?_⟩
  intro i hi
  let b := fun K : Labels => if K=H then i else a K
  have alt : ∀ K ∈ R, b K ∈ t.inside K := by
    intro K m
    by_cases eq : K = H
    · subst K
      simpa [b] using hi
    simpa [b,eq,Frame.inside] using (mem_good.mp (choose K m)).1
  obtain ⟨p',pe'⟩ := c.hinge.panel_using b alt ix iy ne free
  have iw : i ∈ p'.W := by
    rw [pe']
    exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,h,by simp [b]⟩))
  obtain ⟨j,jw,edge⟩ := p'.touches hz
  by_cases same : j=i
  · exact same ▸ adj_symm edge
  have old : j ∈ p.W := by
    rw [pe]
    rw [pe'] at jw
    rcases List.mem_cons.mp jw with rfl | r
    · exact .head _
    rcases List.mem_cons.mp r with rfl | m
    · exact .tail _ (.head _)
    obtain ⟨K,km,rfl⟩ := List.mem_map.mp m
    have diff : K ≠ H := by
      intro eq
      exact same (by simp [b,eq])
    exact .tail _ (.tail _ (List.mem_map.mpr ⟨K,km,by simp [b,diff]⟩))
  have ja : j = a H := (only _ old edge).trans (only _ aw (adj_symm za)).symm
  have jm : j ∈ t.inside H := ja.symm ▸ am
  exact False.elim (p'.stable _ jw _ iw (c.hinge.ordinary _ h _ jm _ hi same))

/-- The surviving representatives in a marked class have identical
    singleton contact lists in Z. -/
theorem ordinary_leaf (c : Certified s M R w)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w)
    (h : H ∈ R) (marked : mark t.G t.Y t.Z H = 1) :
    ∃ z ∈ t.Z, ∀ i ∈ good t.G t.Y t.Z H, contacts t.G t.Z i = [z] := by
  obtain ⟨z,hz,forced⟩ := c.ordinary_forced ix iy ne free sum h marked
  refine ⟨z,hz,?_⟩
  intro i m
  obtain ⟨hi,deg⟩ := mem_good.mp m
  exact singleton_leaf (deg.trans marked) hz (forced _ hi)

/-- A leaf occupied by a representative at M must occur at one of
    the two endpoints of every other independent pair at M. -/
theorem center_forced (c : Certified s M R w)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w)
    (hz : z ∈ t.Z) (zx : z ∈ neighbours x t.G)
    (hi : i ∈ t.inside M) (hj : j ∈ t.inside M) (diff : i ≠ j)
    (miss : j ∉ neighbours i t.G) : z ∈ neighbours i t.G ∨ z ∈ neighbours j t.G := by
  obtain ⟨a,choose⟩ := c.ordinary_choice
  obtain ⟨p,pe,unique⟩ := c.pick_using a choose ix iy ne free sum
  obtain ⟨p',pe'⟩ := c.hinge.panel_using a
    (fun _ m => (mem_good.mp (choose _ m)).1) hi hj diff miss
  obtain ⟨k,m,e⟩ := p'.touches hz
  rw [pe'] at m
  rcases List.mem_cons.mp m with rfl | tail
  · exact .inl (adj_symm e)
  rcases List.mem_cons.mp tail with rfl | tail
  · exact .inr (adj_symm e)
  obtain ⟨_,_,_,only⟩ := unique z hz
  have kw : k ∈ p.W := by rw [pe]; exact .tail _ (.tail _ tail)
  have xw : x ∈ p.W := by simp [pe]
  have eq : k=x := (only _ kw e).trans (only _ xw (adj_symm zx)).symm
  have clean := p.clean
  rw [pe] at clean
  exact False.elim ((List.nodup_cons.mp clean).1 (.tail _ (eq ▸ tail)))

/-- If only the first representative meets Z, the choice of the pair
    cannot change that leaf. -/
theorem center_leaf (c : Certified s M R 1)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (dx : degree t.G t.Z x = 1)
    (dy : degree t.G t.Z y = 0) :
    ∃ z ∈ t.Z, ∀ i ∈ t.inside M, ∀ j ∈ t.inside M, i ≠ j →
      j ∉ neighbours i t.G → degree t.G t.Z i = 1 → degree t.G t.Z j = 0 →
      contacts t.G t.Z i = [z] := by
  obtain ⟨z,hz,zx⟩ := one_leaf (t:=t) dx
  refine ⟨z,hz,?_⟩
  intro i hi j hj diff miss di dj
  have either := c.center_forced ix iy ne free (by omega) hz zx hi hj diff miss
  apply singleton_leaf di hz
  apply either.resolve_right
  intro e
  have pos : 0 < degree t.G t.Z j := List.length_pos_of_mem (mem_contacts.mpr ⟨e,hz⟩)
  omega

end Certified

#print axioms Certified.ordinary_leaf
#print axioms Certified.center_leaf

/-- An ordinary class contributes the contacts of its chosen representative. -/
def leaf (G : Graph.Edges) (Z : Labels) (a : Labels → Nat) (H : Labels) :=
  contacts G Z (a H)

private theorem perm_cover {A B : Labels} (nd : A.Nodup) (sub : A ⊆ B)
    (len : A.length = B.length) : B.Perm A := by
  induction A generalizing B with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero len.symm]
  | cons i A ih =>
    obtain ⟨fresh,na⟩ := List.nodup_cons.mp nd
    obtain ⟨ib,inc⟩ := List.cons_subset.mp sub
    have rest : A ⊆ B.erase i := by
      intro j h
      have ne : j ≠ i := fun e => fresh (e ▸ h)
      exact (List.mem_erase_of_ne ne).mpr (inc h)
    have p := List.perm_cons_erase ib
    exact p.trans ((ih na rest (Nat.succ.inj (len.trans p.length_eq))).cons i)

/-- In a panel that meets the minimum incidence count, listing contacts
    in panel order enumerates the leaves without repetitions. -/
theorem Panel.leaves_perm (p : Panel t) (eq : Stability.incidences t.G p.W t.Z = t.Z.length) :
    (p.W.map (contacts t.G t.Z)).flatten.Perm t.Z := by
  apply perm_cover (meet_nd t.terminal.1 t.Y)
  · intro a ha
    obtain ⟨v,hv,e⟩ := p.touches ha
    exact List.mem_flatten.mpr
      ⟨_,List.mem_map_of_mem hv,mem_contacts.mpr ⟨adj_symm e,ha⟩⟩
  · rw [List.length_flatten,List.map_map]
    exact eq.symm

theorem leaf_size {a : Labels → Nat} (m : a H ∈ good t.G t.Y t.Z H) :
    (leaf t.G t.Z a H).length = mark t.G t.Y t.Z H :=
  (mem_good.mp m).2

theorem Certified.leaf_perm (c : Certified s M R 1)
    (a : Labels → Nat) (choose : ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (zx : contacts t.G t.Z x = [z])
    (dy : degree t.G t.Z y = 0) :
    (z::(R.map (leaf t.G t.Z a)).flatten).Perm t.Z := by
  obtain ⟨p,pe⟩ := c.hinge.panel_using a
    (fun _ m => (mem_good.mp (choose _ m)).1) ix iy ne free
  have len : (R.map (leaf t.G t.Z a)).flatten.length = t.ordinaryMarks R := by
    unfold Frame.ordinaryMarks
    rw [List.length_flatten,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun H h => leaf_size (choose H h)))
  have empty : contacts t.G t.Z y = [] := List.length_eq_zero_iff.mp dy
  have eq : (p.W.map (contacts t.G t.Z)).flatten =
      z::(R.map (leaf t.G t.Z a)).flatten := by
    rw [pe,List.map_cons,List.map_cons,List.map_map,zx,empty,List.flatten_cons,List.flatten_cons]
    rfl
  rw [←eq]
  apply p.leaves_perm
  have size := congrArg List.length eq
  rw [List.length_cons,len,List.length_flatten,List.map_map] at size
  exact size.trans c.marks

#print axioms Certified.leaf_perm

/-- All good choices give the same contact list, including the empty
    list in every unmarked ordinary class. -/
theorem Certified.leaf_eq (c : Certified s M R w)
    (a : Labels → Nat) (choose : ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w)
    (h : H ∈ R) (m : i ∈ good t.G t.Y t.Z H) :
    contacts t.G t.Z i = leaf t.G t.Z a H := by
  by_cases marked : mark t.G t.Y t.Z H = 1
  · obtain ⟨_,_,same⟩ := c.ordinary_leaf ix iy ne free sum h marked
    exact (same _ m).trans (same _ (choose H h)).symm
  have := mark_le t.G t.Y t.Z H
  have zero : mark t.G t.Y t.Z H = 0 := by omega
  have empty (j : Nat) (m : j ∈ good t.G t.Y t.Z H) : contacts t.G t.Z j = [] :=
    List.length_eq_zero_iff.mp ((mem_good.mp m).2.trans zero)
  exact (empty _ m).trans (empty _ (choose H h)).symm

theorem Certified.assign_leaves (c : Certified s M R 1)
    (a : Labels → Nat) (choose : ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (dx : degree t.G t.Z x = 1)
    (dy : degree t.G t.Z y = 0) :
    ∃ z ∈ t.Z, contacts t.G t.Z x = [z] ∧
      (z::(R.map (leaf t.G t.Z a)).flatten).Perm t.Z ∧
      (∀ H ∈ R, ∀ i ∈ good t.G t.Y t.Z H, contacts t.G t.Z i = leaf t.G t.Z a H) ∧
      ∀ i ∈ t.inside M, ∀ j ∈ t.inside M, i ≠ j →
        j ∉ neighbours i t.G → degree t.G t.Z i = 1 → degree t.G t.Z j = 0 →
        contacts t.G t.Z i = [z] := by
  obtain ⟨z,hz,same⟩ := c.center_leaf ix iy ne free dx dy
  have zx := same x ix y iy ne free dx dy
  exact ⟨z,hz,zx,c.leaf_perm a choose ix iy ne free zx dy,
    fun _ h _ m => c.leaf_eq a choose ix iy ne free (by omega) h m,same⟩

#print axioms Certified.assign_leaves

end HHW.ExactPairs.Rainbow.Terminal
