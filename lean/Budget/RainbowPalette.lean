import Budget.RainbowChargeFrame
import Budget.RainbowColor

/-!
# The last private-color obstruction

One internal color at most can fit in the private branch. If the
prescribed leaf remains, an ordinary internal color contains a whole
group of neighbors, and the matching provides one more outside it.
If the leaf is absent, an ordinary group of neighbors is already too
large. In the remaining case restore the entire intact color and
charge its members using only the compatible split representatives.
-/

namespace HHW.ExactPairs.Rainbow.Terminal.Palette

variable {n g d q ρ a b : Nat} {t : Frame n g} {s : Input t d q ρ}
    {W D : Labels} (p : Palette s)

include p

private theorem size : (p.H::p.J₀::p.A).length=g := by
  have h := p.colors
  rw [t.firstLabels] at h
  omega

private theorem split_sub : p.I ⊆ p.H := by
  rcases p.head with h | h
  · rw [h]
    exact List.Subset.refl _
  rw [h]
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

private theorem split_nd : p.I.Nodup := by
  have nd := member_nd (nodup_split p.reduced.data.clean).2.1 (List.Mem.head _)
  rcases p.head with h | h
  · rwa [←h]
  rw [h] at nd
  exact (List.nodup_cons.mp nd).2

private theorem split_live : p.I ≠ [] := by
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil p.V p.live
  exact List.ne_nil_of_mem (p.choose m)

private theorem first_rep : ∃ i ∈ p.I, ∃ a ∈ t.P, contacts t.G t.L i=[a] := by
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ p.split_live
  exact ⟨i,m,p.single i m⟩

private theorem away (m : a ∈ t.P) : a ∉ contacts t.G t.L p.z :=
  fun hit => t.stable _ (mem_meet.mp p.zmem).1 _ (mem_meet.mp m).1 (mem_contacts.mp hit).1

private theorem split_contacts (i : Nat) (m : i ∈ p.I) : contacts t.G t.L i ⊆ t.P := by
  obtain ⟨u,up,e⟩ := p.single _ m
  simpa [e] using up

private theorem same (all : ∀ i ∈ p.I, a ∈ contacts t.G t.L i) :
    ∀ i ∈ p.I, contacts t.G t.L i=[a] := by
  intro i m
  obtain ⟨u,_,e⟩ := p.single i m
  have h := all i m
  rw [e,List.mem_singleton] at h
  rwa [h]

private theorem upper (all : ∀ i ∈ p.I, a ∈ contacts t.G t.L i)
    (nd : W.Nodup) (inc : W ⊆ (p.J₀::p.A).flatten)
    (links : ∀ y ∈ W, a ∈ contacts t.G t.L y) :
    W.length ≤ p.B+2 ∧ (p.z ∉ p.H → W.length ≤ p.B+1) := by
  have cap := Nat.le_trans (Nat.le_add_right s.r _) p.margin
  have inc' : W ⊆ ((p.H::p.J₀::p.A).erase p.H).flatten := by
    rwa [List.erase_cons_head]
  have le := s.charge_subset p.reduced p.size p.early p.marked cap (.head _)
    p.split_nd p.split_live p.split_sub (p.same all) nd inc' links
  have small : (priv (contacts t.G t.L) p.H).length ≤ p.H.length :=
    (List.filter_sublist ..).length_le
  rcases p.head with h | h
  · rw [h] at small le
    omega
  rw [h] at le
  rw [h,List.length_cons] at small
  exact ⟨by omega,fun miss => False.elim (miss (h ▸ List.Mem.head _))⟩

/-- The surviving private branch contains at most one internal color. -/
private theorem branch :
    Shared (contacts t.G t.L) p.H ∨
      ∃ D ∈ p.J₀::p.A, D.length ≤ p.B+2 ∧ ∃ u v, u ≠ v ∧
        (∀ i ∈ D, u ∈ contacts t.G t.L i ∧ v ∈ contacts t.G t.L i) ∧
        (∀ j ∈ p.H, u ∈ contacts t.G t.L j ∨ v ∈ contacts t.G t.L j) := by
  have cap := Nat.le_trans (Nat.le_add_right s.r _) p.margin
  obtain ⟨i,m,a,_,e⟩ := p.first_rep
  have live := List.ne_nil_of_mem (mem_priv.mpr ⟨p.split_sub m,a,e⟩)
  have heavy : ∀ D ∈ p.H::p.J₀::p.A, D ≠ p.H →
      ∀ E ∈ p.H::p.J₀::p.A, E ≠ p.H → D ≠ E → p.B+1 < weight [D,E] := by
    intro D md dh E me eh diff
    have dl := p.reduced.data.many _ md
    have el := p.reduced.data.many _ me
    have one : D ∈ p.A ∨ E ∈ p.A := by
      rcases List.mem_cons.mp ((List.mem_cons.mp md).resolve_left dh) with rfl | d
      · exact .inr ((List.mem_cons.mp ((List.mem_cons.mp me).resolve_left eh)).resolve_left
          (Ne.symm diff))
      exact .inl d
    have low := p.few
    change p.B+1 < D.length-1+(E.length-1+0)
    rcases one with d | e
    · have := p.ordinary _ d
      omega
    have := p.ordinary _ e
    omega
  rcases charge_branch p.reduced t.critical.1 p.colors (s.clean_rigid p.early p.marked)
      (s.fits_budget p.reduced p.early cap) (.head _) live heavy with
    shared | ⟨D,md,dh,cost,u,v,diff,both,hit⟩
  · exact .inl shared
  change D.length-1+0 ≤ p.B+1 at cost
  refine .inr ⟨D,(List.mem_cons.mp md).resolve_left dh,by omega,u,v,diff,?_,hit⟩
  intro j mj
  rcases both j mj with h | h <;> simp [h]

/-- If the prescribed leaf z survives, an internal ordinary color
touches both the common private label and a contact of z. -/
private theorem common :
    ∃ a ∈ t.P, (∀ i ∈ p.I, a ∈ contacts t.G t.L i) ∧
      (p.z ∈ p.H → ∃ D ∈ p.A, ∀ y ∈ D, a ∈ contacts t.G t.L y ∧
        ∃ b ∈ contacts t.G t.L y, b ∈ contacts t.G t.L p.z) := by
  obtain ⟨i,mi,_⟩ := p.first_rep
  rcases p.branch with ⟨a,all⟩ | ⟨D,md,small,u,v,diff,both,hit⟩
  · have ap := p.split_contacts i mi (all i (p.split_sub mi))
    exact ⟨a,ap,fun j m => all j (p.split_sub m),
      fun z => False.elim (p.away ap (all _ z))⟩
  have at_most : (∀ j ∈ p.I, u ∉ contacts t.G t.L j) ∨
      (∀ j ∈ p.I, v ∉ contacts t.G t.L j) := by
    rcases List.mem_cons.mp md with rfl | d
    · have many := p.reduced.data.many _ (.tail _ (.head _))
      obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
        (show 0 < p.J₀.length by omega))
      exact p.side y (p.intact my) _ (both _ my).1 _ (both _ my).2 diff
    have z : p.z ∈ p.H := by
      apply Classical.byContradiction
      intro miss
      have big := p.extra miss D d
      have low := p.few
      omega
    rcases hit _ z with l | r
    · exact .inl (fun j m h => p.away (p.split_contacts j m h) l)
    exact .inr (fun j m h => p.away (p.split_contacts j m h) r)
  obtain ⟨a,choice,all⟩ : ∃ a, (a=u ∨ a=v) ∧ ∀ j ∈ p.I, a ∈ contacts t.G t.L j := by
    rcases at_most with l | r
    · exact ⟨v,.inr rfl,fun j m => (hit _ (p.split_sub m)).resolve_left (l j m)⟩
    exact ⟨u,.inl rfl,fun j m => (hit _ (p.split_sub m)).resolve_right (r j m)⟩
  refine ⟨a,p.split_contacts _ mi (all _ mi),all,?_⟩
  intro z
  have across (y : Nat) (my : y ∈ D) : ∃ b ∈ contacts t.G t.L y, b ∈ contacts t.G t.L p.z := by
    rcases hit _ z with l | r
    · exact ⟨u,(both _ my).1,l⟩
    exact ⟨v,(both _ my).2,r⟩
  have ordinary : D ∈ p.A := by
    rcases List.mem_cons.mp md with rfl | d
    · have many := p.reduced.data.many _ (.tail _ (.head _))
      obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
        (show 0 < p.J₀.length by omega))
      obtain ⟨b,m,adj⟩ := across y my
      exact False.elim (p.away ((p.both y (p.intact my)).1 m) adj)
    exact d
  refine ⟨D,ordinary,fun y m => ⟨?_,across _ m⟩⟩
  rcases choice with rfl | rfl
  · exact (both _ m).1
  exact (both _ m).2

/-- Matching supplies a further neighbor whose contacts avoid those of z.
For the intact color it suffices to use one surviving member. -/
private theorem extra_neighbor (ap : a ∈ t.P) (all : ∀ i ∈ p.I, a ∈ contacts t.G t.L i) :
    ∃ y ∈ (p.J₀::p.A).flatten, a ∈ contacts t.G t.L y ∧
      Avoid (contacts t.G t.L y) (contacts t.G t.L p.z) := by
  rcases p.matchP _ ap all with full | ⟨D,d,links,avoid⟩
  · have many := p.reduced.data.many _ (.tail _ (.head _))
    obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
      (show 0 < p.J₀.length by omega))
    exact ⟨y,group_mem (.head _) my,full _ (p.intact my),
      fun _ h => p.away ((p.both _ (p.intact my)).1 h)⟩
  have many := p.ordinary _ d
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (show 0 < D.length by omega))
  exact ⟨y,group_mem (.tail _ d) my,links y my,avoid y my⟩

private theorem restored_bound (miss : p.z ∉ p.H)
    (all : ∀ i ∈ p.I, a ∈ contacts t.G t.L i)
    (full : ∀ j ∈ p.J, a ∈ contacts t.G t.L j) : False := by
  have sizes := p.size
  rw [List.length_cons,List.length_cons] at sizes
  have sz : (p.J::p.A).length+1=g := by rw [List.length_cons]; omega
  have clean (y : Nat) (my : y ∈ (p.J::p.A).flatten) (marked : y ∈ s.T) :
      (contacts t.G t.L y).length=1 ∨ a ∈ contacts t.G t.L y := by
    rcases List.mem_append.mp my with m | m
    · exact .inr (full _ m)
    exact .inl (p.marked _ (List.mem_append_right _ (List.mem_append_right _ m)) marked)
  have vh : p.V ⊆ p.H := p.choose.trans p.split_sub
  have vy : p.V ⊆ t.Y := fun _ m => p.early (group_mem (.head _) (vh m))
  have fresh := (nodup_split p.reduced.data.clean).2.1
  rw [List.flatten_cons,List.flatten_cons] at fresh
  have avoid := (nodup_split fresh).2.2
  have dis : Avoid p.V (p.J::p.A).flatten := by
    intro i iv m
    rcases List.mem_append.mp m with j | h
    · exact p.disjoint _ (p.choose iv) j
    exact avoid _ (vh iv) (List.mem_append_right _ h)
  have apart (i : Nat) (iv : i ∈ p.V) (j : Nat) (m : j ∈ (p.J::p.A).flatten) :
      j ∉ Graph.neighbours i t.G := by
    rcases List.mem_append.mp m with jh | h
    · exact p.safe i iv j jh
    obtain ⟨D,d,mj⟩ := List.mem_flatten.mp h
    have ne : p.H ≠ D := fun e =>
      (List.nodup_cons.mp p.reduced.data.nodup).1 (.tail _ (e.symm ▸ d))
    exact p.reduced.apart _ (.head _) _ (.tail _ (.tail _ d)) ne _ (vh iv) _ mj
  have nd := member_nd (nodup_split p.restored.data.clean).2.1 (List.Mem.head _)
  have le := s.charge_restored p.restored sz p.original clean p.vclean p.live vy dis
    (fun i m => p.same all _ (p.choose m)) apart nd (fun _ m => group_mem (.head _) m) full
  have empty : priv (contacts t.G t.L) p.J₀=[] := by
    apply Classical.byContradiction
    intro non
    obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ non
    obtain ⟨h,v,e⟩ := mem_priv.mp my
    have two := (p.both _ (p.intact h)).2
    simp [e] at two
  have small : (priv (contacts t.G t.L) p.H).length ≤ p.H.length :=
    (List.filter_sublist ..).length_le
  have eq : p.H=p.I := p.head.resolve_right (fun h => miss (h ▸ List.Mem.head _))
  have len := congrArg List.length eq
  have cap := p.margin
  rw [count_cons,count_cons,empty,List.length_nil] at cap
  rw [count_cons] at le
  have enough := p.enough
  have large := p.large
  omega

/-- Neither the retained-leaf nor the restored-color alternative can
fit inside the available budget at terminal equality. -/
theorem impossible : False := by
  obtain ⟨a,ap,all,ifkept⟩ := p.common
  have nd := (nodup_split p.reduced.data.clean).2.1
  have low := p.few
  by_cases kept : p.z ∈ p.H
  · obtain ⟨D,d,both⟩ := ifkept kept
    obtain ⟨y,my,edge,away⟩ := p.extra_neighbor ap all
    have notin : y ∉ D := by
      intro m
      obtain ⟨b,mb,hit⟩ := (both _ m).2
      exact away _ mb hit
    have ndD := member_nd nd (.tail _ (.tail _ d))
    have sub : y :: D ⊆ (p.J₀::p.A).flatten :=
      List.cons_subset.mpr ⟨my,fun _ m => group_mem (.tail _ d) m⟩
    have links (v : Nat) (m : v ∈ y::D) : a ∈ contacts t.G t.L v := by
      rcases List.mem_cons.mp m with rfl | m
      · exact edge
      exact (both _ m).1
    have le := (p.upper all (List.nodup_cons.mpr ⟨notin,ndD⟩) sub links).1
    rw [List.length_cons] at le
    have big := p.ordinary D d
    omega
  rcases p.matchP a ap all with full | ⟨D,d,links,_⟩
  · exact p.restored_bound kept all full
  have ndD := member_nd nd (.tail _ (.tail _ d))
  have le := (p.upper all ndD (fun _ m => group_mem (.tail _ d) m) links).2 kept
  have big := p.ordinary D d
  omega

#print axioms impossible

end HHW.ExactPairs.Rainbow.Terminal.Palette
