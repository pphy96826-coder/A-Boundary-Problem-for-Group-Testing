import Budget.RainbowWings

/-!
# Geometry at the unique terminal node with two representatives

Two dedicated earlier neighbors would force incompatible charges on
the two sides. With just one dedicated leaf at a node containing no
earlier label, the other representative must see an earlier label on
each side.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (neighbours Independent)

variable {n g i j u v e d : Nat} {H : Labels} {t : Frame n g} {w : Panel t}

theorem Panel.two (w : Panel t) (uh : u ∈ H) (uw : u ∈ w.W)
    (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v) :
    2 ≤ (meet H w.W).length := by
  have nd : [u,v].Nodup := by simp [ne]
  have sub : [u,v] ⊆ meet H w.W :=
    List.cons_subset.mpr ⟨mem_meet.mpr ⟨uh,uw⟩,List.cons_subset.mpr ⟨mem_meet.mpr ⟨vh,vw⟩,List.nil_subset _⟩⟩
  exact nd.length_le_of_subset sub

namespace Fork
variable (f : Fork t H)

theorem opposite (uh : u ∈ H) (ez : e ∈ t.Z) (eu : e ∈ neighbours u t.G)
    (el : e ∈ f.left) : f.swap.Faces u := by
  intro z zl adj
  have k := t.old _ _ adj
  rcases t.last_mem (t.inL zl) with za | zb
  · obtain ⟨ea,ey⟩ := mem_meet.mp ez
    have diff : e ≠ z := fun eq => t.initial.2.2 _ zl (eq ▸ ey)
    have alt := f.split _ uh _ ea (t.old _ _ eu) _ za k diff
    exact .inl (alt.resolve_right (fun a => f.sides _ el a.1)).2
  exact .inr (t.same_clique f.center uh zb k)

theorem same_side_false (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (el : e ∈ f.left) (dl : d ∈ f.left) (ne : e ≠ d)
    (ey : e ∈ t.Y) (dy : d ∈ t.Y)
    (ex : f.Exclusive w e) (dx : f.Exclusive w d) : False := by
  have inside : [e,d] ⊆ f.left := by simp [el,dl]
  have pair := inside.trans f.side_A
  have one : [e,d] ⊆ t.Y := by simp [ey,dy]
  have sub : f.reps w ⊆ w.W := fun _ m => f.rep_trace m
  have nd := ((f.rep_avoid w).symm.subset pair (List.Subset.refl _)).nd
    (by simp [ne]) (f.reps_nd w)
  have ind : Independent t.G ([e,d]++f.reps w) := by
    apply independent_join (t.stable.subset pair) (w.stable.subset sub)
    intro x m y my z
    simp at m
    rcases m with rfl | rfl
    · exact f.rep_fresh (ex _ (sub my) z) my
    exact f.rep_fresh (dx _ (sub my) z) my
  have hit : Contacts t.G ([e,d]++f.reps w) t.A f.left := by
    intro x m y my z
    rcases List.mem_append.mp m with h | r
    · exact False.elim (t.stable _ (pair h) _ my z)
    exact f.closeL _ (mem_meet.mp r).1 _ my (t.old _ _ z)
  have cover : ∀ x ∈ [e,d]++f.reps w, x ∈ t.A → x ∈ f.left := by
    intro x m ma
    exact inside ((List.mem_append.mp m).resolve_right (fun r => f.rep_avoid w x r ma))
  have bound := t.exchange_inside nd (append_sub one (sub.trans w.earlier)) cover ind hit
  have len : (f.reps w).length=f.a.length := (f.loads w two).2.1
  have s := f.lenL
  rw [List.length_append,len] at bound
  simp only [List.length_cons,List.length_nil] at bound
  omega

theorem paired (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (el : e ∈ f.left) (ey : e ∈ t.Y) (ex : f.Exclusive w e)
    (vh : v ∈ H) (vw : v ∈ w.W) (ve : v ∉ neighbours e t.G) (facing : f.Faces v) :
    f.CostOn 2 :=
  f.charge w two (E:=[e]) (D:=[v]) (by simp) (by simp [el]) (by simp [ey])
    (by simpa using ex) (by simpa using ve)
    (by simp) (by simp [vh]) (by simp [vw]) (by simpa using facing)

private theorem one_leaf (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (el : e ∈ f.left) (ey : e ∈ t.Y) (ex : f.Exclusive w e) :
    f.CostOn 1 :=
  f.charge w two (E:=[e]) (D:=[]) (by simp) (by simp [el]) (by simp [ey])
    (by simpa using ex) (by simp) (by simp) (by simp) (by simp) (by simp)

private theorem one_rep (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (uh : u ∈ H) (uw : u ∈ w.W) (face : f.Faces u) :
    f.CostOn 1 :=
  f.charge w two (E:=[]) (D:=[u]) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [uh]) (by simp [uw]) (by simpa using face)

private theorem two_reps (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (uh : u ∈ H) (uw : u ∈ w.W) (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v)
    (a : f.Faces u) (b : f.Faces v) :
    f.CostOn 2 :=
  f.charge w two (E:=[]) (D:=[u,v]) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp [ne]) (by simp [uh,vh]) (by simp [uw,vw]) (by simp [a,b])

private theorem different_sides (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (cap : (meet H t.L).length ≤ 1)
    (uh : u ∈ H) (uw : u ∈ w.W) (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v)
    (ez : e ∈ t.Z) (dz : d ∈ t.Z) (eu : e ∈ neighbours u t.G)
    (dv : d ∈ neighbours v t.G)
    (onlyE : ∀ i ∈ w.W, i ∈ neighbours e t.G → i=u)
    (onlyD : ∀ i ∈ w.W, i ∈ neighbours d t.G → i=v)
    (el : e ∈ f.left) (dr : d ∈ f.right) : False := by
  have ex : f.Exclusive w e := fun _ m a => (onlyE _ m a).symm ▸ uh
  have dx : f.swap.Exclusive w d := fun _ m a => (onlyD _ m a).symm ▸ vh
  have l := f.paired w two el (mem_meet.mp ez).2 ex vh vw
    (fun m => ne (onlyE _ vw m).symm) (f.swap.opposite vh dz dv dr)
  have r := f.swap.paired w two dr (mem_meet.mp dz).2 dx uh uw
    (fun m => ne (onlyD _ uw m)) (f.opposite uh ez eu el)
  exact f.no_charges w two l r (show (meet H t.L).length+3 ≤ 2+2 by omega)

end Fork

theorem Panel.no_split (w : Panel t) (m : H ∈ t.B) (cap : (meet H t.L).length ≤ 1)
    (uh : u ∈ H) (uw : u ∈ w.W) (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v)
    (ez : e ∈ t.Z) (dz : d ∈ t.Z) (eu : e ∈ neighbours u t.G)
    (dv : d ∈ neighbours v t.G)
    (onlyE : ∀ i ∈ w.W, i ∈ neighbours e t.G → i=u)
    (onlyD : ∀ i ∈ w.W, i ∈ neighbours d t.G → i=v) : False := by
  obtain ⟨f⟩ := t.focus m
  have ed : e ≠ d := by
    intro eq
    exact ne (onlyD _ uw (eq ▸ adj_symm eu))
  have two := w.two uh uw vh vw ne
  have ex : f.Exclusive w e := fun _ m a => (onlyE _ m a).symm ▸ uh
  have dx : f.Exclusive w d := fun _ m a => (onlyD _ m a).symm ▸ vh
  have a := List.mem_append.mp (f.closeH _ uh _ (mem_meet.mp ez).1 (t.old _ _ eu))
  have b := List.mem_append.mp (f.closeH _ vh _ (mem_meet.mp dz).1 (t.old _ _ dv))
  rcases a with p | p <;> rcases b with r | r
  · exact f.same_side_false w two p r ed (mem_meet.mp ez).2 (mem_meet.mp dz).2 ex dx
  · exact f.different_sides w two cap uh uw vh vw ne ez dz eu dv onlyE onlyD p r
  · exact f.swap.different_sides w two cap uh uw vh vw ne ez dz eu dv onlyE onlyD p r
  exact f.swap.same_side_false w two p r ed (mem_meet.mp ez).2 (mem_meet.mp dz).2 ex dx


namespace Fork

variable (f : Fork t H)

theorem both_sides (w : Panel t) (all : H ⊆ t.Y)
    (uh : u ∈ H) (uw : u ∈ w.W) (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v)
    (ez : e ∈ t.Z) (eu : e ∈ neighbours u t.G)
    (onlyE : ∀ i ∈ w.W, i ∈ neighbours e t.G → i=u ∨ i=v)
    (el : e ∈ f.left) :
    (∃ a ∈ contacts t.G t.P v, a ∈ f.left) ∧ (∃ b ∈ contacts t.G t.P v, b ∈ f.right) := by
  have two := w.two uh uw vh vw ne
  have xfree : f.centerX=[] := by
    apply Classical.byContradiction
    intro nope
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil f.centerX nope
    exact t.initial.2.2 _ (mem_meet.mp m).2 (all (mem_meet.mp m).1)
  have ex : f.Exclusive w e := by
    intro i m adj
    rcases onlyE _ m adj with rfl | rfl
    · exact uh
    exact vh
  have face := f.opposite uh ez eu el
  have whereAt (z : Nat) (zl : z ∈ t.L) (adj : z ∈ neighbours v t.G) :
      z ∈ contacts t.G t.P v ∧ (z ∈ f.left ∨ z ∈ f.right) := by
    have k := t.old _ _ adj
    have za := (t.last_mem (t.inL zl)).resolve_right
      (fun zb => t.initial.2.2 _ zl (all (t.same_clique f.center vh zb k)))
    exact ⟨mem_contacts.mpr ⟨adj,mem_meet.mpr ⟨za,zl⟩⟩,List.mem_append.mp (f.closeH _ vh _ za k)⟩
  have l : ∃ a ∈ contacts t.G t.P v, a ∈ f.left := by
    apply Classical.byContradiction
    intro no
    have other : f.swap.Faces v := by
      intro z zl adj
      obtain ⟨m,atSide⟩ := whereAt _ zl adj
      exact .inl (atSide.resolve_left (fun a => no ⟨z,m,a⟩))
    exact f.no_charges w two (f.one_leaf w two el (mem_meet.mp ez).2 ex)
      (f.swap.two_reps w two uh uw vh vw ne face other) (by simp [xfree])
  refine ⟨l,?_⟩
  apply Classical.byContradiction
  intro no
  have near : f.Faces v := by
    intro z zl adj
    obtain ⟨m,atSide⟩ := whereAt _ zl adj
    exact .inl (atSide.resolve_right (fun a => no ⟨z,m,a⟩))
  obtain ⟨z,m,zl⟩ := l
  obtain ⟨adj,zp⟩ := mem_contacts.mp m
  obtain ⟨za,zx⟩ := mem_meet.mp zp
  have ve : v ∉ neighbours e t.G := by
    intro edge
    have diff : e ≠ z := fun eq => t.initial.2.2 _ zx (eq ▸ (mem_meet.mp ez).2)
    have alt := f.split _ vh _ (mem_meet.mp ez).1 (t.old _ _ (adj_symm edge))
      _ za (t.old _ _ adj) diff
    exact alt.elim (fun h => f.sides _ zl h.2) (fun h => f.sides _ el h.1)
  exact f.no_charges w two (f.paired w two el (mem_meet.mp ez).2 ex vh vw ve near)
    (f.swap.one_rep w two uh uw face) (by simp [xfree])

end Fork

theorem Panel.intact (w : Panel t) (m : H ∈ t.B) (all : H ⊆ t.Y)
    (uh : u ∈ H) (uw : u ∈ w.W) (vh : v ∈ H) (vw : v ∈ w.W) (ne : u ≠ v)
    (ez : e ∈ t.Z) (eu : e ∈ neighbours u t.G)
    (onlyE : ∀ i ∈ w.W, i ∈ neighbours e t.G → i=u ∨ i=v) :
    (contacts t.G t.P v).length=2 := by
  obtain ⟨f⟩ := t.focus m
  have side := List.mem_append.mp (f.closeH _ uh _ (mem_meet.mp ez).1 (t.old _ _ eu))
  have both : (∃ a ∈ contacts t.G t.P v, a ∈ f.left) ∧
      (∃ b ∈ contacts t.G t.P v, b ∈ f.right) := by
    rcases side with el | er
    · exact f.both_sides w all uh uw vh vw ne ez eu onlyE el
    exact (f.swap.both_sides w all uh uw vh vw ne ez eu onlyE er).symm
  obtain ⟨⟨a,am,al⟩,b,bm,br⟩ := both
  have ab : a ≠ b := fun eq => f.sides _ al (eq.symm ▸ br)
  have nd : [a,b].Nodup := by simp [ab]
  have lo := nd.length_le_of_subset (l₂:=contacts t.G t.P v) (by simp [am,bm])
  have nc : (contacts t.G t.P v).Nodup := List.Pairwise.filter _ (t.simple v)
  have hi := nc.length_le_of_subset (l₂:=contacts t.K t.A v) (fun _ h =>
    mem_contacts.mpr ⟨t.old _ _ (mem_contacts.mp h).1,(mem_meet.mp (mem_contacts.mp h).2).1⟩)
  rw [t.pair v (group_mem m vh)] at hi
  exact Nat.le_antisymm hi lo

#print axioms Panel.no_split
#print axioms Panel.intact

end HHW.ExactPairs.Rainbow.Terminal
