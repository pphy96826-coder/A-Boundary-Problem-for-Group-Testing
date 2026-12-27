import Budget.RainbowFork

/-!
# Counting regions around the merged node
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {n g i j : Nat} {L X Y U V H : Labels}
  {C : Groups} {t : Transition n g}

theorem Avoid.left (h : Avoid (X++Y) V) : Avoid X V :=
  h.subset (List.subset_append_left _ _) (List.Subset.refl _)

theorem Avoid.right (h : Avoid (X++Y) V) : Avoid Y V :=
  h.subset (List.subset_append_right _ _) (List.Subset.refl _)

theorem Avoid.before (h : Avoid V (X++Y)) : Avoid V X :=
  h.subset (List.Subset.refl _) (List.subset_append_left _ _)

theorem Avoid.after (h : Avoid V (X++Y)) : Avoid V Y :=
  h.subset (List.Subset.refl _) (List.subset_append_right _ _)

theorem append_sub {α : Type} {X Y Z : List α}
    (h : X ⊆ Z) (k : Y ⊆ Z) : X++Y ⊆ Z :=
  fun _ m => (List.mem_append.mp m).elim (fun a => h a) (fun a => k a)

theorem Transition.split_count (t : Transition n g) (p : U ⊆ t.A) :
    (meet U t.L).length + (meet U t.C.flatten).length=U.length := by
  have e : minus U t.L = meet U t.C.flatten := by
    unfold minus meet
    apply List.filter_congr
    intro u m
    have h := t.first_mem (p m)
    have q := t.initial.2.2 u
    rcases h with m | m
    · simp [m,q m]
    simp [m,t.initial.2.2.symm _ m]
  rw [←e,←List.length_append]
  exact (List.filter_append_perm (fun y => decide (y ∈ t.L)) U).length_eq

namespace Fork

variable (f : Fork t H)

def bag := f.left++f.right
def zone := H++(f.a.flatten++f.b.flatten)

def sideX := meet (f.left++f.a.flatten) t.L
def centerX (_f : Fork t H) := meet H t.L
def outsideX := meet f.c.flatten t.L
def outsideY := meet f.out t.C.flatten

def swap : Fork t H where
  left := f.right
  right := f.left
  out := f.out
  a := f.b
  b := f.a
  c := f.c
  labels := f.labels.trans (List.perm_append_comm.append_right _)
  colors := f.colors.trans ((List.Perm.cons _ List.perm_append_comm).append_right _)
  lenL := f.lenR
  lenR := f.lenL
  closeL := f.closeR
  closeR := f.closeL
  split := fun _ z _ u e _ v h ne => (f.split _ z _ u e _ v h ne).symm
  closeH := fun _ z _ u e => List.perm_append_comm.subset (f.closeH _ z _ u e)

theorem swap_side : f.swap.swap.sideX=f.sideX := rfl

theorem lp : t.A.Perm (f.bag++f.out) := f.labels

theorem cp : t.B.flatten.Perm (f.zone++f.c.flatten) := by
  have h := f.colors.flatten
  rw [List.flatten_append,List.flatten_cons,List.flatten_append] at h
  exact h

theorem nl : (f.bag++f.out).Nodup := f.lp.nodup t.terminal.1

theorem nb : (f.zone++f.c.flatten).Nodup := f.cp.nodup t.terminal.2.1

theorem sides : Avoid f.left f.right :=
  (nodup_split (nodup_split f.nl).1).2.2

theorem apart : Avoid f.bag f.out := (nodup_split f.nl).2.2

theorem colors_apart : Avoid H (f.a.flatten++f.b.flatten) :=
  (nodup_split (nodup_split f.nb).1).2.2

theorem colors_disjoint : Avoid f.a.flatten f.b.flatten :=
  (nodup_split (nodup_split (nodup_split f.nb).1).2.1).2.2

theorem side_nd : f.a.flatten.Nodup :=
  (nodup_split (nodup_split (nodup_split f.nb).1).2.1).1

theorem side_A : f.left ⊆ t.A :=
  (List.subset_append_left _ _).trans ((List.subset_append_left _ _).trans f.lp.symm.subset)

theorem out_A : f.out ⊆ t.A := (List.subset_append_right _ _).trans f.lp.symm.subset

theorem inside : H::(f.a++f.b) ⊆ t.B :=
  (List.subset_append_left _ _).trans f.colors.symm.subset

theorem center (f : Fork t H) : H ∈ t.B := f.inside (.head _)

theorem left_B : f.a ⊆ t.B :=
  fun _ m => f.inside (.tail _ (List.mem_append_left _ m))

theorem right_B : f.b ⊆ t.B :=
  fun _ m => f.inside (.tail _ (List.mem_append_right _ m))

theorem out_B : f.c ⊆ t.B := (List.subset_append_right _ _).trans f.colors.symm.subset

theorem zone_B : f.zone ⊆ t.B.flatten :=
  (List.subset_append_left _ _).trans f.cp.symm.subset

theorem width_out : f.c.length=f.out.length := by
  have p := f.labels.length_eq
  have q := f.colors.length_eq
  have s := t.lastLabels
  have z := t.lastColors
  have a := f.lenL
  have b := f.lenR
  simp only [List.length_append,List.length_cons] at p q
  omega

theorem closed : Contacts t.K f.zone t.A f.bag := by
  intro z m u a e
  rcases List.mem_append.mp m with h | q
  · exact f.closeH _ h _ a e
  rcases List.mem_append.mp q with l | r
  · exact List.mem_append_left _ (f.closeL _ l _ a e)
  exact List.mem_append_right _ (f.closeR _ r _ a e)

theorem keep (m : i ∈ f.zone) (y : j ∈ t.B.flatten) (e : j ∈ neighbours i t.K) :
    j ∈ f.zone := by
  have eq : (H::(f.a++f.b)).flatten=f.zone := by
    simp only [List.flatten_cons,List.flatten_append,zone]
  rw [←eq] at m ⊢
  exact t.same_side f.inside m y e

theorem loads (w : Trace t) (two : 2 ≤ (meet H w.W).length) :
    (meet H w.W).length=2 ∧ (meet f.a.flatten w.W).length=f.a.length ∧
    (meet f.b.flatten w.W).length=f.b.length ∧
    (meet f.c.flatten w.W).length=f.c.length := by
  have eq := meet_perm f.cp w.W
  rw [meet_size t.terminal.2.1 w.clean w.later,w.width] at eq
  unfold zone at eq
  simp only [meet_append,List.length_append] at eq
  have q := f.colors.length_eq
  simp only [List.length_append,List.length_cons] at q
  have a := w.load f.left_B
  have b := w.load f.right_B
  have c := w.load f.out_B
  have s := t.lastColors
  omega

theorem center_cap (w : Trace t) (two : 2 ≤ (meet H w.W).length) :
    f.centerX.length ≤ 1 := by
  have nh := member_nd t.terminal.2.1 f.center
  have m := t.cap H f.center
  have nd := meet_nd nh w.W
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil (meet H w.W)
    (List.length_pos_iff.mp (by omega))
  have len := List.length_erase_of_mem mu
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil ((meet H w.W).erase u)
    (List.length_pos_iff.mp (by omega))
  obtain ⟨ne,mv⟩ := nd.mem_erase_iff.mp mv
  obtain ⟨uh,uw⟩ := mem_meet.mp mu
  obtain ⟨vh,vw⟩ := mem_meet.mp mv
  exact (m _ uh (w.earlier uw) _ vh (w.earlier vw) ne.symm (w.stable _ uw _ vw)).1

theorem account :
    f.sideX.length + f.swap.sideX.length + f.centerX.length + f.outsideX.length =
      f.a.length + f.b.length + 3 + f.outsideY.length := by
  have inside : t.L ⊆ t.A++t.B.flatten := (List.subset_append_left _ _).trans t.cover
  have u := meet_size t.late.data.clean t.initial.1 inside
  have p := meet_perm (f.lp.append f.cp) t.L
  rw [u,t.firstLabels] at p
  unfold bag zone at p
  simp only [meet_append,List.length_append] at p
  have o := t.split_count f.out_A
  have len := f.width_out
  have eq := f.colors.length_eq
  simp only [List.length_cons,List.length_append] at eq
  have size := t.lastColors
  change (meet (f.left++f.a.flatten) t.L).length + (meet (f.right++f.b.flatten) t.L).length +
    (meet H t.L).length + (meet f.c.flatten t.L).length =
    f.a.length + f.b.length + 3 + (meet f.out t.C.flatten).length
  simp only [meet_append,List.length_append]
  omega

end Fork

end HHW.ExactPairs.Rainbow
