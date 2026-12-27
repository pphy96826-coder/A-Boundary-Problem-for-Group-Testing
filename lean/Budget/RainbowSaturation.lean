import Budget.RainbowSides

/-!
# Saturation by three transversals of subsets
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {n g i j u v e d : Nat} {H V W : Labels} {t : Transition n g} {w : Trace t}

def Paid (t : Transition n g) (k : Nat) (V : Labels) :=
  k ≤ V.length ∧ ∀ z ∈ V, z=t.x ∨ z=t.y → k < V.length

theorem Transition.paid (t : Transition n g) {k : Nat}
    (nd : W.Nodup) (sub : W ⊆ t.C.flatten)
    (ind : Independent t.G W) (hit : Contacts t.G W t.L V) (size : W.length=k) :
    Paid t k V := by
  obtain ⟨le,eq⟩ := t.exchange nd sub ind hit
  refine ⟨by omega,?_⟩
  intro z m h
  apply Nat.lt_of_le_of_ne (by omega)
  intro same
  obtain ⟨nx,ny⟩ := eq (size.trans same)
  rcases h with rfl | rfl
  · exact nx m
  exact ny m

namespace Fork

variable (f : Fork t H)

theorem middle (w : Trace t) (two : 2 ≤ (meet H w.W).length) :
    Paid t (f.a.length+f.b.length+2) (f.sideX++f.swap.sideX++f.centerX) := by
  have nd := meet_nd (nodup_split f.nb).1 w.W
  have sub : meet f.zone w.W ⊆ w.W := fun _ m => (mem_meet.mp m).2
  apply t.paid nd (sub.trans w.earlier) (w.stable.subset sub)
  · intro y m z mz e
    have yz := (mem_meet.mp m).1
    have k := t.old y z e
    rcases t.last_mem (List.mem_append_left _ mz) with a | b
    · have p := f.closed y yz z a k
      rcases List.mem_append.mp p with l | r
      · exact List.mem_append_left _ (List.mem_append_left _
          (mem_meet.mpr ⟨List.mem_append_left _ l,mz⟩))
      exact List.mem_append_left _ (List.mem_append_right _
        (mem_meet.mpr ⟨List.mem_append_left _ r,mz⟩))
    have p := f.keep yz b k
    rcases List.mem_append.mp p with h | q
    · exact List.mem_append_right _ (mem_meet.mpr ⟨h,mz⟩)
    rcases List.mem_append.mp q with l | r
    · exact List.mem_append_left _ (List.mem_append_left _
        (mem_meet.mpr ⟨List.mem_append_right _ l,mz⟩))
    exact List.mem_append_left _ (List.mem_append_right _
      (mem_meet.mpr ⟨List.mem_append_right _ r,mz⟩))
  obtain ⟨size,a,b,_⟩ := f.loads w two
  unfold zone
  simp only [meet_append,List.length_append]
  omega

private theorem outer_target {z : Nat} (zs : z ∈ t.B.flatten) (zl : z ∈ t.L)
    (avoid : z ∉ f.b.flatten) : z ∈ f.sideX++f.centerX++f.outsideX := by
  rcases List.mem_append.mp (f.cp.subset zs) with inside | out
  · rcases List.mem_append.mp inside with h | ab
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_meet.mpr ⟨h,zl⟩))
    exact List.mem_append_left _ (List.mem_append_left _
      (mem_meet.mpr ⟨List.mem_append_right _ ((List.mem_append.mp ab).resolve_right avoid),zl⟩))
  exact List.mem_append_right _ (mem_meet.mpr ⟨out,zl⟩)

private theorem wing_contacts (a : Mate w H u e) (b : Mate w H v d)
    (p : e ∈ f.left) (q : d ∈ f.right) :
    Contacts t.G ((e::f.outsideY)++(v::f.reps w)) t.L
      (f.sideX++f.centerX++f.outsideX) := by
  intro y m z mz adj
  have k := t.old y z adj
  rcases List.mem_append.mp m with l | r
  · have ma : y ∈ t.A := by
      rcases List.mem_cons.mp l with rfl | h
      · exact a.leaf
      exact f.out_A (mem_meet.mp h).1
    have zb := (t.last_mem (List.mem_append_left _ mz)).resolve_left (fun m => t.late.labels _ ma _ m k)
    apply f.outer_target zb mz
    intro right
    have yb := f.closeR _ right _ ma (adj_symm k)
    rcases List.mem_cons.mp l with rfl | h
    · exact f.sides _ p yb
    exact f.apart _ (List.mem_append_right _ yb) (mem_meet.mp h).1
  rcases List.mem_cons.mp r with rfl | h
  · rcases t.last_mem (List.mem_append_left _ mz) with za | zb
    · have diff : z ≠ d := fun eq => t.initial.2.2 _ mz (eq.symm ▸ b.early)
      have alt := f.split _ b.center _ b.leaf (t.old _ _ b.edge) _ za k (Ne.symm diff)
      have zl := (alt.resolve_left (fun h => f.sides _ h.1 q)).2
      exact List.mem_append_left _ (List.mem_append_left _
        (mem_meet.mpr ⟨List.mem_append_left _ zl,mz⟩))
    have zh := t.same_clique f.center b.center zb k
    exact List.mem_append_left _ (List.mem_append_right _ (mem_meet.mpr ⟨zh,mz⟩))
  have ya := (mem_meet.mp h).1
  have zside : z ∈ f.left++f.a.flatten := by
    rcases t.last_mem (List.mem_append_left _ mz) with za | zb
    · exact List.mem_append_left _ (f.closeL _ ya _ za k)
    exact List.mem_append_right _ (t.same_side f.left_B ya zb k)
  exact List.mem_append_left _ (List.mem_append_left _ (mem_meet.mpr ⟨zside,mz⟩))

private theorem wing_independent (a : Mate w H u e) (b : Mate w H v d)
    (diff : u ≠ v) :
    Independent t.G ((e::f.outsideY)++(v::f.reps w)) := by
  have leaf : e::f.outsideY ⊆ t.A := List.cons_subset.mpr
    ⟨a.leaf,fun _ m => f.out_A (mem_meet.mp m).1⟩
  have group : v::f.reps w ⊆ w.W := List.cons_subset.mpr ⟨b.rep,fun _ m => f.rep_trace m⟩
  apply independent_join (t.stable.subset leaf) (w.stable.subset group)
  intro x mx y my edge
  rcases List.mem_cons.mp mx with rfl | out
  · have eq := a.unique (group my) edge
    subst y
    exact f.rep_fresh a.center ((List.mem_cons.mp my).resolve_left diff)
  have owned : y ∈ f.zone := by
    rcases List.mem_cons.mp my with rfl | m
    · exact List.mem_append_left _ b.center
    exact f.rep_in m
  have same := f.closed y owned x (f.out_A (mem_meet.mp out).1)
    (adj_symm (t.old _ _ edge))
  exact f.apart _ same (mem_meet.mp out).1

theorem wing (two : 2 ≤ (meet H w.W).length)
    (a : Mate w H u e) (b : Mate w H v d) (diff : u ≠ v)
    (p : e ∈ f.left) (q : d ∈ f.right) :
    Paid t (f.a.length+2+f.outsideY.length) (f.sideX++f.centerX++f.outsideX) := by
  have leaf : e::f.outsideY ⊆ t.A := List.cons_subset.mpr
    ⟨a.leaf,fun _ m => f.out_A (mem_meet.mp m).1⟩
  have group : v::f.reps w ⊆ w.W := List.cons_subset.mpr ⟨b.rep,fun _ m => f.rep_trace m⟩
  have lnd : (e::f.outsideY).Nodup := List.nodup_cons.mpr
    ⟨fun m => f.apart _ (List.mem_append_left _ p) (mem_meet.mp m).1,
     meet_nd (nodup_split f.nl).2.1 _⟩
  have rnd := List.nodup_cons.mpr ⟨f.rep_fresh b.center,f.reps_nd w⟩
  have sep := t.terminal.2.2.subset leaf (group.trans w.later)
  have leftY : e::f.outsideY ⊆ t.C.flatten :=
    List.cons_subset.mpr ⟨a.early,fun _ m => (mem_meet.mp m).2⟩
  apply t.paid (sep.nd lnd rnd) (append_sub leftY (group.trans w.earlier))
    (f.wing_independent a b diff) (f.wing_contacts a b p q)
  have h : (f.reps w).length=f.a.length := (f.loads w two).2.1
  rw [List.length_append,List.length_cons,List.length_cons,h]
  omega

private theorem impossible (two : 2 ≤ (meet H w.W).length)
    (a : Mate w H u e) (b : Mate w H v d) (diff : u ≠ v)
    (p : e ∈ f.left) (q : d ∈ f.right) : False := by
  obtain ⟨z,zl,zb,crit⟩ : ∃ z ∈ t.L, z ∈ t.B.flatten ∧ (z=t.x ∨ z=t.y) := by
    by_cases hit : t.x ∈ t.B.flatten
    · exact ⟨_,t.critical.1,hit,.inl rfl⟩
    have xa := (t.last_mem (List.mem_append_left _ t.critical.1)).resolve_right hit
    exact ⟨_,t.critical.2,(t.last_mem (List.mem_append_left _ t.critical.2)).resolve_left
      (t.no_both xa),.inr rfl⟩
  have mid := f.middle w two
  have left := f.wing two a b diff p q
  have right : Paid t (f.b.length+2+f.outsideY.length)
      (f.swap.sideX++f.centerX++f.outsideX) :=
    f.swap.wing two b a (Ne.symm diff) q p
  have cap := f.center_cap w two
  have acc := f.account
  have low1 := mid.1
  have low2 := left.1
  have low3 := right.1
  have strict1 := fun m => mid.2 z m crit
  have strict2 := fun m => left.2 z m crit
  have strict3 := fun m => right.2 z m crit
  simp only [List.length_append,List.mem_append] at low1 low2 low3 strict1 strict2 strict3
  have loc : z ∈ f.sideX ∨ z ∈ f.swap.sideX ∨ z ∈ f.centerX ∨ z ∈ f.outsideX := by
    rcases List.mem_append.mp (f.cp.subset zb) with inside | out
    · rcases List.mem_append.mp inside with h | ab
      · exact .inr (.inr (.inl (mem_meet.mpr ⟨h,zl⟩)))
      rcases List.mem_append.mp ab with l | r
      · exact .inl (mem_meet.mpr ⟨List.mem_append_right _ l,zl⟩)
      exact .inr (.inl (mem_meet.mpr ⟨List.mem_append_right _ r,zl⟩))
    exact .inr (.inr (.inr (mem_meet.mpr ⟨out,zl⟩)))
  rcases loc with l | r | c | o
  · have s := strict1 (.inl (.inl l))
    have h := strict2 (.inl (.inl l))
    omega
  · have s := strict1 (.inl (.inr r))
    have h := strict3 (.inl (.inl r))
    omega
  · have s := strict1 (.inr c)
    have h := strict2 (.inl (.inr c))
    omega
  have s := strict2 (.inr o)
  have h := strict3 (.inr o)
  omega

end Fork

theorem Transition.impossible (t : Transition n g) : False := by
  obtain ⟨w⟩ := t.trace
  obtain ⟨H,h,two⟩ := w.merged
  obtain ⟨f⟩ := t.focus h
  obtain ⟨u,e,v,d,a,b,diff,p,q⟩ := f.mates w two
  exact f.impossible two a b diff p q

#print axioms Transition.impossible

end HHW.ExactPairs.Rainbow
