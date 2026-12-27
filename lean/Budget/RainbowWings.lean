import Budget.RainbowDistrict

/-!
# Counting the charges of three independent sets
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

variable {n g i j u v e d : Nat} {H V W : Labels} {t : Frame n g} {w : Panel t}

def Paid (t : Frame n g) (k : Nat) (V : Labels) :=
  k ≤ V.length ∧ ∀ z ∈ V, z=t.x ∨ z=t.y → k < V.length

theorem Frame.paid (t : Frame n g) {k : Nat}
    (nd : W.Nodup) (sub : W ⊆ t.Y)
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

theorem middle (w : Panel t) (two : 2 ≤ (meet H w.W).length) :
    Paid t (f.a.length+f.b.length+2) (f.sideX++f.swap.sideX++f.centerX) := by
  have nd := meet_nd (nodup_split f.nb).1 w.W
  have sub : meet f.zone w.W ⊆ w.W := fun _ m => (mem_meet.mp m).2
  apply t.paid nd (sub.trans w.earlier) (w.stable.subset sub)
  · intro y m z mz e
    have yz := (mem_meet.mp m).1
    have k := t.old y z e
    rcases t.last_mem (t.inL mz) with a | b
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

/-- The earlier labels reached from a center representative all lie on
    this side or at the center itself. -/
def Faces (v : Nat) :=
  ∀ z ∈ t.L, z ∈ neighbours v t.G → z ∈ f.left ∨ z ∈ H

/-- A selected early outside leaf has no edges to representatives away
    from the center. -/
def Exclusive (_f : Fork t H) (w : Panel t) (e : Nat) :=
  ∀ i ∈ w.W, i ∈ neighbours e t.G → i ∈ H

def CostOn (k : Nat) :=
  Paid t (f.a.length+k+f.outsideY.length) (f.sideX++f.centerX++f.outsideX)

variable {E D : Labels}

theorem charge (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (en : E.Nodup) (el : E ⊆ f.left) (ey : E ⊆ t.Y)
    (ex : ∀ e ∈ E, f.Exclusive w e) (no : ∀ e ∈ E, ∀ v ∈ D, v ∉ neighbours e t.G)
    (dn : D.Nodup) (dh : D ⊆ H) (dw : D ⊆ w.W) (face : ∀ v ∈ D, f.Faces v) :
    f.CostOn (E.length+D.length) := by
  have leaf : E++f.outsideY ⊆ t.A :=
    append_sub (el.trans f.side_A) (fun _ m => f.out_A (mem_meet.mp m).1)
  have group : D++f.reps w ⊆ w.W := append_sub dw (fun _ m => f.rep_trace m)
  have lnd := (f.apart.subset (el.trans (List.subset_append_left _ _))
    (show f.outsideY ⊆ f.out from fun _ m => (mem_meet.mp m).1)).nd en
      (meet_nd (nodup_split f.nl).2.1 _)
  have sepD : Avoid D (f.reps w) := fun _ m => f.rep_fresh (dh m)
  have rnd := sepD.nd dn (f.reps_nd w)
  have sep := t.terminal.2.2.subset leaf (group.trans w.later)
  have leftY : E++f.outsideY ⊆ t.Y := append_sub ey (fun _ m => (mem_meet.mp m).2)
  have ind : Independent t.G ((E++f.outsideY)++(D++f.reps w)) := by
    apply independent_join (t.stable.subset leaf) (w.stable.subset group)
    intro x mx y my edge
    rcases List.mem_append.mp mx with m | out
    · rcases List.mem_append.mp my with a | b
      · exact no _ m _ a edge
      exact f.rep_fresh (ex _ m _ (f.rep_trace b) edge) b
    have owned : y ∈ f.zone := (List.mem_append.mp my).elim
      (fun a => List.mem_append_left _ (dh a)) (fun b => f.rep_in b)
    have same := f.closed y owned x (f.out_A (mem_meet.mp out).1)
      (adj_symm (t.old _ _ edge))
    exact f.apart _ same (mem_meet.mp out).1
  apply t.paid (sep.nd lnd rnd) (append_sub leftY (group.trans w.earlier)) ind
  · intro y m z mz adj
    have k := t.old y z adj
    rcases List.mem_append.mp m with l | r
    · have ma := leaf l
      have zb := (t.last_mem (t.inL mz)).resolve_left (fun a => t.late.labels _ ma _ a k)
      apply f.outer_target zb mz
      intro right
      have yb := f.closeR _ right _ ma (adj_symm k)
      rcases List.mem_append.mp l with e | h
      · exact f.sides _ (el e) yb
      exact f.apart _ (List.mem_append_right _ yb) (mem_meet.mp h).1
    rcases List.mem_append.mp r with e | h
    · rcases face _ e _ mz adj with zl | zh
      · exact List.mem_append_left _ (List.mem_append_left _
          (mem_meet.mpr ⟨List.mem_append_left _ zl,mz⟩))
      exact List.mem_append_left _ (List.mem_append_right _ (mem_meet.mpr ⟨zh,mz⟩))
    have ya := (mem_meet.mp h).1
    have zside : z ∈ f.left++f.a.flatten := by
      rcases t.last_mem (t.inL mz) with za | zb
      · exact List.mem_append_left _ (f.closeL _ ya _ za k)
      exact List.mem_append_right _ (t.same_side f.left_B ya zb k)
    exact List.mem_append_left _ (List.mem_append_left _ (mem_meet.mpr ⟨zside,mz⟩))
  have len : (f.reps w).length=f.a.length := (f.loads w two).2.1
  simp only [List.length_append]
  omega

theorem no_charges (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    {k l : Nat} (left : f.CostOn k) (right : f.swap.CostOn l)
    (enough : f.centerX.length + 3 ≤ k+l) : False := by
  obtain ⟨z,zl,zb,crit⟩ : ∃ z ∈ t.L, z ∈ t.B.flatten ∧ (z=t.x ∨ z=t.y) := by
    by_cases hit : t.x ∈ t.B.flatten
    · exact ⟨_,t.critical.1,hit,.inl rfl⟩
    have xa := (t.last_mem (t.inL t.critical.1)).resolve_right hit
    exact ⟨_,t.critical.2,(t.last_mem (t.inL t.critical.2)).resolve_left
      (t.no_both xa),.inr rfl⟩
  have mid := f.middle w two
  have right' : Paid t (f.b.length+l+f.outsideY.length)
      (f.swap.sideX++f.centerX++f.outsideX) := right
  have acc := f.account
  have low1 := mid.1
  have low2 := left.1
  have low3 := right'.1
  have strict1 := fun m => mid.2 z m crit
  have strict2 := fun m => left.2 z m crit
  have strict3 := fun m => right'.2 z m crit
  simp only [List.length_append,List.mem_append] at low1 low2 low3 strict1 strict2 strict3
  have loc : z ∈ f.sideX ∨ z ∈ f.swap.sideX ∨ z ∈ f.centerX ∨ z ∈ f.outsideX := by
    rcases List.mem_append.mp (f.cp.subset zb) with inside | out
    · rcases List.mem_append.mp inside with h | ab
      · exact .inr (.inr (.inl (mem_meet.mpr ⟨h,zl⟩)))
      rcases List.mem_append.mp ab with l | r
      · exact .inl (mem_meet.mpr ⟨List.mem_append_right _ l,zl⟩)
      exact .inr (.inl (mem_meet.mpr ⟨List.mem_append_right _ r,zl⟩))
    exact .inr (.inr (.inr (mem_meet.mpr ⟨out,zl⟩)))
  rcases loc with a | b | c | o
  · have s := strict1 (.inl (.inl a))
    have h := strict2 (.inl (.inl a))
    omega
  · have s := strict1 (.inl (.inr b))
    have h := strict3 (.inl (.inl b))
    omega
  · have s := strict1 (.inr c)
    have h := strict2 (.inl (.inr c))
    omega
  have s := strict2 (.inr o)
  have h := strict3 (.inr o)
  omega

end Fork

#print axioms Fork.no_charges

end HHW.ExactPairs.Rainbow.Terminal
