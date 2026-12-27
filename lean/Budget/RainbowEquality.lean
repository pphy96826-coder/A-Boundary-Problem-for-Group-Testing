import Budget.RainbowTuran
import Budget.RainbowBroadScene
import Budget.RainbowMerge

/-!
# Simultaneous equality at different supporting slopes

The first graph has enough time left to enforce regularity, and the
terminal graph has two contacts at every outside vertex. An earlier
minimum group size q and a later maximum of 2q-1 suffice.
-/

namespace HHW.ExactPairs.Rainbow

variable {n r d g h q p : Nat} {G : Graph.Edges} {L A X T : Labels} {C B : Groups}

theorem Isolated.scene (s : Isolated n r G L X T)
    (simple : ∀ u, (Graph.neighbours u G).Nodup)
    (cap : 2*G.length + 2*T.length + 6*r ≤ 8*X.length) :
    ∃ C, Scene G (contacts G L) L C ∧ (L++C.flatten).Perm (List.range n) ∧
      C.length = r ∧ (∀ H ∈ C, H.length ≤ 3) ∧
      (∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u G) ∧
      count (contacts G L) C = T.length ∧ T ⊆ priv (contacts G L) C.flatten ∧
      2*G.length + 2*T.length + 6*r = 8*X.length := by
  obtain ⟨C,scene,part,len,sizes,complete,count,marked,all⟩ :=
    s.scene_at simple (q:=2) (by decide) (by omega)
  exact ⟨C,scene,part,len,fun _ m => (sizes _ m).2,complete,count,marked,by omega⟩

theorem Isolated.unique_empty (s : Isolated n r G L X []) :
    ∀ W : Labels, W.Nodup → W ⊆ List.range n → Graph.Independent G W →
      r+1 ≤ W.length → W ⊆ L :=
  fun W nd dom iw big => s.unique W nd dom iw big (fun _ _ m => List.not_mem_nil m)

theorem Isolated.at_least_two (s : Isolated n r G L X []) {v : Nat} (m : v ∈ X) :
    2 ≤ (contacts G L v).length := by
  have pos := s.live m
  apply Nat.le_of_not_gt
  intro few
  have one : ∃ a, contacts G L v = [a] := List.length_eq_one_iff.mp (by omega)
  exact List.not_mem_nil (s.marked (mem_priv.mpr ⟨m,one⟩))

structure Front (G : Graph.Edges) (n g q : Nat) (L : Labels) (C : Groups) : Prop where
  scene : Scene G (contacts G L) L C
  first : (L++C.flatten).Perm (List.range n)
  size : L.length=g+1
  length : C.length=g
  lower : ∀ I ∈ C, q ≤ I.length
  complete : ∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u G
  regular : Regular (contacts G L) C

theorem Front.live (f : Front G n g q L C) :
    ∀ v ∈ C.flatten, 1 ≤ (contacts G L v).length := by
  intro v m
  rcases f.scene.data.shape _ m with ⟨u,eq⟩ | ⟨u,w,eq⟩ <;> simp [eq]

theorem Critical.front (s : Critical n d h) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (sz : n=d+g) (hq : 2 ≤ q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2)) :
    ∃ L C, Front s.G n g q L C := by
  obtain ⟨L,X,T,e,xsize,cost⟩ := s.early_isolated hd hg sz
  have early := s.early
  have earlyCap : 2*s.G.length + 2*T.length + g*(q*(q+1)) ≤ 2*(X.length*(q+2)) := by
    rw [xsize]
    omega
  obtain ⟨C,ce,first,csize,clen,complete,cnt,marks,all⟩ :=
    e.scene_at s.simpleG hq earlyCap
  have len := e.size
  have force := s.forced
  rw [show n-d=g by omega] at force
  have root := (force L e.nd.1 e.left e.labels (Nat.le_of_eq len.symm)).2.1
  have rig : Rigid s.G (contacts s.G L) s.x L C := by
    intro W nd sub iw big
    have dom := sub.trans first.subset
    have hi : g+1 ≤ W.length := by omega
    exact ⟨(force W nd dom iw hi).2.1,
      fun avoid => e.unique W nd dom iw hi (fun i m k => avoid i m (marks k))⟩
  rw [xsize] at all
  have regular := ce.private_regular root (by omega) rig s.tree first.subset
    (d:=d-1) (by omega) (by omega) s.domG
    (by rw [Nat.sub_add_cancel hd]; exact fun _ f => f) (by omega)
  exact ⟨L,C,ce,first,len,csize,fun _ m => (clen _ m).1,complete,regular⟩

theorem Critical.bridge (s : Critical n d h)
    (hg : 1 ≤ g) (sz : n=d+g) (late : Isolated n (g-1) s.K A X [])
    (early : Initial s.G L C) (scene : Scene s.K (contacts s.K A) A B)
    (first : L++C.flatten ⊆ List.range n)
    (retain : A ⊆ L++C.flatten) (cover : L++C.flatten ⊆ A++B.flatten)
    (flat : B.flatten ⊆ X)
    (len : L.length=g+1) (csize : C.length=g) (bsize : B.length=g-1)
    (complete : ∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u s.G)
    (merge : ∀ H ∈ B, Merge s.G L A C H) : Nonempty (Transition n g) := by
  have pair : ∀ v ∈ B.flatten, (contacts s.K A v).length=2 := by
    intro v m
    have lo := late.at_least_two (flat m)
    rcases scene.data.shape v m with ⟨u,eq⟩ | ⟨u,w,eq⟩
    · simp [eq] at lo
    · simp [eq]
  have force := s.forced
  rw [show n-d=g by omega] at force
  exact ⟨{
    G := s.G, K := s.K, M := contacts s.K A,
    L := L, A := A, C := C, B := B, x := s.x, y := s.y,
    early := early, late := scene, first := first,
    last := fun _ m => (List.mem_append.mp m).elim (fun a => late.left a)
      (fun b => late.right (flat b)),
    retain := retain, cover := cover, firstLabels := len, firstColors := csize,
    lastLabels := by have := late.size; omega, lastColors := by omega,
    cap := merge, pair := pair, complete := complete, old := s.old, edge := s.edge,
    forced := force, unique := fun W nd dom iw _ => late.unique_empty W nd dom iw (by omega) }⟩

theorem Critical.join (s : Critical n d h) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 2 ≤ q) (f : Front s.G n g q L C)
    (l : Isolated n (g-1) s.K A X [])
    (scene : Scene s.K (contacts s.K A) A B)
    (last : (A++B.flatten).Perm (List.range n))
    (length : B.length=g-1)
    (small : ∀ H ∈ B, H.length+1 ≤ 2*q) : Nonempty (Transition n g) := by
  have flat : B.flatten ⊆ X := by
    intro v m
    have either := List.mem_append.mp (l.partition.symm.subset
      (last.subset (List.mem_append_right _ m)))
    exact either.resolve_left (fun a => (nodup_split scene.data.clean).2.2 _ a m)
  have cover := f.first.subset.trans last.symm.subset
  have align := Alignment.of_late f.scene.initial scene s.simpleG f.complete f.live cover s.old
  exact s.bridge hg sz l f.scene.initial scene f.first.subset
    (l.left.trans f.first.symm.subset) cover flat f.size f.length length f.complete
    (fun _ m => align.balanced m hq f.lower (small _ m) f.regular)

theorem transition_slopes (s : Critical n d h)
    (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 2 ≤ q) (hp : 2 ≤ p) (width : p+2 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2))
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2))) :
    Nonempty (Transition n g) := by
  obtain ⟨L,C,f⟩ := s.front hd hg sz hq ecap
  obtain ⟨A,Y,l,ysize⟩ := s.late_isolated hg sz
  have late := s.late
  have lateCap : 2*s.K.length + 2*0 + (g-1)*(p*(p+1)) ≤ 2*(Y.length*(p+2)) := by
    rw [ysize]
    omega
  obtain ⟨B,cl,last,bsize,blen,_⟩ := l.scene_at s.simpleK hp lateCap
  exact s.join hg sz hq f l cl last bsize (fun _ m => by have := (blen _ m).2; omega)

theorem transition_general (s : Critical n d h)
    (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (ecap : h+3*g+4 ≤ 4*d+(g+2)/2) (lcap : h+3*g ≤ 4*d+3) :
    Nonempty (Transition n g) :=
  transition_slopes s hd hg sz (q:=2) (p:=2) (by decide) (by decide) (by decide)
    (by omega) (by omega)

theorem transition (s : Critical 37 25 67) : Nonempty (Transition 37 12) :=
  transition_general s (by decide) (by decide) rfl (by decide) (by decide)

#print axioms transition_slopes
#print axioms transition_general
#print axioms transition

end HHW.ExactPairs.Rainbow
