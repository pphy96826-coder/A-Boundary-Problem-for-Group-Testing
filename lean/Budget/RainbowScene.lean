import Budget.RainbowPrivate
import Budget.PairGraph

/-!
# From independent sets to colored trees

The earlier and terminal positive graphs give the same forest argument.
Starting with a fixed independent set L, the outside groups are mutually
nonadjacent. A label x belongs to every maximum independent set, and L
is the unique maximum after private vertices are removed.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent Loopless neighbours)

variable {N : Neighbors} {x u v : Nat} {H D L X V W : Labels} {A C U : Groups}
    {G : Graph.Edges}

theorem unique_group (nd : C.flatten.Nodup) (m : H ∈ C) (n : D ∈ C)
    (h : u ∈ H) (d : u ∈ D) : H=D := by
  induction C with
  | nil => simp at m
  | cons J C ih =>
    obtain ⟨_,nc,sep⟩ := nodup_split (show (J++C.flatten).Nodup by simpa using nd)
    rcases List.mem_cons.mp m with rfl | ml <;> rcases List.mem_cons.mp n with rfl | nl
    · rfl
    · exact False.elim (sep _ h (group_mem nl d))
    · exact False.elim (sep _ d (group_mem ml h))
    exact ih nc ml nl

theorem Data.nodup (s : Data N L C) : C.Nodup := by
  have nd := (nodup_split s.clean).2.1
  have size := s.many
  clear s
  induction C with
  | nil => simp
  | cons H A ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,na,sep⟩ := nodup_split nd
    have h := size H (.head _)
    obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by omega))
    exact List.nodup_cons.mpr ⟨fun q => sep _ m (group_mem q m),
      ih na (fun _ r => size _ (.tail _ r))⟩

theorem transversal {P : Nat → Prop} (nd : C.flatten.Nodup) (nu : U.Nodup)
    (sub : U ⊆ C) (pick : ∀ H ∈ U, ∃ u ∈ H, P u) :
    ∃ W : Labels, W.Nodup ∧ W ⊆ U.flatten ∧ W.length=U.length ∧
      (∀ H ∈ C, AtMost H W) ∧ ∀ u ∈ W, P u := by
  induction U with
  | nil => exact ⟨[],by simp [AtMost]⟩
  | cons H A ih =>
    obtain ⟨h,na⟩ := List.nodup_cons.mp nu
    obtain ⟨mh,inC⟩ := List.cons_subset.mp sub
    obtain ⟨i,mi,pi⟩ := pick _ (.head _)
    obtain ⟨Y,ny,sy,ly,one,ok⟩ := ih na inC (fun _ m => pick _ (.tail _ m))
    have dis : Avoid H Y := by
      intro j m y
      obtain ⟨D,d,t⟩ := List.mem_flatten.mp (sy y)
      have e := unique_group nd mh (inC d) m t
      exact h (e.symm ▸ d)
    refine ⟨i::Y,List.nodup_cons.mpr ⟨dis i mi,ny⟩,
      List.cons_subset.mpr ⟨group_mem (.head _) mi,fun _ m =>
        List.mem_append_right _ (sy m)⟩,by simp [ly],?_,?_⟩
    · intro D md j jm jy k km ky
      rcases List.mem_cons.mp jy with rfl | yj <;>
          rcases List.mem_cons.mp ky with rfl | yk
      · rfl
      · have eq := unique_group nd md mh jm mi
        exact False.elim (dis _ (eq ▸ km) yk)
      · have eq := unique_group nd md mh km mi
        exact False.elim (dis _ (eq ▸ jm) yj)
      exact one _ md _ jm yj _ km yk
    intro j m
    rcases List.mem_cons.mp m with rfl | y
    · exact pi
    exact ok _ y

def minus (L V : Labels) := L.filter (fun u => !decide (u ∈ V))

theorem mem_minus : u ∈ minus L V ↔ u ∈ L ∧ u ∉ V := by simp [minus]

theorem minus_size (nl : L.Nodup) (nv : V.Nodup) (inc : V ⊆ L) :
    (minus L V).length + V.length=L.length := by
  let p := fun u => decide (u ∈ V)
  have eq := (List.filter_append_perm p L).length_eq
  rw [List.length_append] at eq
  have nd : (L.filter p).Nodup := List.Pairwise.filter _ nl
  have lo := nv.length_le_of_subset (l₂:=L.filter p)
    (fun _ m => List.mem_filter.mpr ⟨inc m,decide_eq_true m⟩)
  have hi := nd.length_le_of_subset (l₂:=V)
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  change (L.filter (fun u => !(p u))).length + _ = _
  omega

structure Scene (G : Graph.Edges) (N : Neighbors) (L : Labels) (C : Groups) : Prop where
  data : Data N L C
  loopless : Loopless G
  labels : Independent G L
  localN : ∀ y ∈ C.flatten, N y ⊆ L
  incident : ∀ y ∈ C.flatten, ∀ u ∈ L, u ∈ neighbours y G → u ∈ N y
  apart : ∀ H ∈ C, ∀ D ∈ C, H ≠ D →
    ∀ u ∈ H, ∀ v ∈ D, v ∉ neighbours u G

def Rigid (G : Graph.Edges) (N : Neighbors) (x : Nat) (L : Labels) (C : Groups) :=
  ∀ X : Labels, X.Nodup → X ⊆ L++C.flatten → Independent G X → L.length ≤ X.length →
    x ∈ X ∧ (Avoid X (priv N C.flatten) → X ⊆ L)

private theorem flip {G : Graph.Edges} {u v : Nat}
    (h : v ∈ neighbours u G) : u ∈ neighbours v G :=
  Graph.adjacent.mpr (Graph.adjacent.mp h).symm

theorem Scene.independent (s : Scene G N L C)
    (sub : X ⊆ L++C.flatten) (one : ∀ H ∈ C, AtMost H X)
    (free : ∀ y ∈ C.flatten, y ∈ X → Avoid (N y) X) : Independent G X := by
  intro u mu v mv adj
  rcases List.mem_append.mp (sub mu) with a | b <;>
    rcases List.mem_append.mp (sub mv) with c | d
  · exact s.labels _ a _ c adj
  · exact free _ d mv _ (s.incident _ d _ a (flip adj)) mu
  · exact free _ b mu _ (s.incident _ b _ c adj) mv
  obtain ⟨H,m,h⟩ := List.mem_flatten.mp b
  obtain ⟨D,n,k⟩ := List.mem_flatten.mp d
  by_cases eq : H=D
  · subst D
    have same := one H m u h mu v k mv
    subst v
    have edge : (u,u) ∈ G := (Graph.adjacent.mp adj).elim id id
    exact s.loopless _ _ edge rfl
  exact s.apart _ m _ n eq _ h _ k adj

theorem Scene.fits (s : Scene G N L C) (f : Fits N L C X) : Independent G X := by
  refine s.independent f.2.1 (fun _ h => (f.2.2.2 _ h).1) ?_
  intro y m yy
  obtain ⟨H,h,t⟩ := List.mem_flatten.mp m
  exact ((f.2.2.2 _ h).2 _ t yy).2

theorem Scene.replace (s : Scene G N L C)
    (sub : W ⊆ C.flatten) (one : ∀ H ∈ C, AtMost H W)
    (bound : ∀ y ∈ W, N y ⊆ V) :
    Independent G (minus L V ++ W) := by
  obtain ⟨_,_,dis⟩ := nodup_split s.data.clean
  have tail (u : Nat) (m : u ∈ C.flatten) (p : u ∈ minus L V ++ W) : u ∈ W :=
    (List.mem_append.mp p).resolve_left (fun t => dis _ (mem_minus.mp t).1 m)
  refine s.independent ?_ ?_ ?_
  · intro u p
    rcases List.mem_append.mp p with m | m
    · exact List.mem_append_left _ (mem_minus.mp m).1
    exact List.mem_append_right _ (sub m)
  · intro H h i mi p j mj q
    exact one _ h i mi (tail _ (group_mem h mi) p) j mj (tail _ (group_mem h mj) q)
  intro y m q u a h
  rcases List.mem_append.mp h with r | r
  · exact (mem_minus.mp r).2 (bound _ (tail _ m q) a)
  exact dis _ (s.localN y m a) (sub r)

theorem Scene.system (s : Scene G N L C) (root : x ∈ L)
    (size : C.length+1=L.length) (rigid : Rigid G N x L C) :
    System (Edges x N) L C := by
  obtain ⟨nl,nc,dis⟩ := nodup_split s.data.clean
  refine ⟨nl,s.data.nodup,size,?_,?_,?_⟩
  · intro H h
    have n := s.data.many H h
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by omega))
    rcases s.data.shape _ (group_mem h m) with ⟨v,eq⟩ | ⟨u,v,eq⟩
    · exact ⟨x,v,y,m,.inr ⟨eq,rfl⟩⟩
    exact ⟨u,v,y,m,.inl eq⟩
  · rintro H h u v ⟨y,m,q⟩
    have sub := s.localN _ (group_mem h m)
    rcases q with e | ⟨e,rfl⟩
    · rw [e] at sub
      exact ⟨sub (.head _),sub (.tail _ (.head _))⟩
    rw [e] at sub
    exact ⟨root,sub (.head _)⟩
  intro V nv vl live U nu uc pick
  have good (H : Labels) (m : H ∈ U) :
      ∃ y ∈ H, N y ⊆ V ∧ ((N y).length = 1 → x ∈ V) := by
    obtain ⟨u,mu,v,mv,y,h,e⟩ := pick H m
    refine ⟨y,h,?_⟩
    rcases e with eq | ⟨eq,rfl⟩
    · simp [eq,mu,mv]
    simp [eq,mu,mv]
  obtain ⟨W,nw,ws,len,single,ok⟩ := transversal nc nu uc good
  have sub : W ⊆ C.flatten := by
    intro y m
    obtain ⟨H,h,t⟩ := List.mem_flatten.mp (ws m)
    exact group_mem (uc h) t
  apply Nat.lt_of_not_ge
  intro many
  have nrem : (minus L V).Nodup := List.Pairwise.filter _ nl
  have rem : minus L V ⊆ L := fun _ m => (mem_minus.mp m).1
  have nd := (dis.subset rem sub).nd nrem nw
  have ind := s.replace (V:=V) sub single (fun y m => (ok y m).1)
  have big : L.length ≤ (minus L V ++ W).length := by
    have sz := minus_size nl nv vl
    rw [List.length_append]
    omega
  have within : minus L V ++ W ⊆ L++C.flatten := by
    intro u h
    rcases List.mem_append.mp h with m | m
    · exact List.mem_append_left _ (rem m)
    exact List.mem_append_right _ (sub m)
  obtain ⟨rx,only⟩ := rigid _ nd within ind big
  have xv : x ∉ V :=
    (mem_minus.mp ((List.mem_append.mp rx).resolve_right (fun m => dis _ root (sub m)))).2
  have safe : Avoid (minus L V ++ W) (priv N C.flatten) := by
    intro y m p
    obtain ⟨inC,test⟩ := List.mem_filter.mp p
    rcases List.mem_append.mp m with r | r
    · exact dis _ (rem r) inC
    exact xv ((ok _ r).2 (of_decide_eq_true test))
  have pos := List.length_pos_iff.mpr live
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil W (List.length_pos_iff.mp (by omega))
  exact dis y (only safe (List.mem_append_right _ my)) (sub my)

#print axioms Scene.system

end HHW.ExactPairs.Rainbow
