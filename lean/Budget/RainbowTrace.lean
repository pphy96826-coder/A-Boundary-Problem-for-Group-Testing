import Budget.RainbowBridge

/-!
# A transversal of the earlier cliques inside the terminal bad set
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {n g x y : Nat} {G : Graph.Edges} {L X Y V W H : Labels}
    {C : Groups}

def meet (X Y : Labels) := X.filter (fun y => decide (y ∈ Y))

theorem mem_meet : x ∈ meet X Y ↔ x ∈ X ∧ x ∈ Y := by simp [meet]

theorem meet_nd (n : X.Nodup) (Y : Labels) : (meet X Y).Nodup :=
  List.Pairwise.filter _ n

theorem meet_size (nx : X.Nodup) (ny : Y.Nodup) (sub : Y ⊆ X) :
    (meet X Y).length=Y.length := by
  apply Nat.le_antisymm
  · exact (meet_nd nx _).length_le_of_subset (fun _ m => (mem_meet.mp m).2)
  exact ny.length_le_of_subset (fun _ m => mem_meet.mpr ⟨sub m,m⟩)

theorem meet_append (X Y Z : Labels) : meet (X++Y) Z = meet X Z ++ meet Y Z :=
  List.filter_append X Y

theorem meet_perm (p : X.Perm Y) (V : Labels) : (meet X V).length=(meet Y V).length :=
  (p.filter _).length_eq

theorem minus_add (nx : X.Nodup) (Y : Labels) : X.length ≤ (minus X Y).length+Y.length := by
  have z := (List.filter_append_perm (fun y => decide (y ∈ Y)) X).length_eq
  rw [List.length_append] at z
  have le := (meet_nd nx Y).length_le_of_subset (l₂:=Y)
    (fun i m => (mem_meet.mp m).2)
  change (meet X Y).length+(minus X Y).length=X.length at z
  omega

theorem adj_symm (h : y ∈ neighbours x G) : x ∈ neighbours y G :=
  Graph.adjacent.mpr (Graph.adjacent.mp h).symm

theorem independent_join (a : Independent G X) (b : Independent G Y)
    (free : ∀ u ∈ X, ∀ v ∈ Y, v ∉ neighbours u G) : Independent G (X++Y) := by
  intro u mu v mv
  rcases List.mem_append.mp mu with m | m <;> rcases List.mem_append.mp mv with j | j
  · exact a _ m _ j
  · exact free _ m _ j
  · exact fun e => free _ j _ m (adj_symm e)
  exact b _ m _ j

def InRange (n : Nat) (X : Labels) := X ⊆ List.range n

theorem join_range (a : InRange n X) (b : InRange n Y) : InRange n (X++Y) :=
  fun _ m => (List.mem_append.mp m).elim (fun p => a p) (fun p => b p)

def Contacts (G : Graph.Edges) (S T U : Labels) :=
  ∀ y ∈ S, ∀ u ∈ T, u ∈ neighbours y G → u ∈ U

theorem replace_set {T : Labels}
    (nx : X.Nodup) (ny : Y.Nodup) (s : Avoid X Y)
    (rx : InRange n X) (ry : InRange n Y)
    (a : Independent G X) (b : Independent G Y)
    (hit : Contacts G X Y T) :
    (X++minus Y T).Nodup ∧ InRange n (X++minus Y T) ∧
    Independent G (X++minus Y T) ∧ X.length+Y.length ≤ (X++minus Y T).length+T.length := by
  have sub : minus Y T ⊆ Y := (List.filter_sublist ..).subset
  have d := s.subset (List.Subset.refl _) sub
  have h := minus_add ny T
  exact ⟨d.nd nx (List.Pairwise.filter _ ny),join_range rx (sub.trans ry),
    independent_join a (b.subset sub)
      (fun _ m _ r e => (mem_minus.mp r).2 (hit _ m _ (sub r) e)),
    by rw [List.length_append]; omega⟩

namespace Transition

variable (t : Transition n g)

theorem initial : t.L.Nodup ∧ t.C.flatten.Nodup ∧ Avoid t.L t.C.flatten :=
  nodup_split t.early.clean

theorem terminal : t.A.Nodup ∧ t.B.flatten.Nodup ∧ Avoid t.A t.B.flatten :=
  nodup_split t.late.data.clean

theorem labels : InRange n t.L := fun _ m => t.first (List.mem_append_left _ m)

theorem leaves : InRange n t.A := fun _ m => t.last (List.mem_append_left _ m)

theorem early_out : InRange n t.C.flatten :=
  fun _ m => t.first (List.mem_append_right _ m)

theorem late_out : InRange n t.B.flatten :=
  fun _ m => t.last (List.mem_append_right _ m)

theorem first_mem (m : x ∈ t.A) : x ∈ t.L ∨ x ∈ t.C.flatten :=
  List.mem_append.mp (t.retain m)

theorem last_mem (m : x ∈ t.L++t.C.flatten) : x ∈ t.A ∨ x ∈ t.B.flatten :=
  List.mem_append.mp (t.cover m)

theorem critical : t.x ∈ t.L ∧ t.y ∈ t.L :=
  (t.forced _ t.initial.1 t.labels t.early.labels (Nat.le_of_eq t.firstLabels.symm)).2

theorem sep : t.x ≠ t.y := by
  intro e
  have h := t.edge
  rw [e] at h
  exact t.late.loopless _ _ ((Graph.adjacent.mp h).elim id id) rfl

theorem no_both (m : t.x ∈ t.A) (p : t.y ∈ t.A) : False :=
  t.late.labels _ m _ p t.edge

theorem stable : Independent t.G t.A :=
  fun _ m _ k e => t.late.labels _ m _ k (t.old _ _ e)

theorem exchange (nd : W.Nodup) (sub : W ⊆ t.C.flatten)
    (ind : Independent t.G W) (hit : Contacts t.G W t.L V) :
    W.length ≤ V.length ∧ (W.length=V.length → t.x ∉ V ∧ t.y ∉ V) := by
  obtain ⟨u,r,a,h⟩ := replace_set nd t.initial.1
    (t.initial.2.2.symm.subset sub (List.Subset.refl _))
    (sub.trans t.early_out) t.labels ind t.early.labels hit
  have sz := t.firstLabels
  by_cases large : g+1 ≤ (W++minus t.L V).length
  · obtain ⟨eq,mx,my⟩ := t.forced _ u r a large
    have dx : t.x ∉ W := fun m => t.initial.2.2 _ t.critical.1 (sub m)
    have dy : t.y ∉ W := fun m => t.initial.2.2 _ t.critical.2 (sub m)
    exact ⟨by omega,fun _ => ⟨(mem_minus.mp
      ((List.mem_append.mp mx).resolve_left dx)).2,
      (mem_minus.mp ((List.mem_append.mp my).resolve_left dy)).2⟩⟩
  exact ⟨by omega,fun _ => False.elim (by omega)⟩

/-- A version of the same replacement argument which allows some of
    the replacement vertices to be leaves themselves, as long as
    these are among the leaves that have been removed. -/
theorem exchange_inside (nd : W.Nodup) (sub : W ⊆ t.C.flatten)
    (overlap : ∀ u ∈ W, u ∈ t.A → u ∈ V)
    (ind : Independent t.G W) (hit : Contacts t.G W t.A V) :
    W.length ≤ V.length := by
  have rem : minus t.A V ⊆ t.A := (List.filter_sublist ..).subset
  have dis : Avoid W (minus t.A V) :=
    fun i m p => (mem_minus.mp p).2 (overlap i m (rem p))
  have join := independent_join ind (t.stable.subset rem)
    (fun _ h _ j e => (mem_minus.mp j).2 (hit _ h _ (rem j) e))
  have u := dis.nd nd (List.Pairwise.filter _ t.terminal.1)
  have inR := join_range (sub.trans t.early_out) (rem.trans t.leaves)
  have h := minus_add t.terminal.1 V
  have sz := t.lastLabels
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨_,mx,my⟩ := t.forced _ u inR join (by rw [List.length_append]; omega)
  have dx : t.x ∉ W := fun m => t.initial.2.2 _ t.critical.1 (sub m)
  have dy : t.y ∉ W := fun m => t.initial.2.2 _ t.critical.2 (sub m)
  exact t.no_both (rem ((List.mem_append.mp mx).resolve_left dx))
    (rem ((List.mem_append.mp my).resolve_left dy))

theorem terminal_tree : ∃ a ∈ t.A, Hierarchy (Edges a t.M) t.A t.B := by
  have pos := t.lastColors
  have sz := t.lastLabels
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil t.A (List.length_pos_iff.mp (by omega))
  have rigid : Rigid t.K t.M a t.A t.B := by
    intro W nd sub ind large
    have only := t.unique _ nd (sub.trans t.last) ind (by omega)
    have full : t.A ⊆ W := by
      intro z mz
      apply Classical.byContradiction
      intro no
      have diff := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
        (List.cons_subset.mpr ⟨mz,only⟩)
      rw [List.length_cons] at diff
      omega
    exact ⟨full ma,fun _ => only⟩
  have sys := t.late.system ma (by omega) rigid
  exact ⟨a,ma,sys.hierarchy⟩

end Transition

structure Trace (t : Transition n g) where
  W : Labels
  clean : W.Nodup
  earlier : W ⊆ t.C.flatten
  later : W ⊆ t.B.flatten
  width : W.length=g
  one : ∀ H ∈ t.C, AtMost H W
  stable : Independent t.G W

theorem member_nd (clean : C.flatten.Nodup) (m : H ∈ C) : H.Nodup := by
  induction C with
  | nil => simp at m
  | cons J C ih =>
    rw [List.flatten_cons] at clean
    rcases List.mem_cons.mp m with rfl | a
    · exact (nodup_split clean).1
    exact ih (nodup_split clean).2.1 a

theorem Transition.trace (t : Transition n g) : Nonempty (Trace t) := by
  have choose (H : Labels) (m : H ∈ t.C) : ∃ u ∈ H, u ∈ t.B.flatten := by
    have two := t.early.many _ m
    apply Classical.byContradiction
    intro none
    have all (u : Nat) (h : u ∈ H) : u ∈ t.A :=
      (t.last_mem (List.mem_append_right _ (group_mem m h))).resolve_right (fun e => none ⟨u,h,e⟩)
    have nd := member_nd t.initial.2.1 m
    obtain ⟨u,h⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by omega))
    have le := nd.length_le_of_subset (l₂:=[u]) (by
      intro v mv
      by_cases eq : v=u
      · simp [eq]
      exact False.elim (t.stable _ (all _ mv) _ (all _ h) (t.complete _ m _ mv _ h eq)))
    simp at le
    omega
  obtain ⟨W,nd,sub,len,one,h⟩ :=
    transversal t.initial.2.1 t.early.nodup (List.Subset.refl _) choose
  have ind : Independent t.G W := by
    intro u mu v mv edge
    obtain ⟨I,i,ui⟩ := List.mem_flatten.mp (sub mu)
    obtain ⟨J,j,vj⟩ := List.mem_flatten.mp (sub mv)
    by_cases eq : I=J
    · subst J
      have same := one _ i _ ui mu _ vj mv
      subst v
      exact t.early.loopless _ _ ((Graph.adjacent.mp edge).elim id id) rfl
    exact t.early.apart _ i _ j eq _ ui _ vj edge
  exact ⟨⟨W,nd,sub,fun _ m => h _ m,len.trans t.firstColors,one,ind⟩⟩

end HHW.ExactPairs.Rainbow
