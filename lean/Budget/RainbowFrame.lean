import Budget.RainbowNearFormula

/-! # The two complementary sets in a terminal equality case -/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

structure Frame (n g : Nat) where
  G : Graph.Edges
  K : Graph.Edges
  L : Labels
  Y : Labels
  A : Labels
  B : Groups
  x : Nat
  y : Nat
  first : (L++Y).Perm (List.range n)
  last : (A++B.flatten).Perm (List.range n)
  firstLabels : L.length=g+1
  lastLabels : A.length=g
  lastColors : B.length+1=g
  loopless : Graph.Loopless G
  simple : ∀ i, (neighbours i G).Nodup
  labels : Independent G L
  late : Scene K (contacts K A) A B
  pair : ∀ v ∈ B.flatten, (contacts K A v).length=2
  old : ∀ u v, v ∈ neighbours u G → v ∈ neighbours u K
  edge : y ∈ neighbours x K
  forced : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Independent G W →
    g+1 ≤ W.length → W.length=g+1 ∧ x ∈ W ∧ y ∈ W
  unique : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Independent K W →
    g ≤ W.length → W ⊆ A

variable {n g i j : Nat} {H : Labels} {C : Groups}

namespace Frame
variable (t : Frame n g)

def Z := meet t.A t.Y
def Cset := meet t.B.flatten t.Y
def P := meet t.A t.L
def D := meet t.B.flatten t.L

theorem initial : t.L.Nodup ∧ t.Y.Nodup ∧ Avoid t.L t.Y :=
  nodup_split (t.first.nodup_iff.mpr List.nodup_range)

theorem terminal : t.A.Nodup ∧ t.B.flatten.Nodup ∧ Avoid t.A t.B.flatten :=
  nodup_split t.late.data.clean

theorem inL : InRange n t.L := (List.subset_append_left _ _).trans t.first.subset

theorem leaves : InRange n t.A := (List.subset_append_left _ _).trans t.last.subset

theorem early_out : InRange n t.Y := (List.subset_append_right _ _).trans t.first.subset

theorem late_out : InRange n t.B.flatten := (List.subset_append_right _ _).trans t.last.subset

theorem first_mem (m : i ∈ List.range n) : i ∈ t.L ∨ i ∈ t.Y :=
  List.mem_append.mp (t.first.symm.subset m)

theorem last_mem (m : i ∈ List.range n) : i ∈ t.A ∨ i ∈ t.B.flatten :=
  List.mem_append.mp (t.last.symm.subset m)

theorem critical : t.x ∈ t.L ∧ t.y ∈ t.L :=
  (t.forced _ t.initial.1 t.inL t.labels (Nat.le_of_eq t.firstLabels.symm)).2

theorem sep : t.x ≠ t.y := by
  intro e
  have h := t.edge
  rw [e] at h
  exact t.late.loopless _ _ ((Graph.adjacent.mp h).elim id id) rfl

theorem no_both (m : t.x ∈ t.A) (p : t.y ∈ t.A) : False :=
  t.late.labels _ m _ p t.edge

theorem stable : Independent t.G t.A :=
  fun _ m _ k e => t.late.labels _ m _ k (t.old _ _ e)

theorem same_clique (m : H ∈ t.B) (a : i ∈ H) (b : j ∈ t.B.flatten)
    (e : j ∈ neighbours i t.K) : j ∈ H := by
  obtain ⟨K,h,q⟩ := List.mem_flatten.mp b
  by_cases eq : H=K
  · exact eq.symm ▸ q
  exact False.elim (t.late.apart _ m _ h eq _ a _ q e)

theorem same_side (sub : C ⊆ t.B) (a : i ∈ C.flatten) (b : j ∈ t.B.flatten)
    (e : j ∈ neighbours i t.K) : j ∈ C.flatten := by
  obtain ⟨H,m,y⟩ := List.mem_flatten.mp a
  exact group_mem m (t.same_clique (sub m) y b e)

theorem parts : (t.Z++t.Cset).Perm t.Y := by
  have p := (t.last.trans t.first.symm).filter (fun y => decide (y ∈ t.Y))
  have empty : meet t.L t.Y = [] := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ ne
    exact t.initial.2.2 _ (mem_meet.mp m).1 (mem_meet.mp m).2
  have same : meet t.Y t.Y = t.Y := List.filter_eq_self.mpr (fun _ m => decide_eq_true m)
  change (meet (t.A++t.B.flatten) t.Y).Perm (meet (t.L++t.Y) t.Y) at p
  rw [meet_append,meet_append,empty,same,List.nil_append] at p
  exact p

theorem support : Near.Support t.G t.Y g := by
  intro V nv sub iv
  apply Nat.le_of_not_gt
  intro big
  have := t.forced _ nv (sub.trans t.early_out) iv big
  exact t.initial.2.2 _ t.critical.1 (sub this.2.1)

theorem exchange {W V : Labels} (nd : W.Nodup) (sub : W ⊆ t.Y)
    (ind : Independent t.G W) (hit : Contacts t.G W t.L V) :
    W.length ≤ V.length ∧ (W.length=V.length → t.x ∉ V ∧ t.y ∉ V) := by
  obtain ⟨u,r,a,h⟩ := replace_set nd t.initial.1
    (t.initial.2.2.symm.subset sub (List.Subset.refl _))
    (sub.trans t.early_out) t.inL ind t.labels hit
  have sz := t.firstLabels
  by_cases large : g+1 ≤ (W++minus t.L V).length
  · obtain ⟨eq,mx,my⟩ := t.forced _ u r a large
    have dx : t.x ∉ W := fun m => t.initial.2.2 _ t.critical.1 (sub m)
    have dy : t.y ∉ W := fun m => t.initial.2.2 _ t.critical.2 (sub m)
    exact ⟨by omega,fun _ => ⟨(mem_minus.mp
      ((List.mem_append.mp mx).resolve_left dx)).2,
      (mem_minus.mp ((List.mem_append.mp my).resolve_left dy)).2⟩⟩
  exact ⟨by omega,fun _ => False.elim (by omega)⟩

theorem exchange_inside {W V : Labels} (nd : W.Nodup) (sub : W ⊆ t.Y)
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

end Frame

structure Panel {n g : Nat} (t : Frame n g) where
  W : Labels
  clean : W.Nodup
  earlier : W ⊆ t.Y
  later : W ⊆ t.B.flatten
  width : W.length=g
  stable : Independent t.G W

end HHW.ExactPairs.Rainbow.Terminal
