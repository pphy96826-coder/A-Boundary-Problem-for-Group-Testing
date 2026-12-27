import Budget.RainbowNearFormula

/-!
# Removing the common label of a private color

Keep a nonempty list V of interchangeable private vertices, with sole
neighbor u in L. In the remaining colors A, we may restore previously
discarded vertices. We need uniqueness only for sets containing u.
In particular, restoration of any vertices adjacent to u is harmless
for that hypothesis.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

variable {G : Graph.Edges} {N : Neighbors} {x u v y : Nat}
    {L V W X : Labels} {A : Groups}

/-- A local exchange that removes a private color and its common label.
The contact lists of the remaining colors need only contain all actual
contacts. The witness for each member of V is its sole possible label u. -/
structure Removal (G : Graph.Edges) (N : Neighbors) (x u : Nat)
    (L V : Labels) (A : Groups) : Prop where
  scene : Scene G N L A
  root : x ∈ L
  label : u ∈ L
  live : V ≠ []
  avoid : Avoid V (L++A.flatten)
  only : ∀ v ∈ V, ∀ y ∈ L, y ∈ neighbours v G → y=u
  apart : ∀ v ∈ V, ∀ y ∈ A.flatten, y ∉ neighbours v G
  force : ∀ X : Labels, X.Nodup → X ⊆ L++(V++A.flatten) → Independent G X →
    L.length ≤ X.length → x ∈ X
  unique : ∀ X : Labels, X.Nodup → X ⊆ L++A.flatten → Independent G X →
    L.length ≤ X.length → u ∈ X → Avoid X (priv N A.flatten) → X ⊆ L

/-- Contacts after deletion of u. -/
def prune (N : Neighbors) (u : Nat) : Neighbors :=
  fun y => (N y).filter (fun z => decide (z ≠ u))

theorem mem_prune : v ∈ prune N u y ↔ v ∈ N y ∧ v ≠ u := by
  simp [prune]

namespace Removal

variable (c : Removal G N x u L V A)

theorem reduced_sub (sub : X ⊆ L.erase u ++ A.flatten) : X ⊆ L++A.flatten := by
  intro y m
  exact (List.mem_append.mp (sub m)).elim
    (fun a => List.mem_append_left _ (List.erase_subset a)) (List.mem_append_right _)

include c

theorem missing (sub : X ⊆ L.erase u ++ A.flatten) : u ∉ X := by
  obtain ⟨nl,_,dis⟩ := nodup_split c.scene.data.clean
  intro m
  exact (List.mem_append.mp (sub m)).elim nl.not_mem_erase (dis _ c.label)

theorem augment (hv : v ∈ V) (nd : X.Nodup) (sub : X ⊆ L.erase u ++ A.flatten)
    (ok : Independent G X) :
    (v :: X).Nodup ∧ v :: X ⊆ L++(V++A.flatten) ∧ Independent G (v :: X) := by
  have inc := reduced_sub sub
  refine ⟨List.nodup_cons.mpr ⟨fun m => c.avoid _ hv (inc m),nd⟩,
    List.cons_subset.mpr ⟨List.mem_append_right _ (List.mem_append_left _ hv),?_⟩,
    ok.cons c.scene.loopless ?_⟩
  · intro y m
    exact (List.mem_append.mp (inc m)).elim (List.mem_append_left _)
      (fun a => List.mem_append_right _ (List.mem_append_right _ a))
  intro y m adj
  rcases List.mem_append.mp (inc m) with yl | ya
  · exact c.missing sub (c.only _ hv _ yl adj ▸ m)
  exact c.apart _ hv _ ya adj

theorem mandatory (nd : X.Nodup) (sub : X ⊆ L.erase u ++ A.flatten)
    (ok : Independent G X) (big : (L.erase u).length ≤ X.length) : x ∈ X := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ c.live
  obtain ⟨nd',sub',ok'⟩ := c.augment hi nd sub ok
  rw [List.length_erase_of_mem c.label] at big
  have m := c.force _ nd' sub' ok' (by rw [List.length_cons]; omega)
  exact (List.mem_cons.mp m).resolve_left (fun e =>
    c.avoid _ hi (List.mem_append_left _ (e ▸ c.root)))

theorem root_remains : x ∈ L.erase u := by
  have nl := (nodup_split c.scene.data.clean).1
  exact c.mandatory (nl.erase _) (List.subset_append_left _ _)
    (c.scene.labels.subset List.erase_subset) (Nat.le_refl _)

/-- No other color has a vertex whose entire contact list is u.
Otherwise its insertion, followed by removal of the mandatory root,
would leave an equally large independent set without the root. -/
theorem survives (m : y ∈ A.flatten) : ∃ z ∈ N y, z ≠ u := by
  obtain ⟨nl,_,dis⟩ := nodup_split c.scene.data.clean
  apply Classical.byContradiction
  intro none
  have nd : (y :: L.erase u).Nodup :=
    List.nodup_cons.mpr ⟨fun h => dis _ (List.erase_subset h) m,nl.erase _⟩
  have ok : Independent G (y :: L.erase u) := by
    apply (c.scene.labels.subset List.erase_subset).cons c.scene.loopless
    intro z h a
    exact none ⟨z,c.scene.incident _ m _ (List.erase_subset h) a,(nl.mem_erase_iff.mp h).1⟩
  have sub : y :: L.erase u ⊆ L.erase u ++ A.flatten :=
    List.cons_subset.mpr ⟨List.mem_append_right _ m,List.subset_append_left _ _⟩
  have rx : x ∈ y :: L.erase u := .tail _ c.root_remains
  have eq := c.mandatory (nd.erase x) (List.erase_subset.trans sub)
    (ok.subset List.erase_subset) (by rw [List.length_erase_of_mem rx,List.length_cons]; omega)
  exact nd.not_mem_erase eq

/-- An old private vertex remains private. Each vertex incident to u
becomes private and was not previously private. -/
theorem status (m : y ∈ A.flatten) :
    (y ∈ priv (prune N u) A.flatten ↔ y ∈ priv N A.flatten ∨ u ∈ N y) ∧
    (y ∈ priv N A.flatten → u ∉ N y) := by
  obtain ⟨z,hit,ne⟩ := c.survives m
  rcases c.scene.data.shape _ m with ⟨a,e⟩ | ⟨a,b,e⟩
  · have au : a ≠ u := by
      rw [e,List.mem_singleton] at hit
      exact hit ▸ ne
    simp [mem_priv,prune,e,m,au,Ne.symm au]
  by_cases au : a = u
  · subst a
    have bu : b ≠ u := by
      have zb : z=b := by simpa [e,ne] using hit
      exact zb ▸ ne
    simp [mem_priv,prune,e,m,bu,Ne.symm bu]
  by_cases bu : b = u
  · subst b
    simp [mem_priv,prune,e,m,au,Ne.symm au]
  simp [mem_priv,prune,e,m,au,bu,Ne.symm au,Ne.symm bu]

theorem count_lower (nw : W.Nodup) (sw : W ⊆ A.flatten) (links : ∀ y ∈ W, u ∈ N y) :
    count N A + W.length ≤ count (prune N u) A := by
  have na := (nodup_split c.scene.data.clean).2.1
  have np : (priv N A.flatten).Nodup := List.Pairwise.filter _ na
  have dis : Avoid (priv N A.flatten) W :=
    fun y p w => (c.status (sw w)).2 p (links _ w)
  have sub : priv N A.flatten ++ W ⊆ priv (prune N u) A.flatten := by
    intro y m
    rcases List.mem_append.mp m with p | w
    · exact (c.status (mem_priv.mp p).1).1.mpr (.inl p)
    exact (c.status (sw w)).1.mpr (.inr (links _ w))
  have le := (dis.nd np nw).length_le_of_subset sub
  rwa [List.length_append] at le

theorem scene_reduced : Scene G (prune N u) (L.erase u) A := by
  obtain ⟨nl,na,dis⟩ := nodup_split c.scene.data.clean
  have clean := (dis.subset (show L.erase u ⊆ L from List.erase_subset)
    (List.Subset.refl _)).nd (nl.erase _) na
  refine ⟨⟨clean,c.scene.data.many,?_⟩,c.scene.loopless,
    c.scene.labels.subset List.erase_subset,?_,?_,c.scene.apart⟩
  · intro y m
    obtain ⟨z,hit,ne⟩ := c.survives m
    have has : z ∈ prune N u y := mem_prune.mpr ⟨hit,ne⟩
    have upper : (prune N u y).length ≤ 2 := by
      refine Nat.le_trans (List.filter_sublist ..).length_le ?_
      rcases c.scene.data.shape _ m with ⟨a,e⟩ | ⟨a,b,e⟩ <;> simp [e]
    cases e : prune N u y with
    | nil => simp [e] at has
    | cons a tail =>
      cases tail with
      | nil => exact .inl ⟨a,rfl⟩
      | cons b tail =>
        rw [e,List.length_cons,List.length_cons] at upper
        have eq := List.length_eq_zero_iff.mp (show tail.length=0 by omega)
        exact .inr ⟨a,b,by rw [eq]⟩
  · intro y m z h
    obtain ⟨hit,ne⟩ := mem_prune.mp h
    exact nl.mem_erase_iff.mpr ⟨ne,c.scene.localN _ m hit⟩
  intro y m z h adj
  obtain ⟨ne,zl⟩ := nl.mem_erase_iff.mp h
  exact mem_prune.mpr ⟨c.scene.incident _ m _ zl adj,ne⟩

/-- For the uniqueness part, put u back. Avoiding all new private
vertices excludes every possible contact with u. For the mandatory
root part, put back an arbitrary member of V instead. -/
theorem rigid_reduced : Rigid G (prune N u) x (L.erase u) A := by
  intro X nd sub ok big
  refine ⟨c.mandatory nd sub ok big,?_⟩
  intro safe
  have inc := reduced_sub sub
  have miss := c.missing sub
  have ok' : Independent G (u::X) := by
    apply ok.cons c.scene.loopless
    intro y m adj
    rcases List.mem_append.mp (inc m) with yl | ya
    · exact c.scene.labels _ c.label _ yl adj
    have hit := c.scene.incident _ ya _ c.label (Graph.adjacent.mpr (Graph.adjacent.mp adj).symm)
    exact safe _ m ((c.status ya).1.mpr (.inr hit))
  have free : Avoid (u::X) (priv N A.flatten) := by
    intro y m p
    have ya := (mem_priv.mp p).1
    rcases List.mem_cons.mp m with rfl | m
    · exact (nodup_split c.scene.data.clean).2.2 _ c.label ya
    exact safe _ m ((c.status ya).1.mpr (.inl p))
  rw [List.length_erase_of_mem c.label] at big
  have only := c.unique _ (List.nodup_cons.mpr ⟨miss,nd⟩)
    (List.cons_subset.mpr ⟨List.mem_append_left _ c.label,inc⟩)
    ok' (by rw [List.length_cons]; omega) (.head _) free
  intro y m
  exact (nodup_split c.scene.data.clean).1.mem_erase_iff.mpr
    ⟨fun e => miss (e ▸ m),only (.tail _ m)⟩

/-- A product of one interchangeable private vertex and a family in
the reduced graph. The second factor pays for the old private vertices
and any chosen list W of vertices that become private. -/
theorem product {P : Labels → Prop} (colors : A.length+2=L.length) (nv : V.Nodup)
    (nw : W.Nodup) (sw : W ⊆ A.flatten) (links : ∀ y ∈ W, u ∈ N y)
    (extend : ∀ v ∈ V, ∀ X, Fits (prune N u) (L.erase u) A X → P (v::X)) :
    Rich P (V.length-1 + count N A + W.length) := by
  have size : A.length+1=(L.erase u).length := by
    rw [List.length_erase_of_mem c.label]
    omega
  have scene := c.scene_reduced
  have tree := (scene.system c.root_remains size c.rigid_reduced).hierarchy
  have gain := (tree.gain scene.data c.root_remains).1
  have low := c.count_lower nw sw links
  rw [Nat.add_assoc]
  apply (choices nv c.live).product (gain.relax low (fun _ h => h)) (U:=V)
  · rintro _ ⟨v,hv,rfl⟩
    exact List.cons_subset.mpr ⟨hv,List.nil_subset _⟩
  · intro X f
    exact c.avoid.symm.subset (reduced_sub f.2.1) (List.Subset.refl _)
  rintro _ X ⟨v,hv,rfl⟩ f
  exact extend v hv X f

end Removal

#print axioms Removal.product

end HHW.ExactPairs.Rainbow.Terminal
