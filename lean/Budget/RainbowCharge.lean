import Budget.RainbowChargeCore

/-!
# Charging a common contact, with optional restoration

The tree budget applies to arbitrary families of independent sets,
including those formed after restoring vertices. This avoids requiring
the restored color classes and the removed private color to form a
single scene, or requiring at least two surviving private choices.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

variable {G : Graph.Edges} {N : Neighbors} {x u n h d r k : Nat}
    {L V W : Labels} {A : Groups} {P : Labels → Prop}

/-- Independent sets on the original ground set, at a specified size. -/
def IndependentSets (G : Graph.Edges) (n k : Nat) (X : Labels) :=
  X.Nodup ∧ X ⊆ List.range n ∧ Independent G X ∧ X.length=k

/-- Shadow extraction in the original graph, without imposing any
particular division of the vertices into color classes. -/
theorem independent_budget (t : Tree n h P) (size : k+d=n) (many : 2 ≤ k)
    (dom : Graph.Within (List.range n) G) (ok : ∀ X, Shadow.Family n (d+1) G X → P X)
    (short : h ≤ r+(k+1)/2) : Budget (IndependentSets G n k) r := by
  rintro F ⟨W,w⟩ sub
  let B := fun Z => ∃ X, F X ∧ Z=minus (List.range n) X
  have live : ∃ Z, B Z := ⟨_,W,w,rfl⟩
  have covered (Z : Labels) (m : B Z) : Shadow.Family n d G Z := by
    obtain ⟨X,f,rfl⟩ := m
    obtain ⟨nd,s,ind,len⟩ := sub X f
    exact independent_cover dom nd s ind (by rw [len,size])
  have room (Z : Labels) (m : B Z) : Z.length + ([] : Labels).length + k ≤ n := by
    rw [(covered _ m).1.2.2.1,List.length_nil]
    omega
  have openSet : Shadow.Open n [] B P :=
    fun Z m _ hx miss _ => ok _ (extend_cover (covered _ m) hx miss)
  obtain ⟨K,_,⟨X,f,rfl⟩,mark,length,unique⟩ := Shadow.extract t live room many openSet
  refine ⟨K,X,f,fun u m a => (mem_minus.mp (mark a)).2 m,?_,by omega⟩
  intro Y g free i iy
  have small : K ⊆ minus (List.range n) Y :=
    fun j jk => mem_minus.mpr ⟨(mem_minus.mp (mark jk)).1,fun jy => free j jy jk⟩
  have big := unique _ ⟨Y,g,rfl⟩ small
  apply Classical.byContradiction
  intro no
  exact (mem_minus.mp (big (mem_minus.mpr ⟨(sub _ g).2.1 iy,no⟩))).2 iy

/-- Transfer the product cost to a budget on the original independent sets. -/
theorem Removal.charge (c : Removal G N x u L V A) (colors : A.length+2=L.length)
    (nv : V.Nodup) (nw : W.Nodup) (sw : W ⊆ A.flatten) (links : ∀ y ∈ W, u ∈ N y)
    (host : L++(V++A.flatten) ⊆ List.range n)
    (bound : Budget (IndependentSets G n L.length) r) :
    V.length-1 + count N A + W.length ≤ r := by
  refine (c.product colors nv nw sw links ?_).le_budget bound
  intro v m X f
  obtain ⟨nd,sub,ind⟩ := c.augment m f.1 f.2.1 (c.scene_reduced.fits f)
  refine ⟨nd,sub.trans host,ind,?_⟩
  rw [List.length_cons,f.2.2.1,List.length_erase_of_mem c.label]
  omega

/-- The common-contact charge (10). Here A comprises all remaining
colors, including any restored vertices, V comprises the available
private choices, and W is any list of distinct vertices adjacent to u
in the remaining colors. Only uniqueness for sets containing u is used. -/
theorem charge (s : Scene G N L A) (colors : A.length+2=L.length) (root : x ∈ L)
    (force : ∀ X : Labels, X.Nodup → X ⊆ L++(V++A.flatten) → Independent G X →
      L.length ≤ X.length → x ∈ X)
    (unique : ∀ X : Labels, X.Nodup → X ⊆ L++A.flatten → Independent G X →
      L.length ≤ X.length → u ∈ X → Avoid X (priv N A.flatten) → X ⊆ L)
    (nv : V.Nodup) (ne : V ≠ []) (dis : Avoid V (L++A.flatten))
    (same : ∀ v ∈ V, contacts G L v=[u])
    (apart : ∀ v ∈ V, ∀ y ∈ A.flatten, y ∉ neighbours v G)
    (nw : W.Nodup) (sw : W ⊆ A.flatten) (links : ∀ y ∈ W, u ∈ N y)
    (t : Tree n h P) (host : L++(V++A.flatten) ⊆ List.range n)
    (size : L.length+d=n) (dom : Graph.Within (List.range n) G)
    (ok : ∀ X, Shadow.Family n (d+1) G X → P X)
    (short : h ≤ r+(L.length+1)/2) :
    V.length-1 + count N A + W.length ≤ r := by
  obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ ne
  have label := (mem_contacts.mp (show u ∈ contacts G L v by simp [same _ m])).2
  have only (i : Nat) (iv : i ∈ V) (y : Nat) (yl : y ∈ L) (adj : y ∈ neighbours i G) :
      y=u := by
    have hit := mem_contacts.mpr ⟨adj,yl⟩
    rw [same _ iv] at hit
    exact List.mem_singleton.mp hit
  have c : Removal G N x u L V A :=
    ⟨s,root,label,ne,dis,only,apart,force,unique⟩
  exact c.charge colors nv nw sw links host (independent_budget t size (by omega) dom ok short)

#print axioms charge

end HHW.ExactPairs.Rainbow.Terminal
