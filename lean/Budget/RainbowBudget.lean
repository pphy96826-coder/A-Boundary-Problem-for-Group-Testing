import Budget.RainbowScene
import Budget.PairShadow

/-!
# Charging the private vertices to an actual continuation tree

At the critical query every independent set one label below the
maximum is a possible good set. The shadow argument can be applied
separately to every chosen nonempty subfamily of maximum sets.
-/

namespace HHW.ExactPairs.Rainbow

variable {G : Graph.Edges} {N : Neighbors} {x n d h r : Nat} {L X : Labels}
    {C : Groups} {P : Labels → Prop}

theorem independent_cover (dom : Graph.Within (List.range n) G) (nd : X.Nodup)
    (sub : X ⊆ List.range n) (ind : Graph.Independent G X) (len : X.length+d=n) :
    Shadow.Family n d G (minus (List.range n) X) := by
  have sz := minus_size List.nodup_range nd sub
  rw [List.length_range] at sz
  refine ⟨⟨List.Pairwise.filter _ List.nodup_range,(List.filter_sublist ..).subset,
    by omega,by simp⟩,?_⟩
  intro u v e
  obtain ⟨a,b⟩ := dom _ _ e
  by_cases chosen : u ∈ X
  · exact .inr (mem_minus.mpr ⟨b,fun m => ind _ chosen _ m (Graph.adjacent.mpr (.inl e))⟩)
  exact .inl (mem_minus.mpr ⟨a,chosen⟩)

theorem extend_cover (fx : Shadow.Family n d G X)
    (hx : x < n) (miss : x ∉ X) : Shadow.Family n (d+1) G (x::X) := by
  refine ⟨⟨List.nodup_cons.mpr ⟨miss,fx.1.1⟩,
    List.cons_subset.mpr ⟨List.mem_range.mpr hx,fx.1.2.1⟩,
    by simp [fx.1.2.2.1],by simp⟩,?_⟩
  intro i j e
  exact (fx.2 _ _ e).imp (fun m => .tail _ m) (fun m => .tail _ m)

/-- The argument uses the height of the full continuation, with no
    requirement that remaining answers have already been fixed. -/
theorem Scene.budget (s : Scene G N L C) (t : Tree n h P)
    (host : L++C.flatten ⊆ List.range n) (size : L.length+d=n) (many : 2 ≤ L.length)
    (dom : Graph.Within (List.range n) G) (ok : ∀ X, Shadow.Family n (d+1) G X → P X)
    (short : h ≤ r+(L.length+1)/2) : Budget (Fits N L C) r := by
  rintro F ⟨W,w⟩ sub
  let B := fun Z => ∃ X, F X ∧ Z=minus (List.range n) X
  have live : ∃ Z, B Z := ⟨_,W,w,rfl⟩
  have covered (Z : Labels) (m : B Z) : Shadow.Family n d G Z := by
    obtain ⟨X,f,rfl⟩ := m
    have a := sub X f
    exact independent_cover dom a.1 (a.2.1.trans host) (s.fits a)
      (by rw [a.2.2.1,size])
  have room (Z : Labels) (m : B Z) : Z.length + ([] : Labels).length + L.length ≤ n := by
    rw [(covered _ m).1.2.2.1,List.length_nil]
    omega
  have openSet : Shadow.Open n [] B P :=
    fun Z m _ hx miss _ => ok _ (extend_cover (covered _ m) hx miss)
  obtain ⟨K,_,⟨X,f,rfl⟩,mark,length,unique⟩ := Shadow.extract t live room many openSet
  refine ⟨K,X,f,fun u m k => (mem_minus.mp (mark k)).2 m,?_,by omega⟩
  intro Y g free i iy
  have small : K ⊆ minus (List.range n) Y :=
    fun j jk => mem_minus.mpr ⟨(mem_minus.mp (mark jk)).1,fun jy => free j jy jk⟩
  have big := unique _ ⟨Y,g,rfl⟩ small
  apply Classical.byContradiction
  intro no
  exact (mem_minus.mp (big (mem_minus.mpr ⟨host ((sub _ g).2.1 iy),no⟩))).2 iy

/-- A private pair or a private color among groups all of size at
    least three has a shared neighbor at a tight critical node. -/
theorem Scene.private_regular (s : Scene G N L C)
    (root : x ∈ L) (colors : C.length+1=L.length) (rigid : Rigid G N x L C)
    (t : Tree n h P) (host : L++C.flatten ⊆ List.range n)
    (size : L.length+d=n) (many : 2 ≤ L.length)
    (dom : Graph.Within (List.range n) G) (ok : ∀ X, Shadow.Family n (d+1) G X → P X)
    (short : h ≤ count N C+(L.length+1)/2) : Regular N C :=
  (s.system root colors rigid).private_regular s.data root
    (s.budget t host size many dom ok short)

#print axioms Scene.budget
#print axioms Scene.private_regular

end HHW.ExactPairs.Rainbow
