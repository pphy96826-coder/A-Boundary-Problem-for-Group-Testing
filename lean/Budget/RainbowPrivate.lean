import Budget.RainbowBlock

/-!
# Private colors at equality

The deletion budget is the number of vertices that have just one actual
neighbor in the original independent set. At equality a two-vertex color
containing a private vertex must have a common neighbor. If every color
has at least three vertices, the conclusion holds for every private
color.
-/

namespace HHW.ExactPairs.Rainbow

variable {N : Neighbors} {x : Nat} {H D L M V : Labels} {A B C : Groups}

def Wide (C : Groups) := ∀ H ∈ C, 3 ≤ H.length

def Regular (N : Neighbors) (C : Groups) :=
  ∀ H ∈ C, priv N H ≠ [] → H.length=2 ∨ Wide C → Shared N H

def Gain (N : Neighbors) (L : Labels) (C : Groups) :=
  Rich (Fits N L C) (count N C) ∧
    (¬ Regular N C → Rich (Fits N L C) (count N C+1))

private theorem regular_append (q : C.Perm (A++B))
    (a : Regular N A) (b : Regular N B) : Regular N C := by
  intro H m hp test
  rcases List.mem_append.mp (q.subset m) with u | v
  · apply a _ u hp
    exact test.imp_right (fun w J j => w _ (q.symm.subset (List.mem_append_left _ j)))
  apply b _ v hp
  exact test.imp_right (fun w J j => w _ (q.symm.subset (List.mem_append_right _ j)))

theorem Gain.merge (s : Data N L C) (p : L.Perm (M++V))
    (q : C.Perm (A++B)) (a : Gain N M A) (b : Gain N V B) : Gain N L C := by
  unfold Gain
  rw [count_perm N q,count_append]
  refine ⟨Rich.merge s p q a.1 b.1,?_⟩
  intro bad
  by_cases left : Regular N A
  · have right : ¬ Regular N B := fun h => bad (regular_append q left h)
    rw [Nat.add_assoc]
    exact Rich.merge s p q a.1 (b.2 right)
  have cost := Rich.merge s p q (a.2 left) b.1
  exact cost.relax (by omega) (fun _ h => h)

private theorem light (many : ∀ H ∈ A, 2 ≤ H.length) (live : A ≠ [])
    (le : weight A ≤ 1) : ∃ H, A=[H] ∧ H.length=2 := by
  have lower := weight_ge many
  have pos := List.length_pos_iff.mpr live
  obtain ⟨H,rfl⟩ := List.length_eq_one_iff.mp (by omega : A.length=1)
  have size := many H (.head _)
  simp [weight] at le
  exact ⟨H,rfl,by omega⟩

theorem Block.score (b : Block x N L A H) (outside : x ∉ L)
    (ifone : L.length=1 → Shared N H) : Gain N L (H::A) := by
  have none : ∀ J ∈ A, priv N J = [] := by
    intro J m
    apply Classical.byContradiction
    intro ne
    obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨h,v,n⟩ := mem_priv.mp my
    exact outside (b.tree.bound J m x v ⟨y,h,.inr ⟨n,rfl⟩⟩).1
  have rule (ok : priv N H ≠ [] → H.length=2 ∨ Wide (H::A) → Shared N H) :
      Regular N (H::A) := by
    intro J m j live
    rcases List.mem_cons.mp m with rfl | ma
    · exact ok j live
    exact False.elim (j (none _ ma))
  unfold Gain
  rw [count_cons, no_private b.tree outside,Nat.add_zero]
  by_cases empty : priv N H=[]
  · rw [empty]
    exact ⟨b.data.trivial,fun h => False.elim (h
      (rule (fun z => False.elim (z empty))))⟩
  by_cases one : L.length=1
  · exact ⟨b.single one,fun h =>
      False.elim (h (rule (fun _ _ => ifone one)))⟩
  have pos := List.length_pos_iff.mpr empty
  have num := b.tree.size
  have weight := weight_ge b.localData.1.many
  have all := b.all_choices empty
  refine ⟨all.relax (by omega) (fun _ h => h),?_⟩
  intro bad
  by_cases high : 2 ≤ Rainbow.weight A
  · exact all.relax (by omega) (fun _ h => h)
  obtain ⟨D,rfl,size⟩ := light b.localData.1.many (List.length_pos_iff.mp
    (by omega)) (by omega)
  have small : H.length=2 := by
    apply Classical.byContradiction
    intro big
    apply bad
    apply rule
    intro _ test
    have wide := test.resolve_left big
    have sz := wide D (.tail _ (.head _))
    omega
  exact b.two empty small

private theorem branch (s : Data N L C) (p : L.Perm (M++V)) (q : C.Perm (H::(A++B)))
    (cross : ∀ u v, Edges x N H u v →
      (u ∈ M ∧ v ∈ V) ∨ (u ∈ V ∧ v ∈ M))
    (t : Hierarchy (Edges x N) M A) (root : x ∈ V)
    (ih : Data N V B → Gain N V B) : Gain N L C := by
  have qq : C.Perm ((H::A)++B) := q
  obtain ⟨left,right,_⟩ := s.split p qq
  have sep := (nodup_split (p.nodup (nodup_split s.clean).1)).2.2
  have away : x ∉ M := fun m => sep _ m root
  have side (y z : Nat) (m : y ∈ H) (eq : N y=[z]) : z ∈ M := by
    rcases cross x z ⟨y,m,.inr ⟨eq,rfl⟩⟩ with h | h
    · exact False.elim (away h.1)
    exact h.2
  have block : Block x N M A H := by
    refine ⟨left,t,?_⟩
    intro y m
    obtain ⟨h,z,eq⟩ := mem_priv.mp m
    have v := side _ _ h eq
    simpa [eq] using v
  have shared : M.length=1 → Shared N H := by
    intro one
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
    refine ⟨u,?_⟩
    intro y m
    rcases left.shape y (group_mem (.head _) m) with ⟨z,eq⟩ | ⟨a,b,eq⟩
    · have zy := side _ _ m eq
      simp at zy
      simp [eq,zy]
    rcases cross a b ⟨y,m,.inl eq⟩ with h | h
    · have z : a=u := by simpa using h.1
      simp [eq,z]
    have z : b=u := by simpa using h.2
    simp [eq,z]
  exact Gain.merge s p qq (block.score away shared) (ih right)

theorem Hierarchy.gain (t : Hierarchy (Edges x N) L C) (s : Data N L C)
    (root : x ∈ L) : Gain N L C := by
  induction t with
  | leaf u =>
    refine ⟨s.trivial,?_⟩
    intro h
    exact False.elim (h (by simp [Regular]))
  | @node L C i l r a b p q cross tl tr ihl ihr =>
    rcases List.mem_append.mp (p.subset root) with left | right
    · have pl : L.Perm (r++l) := p.trans List.perm_append_comm
      have pc : C.Perm (i::(b++a)) := q.trans (List.Perm.cons _ List.perm_append_comm)
      exact branch s pl pc (fun u v e => (cross u v e).symm) tr left (fun d => ihl d left)
    exact branch s p q cross tl right (fun d => ihr d right)

/-- The precise deletion assumption needed from an equality argument. -/
def Budget (P : Labels → Prop) (r : Nat) :=
  ∀ F : Labels → Prop, (∃ X, F X) → (∀ X, F X → P X) →
    ∃ K X, F X ∧ Avoid X K ∧ (∀ Y, F Y → Avoid Y K → Y ⊆ X) ∧ K.length ≤ r

theorem Rich.le_budget {P : Labels → Prop} {r k : Nat}
    (rich : Rich P k) (bound : Budget P r) : k ≤ r := by
  obtain ⟨F,live,sub,cost⟩ := rich
  obtain ⟨K,X,f,free,iso,len⟩ := bound F live sub
  exact Nat.le_trans (cost K X f free iso) len

theorem System.private_regular (z : System (Edges x N) L C)
    (s : Data N L C) (root : x ∈ L)
    (bound : Budget (Fits N L C) (count N C)) : Regular N C := by
  apply Classical.byContradiction
  intro bad
  have extra := ((z.hierarchy.gain s root).2 bad).le_budget bound
  omega

theorem System.private_pair (z : System (Edges x N) L C)
    (s : Data N L C) (root : x ∈ L)
    (bound : Budget (Fits N L C) (count N C))
    (mem : H ∈ C) (has : priv N H ≠ []) (two : H.length=2) : Shared N H :=
  z.private_regular s root bound H mem has (.inl two)

theorem System.private_wide (z : System (Edges x N) L C)
    (s : Data N L C) (root : x ∈ L)
    (bound : Budget (Fits N L C) (count N C))
    (mem : H ∈ C) (has : priv N H ≠ []) (wide : Wide C) : Shared N H :=
  z.private_regular s root bound H mem has (.inr wide)

#print axioms Hierarchy.gain
#print axioms System.private_pair
#print axioms System.private_wide

end HHW.ExactPairs.Rainbow
