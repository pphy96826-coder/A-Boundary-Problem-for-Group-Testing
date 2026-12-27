import Std

/-!
# Colored forests at full rank

Each color admits a nonempty set of unordered edges on a finite list
of labels. We use the forest property in counting form. A nonempty
label set cannot contain an edge of each of as many colors as labels.
At full rank this implies a binary hierarchy of cuts.
-/

namespace HHW.ExactPairs.Rainbow

variable {κ : Type} {E : κ → Nat → Nat → Prop} {L : List Nat} {C : List κ}

/-- The color classes have one fewer color than there are labels.
    In particular every choice of one edge per color is a tree. -/
structure System (E : κ → Nat → Nat → Prop) (L : List Nat) (C : List κ) : Prop where
  labels : L.Nodup
  colors : C.Nodup
  size : C.length+1=L.length
  live : ∀ i ∈ C, ∃ u v, E i u v
  bound : ∀ i ∈ C, ∀ u v, E i u v → u ∈ L ∧ v ∈ L
  forest : ∀ V : List Nat, V.Nodup → V ⊆ L → V ≠ [] →
    ∀ U : List κ, U.Nodup → U ⊆ C →
    (∀ i ∈ U, ∃ u ∈ V, ∃ v ∈ V, E i u v) → U.length < V.length

/-- The node indexed by i puts the endpoints of every edge of color i
    in different child subtrees. -/
inductive Hierarchy (E : κ → Nat → Nat → Prop) : List Nat → List κ → Prop where
  | leaf (u : Nat) : Hierarchy E [u] []
  | node {L : List Nat} {C : List κ} (i : κ)
    {left right : List Nat} {before after : List κ}
    (labels : L.Perm (left ++ right))
    (colors : C.Perm (i :: (before ++ after)))
    (across : ∀ u v, E i u v →
      (u ∈ left ∧ v ∈ right) ∨ (u ∈ right ∧ v ∈ left))
    (a : Hierarchy E left before) (b : Hierarchy E right after) :
    Hierarchy E L C

def Separates (L : List Nat) (f : Nat → Bool) :=
  ∃ u ∈ L, ∃ v ∈ L, f u ≠ f v

def Cross (E : κ → Nat → Nat → Prop) (i : κ) (f : Nat → Bool) :=
  ∀ u v, E i u v → f u ≠ f v

theorem System.available (s : System E L C) :
    ∃ p : κ → Nat × Nat, ∀ i ∈ C, E i (p i).1 (p i).2 := by
  classical
  have h : ∀ i, ∃ e : Nat × Nat, i ∈ C → E i e.1 e.2 := by
    intro i
    by_cases hi : i ∈ C
    · obtain ⟨u,v,h⟩ := s.live i hi
      exact ⟨(u,v),fun _ => h⟩
    exact ⟨(0,0),fun m => False.elim (hi m)⟩
  exact Classical.axiomOfChoice h

/-- Every nonconstant two-coloring of the labels has a forced color
    across the cut. -/
theorem System.cross (s : System E L C) {f : Nat → Bool} (sep : Separates L f) :
    ∃ i ∈ C, Cross E i f := by
  classical
  apply Classical.byContradiction
  intro bad
  have avoid (i : κ) (m : i ∈ C) : ∃ u v, E i u v ∧ f u = f v := by
    apply Classical.byContradiction
    intro h
    exact bad ⟨i,m,fun u v e eq => h ⟨u,v,e,eq⟩⟩
  let pred : κ → Bool := fun i => decide (∃ u v, E i u v ∧ f u = true ∧ f v = true)
  have low : L.filter f ≠ [] := by
    obtain ⟨u,hu,v,hv,e⟩ := sep
    by_cases h : f u = true
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu,h⟩)
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hv,by cases a : f u <;> cases b : f v <;> grind⟩)
  have high : L.filter (fun i => !(f i)) ≠ [] := by
    obtain ⟨u,hu,v,hv,e⟩ := sep
    by_cases h : f u = false
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu,by simp [h]⟩)
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hv,by cases a : f u <;> cases b : f v <;> grind⟩)
  have a := s.forest _ (List.Pairwise.filter _ s.labels)
    (List.filter_sublist ..).subset low (C.filter pred)
    (List.Pairwise.filter _ s.colors) (List.filter_sublist ..).subset (by
      intro i hi
      obtain ⟨mi,yes⟩ := List.mem_filter.mp hi
      obtain ⟨u,v,h,x,y⟩ := of_decide_eq_true yes
      obtain ⟨mu,mv⟩ := s.bound _ mi _ _ h
      exact ⟨u,List.mem_filter.mpr ⟨mu,x⟩,v,List.mem_filter.mpr ⟨mv,y⟩,h⟩)
  have b := s.forest _ (List.Pairwise.filter _ s.labels)
    (List.filter_sublist ..).subset high (C.filter (fun i => !(pred i)))
    (List.Pairwise.filter _ s.colors) (List.filter_sublist ..).subset (by
      intro i hi
      obtain ⟨mi,no⟩ := List.mem_filter.mp hi
      obtain ⟨u,v,h,eq⟩ := avoid _ mi
      obtain ⟨mu,mv⟩ := s.bound _ mi _ _ h
      have x : f u = false := by
        cases t : f u with
        | false => rfl
        | true =>
          have pos : pred i = true := decide_eq_true ⟨u,v,h,t,eq.symm.trans t⟩
          simp [pos] at no
      exact ⟨u,List.mem_filter.mpr ⟨mu,by simp [x]⟩,v,List.mem_filter.mpr
        ⟨mv,by simp [← eq,x]⟩,h⟩)
  have v := (List.filter_append_perm f L).length_eq
  have u := (List.filter_append_perm pred C).length_eq
  rw [List.length_append] at v u
  have z := s.size
  omega

variable {p : κ → Nat × Nat}

private theorem grow (nd : L.Nodup) (small : C.length+1 < L.length)
    (bound : ∀ i ∈ C, (p i).1 ∈ L ∧ (p i).2 ∈ L)
    {U : List κ} {V : List Nat} (nu : U.Nodup) (uc : U ⊆ C)
    (nv : V.Nodup) (vl : V ⊆ L) (eq : U.length+1=V.length)
    (cover : ∀ i ∈ U, (p i).1 ∈ V ∧ (p i).2 ∈ V) :
    ∃ f : Nat → Bool, Separates L f ∧ ∀ i ∈ C, f (p i).1 = f (p i).2 := by
  classical
  by_cases all : ∀ i ∈ C, (p i).1 ∈ V ↔ (p i).2 ∈ V
  · have len := nu.length_le_of_subset uc
    obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil V (List.length_pos_iff.mp (by omega))
    have out : ∃ v ∈ L, v ∉ V := by
      apply Classical.byContradiction
      intro t
      have sb : L ⊆ V := fun i mi => Classical.byContradiction (fun m => t ⟨i,mi,m⟩)
      have := nd.length_le_of_subset sb
      omega
    obtain ⟨v,mv,no⟩ := out
    refine ⟨fun a => decide (a ∈ V),⟨u,vl mu,v,mv,by simp [mu,no]⟩,?_⟩
    intro i mi
    simp [all i mi]
  have some : ∃ i ∈ C, ¬ ((p i).1 ∈ V ↔ (p i).2 ∈ V) := by
    apply Classical.byContradiction
    intro none
    exact all (fun i mi => Classical.byContradiction (fun h => none ⟨i,mi,h⟩))
  obtain ⟨i,mi,bad⟩ := some
  have free : i ∉ U := fun h => bad (iff_of_true (cover _ h).1 (cover _ h).2)
  obtain ⟨x,mx,out,both⟩ :
      ∃ x ∈ L, x ∉ V ∧ (p i).1 ∈ x::V ∧ (p i).2 ∈ x::V := by
    obtain ⟨b1,b2⟩ := bound i mi
    by_cases y : (p i).1 ∈ V
    · refine ⟨(p i).2,b2,fun h => bad (iff_of_true y h),.tail _ y,.head _⟩
    refine ⟨(p i).1,b1,y,.head _,.tail _ (Classical.byContradiction ?_)⟩
    intro h
    exact bad (iff_of_false y h)
  refine grow nd small bound (U:=i::U) (V:=x::V) (List.nodup_cons.mpr ⟨free,nu⟩)
    (List.cons_subset.mpr ⟨mi,uc⟩) (List.nodup_cons.mpr ⟨out,nv⟩)
    (List.cons_subset.mpr ⟨mx,vl⟩) (by simp [eq]) ?_
  intro j hj
  rcases List.mem_cons.mp hj with rfl | m
  · exact both
  exact ⟨.tail _ (cover _ m).1,.tail _ (cover _ m).2⟩
termination_by C.length-U.length
decreasing_by
  have h := (List.nodup_cons.mpr ⟨free,nu⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨mi,uc⟩)
  simp only [List.length_cons] at *
  omega

/-- The fundamental cuts of an arbitrary choice of one edge per color. -/
theorem System.cuts [DecidableEq κ] (s : System E L C)
    (pick : ∀ i ∈ C, E i (p i).1 (p i).2) :
    ∃ f : κ → Nat → Bool, ∀ i ∈ C, Cross E i (f i) ∧
      ∀ j ∈ C, j ≠ i → f i (p j).1 = f i (p j).2 := by
  classical
  refine Classical.axiomOfChoice (r:=fun i (g : Nat → Bool) => i ∈ C → Cross E i g ∧
    ∀ j ∈ C, j ≠ i → g (p j).1 = g (p j).2) ?_
  intro i
  by_cases mi : i ∈ C
  · obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil L
      (List.length_pos_iff.mp (by have := s.size; omega))
    have small : (C.erase i).length+1<L.length := by
      have := s.size
      rw [List.length_erase_of_mem mi]
      have := List.length_pos_of_mem mi
      omega
    have bd (j : κ) (mj : j ∈ C.erase i) :=
      s.bound j (List.erase_subset mj) _ _ (pick j (List.erase_subset mj))
    obtain ⟨f,sep,avoid⟩ := grow (p:=p) s.labels small bd (U:=[]) (V:=[x]) (by simp)
      (by simp) (by simp) (by simp [mx]) rfl (by simp)
    obtain ⟨j,mj,forced⟩ := s.cross sep
    have eq : j = i := by
      apply Classical.byContradiction
      intro bad
      exact forced _ _ (pick j mj) (avoid j (s.colors.mem_erase_iff.mpr ⟨bad,mj⟩))
    subst j
    exact ⟨f,fun _ => ⟨forced,fun j m h => avoid j
      (s.colors.mem_erase_iff.mpr ⟨h,m⟩)⟩⟩
  exact ⟨fun _ => false,fun h => False.elim (mi h)⟩

end HHW.ExactPairs.Rainbow
