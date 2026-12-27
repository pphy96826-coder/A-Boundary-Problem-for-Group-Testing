import Budget.RainbowTrace
import Budget.RainbowTuranGeneral

/-!
# Counting the boundary of a minimum-degree neighborhood

In the one-edge stability argument, each vertex on the far side
adjacent to the near side costs at least one degree above its induced
degree. A missing edge inside the near side consequently leaves at
most two vertices to avoid on the far side.
-/

namespace HHW.ExactPairs.Rainbow.Near

open Graph

variable {G : Graph.Edges} {A B X F H D : Labels} {C : Groups} {u v a b : Nat}

def Complete (G : Graph.Edges) (A : Labels) :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → v ∈ neighbours u G

def Separated (G : Graph.Edges) (A B : Labels) :=
  ∀ u ∈ A, ∀ v ∈ B, v ∉ neighbours u G

def Between (G : Graph.Edges) (C : Groups) :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Separated G A B

def Exception (G : Graph.Edges) (C : Groups) (u v : Nat) :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ i ∈ A, ∀ j ∈ B,
    j ∈ neighbours i G → (i=u ∧ j=v) ∨ (i=v ∧ j=u)

def Normal (C : Groups) := ∀ H ∈ C, 3 ≤ H.length ∧ H.length ≤ 4

def Unbalanced (C : Groups) :=
  (∀ H ∈ C, 2 ≤ H.length ∧ H.length ≤ 5) ∧
  (∀ H ∈ C, ∀ D ∈ C, (H.length=2 ∨ H.length=5) →
    (D.length=2 ∨ D.length=5) → H=D)

def Support (G : Graph.Edges) (X : Labels) (r : Nat) :=
  ∀ Y : Labels, Y.Nodup → Y ⊆ X → Independent G Y → Y.length ≤ r

theorem full_bound (nd : A.Nodup) (inc : A ⊆ X) (comp : Complete G A)
    (m : u ∈ A) : A.length ≤ degree G X u+1 := by
  apply nd.length_le_of_subset (l₂:=u::((neighbours u G).filter (fun y => decide (y ∈ X))))
  intro v h
  by_cases eq : v=u
  · exact List.mem_cons.mpr (.inl eq)
  exact .tail _ (List.mem_filter.mpr ⟨comp _ m _ h (Ne.symm eq),decide_eq_true (inc h)⟩)

theorem degree_step (simple : ∀ u, (neighbours u G).Nodup)
    (inc : B ⊆ X) (u : Nat) : degree G B u ≤ degree G X u ∧
      (∀ v ∈ X, v ∉ B → v ∈ neighbours u G → degree G B u < degree G X u) := by
  let F := (neighbours u G).filter (fun z => decide (z ∈ B))
  let Q := (neighbours u G).filter (fun z => decide (z ∈ X))
  have n : F.Nodup := List.Pairwise.filter _ (simple _)
  have sub : F ⊆ Q := by
    intro z hz
    obtain ⟨e,m⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨e,decide_eq_true (inc (of_decide_eq_true m))⟩
  refine ⟨n.length_le_of_subset sub,?_⟩
  intro v vx vb e
  have miss : v ∉ F := by simp [F,vb]
  have incl : v::F ⊆ Q :=
    List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨e,decide_eq_true vx⟩,sub⟩
  exact (List.nodup_cons.mpr ⟨miss,n⟩).length_le_of_subset incl

noncomputable def frontier (G : Graph.Edges) (B A : Labels) := by
  classical
  exact B.filter (fun v => decide (∃ u ∈ A, v ∈ neighbours u G))

theorem mem_frontier : v ∈ frontier G B A ↔ v ∈ B ∧ ∃ u ∈ A, v ∈ neighbours u G := by
  classical
  simp [frontier]

theorem frontier_nd (nd : B.Nodup) (G : Graph.Edges) (A : Labels) :
    (frontier G B A).Nodup := List.Pairwise.filter _ nd

theorem frontier_cost (simple : ∀ u, (neighbours u G).Nodup)
    (inc : B ⊆ X) (other : A ⊆ X) (sep : Avoid A B) :
    total B (degree G B) + (frontier G B A).length ≤ total B (degree G X) := by
  classical
  have aux (F : Labels) :
      total F (degree G B) + (frontier G F A).length ≤ total F (degree G X) := by
    induction F with
    | nil => simp [total,frontier]
    | cons v F ih =>
      have a := degree_step simple inc v
      have eq : frontier G (v::F) A =
          if ∃ u ∈ A, v ∈ neighbours u G then v::frontier G F A else frontier G F A := by
        by_cases m : ∃ u ∈ A, v ∈ neighbours u G <;> simp [frontier,m]
      rw [eq]
      change degree G B v + total F (degree G B) + _ ≤ degree G X v + total F (degree G X)
      split
      · next yes =>
        obtain ⟨u,mu,e⟩ := yes
        have strict := a.2 u (other mu) (sep _ mu) (adj_symm e)
        rw [List.length_cons]
        omega
      omega
  exact aux B

theorem two_distinct (hu : u ∈ X) (hv : v ∈ X) (ne : u ≠ v) :
    2 ≤ X.length :=
  (show [u,v].Nodup by simp [ne]).length_le_of_subset (by simp [hu,hv] : [u,v] ⊆ X)

theorem unique_frontier (len : (frontier G B A).length ≤ 1)
    (a : u ∈ A) (b : v ∈ B) (edge : v ∈ neighbours u G)
    (i : a' ∈ A) (j : b' ∈ B) (other : b' ∈ neighbours a' G) : b'=v := by
  apply Classical.byContradiction
  intro ne
  have low := two_distinct
    (mem_frontier.mpr ⟨j,a',i,other⟩) (mem_frontier.mpr ⟨b,u,a,edge⟩) ne
  omega

theorem missing_incidence (simple : ∀ u, (neighbours u G).Nodup)
    (loopless : Loopless G)
    (perm : (A++B).Perm X) (dense : ∀ u ∈ A, A.length ≤ degree G X u+1)
    (au : u ∈ A) (av : v ∈ A) (ne : u ≠ v) (miss : v ∉ neighbours u G) :
    u ∈ frontier G A B := by
  have nu : u ∉ neighbours u G :=
    fun e => loopless _ _ ((adjacent.mp e).elim id id) rfl
  apply mem_frontier.mpr
  refine ⟨au,?_⟩
  apply Classical.byContradiction
  intro none
  let F := (neighbours u G).filter (fun z => decide (z ∈ X))
  have nd : (u::v::F).Nodup := List.nodup_cons.mpr
    ⟨by simp [F,nu,ne],List.nodup_cons.mpr
      ⟨by simp [F,miss],List.Pairwise.filter _ (simple u)⟩⟩
  have sub : u::v::F ⊆ A := by
    refine List.cons_subset.mpr ⟨au,List.cons_subset.mpr ⟨av,?_⟩⟩
    intro z m
    obtain ⟨e,t⟩ := List.mem_filter.mp m
    exact (List.mem_append.mp (perm.symm.subset (of_decide_eq_true t))).resolve_right
      (fun b => none ⟨z,b,adj_symm e⟩)
  have cost : degree G X u + 2 ≤ A.length := nd.length_le_of_subset sub
  have low := dense _ au
  omega

theorem missing_pair_cost (simple : ∀ u, (neighbours u G).Nodup)
    (loopless : Loopless G) (n : X.Nodup)
    (perm : (A++B).Perm X) (dense : ∀ u ∈ A, A.length ≤ degree G X u+1)
    (au : u ∈ A) (av : v ∈ A) (ne : u ≠ v) (miss : v ∉ neighbours u G) :
    total B (degree G B)+2 ≤ total B (degree G X) := by
  have f := missing_incidence simple loopless perm dense au av ne miss
  have r := missing_incidence simple loopless perm dense av au (Ne.symm ne)
    (fun e => miss (adj_symm e))
  obtain ⟨_,_,sep⟩ := nodup_split (perm.symm.nodup n)
  have ax := (List.subset_append_left _ _).trans perm.subset
  have bx := (List.subset_append_right _ _).trans perm.subset
  obtain ⟨_,a,eu⟩ := (mem_frontier.mp f).2
  obtain ⟨_,b,ev⟩ := (mem_frontier.mp r).2
  have low (i : Nat) : degree G B i ≤ degree G X i := (degree_step simple bx i).1
  have ex (i : Nat) (m : i ∈ B) :
      degree G B i + (if i ∈ neighbours u G then 1 else 0) +
        (if i ∈ neighbours v G then 1 else 0) ≤ degree G X i := by
    let F := (neighbours i G).filter (fun z => decide (z ∈ B))
    let T := (neighbours i G).filter (fun z => decide (z ∈ X))
    have sub : F ⊆ T := by
      intro z h
      obtain ⟨e,q⟩ := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨e,decide_eq_true (bx (of_decide_eq_true q))⟩
    by_cases i1 : i ∈ neighbours u G <;> by_cases i2 : i ∈ neighbours v G
    · simp only [if_pos i1,if_pos i2]
      have iu : u ∈ T := List.mem_filter.mpr ⟨adj_symm i1,decide_eq_true (ax au)⟩
      have iv : v ∈ T := List.mem_filter.mpr ⟨adj_symm i2,decide_eq_true (ax av)⟩
      have nd : (u::v::F).Nodup := List.nodup_cons.mpr
        ⟨by simp [F,ne,sep _ au],List.nodup_cons.mpr
          ⟨by simp [F,sep _ av],List.Pairwise.filter _ (simple i)⟩⟩
      exact nd.length_le_of_subset (List.cons_subset.mpr ⟨iu,List.cons_subset.mpr ⟨iv,sub⟩⟩)
    · simp only [if_pos i1,if_neg i2,Nat.add_zero]
      exact (degree_step simple bx i).2 _ (ax au) (sep _ au) (adj_symm i1)
    · simp only [if_neg i1,if_pos i2,Nat.add_zero]
      exact (degree_step simple bx i).2 _ (ax av) (sep _ av) (adj_symm i2)
    simp only [if_neg i1,if_neg i2,Nat.add_zero]
    exact low i
  have aux (F : Labels) (sub : F ⊆ B) :
      total F (degree G B) + (F.filter (fun z => decide (z ∈ neighbours u G))).length +
        (F.filter (fun z => decide (z ∈ neighbours v G))).length ≤ total F (degree G X) := by
    induction F with
    | nil => simp [total]
    | cons z F ih =>
      obtain ⟨m,s⟩ := List.cons_subset.mp sub
      have lower := ex z m
      have hi := ih s
      change degree G B z + total F (degree G B) + _ + _ ≤ degree G X z + total F (degree G X)
      by_cases f1 : z ∈ neighbours u G <;> by_cases f2 : z ∈ neighbours v G <;>
        simp [f1,f2] at lower ⊢ <;> omega
  have p := aux B (List.Subset.refl _)
  have p1 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨a,decide_eq_true (adj_symm eu)⟩ :
      _ ∈ B.filter (fun z => decide (z ∈ neighbours u G)))
  have p2 := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨b,decide_eq_true (adj_symm ev)⟩ :
      _ ∈ B.filter (fun z => decide (z ∈ neighbours v G)))
  omega

end HHW.ExactPairs.Rainbow.Near
