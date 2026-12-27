import Budget.RainbowNearCore

/-!
# Quantized slack in the first Turán deletion
-/

namespace HHW.ExactPairs.Rainbow.Near
open Graph

variable {G : Graph.Edges} {A B X : Labels} {r q : Nat}

def Standard (q : Nat) (H : Labels) := H.length=q ∨ H.length=q+1

def AdjacentSize (q : Nat) (H : Labels) := H.length+1=q ∨ H.length=q+2

def Exact (G : Graph.Edges) (X : Labels) (r q : Nat) :=
  total X (degree G X) + r*(q*(q+1)) = X.length*q+X.length*q

def NearBy (G : Graph.Edges) (X : Labels) (r q : Nat) :=
  total X (degree G X) + r*(q*(q+1)) ≤ X.length*q+X.length*q+2

def Spent (G : Graph.Edges) (X : Labels) (r q : Nat) :=
  total X (degree G X) + r*(q*(q+1)) = X.length*q+X.length*q+2

theorem step_bound {s q : Nat}
    (le : s*s + q*(q+1) ≤ s*q+s*q+s+2) :
    ((s=q ∨ s=q+1) ∧ s*s+q*(q+1)=s*q+s*q+s) ∨
    ((s+1=q ∨ s=q+2) ∧ s*s+q*(q+1)=s*q+s*q+s+2) := by
  by_cases small : s ≤ q
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le small
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z s] at le ⊢
    have lt : z ≤ 1 := by
      by_cases high : 2 ≤ z
      · have := Nat.mul_le_mul_right z high
        omega
      omega
    rcases (by omega : z=0 ∨ z=1) with rfl | rfl <;> omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q+1≤s)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z q] at le ⊢
  have lt : z ≤ 1 := by
    by_cases high : 2 ≤ z
    · have := Nat.mul_le_mul_right z high
      omega
    omega
  rcases (by omega : z=0 ∨ z=1) with rfl | rfl <;> omega

structure Peel (G : Graph.Edges) (X A B : Labels) (r : Nat) : Prop where
  perm : (A++B).Perm X
  dense : ∀ i ∈ A, A.length ≤ degree G X i+1
  small : Support G B r

theorem peel (active : X ≠ []) (loopless : Loopless G) (nd : X.Nodup)
    (bound : Support G X (r+1)) :
    ∃ A B, Peel G X A B r := by
  obtain ⟨x,hx,lo⟩ := Turan.least (degree G X) active
  let p := fun y => decide (y=x ∨ y ∈ neighbours x G)
  let A := X.filter p
  let B := X.filter (fun y => !(p y))
  have na : A.Nodup := List.Pairwise.filter _ nd
  have ax : A ⊆ X := (List.filter_sublist ..).subset
  have bx : B ⊆ X := (List.filter_sublist ..).subset
  have close : A.length ≤ degree G X x+1 := by
    apply na.length_le_of_subset
      (l₂:=x::(neighbours x G).filter (fun i => decide (i ∈ X)))
    intro i hi
    obtain ⟨ix,hit⟩ := List.mem_filter.mp hi
    rcases of_decide_eq_true hit with e | adj
    · exact List.mem_cons.mpr (.inl e)
    exact .tail _ (List.mem_filter.mpr ⟨adj,decide_eq_true ix⟩)
  refine ⟨A,B,List.filter_append_perm p X,
    fun i m => Nat.le_trans close (Nat.add_le_add_right (lo i (ax m)) 1),?_⟩
  intro Y ny yb ind
  have clear : ∀ i ∈ Y, i ≠ x ∧ i ∉ neighbours x G := by
    intro i hi
    simpa [p] using (List.mem_filter.mp (yb hi)).2
  have out : x ∉ Y := fun m => (clear x m).1 rfl
  have le := bound (x :: Y) (List.nodup_cons.mpr ⟨out,ny⟩)
    (List.cons_subset.mpr ⟨hx,yb.trans bx⟩)
    (ind.cons loopless (fun i m => (clear i m).2))
  exact Nat.le_of_succ_le_succ le

structure Account (G : Graph.Edges) (X A B : Labels) (r q : Nat) : Prop where
  head : Standard q A ∨ AdjacentSize q A
  tail : NearBy G B r q
  propagate : Spent G B r q → Spent G X (r+1) q
  displaced : ¬ Standard q A → Spent G X (r+1) q ∧ Exact G B r q ∧ Separated G A B
  crossing : ¬ Separated G A B → Standard q A ∧ Exact G B r q
  few : (frontier G B A).length ≤ 2
  one : Complete G A → ¬ Separated G A B →
    (frontier G A B).length ≤ 1 ∧ (frontier G B A).length ≤ 1

theorem Peel.account (p : Peel G X A B r) (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (cap : NearBy G X (r+1) q) : Account G X A B r q := by
  obtain ⟨na,nb,sep⟩ := nodup_split (p.perm.symm.nodup nd)
  have ax := (List.subset_append_left _ _).trans p.perm.subset
  have bx := (List.subset_append_right _ _).trans p.perm.subset
  have low := Turan.total_lower p.dense
  have rem := Graph.turan loopless nb p.small q
  have right := frontier_cost simple bx ax sep
  have left := frontier_cost simple ax bx sep.symm
  have sum : total A (degree G X)+total B (degree G X)=total X (degree G X) := by
    have eq := (p.perm.map (degree G X)).sum_nat
    simpa only [total,List.map_append,List.sum_append] using eq
  have count := p.perm.length_eq
  rw [List.length_append] at count
  have mult : X.length*q = A.length*q+B.length*q := by rw [←count,Nat.add_mul]
  unfold NearBy at cap
  rw [Nat.succ_mul r] at cap
  have shape := step_bound (by omega :
    A.length*A.length+q*(q+1)≤A.length*q+A.length*q+A.length+2)
  have base : A.length*q+A.length*q+A.length≤A.length*A.length+q*(q+1) := by omega
  have any : ¬ Separated G A B → 1 ≤ (frontier G A B).length ∧
      1 ≤ (frontier G B A).length := by
    intro bad
    have found : ∃ i ∈ A, ∃ j ∈ B, j ∈ neighbours i G := by
      apply Classical.byContradiction
      intro no
      exact bad (fun i m j k e => no ⟨i,m,j,k,e⟩)
    obtain ⟨i,m,j,k,e⟩ := found
    exact ⟨List.length_pos_of_mem (mem_frontier.mpr ⟨m,j,k,adj_symm e⟩),
      List.length_pos_of_mem (mem_frontier.mpr ⟨k,i,m,e⟩)⟩
  have two : ¬ Separated G A B → total A (degree G X)+total B (degree G X)+A.length ≥
      A.length*A.length + total B (degree G B)+2 := by
    intro bad
    by_cases all : Complete G A
    · have l := Turan.total_lower (f:=degree G A) (fun i m =>
        full_bound na (List.Subset.refl A) all (u:=i) m)
      have h := any bad
      omega
    have missing : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ j ∉ neighbours i G := by
      apply Classical.byContradiction
      intro no
      exact all (fun i m j k ne => Classical.byContradiction
        (fun w => no ⟨i,m,j,k,ne,w⟩))
    obtain ⟨i,m,j,k,ne,w⟩ := missing
    have := missing_pair_cost simple loopless nd p.perm p.dense m k ne w
    omega
  refine ⟨?_,?_,?_,?_,?_,by omega,?_⟩
  · exact shape.imp And.left And.left
  · unfold NearBy
    omega
  · unfold Spent
    rw [Nat.succ_mul]
    omega
  · intro notNormal
    have big := (shape.resolve_left (fun m => notNormal m.1)).2
    refine ⟨?_,?_,?_⟩
    · unfold Spent
      rw [Nat.succ_mul]
      omega
    · unfold Exact
      omega
    apply Classical.byContradiction
    intro no
    have h := two no
    omega
  · intro c
    have h := two c
    refine ⟨?_,?_⟩
    · exact (shape.resolve_right (fun _ => by omega)).1
    unfold Exact
    omega
  intro all c
  have l := Turan.total_lower (f:=degree G A) (fun i m =>
    full_bound na (List.Subset.refl A) all (u:=i) m)
  have h := any c
  omega

end HHW.ExactPairs.Rainbow.Near
