import Budget.RainbowNearPeel
import Budget.RainbowNearAvoid

/-!
# Stability within one edge of an integer Turán supporting line

For q ≥ 3, the allowed slack can pay for one crossing edge, or for
one exceptional clique of size q-1 or q+2. Every other clique is of
size q or q+1.
-/

namespace HHW.ExactPairs.Rainbow.Near
open Graph

variable {G : Graph.Edges} {X A B : Labels} {C : Groups} {r q : Nat}

def Sizes (q : Nat) (C : Groups) := ∀ H ∈ C, Standard q H

def Outlier (q : Nat) (C : Groups) :=
  (∀ H ∈ C, Standard q H ∨ AdjacentSize q H) ∧
  (∀ H ∈ C, ∀ D ∈ C, ¬Standard q H → ¬Standard q D → H=D)

def Plan (G : Graph.Edges) (X : Labels) (r q : Nat) (C : Groups) :=
  C.flatten.Perm X ∧ C.length=r ∧ (∀ H ∈ C, Complete G H) ∧
  ((Sizes q C ∧ ∃ u v, Exception G C u v) ∨
    (Outlier q C ∧ Between G C ∧ Spent G X r q))

private theorem exact_groups (hq : 3 ≤ q)
    (loopless : Loopless G) (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (bound : Support G X r) (tight : Exact G X r q) :
    ∃ C, C.flatten.Perm X ∧ C.length=r ∧ (∀ H ∈ C, Complete G H) ∧
      Sizes q C ∧ Between G C := by
  obtain ⟨C,flat,len,size,full,sep⟩ :=
    turan_general (q:=q) (by omega) loopless simple nd bound tight
  refine ⟨C,flat,len,full,?_,sep⟩
  intro H m
  have h := size H m
  unfold Standard
  omega

private theorem cons_between (sub : C.flatten ⊆ B) (sep : Separated G A B)
    (tail : Between G C) : Between G (A::C) := by
  intro H h D d ne i m j p
  rcases List.mem_cons.mp h with rfl | mh <;> rcases List.mem_cons.mp d with rfl | md
  · exact False.elim (ne rfl)
  · exact sep i m j (sub (group_mem md p))
  · exact fun e => sep j p i (sub (group_mem mh m)) (adj_symm e)
  exact tail H mh D md ne i m j p

private theorem cons_exception {u v : Nat} (sub : C.flatten ⊆ B)
    (sep : Separated G A B) (tail : Exception G C u v) : Exception G (A::C) u v := by
  intro H h D d ne i m j p e
  rcases List.mem_cons.mp h with rfl | mh <;> rcases List.mem_cons.mp d with rfl | md
  · exact False.elim (ne rfl)
  · exact False.elim (sep i m j (sub (group_mem md p)) e)
  · exact False.elim (sep j p i (sub (group_mem mh m)) (adj_symm e))
  exact tail H mh D md ne i m j p e

private theorem head_exception (sub : C.flatten ⊆ B) (tail : Between G C)
    (few : (frontier G A B).length ≤ 1 ∧ (frontier G B A).length ≤ 1)
    (cross : ¬ Separated G A B) : ∃ u v, Exception G (A::C) u v := by
  have found : ∃ i ∈ A, ∃ j ∈ B, j ∈ neighbours i G := by
    apply Classical.byContradiction
    intro no
    exact cross (fun i m j k e => no ⟨i,m,j,k,e⟩)
  obtain ⟨u,ua,v,vb,edge⟩ := found
  refine ⟨u,v,?_⟩
  have one {i j : Nat} := unique_frontier (a':=i) (b':=j) few.1 vb ua (adj_symm edge)
  have two {i j : Nat} := unique_frontier (a':=i) (b':=j) few.2 ua vb edge
  intro H h D d ne i m j p e
  rcases List.mem_cons.mp h with rfl | mh <;> rcases List.mem_cons.mp d with rfl | md
  · exact False.elim (ne rfl)
  · have y := sub (group_mem md p)
    exact .inl ⟨one y m (adj_symm e),two m y e⟩
  · have x := sub (group_mem mh m)
    exact .inr ⟨two p x (adj_symm e),one x p e⟩
  exact False.elim (tail H mh D md ne i m j p e)

private theorem normal_head (close : Peel G X A B r) (all : Complete G A)
    (std : Standard q A) (pay : Account G X A B r q) (sep : Separated G A B)
    (tail : Plan G B r q C) : Plan G X (r+1) q (A::C) := by
  obtain ⟨flat,len,full,last⟩ := tail
  refine ⟨by rw [List.flatten_cons]; exact (flat.append_left A).trans close.perm,
    by simp [len],?_,?_⟩
  · intro H m
    rcases List.mem_cons.mp m with rfl | d
    · exact all
    exact full _ d
  rcases last with ⟨sz,u,v,rare⟩ | ⟨⟨sizes,one⟩,pure,spent⟩
  · left
    refine ⟨?_,u,v,cons_exception flat.subset sep rare⟩
    intro H m
    rcases List.mem_cons.mp m with rfl | h
    · exact std
    exact sz _ h
  right
  refine ⟨⟨?_,?_⟩,cons_between flat.subset sep pure,pay.propagate spent⟩
  · intro H m
    rcases List.mem_cons.mp m with rfl | h
    · exact .inl std
    exact sizes _ h
  intro H h D d bad bad'
  rcases List.mem_cons.mp h with rfl | h
  · exact False.elim (bad std)
  rcases List.mem_cons.mp d with rfl | d
  · exact False.elim (bad' std)
  exact one _ h _ d bad bad'

theorem partition (hq : 3 ≤ q) (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (bound : Support G X r) (cap : NearBy G X r q) : ∃ C, Plan G X r q C := by
  induction r generalizing X with
  | zero =>
    cases X with
    | nil => exact ⟨[],by simp [Plan,Sizes,Exception]⟩
    | cons x X =>
      have no := bound [x] (by simp) (by simp)
        (Independent.cons loopless (by simp [Independent]) (by simp))
      simp at no
  | succ r ih =>
    have nonempty : X ≠ [] := by
      intro e
      subst X
      have z := Nat.mul_le_mul (by omega : 1≤r+1)
        (Nat.mul_le_mul (by omega : 3≤q) (by omega : 4≤q+1))
      simp [NearBy,total] at cap
      omega
    obtain ⟨A,B,step⟩ := peel nonempty loopless nd bound
    have pay := step.account loopless simple nd cap
    have nb := (nodup_split (step.perm.symm.nodup nd)).2.1
    have full : Complete G A := by
      by_cases sep : Separated G A B
      · have inside (i : Nat) (m : i ∈ X) : i ∈ A ∨ i ∈ B :=
          List.mem_append.mp (step.perm.symm.subset m)
        exact Turan.complete loopless simple inside sep step.dense
      have tight := (pay.crossing sep).2
      exact avoid_missing hq loopless simple nd step.perm bound step.small tight pay.few
    by_cases apart : Separated G A B
    · by_cases good : Standard q A
      · obtain ⟨C,tail⟩ := ih nb step.small pay.tail
        exact ⟨_,normal_head step full good pay apart tail⟩
      obtain ⟨spent,tight,_⟩ := pay.displaced good
      obtain ⟨C,flat,len,all,sz,pure⟩ :=
        exact_groups hq loopless simple nb step.small tight
      refine ⟨A::C,by rw [List.flatten_cons]; exact (flat.append_left A).trans step.perm,
        by simp [len],?_,.inr ⟨⟨?_,?_⟩,cons_between flat.subset apart pure,spent⟩⟩
      · intro H h
        rcases List.mem_cons.mp h with rfl | d
        · exact full
        exact all _ d
      · intro H h
        rcases List.mem_cons.mp h with rfl | d
        · exact pay.head
        exact .inl (sz _ d)
      intro H h D d bad bad'
      have a := (List.mem_cons.mp h).resolve_right (fun m => bad (sz _ m))
      have b := (List.mem_cons.mp d).resolve_right (fun m => bad' (sz _ m))
      exact a.trans b.symm
    obtain ⟨normal,tight⟩ := pay.crossing apart
    obtain ⟨C,flat,len,all,sz,pure⟩ :=
      exact_groups hq loopless simple nb step.small tight
    refine ⟨A::C,by rw [List.flatten_cons]; exact (flat.append_left A).trans step.perm,
      by simp [len],?_,.inl ⟨?_,head_exception flat.subset pure (pay.one full apart) apart⟩⟩
    · intro H h
      rcases List.mem_cons.mp h with rfl | d
      · exact full
      exact all _ d
    intro H h
    rcases List.mem_cons.mp h with rfl | d
    · exact normal
    exact sz _ d

#print axioms partition

end HHW.ExactPairs.Rainbow.Near
