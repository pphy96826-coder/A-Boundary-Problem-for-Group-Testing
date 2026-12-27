import Budget.PairGraph

/-!
# Equality in the integer Turán bound at q = 2

Peel the closed neighbourhood of a minimum-degree vertex. Equality
forces its size to be two or three and forbids edges to the remainder.
Simplicity then makes the peeled neighbourhood a clique. The argument
is local to the induced graph on X.
-/

namespace HHW.ExactPairs.Rainbow
open Graph

variable {E : Graph.Edges} {X A B : List Nat} {x y r : Nat}

private theorem least (f : Nat → Nat) (nonempty : X ≠ []) :
    ∃ x ∈ X, ∀ y ∈ X, f x ≤ f y := by
  induction X with
  | nil => contradiction
  | cons x X ih =>
    by_cases empty : X = []
    · subst X
      exact ⟨x,.head _,fun _ h => (List.mem_singleton.mp h) ▸ Nat.le_refl _⟩
    obtain ⟨a,ha,lo⟩ := ih empty
    by_cases le : f x ≤ f a
    · refine ⟨x,.head _,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans le (lo y hy)
    · refine ⟨a,.tail _ ha,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact lo _ hy

private theorem total_lower {f : Nat → Nat} {k : Nat}
    (low : ∀ i ∈ A, k ≤ f i + 1) : A.length * k ≤ total A f + A.length := by
  induction A with
  | nil => simp [total]
  | cons i A ih =>
    have l := low i (.head _)
    have h := ih (fun y hy => low y (.tail _ hy))
    rw [List.length_cons,Nat.succ_mul]
    change _ ≤ f i + total A f + _
    omega

private theorem total_compare {f g : Nat → Nat} (le : ∀ i ∈ B, f i ≤ g i) :
    total B f ≤ total B g ∧
      (total B f = total B g → ∀ i ∈ B, f i = g i) := by
  induction B with
  | nil => simp [total]
  | cons i B ih =>
    have l := le i (.head _)
    obtain ⟨h,eq⟩ := ih (fun y hy => le y (.tail _ hy))
    change f i + total B f ≤ g i + total B g ∧
      (f i + total B f = g i + total B g → _)
    refine ⟨by omega,?_⟩
    intro e j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · exact eq (by omega) j hj

private theorem range_two (s : Nat) (le : s*s + 6 ≤ 5*s) : s = 2 ∨ s = 3 := by
  by_cases big : 5 ≤ s
  · have := Nat.mul_le_mul_right s big
    omega
  have cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem induced_mono (simple : ∀ u, (neighbours u E).Nodup)
    (sub : B ⊆ X) (v : Nat) : degree E B v ≤ degree E X v := by
  let N := (neighbours v E).filter (fun z => decide (z ∈ B))
  have nd : N.Nodup := List.Pairwise.filter _ (simple v)
  apply nd.length_le_of_subset
  intro i hi
  obtain ⟨adj,ib⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨adj,decide_eq_true (sub (of_decide_eq_true ib))⟩

/-- No extra neighbour is possible when the two induced degrees agree. -/
private theorem separated (simple : ∀ u, (neighbours u E).Nodup)
    (sub : B ⊆ X) (same : degree E B y = degree E X y)
    (hx : x ∈ X) (out : x ∉ B) : y ∉ neighbours x E := by
  intro edge
  have back := adjacent.mpr (adjacent.mp edge).symm
  let N := (neighbours y E).filter (fun z => decide (z ∈ B))
  have nd : (x :: N).Nodup :=
    List.nodup_cons.mpr ⟨by simp [N,out],List.Pairwise.filter _ (simple y)⟩
  have inc : x :: N ⊆ (neighbours y E).filter (fun z => decide (z ∈ X)) := by
    apply List.cons_subset.mpr
    refine ⟨List.mem_filter.mpr ⟨back,decide_eq_true hx⟩,?_⟩
    intro i hi
    obtain ⟨adj,ib⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨adj,decide_eq_true (sub (of_decide_eq_true ib))⟩
  have less : degree E B y + 1 ≤ degree E X y := nd.length_le_of_subset inc
  omega

private theorem complete (loopless : Loopless E) (simple : ∀ u, (neighbours u E).Nodup)
    (inside : ∀ i ∈ X, i ∈ A ∨ i ∈ B)
    (sep : ∀ u ∈ A, ∀ v ∈ B, v ∉ neighbours u E)
    (dense : ∀ u ∈ A, A.length ≤ degree E X u + 1) :
    ∀ u ∈ A, ∀ v ∈ A, u ≠ v → v ∈ neighbours u E := by
  intro u hu v hv uv
  apply Classical.byContradiction
  intro missing
  let N := (neighbours u E).filter (fun z => decide (z ∈ X))
  have nu : u ∉ neighbours u E := by
    intro h
    exact loopless _ _ ((adjacent.mp h).elim id id) rfl
  have nd : (u :: v :: N).Nodup := List.nodup_cons.mpr
    ⟨by simp [N,nu,uv],List.nodup_cons.mpr ⟨by simp [N,missing],
      List.Pairwise.filter _ (simple u)⟩⟩
  have inc : u :: v :: N ⊆ A := by
    refine List.cons_subset.mpr ⟨hu,List.cons_subset.mpr ⟨hv,?_⟩⟩
    intro i hi
    obtain ⟨adj,ix⟩ := List.mem_filter.mp hi
    exact (inside i (of_decide_eq_true ix)).resolve_right (fun ib => sep u hu i ib adj)
  have few : degree E X u + 2 ≤ A.length := nd.length_le_of_subset inc
  have many := dense u hu
  omega

/-- The induced graph is exactly the disjoint union of r cliques,
    each of size two or three. -/
theorem turan_eq {E : Graph.Edges} {X : List Nat} {r : Nat}
    (loopless : Graph.Loopless E) (simple : ∀ u, (Graph.neighbours u E).Nodup)
    (nd : X.Nodup)
    (bound : ∀ Y : List Nat, Y.Nodup → Y ⊆ X → Graph.Independent E Y → Y.length ≤ r)
    (tight : Graph.total X (Graph.degree E X) + 6*r = 4*X.length) :
    ∃ C : List (List Nat), C.flatten.Perm X ∧ C.length = r ∧
      (∀ H ∈ C, 2 ≤ H.length ∧ H.length ≤ 3) ∧
      (∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u E) ∧
      (∀ H ∈ C, ∀ D ∈ C, H ≠ D → ∀ u ∈ H, ∀ v ∈ D, v ∉ Graph.neighbours u E) := by
  induction r generalizing X with
  | zero =>
    cases X with
    | nil => exact ⟨[],by simp⟩
    | cons x X =>
      have bad := bound [x] (by simp) (by simp)
        (Independent.cons loopless (by simp [Independent]) (by simp))
      simp at bad
  | succ r ih =>
    have nonempty : X ≠ [] := by
      intro e
      subst X
      simp at tight
    obtain ⟨x,hx,lo⟩ := least (degree E X) nonempty
    let p := fun y => decide (y = x ∨ y ∈ neighbours x E)
    let A := X.filter p
    let B := X.filter (fun y => !(p y))
    have na : A.Nodup := List.Pairwise.filter _ nd
    have nb : B.Nodup := List.Pairwise.filter _ nd
    have ax : A ⊆ X := (List.filter_sublist ..).subset
    have bx : B ⊆ X := (List.filter_sublist ..).subset
    have perm : (A ++ B).Perm X := List.filter_append_perm p X
    have sizes := perm.length_eq
    rw [List.length_append] at sizes
    have close : A.length ≤ degree E X x + 1 := by
      have sub : A ⊆ x :: (neighbours x E).filter (fun i => decide (i ∈ X)) := by
        intro i hi
        obtain ⟨ix,hit⟩ := List.mem_filter.mp hi
        rcases of_decide_eq_true hit with e | adj
        · exact List.mem_cons.mpr (.inl e)
        · exact .tail _ (List.mem_filter.mpr ⟨adj,decide_eq_true ix⟩)
      exact na.length_le_of_subset sub
    have dense : ∀ i ∈ A, A.length ≤ degree E X i + 1 :=
      fun i m => Nat.le_trans close (Nat.add_le_add_right (lo i (ax m)) 1)
    have small : ∀ Y : List Nat, Y.Nodup → Y ⊆ B → Independent E Y → Y.length ≤ r := by
      intro Y ny yb ind
      have clear : ∀ i ∈ Y, i ≠ x ∧ i ∉ neighbours x E := by
        intro i hi
        simpa [p] using (List.mem_filter.mp (yb hi)).2
      have out : x ∉ Y := fun m => (clear x m).1 rfl
      have le := bound (x :: Y) (List.nodup_cons.mpr ⟨out,ny⟩)
        (List.cons_subset.mpr ⟨hx,yb.trans bx⟩)
        (ind.cons loopless (fun i m => (clear i m).2))
      exact Nat.le_of_succ_le_succ le
    have along := total_lower dense
    have rest := Graph.turan loopless nb small 2
    obtain ⟨mono,equal⟩ := total_compare (B := B) (f := degree E B) (g := degree E X)
      (fun i _ => induced_mono simple bx i)
    have split : total A (degree E X) + total B (degree E X) = total X (degree E X) := by
      have eq := (perm.map (degree E X)).sum_nat
      simpa only [total,List.map_append,List.sum_append] using eq
    have cases := range_two A.length (by omega)
    have eqs : total B (degree E B) + 6*r = 4*B.length ∧
        total B (degree E B) = total B (degree E X) := by
      rcases cases with s | s <;> rw [s] at along <;> omega
    have sep : ∀ u ∈ A, ∀ v ∈ B, v ∉ neighbours u E := by
      intro u hu v hv
      apply separated simple bx (equal eqs.2 v hv) (ax hu)
      intro ub
      have p₁ := (List.mem_filter.mp hu).2
      have p₂ := (List.mem_filter.mp ub).2
      simp [p₁] at p₂
    have all : ∀ i ∈ X, i ∈ A ∨ i ∈ B := by
      intro i hi
      exact List.mem_append.mp (perm.mem_iff.mpr hi)
    have clique := complete loopless simple all sep dense
    obtain ⟨C,cover,len,sz,comp,apart⟩ := ih nb small eqs.1
    have member : ∀ H ∈ C, H ⊆ B :=
      fun H hc _ m => cover.mem_iff.mp (List.mem_flatten.mpr ⟨H,hc,m⟩)
    refine ⟨A :: C,?_,by simp [len],?_,?_,?_⟩
    · rw [List.flatten_cons]
      exact (cover.append_left A).trans perm
    · intro H hm
      rcases List.mem_cons.mp hm with rfl | hc
      · omega
      · exact sz H hc
    · intro H hm
      rcases List.mem_cons.mp hm with rfl | hc
      · exact clique
      · exact comp H hc
    · intro H hm D dm ne u hu v hv
      rcases List.mem_cons.mp hm with rfl | hc <;> rcases List.mem_cons.mp dm with rfl | dc
      · exact False.elim (ne rfl)
      · exact sep u hu v (member D dc hv)
      · intro h
        exact sep v hv u (member H hc hu) (adjacent.mpr (adjacent.mp h).symm)
      · exact apart H hc D dc ne u hu v hv

#print axioms turan_eq

end HHW.ExactPairs.Rainbow
