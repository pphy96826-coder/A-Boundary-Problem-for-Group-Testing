import TwoPeel

/-!
# An exact reduction from the clique number to two-good-item testing

Given a graph G on v ≥ 2 vertices, take the disjoint union H of
the complement of G, a v-clique, and a 2-clique. The exact worst-case
cost of identifying an unknown good pair from E(H) is 2v−1−ω(G).

The proof gives both the decision equivalence for every clique target
and the height formula. The interpretation in terms of computational
complexity is separate from these finite combinatorial statements.
-/

namespace HHW.TwoClique
open TwoGood TwoPeel

variable {G E : Graph} {V W S C D X Y U Z A : List Nat} {i j h k : Nat}

/-- Clique with an explicit witness list. -/
structure Complete (G : Graph) (V C : List Nat) : Prop where
  nodup : C.Nodup
  subset : C ⊆ V
  edge : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G i j

/-- Three disjoint vertex sets, with v, v and two labels respectively. -/
structure Parts (V W S : List Nat) : Prop where
  nodup : (V ++ (W ++ S)).Nodup
  equal : W.length = V.length
  pair : S.length = 2
  large : 2 ≤ V.length

/-- Admissible good pairs. As in TwoGood, diagonal values are ignored. -/
def augmented (G : Graph) (V W S : List Nat) (i j : Nat) : Prop :=
  (i ∈ V ∧ j ∈ V ∧ ¬ G i j) ∨ (i ∈ W ∧ j ∈ W) ∨ (i ∈ S ∧ j ∈ S)

theorem symmetric (sym : Symmetric G) : Symmetric (augmented G V W S) := by
  intro i j e
  rcases e with ⟨iv,jv,ng⟩ | ⟨iw,jw⟩ | ⟨is',js⟩
  · exact .inl ⟨jv,iv,fun g => ng (sym g)⟩
  · exact .inr (.inl ⟨jw,iw⟩)
  · exact .inr (.inr ⟨js,is'⟩)

private theorem Parts.vw (a : Parts V W S) (iv : i ∈ V) : i ∉ W :=
  fun iw => (List.nodup_append.mp a.nodup).2.2 i iv i (List.mem_append.mpr (.inl iw)) rfl

private theorem Parts.vs (a : Parts V W S) (iv : i ∈ V) : i ∉ S :=
  fun is' => (List.nodup_append.mp a.nodup).2.2 i iv i (List.mem_append.mpr (.inr is')) rfl

private theorem Parts.ws (a : Parts V W S) (iw : i ∈ W) : i ∉ S :=
  fun is' => (List.nodup_append.mp (List.nodup_append.mp a.nodup).2.1).2.2 i iw i is' rfl

/-! ## Independent sets left by a decision tree -/

private def Free (E : Graph) (X : List Nat) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ¬ E i j

private theorem independent (nd : U.Nodup) (p : Peel E h U) :
    ∃ X, X.Nodup ∧ X ⊆ U ∧ Free E X ∧ U.length ≤ X.length+h+1 := by
  induction p with
  | @done h U o =>
    by_cases free : Free E U
    · exact ⟨U,nd,List.Subset.refl _,free,by omega⟩
    have has : ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ E i j := by
      apply Classical.byContradiction
      intro no
      exact free (fun i hi j hj ne e => no ⟨i,hi,j,hj,ne,e⟩)
    obtain ⟨i,hi,j,hj,ne,e⟩ := has
    refine ⟨U.erase i,nd.erase i,List.erase_subset,?_,?_⟩
    · intro x hx y hy xy edge
      obtain ⟨xi,xu⟩ := nd.mem_erase_iff.mp hx
      obtain ⟨yi,yu⟩ := nd.mem_erase_iff.mp hy
      have := o i hi j hj ne e x xu y yu xy edge
      omega
    · rw [List.length_erase_of_mem hi]
      omega
  | @step _ U i hi _ _ ih =>
    obtain ⟨X,nx,sx,free,len⟩ := ih (nd.erase i)
    rw [List.length_erase_of_mem hi] at len
    exact ⟨X,nx,sx.trans List.erase_subset,free,by omega⟩

private theorem in_clique (nx : X.Nodup)
    (one : ∀ i ∈ X, i ∈ Y → ∀ j ∈ X, j ∈ Y → i = j) :
    (X.filter (fun i => decide (i ∈ Y))).length ≤ 1 := by
  let R := X.filter (fun i => decide (i ∈ Y))
  change R.length ≤ 1
  by_cases empty : R = []
  · simp [empty]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil R empty
  obtain ⟨ix,iy⟩ := List.mem_filter.mp hi
  have nd : R.Nodup := List.Pairwise.filter _ nx
  apply nd.length_le_of_subset (l₂ := [i])
  intro j hj
  obtain ⟨jx,jy⟩ := List.mem_filter.mp hj
  exact List.mem_singleton.mpr (one j jx (of_decide_eq_true jy) i ix (of_decide_eq_true iy))

/-- A tree of height h supplies a clique of size at least 2v−1−h. -/
theorem extract (a : Parts V W S) (sym : Symmetric G)
    (t : Solves (V ++ (W ++ S)) (augmented G V W S) h) :
    ∃ C, Complete G V C ∧ 2*V.length ≤ C.length+h+1 := by
  obtain ⟨X,nx,sx,free,len⟩ :=
    independent a.nodup ((peel_iff a.nodup (symmetric sym)).mp t)
  let C := X.filter (fun i => decide (i ∈ V))
  let L := X.filter (fun i => decide (i ∈ W))
  let R := X.filter (fun i => decide (i ∈ S))
  have left : L.length ≤ 1 := by
    apply in_clique nx
    intro i ix iw j jx jw
    exact Classical.byContradiction (fun ne => free i ix j jx ne (.inr (.inl ⟨iw,jw⟩)))
  have right : R.length ≤ 1 := by
    apply in_clique nx
    intro i ix is' j jx js
    exact Classical.byContradiction (fun ne => free i ix j jx ne (.inr (.inr ⟨is',js⟩)))
  have sub : X ⊆ C ++ (L ++ R) := by
    intro i ix
    have m := sx ix
    simpa [C,L,R,ix] using m
  have le := nx.length_le_of_subset sub
  rw [List.length_append,List.length_append] at le len
  rw [a.equal,a.pair] at len
  refine ⟨C,⟨List.Pairwise.filter _ nx,?_,?_⟩,by omega⟩
  · intro i ic
    exact of_decide_eq_true (List.mem_filter.mp ic).2
  · intro i ic j jc ne
    obtain ⟨ix,iv⟩ := List.mem_filter.mp ic
    obtain ⟨jx,jv⟩ := List.mem_filter.mp jc
    exact Classical.byContradiction (fun ng => free i ix j jx ne
      (.inl ⟨of_decide_eq_true iv,of_decide_eq_true jv,ng⟩))

/-! ## A deletion order from a clique -/

private theorem last_pair (a : Parts V W S) (cl : Complete G V C)
    (zw : Z ⊆ W) (small : Z.length ≤ 1) :
    One (Z ++ (C ++ S)) (augmented G V W S) := by
  have only (i) (hi : i ∈ Z ++ (C ++ S)) (j) (hj : j ∈ Z ++ (C ++ S))
      (ne : i ≠ j) (e : augmented G V W S i j) : i ∈ S ∧ j ∈ S := by
    have orig (x) (m : x ∈ Z ++ (C ++ S)) (xv : x ∈ V) : x ∈ C := by
      simp only [List.mem_append] at m
      exact (m.resolve_left (fun z => a.vw xv (zw z))).resolve_right (a.vs xv)
    have aux (x) (m : x ∈ Z ++ (C ++ S)) (xw : x ∈ W) : x ∈ Z := by
      simp only [List.mem_append] at m
      exact m.resolve_right (fun t =>
        t.elim (fun xc => a.vw (cl.subset xc) xw) (a.ws xw))
    rcases e with ⟨iv,jv,ng⟩ | ⟨iw,jw⟩ | both
    · exact False.elim (ng (cl.edge i (orig i hi iv) j (orig j hj jv) ne))
    · have nd : [i,j].Nodup := by simp [ne]
      have sub : [i,j] ⊆ Z := List.cons_subset.mpr ⟨aux i hi iw,
        List.cons_subset.mpr ⟨aux j hj jw,List.nil_subset _⟩⟩
      have le : 2 ≤ Z.length := nd.length_le_of_subset sub
      omega
    · exact both
  intro i hi j hj ij e x hx y hy xy f
  obtain ⟨is',js⟩ := only i hi j hj ij e
  obtain ⟨xs,ys⟩ := only x hx y hy xy f
  have endpoints (z) (zs : z ∈ S) : z = i ∨ z = j := by
    by_cases yes : z = i ∨ z = j
    · exact yes
    have nd : [z,i,j].Nodup := by simp [ij]; omega
    have sub : [z,i,j] ⊆ S := by simp [List.cons_subset,zs,is',js]
    have low : 3 ≤ S.length := nd.length_le_of_subset sub
    have := a.pair
    omega
  have := endpoints x xs
  have := endpoints y ys
  omega

/-- Leave a single item of the large auxiliary clique alongside the
    original clique and the auxiliary pair. -/
private theorem peel_aux (a : Parts V W S) (cl : Complete G V C)
    (zw : Z ⊆ W) (nd : (Z ++ (C ++ S)).Nodup) :
    Peel (augmented G V W S) (Z.length-1) (Z ++ (C ++ S)) := by
  classical
  induction Z with
  | nil => exact .done (last_pair a cl zw (by simp))
  | cons x Z ih =>
    by_cases small : (x :: Z).length ≤ 1
    · exact .done (last_pair a cl zw small)
    obtain ⟨xw,sub⟩ := List.cons_subset.mp zw
    rw [List.cons_append] at nd ⊢
    have nn := (List.nodup_cons.mp nd).2
    rw [show (x :: Z).length-1 = Z.length-1+1 by rw [List.length_cons] at small ⊢; omega]
    apply Peel.step (x := x) (.head _)
    · let N := neighbors (x :: (Z ++ (C ++ S))) (augmented G V W S) x
      have nN : N.Nodup := List.Pairwise.filter _ (nd.erase x)
      have inc : N ⊆ Z := by
        intro y hy
        obtain ⟨m,adj⟩ := List.mem_filter.mp hy
        have e : augmented G V W S x y := of_decide_eq_true adj
        have yw : y ∈ W := by
          rcases e with ⟨xv,_⟩ | ⟨_,yw⟩ | ⟨xs,_⟩
          · exact False.elim (a.vw xv xw)
          · exact yw
          · exact False.elim (a.ws xw xs)
        simp only [List.erase_cons_head,List.mem_append] at m
        exact m.resolve_right (fun t =>
          t.elim (fun yc => a.vw (cl.subset yc) yw) (a.ws yw))
      have le := nN.length_le_of_subset inc
      exact Nat.le_trans le (by omega)
    · rw [List.erase_cons_head]
      exact ih sub nn

/-- Remove the original vertices outside the chosen clique first. -/
private theorem peel_orig (a : Parts V W S) (cl : Complete G V C)
    (dv : D ⊆ V) (nd : (D ++ (W ++ (C ++ S))).Nodup) :
    Peel (augmented G V W S) (D.length+(W.length-1)) (D ++ (W ++ (C ++ S))) := by
  classical
  induction D with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.zero_add]
    exact peel_aux a cl (List.Subset.refl _) nd
  | cons x D ih =>
    obtain ⟨xv,sub⟩ := List.cons_subset.mp dv
    rw [List.cons_append] at nd ⊢
    have nn := (List.nodup_cons.mp nd).2
    rw [List.length_cons,Nat.succ_add]
    apply Peel.step (x := x) (.head _)
    · let N := neighbors (x :: (D ++ (W ++ (C ++ S)))) (augmented G V W S) x
      have nN : N.Nodup := List.Pairwise.filter _ (nd.erase x)
      have inc : N ⊆ V := by
        intro y hy
        have e : augmented G V W S x y := of_decide_eq_true (List.mem_filter.mp hy).2
        rcases e with ⟨_,yv,_⟩ | ⟨xw,_⟩ | ⟨xs,_⟩
        · exact yv
        · exact False.elim (a.vw xv xw)
        · exact False.elim (a.vs xv xs)
      have le := nN.length_le_of_subset inc
      have := a.equal
      exact Nat.le_trans le (by omega)
    · rw [List.erase_cons_head]
      exact ih sub nn

private theorem labels (perm : X.Perm Y) (t : Solves X E h) : Solves Y E h := by
  apply Lower.Tree.mono t
  rintro Z ⟨i,iy,j,jy,ij,e,per⟩
  exact ⟨i,perm.mem_iff.mpr iy,j,perm.mem_iff.mpr jy,ij,e,
    per.trans (perm.symm.filter _)⟩

private theorem pad (t : Solves U E h) (le : h ≤ k) : Solves U E k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction j with
  | zero => exact t
  | succ j ih =>
    exact Lower.Tree.ask [] (Lower.Tree.mono ih (fun _ m => m.1))
      (Lower.Tree.mono ih (fun _ m => m.1))

/-- An explicit deletion sequence from any clique. -/
theorem build (a : Parts V W S) (sym : Symmetric G) (cl : Complete G V C) :
    Solves (V ++ (W ++ S)) (augmented G V W S) (2*V.length-1-C.length) := by
  let p (i : Nat) := decide (i ∈ C)
  let D := V.filter (fun i => !p i)
  have nv := (List.nodup_append.mp a.nodup).1
  have per : (V.filter p).Perm C := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nv) cl.nodup).mpr
    intro i
    simp only [List.mem_filter,p,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨cl.subset m,m⟩⟩
  have dc : (D ++ C).Perm V :=
    ((per.symm.append_left D).trans List.perm_append_comm).trans (List.filter_append_perm p V)
  have perm : (D ++ (W ++ (C ++ S))).Perm (V ++ (W ++ S)) := by
    have swap : (W ++ (C ++ S)).Perm (C ++ (W ++ S)) := by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right S
    have back := dc.append_right (W ++ S)
    rw [List.append_assoc] at back
    exact (swap.append_left D).trans back
  have nd := perm.symm.nodup a.nodup
  have seq := peel_orig a cl (D := D) (List.filter_sublist ..).subset nd
  have len := dc.length_eq
  rw [List.length_append] at len
  have := a.equal
  rw [show D.length+(W.length-1) = 2*V.length-1-C.length by omega] at seq
  exact labels perm ((peel_iff nd (symmetric sym)).mpr seq)

/-- The target k can be arbitrary up to the input graph size. -/
theorem decision_iff (a : Parts V W S) (sym : Symmetric G) (le : k ≤ V.length) :
    Solves (V ++ (W ++ S)) (augmented G V W S) (2*V.length-1-k) ↔
      ∃ C, Complete G V C ∧ k ≤ C.length := by
  have big := a.large
  constructor
  · intro t
    obtain ⟨C,cl,size⟩ := extract a sym t
    exact ⟨C,cl,by omega⟩
  · rintro ⟨C,cl,size⟩
    exact pad (build a sym cl) (by omega)

private theorem exists_max (G : Graph) (V : List Nat) :
    ∃ C, Complete G V C ∧ ∀ D, Complete G V D → D.length ≤ C.length := by
  suffices choose : ∀ m, ∃ C, Complete G V C ∧
      ∀ D, Complete G V D → D.length ≤ m → D.length ≤ C.length by
    obtain ⟨C,cl,maximal⟩ := choose V.length
    exact ⟨C,cl,fun D d => maximal D d (d.nodup.length_le_of_subset d.subset)⟩
  intro m
  induction m with
  | zero => exact ⟨[],⟨by simp,by simp,by simp⟩,fun _ _ h => h⟩
  | succ m ih =>
    by_cases has : ∃ C, Complete G V C ∧ C.length = m+1
    · obtain ⟨C,cl,len⟩ := has
      exact ⟨C,cl,fun _ _ _ => by omega⟩
    · obtain ⟨C,cl,maximal⟩ := ih
      refine ⟨C,cl,?_⟩
      intro D d small
      have ne : D.length ≠ m+1 := fun eq => has ⟨D,d,eq⟩
      exact maximal D d (by omega)

noncomputable def cliqueNumber (G : Graph) (V : List Nat) :=
  (Classical.choose (exists_max G V)).length

/-- The exact optimum on the augmented graph is 2v−1−ω(G). -/
theorem exact_height (a : Parts V W S) (sym : Symmetric G) :
    Solves (V ++ (W ++ S)) (augmented G V W S) h ↔
      2*V.length-1-cliqueNumber G V ≤ h := by
  obtain ⟨cl,maximal⟩ := Classical.choose_spec (exists_max G V)
  unfold cliqueNumber
  constructor
  · intro t
    obtain ⟨C,c,size⟩ := extract a sym t
    have := maximal C c
    omega
  · exact pad (build a sym cl)

#print axioms extract
#print axioms build
#print axioms decision_iff
#print axioms exact_height

end HHW.TwoClique
