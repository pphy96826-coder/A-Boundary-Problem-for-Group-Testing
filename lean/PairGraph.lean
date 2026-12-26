import Basic
import Lower.Rename
import Lower.Reverse
import Clique.Compression

/-!
# Arbitrary graphs of known positive pairs

Let g ≥ 2 be the number of good items. The vertices are U, the edges
are pairs known to test positive, and C contains exactly one vertex per
connected component, isolated vertices included.

The budget |U| - 2 suffices exactly when the budget |C| - 2 suffices
for the unconstrained instance on |C| labels with |C| - g defectives.
Here natural subtraction truncates at zero. In particular, when |C| ≤ g
the original problem always admits the smaller budget.

A general lower bound comes from requiring at most one good vertex in
each component and compressing whole components. The upper bound grows
a spanning forest from C and tests nonroots in reverse order.
-/

namespace HHW.PairGraph
open Lower

abbrev Graph := Nat → Nat → Prop

def Symmetric (E : Graph) := ∀ ⦃i j⦄, E i j → E j i

/-- An edge forbids its two distinct endpoints from both being good. -/
def Family (U : List Nat) (g : Nat) (E : Graph) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length + g = U.length ∧
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j → i ∈ X ∨ j ∈ X

def Solves (U : List Nat) (g : Nat) (E : Graph) (h : Nat) := Tree h (Family U g E)

inductive Path (U : List Nat) (E : Graph) : Nat → Nat → Prop where
  | refl (i : Nat) : Path U E i i
  | step {i j k : Nat} (p : Path U E i j) (hj : j ∈ U) (hk : k ∈ U)
      (e : E j k) : Path U E i k

def Spans (U : List Nat) (E : Graph) (C : List Nat) :=
  ∀ x ∈ U, ∃ y ∈ C, Path U E y x

structure Representatives (U : List Nat) (E : Graph) (C : List Nat) : Prop where
  nodup : C.Nodup
  subset : C ⊆ U
  spans : Spans U E C
  unique : ∀ i ∈ C, ∀ j ∈ C, Path U E i j → i = j

variable {U V C K X Y : List Nat} {i j k x y g d h : Nat} {E : Graph}

theorem Path.trans (p : Path U E i j) (q : Path U E j k) : Path U E i k := by
  induction q with
  | refl => exact p
  | step _ hj hk e ih => exact .step ih hj hk e

theorem Path.symm (p : Path U E i j) (sym : Symmetric E) : Path U E j i := by
  induction p with
  | refl => exact .refl _
  | @step j k _ hj hk e ih =>
    exact (Path.step (.refl k) hk hj (sym e)).trans ih

/-- Every finite symmetric graph admits a list of component representatives. -/
theorem exists_representatives (U : List Nat) (sym : Symmetric E) :
    ∃ C, Representatives U E C := by
  suffices grow : ∀ V : List Nat, V ⊆ U →
      ∃ C : List Nat, C.Nodup ∧ C ⊆ U ∧ (∀ x ∈ V, ∃ y ∈ C, Path U E y x) ∧
        (∀ i ∈ C, ∀ j ∈ C, Path U E i j → i = j) by
    obtain ⟨C,nd,sub,span,uniq⟩ := grow U (List.Subset.refl _)
    exact ⟨C,nd,sub,span,uniq⟩
  intro V
  induction V with
  | nil => exact fun _ => ⟨[],by simp,by simp,by simp,by simp⟩
  | cons x V ih =>
    intro sub
    obtain ⟨xu,sub⟩ := List.cons_subset.mp sub
    obtain ⟨C,nd,inc,span,uniq⟩ := ih sub
    by_cases found : ∃ y ∈ C, Path U E y x
    · refine ⟨C,nd,inc,?_,uniq⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact found
      · exact span _ hz
    have out : x ∉ C := fun inC => found ⟨x,inC,.refl _⟩
    refine ⟨x :: C,List.nodup_cons.mpr ⟨out,nd⟩,List.cons_subset.mpr ⟨xu,inc⟩,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨_,List.mem_cons_self,.refl _⟩
      obtain ⟨y,hy,p⟩ := span _ hz
      exact ⟨y,List.Mem.tail _ hy,p⟩
    · intro i hi j hj p
      rcases List.mem_cons.mp hi with rfl | ic <;> rcases List.mem_cons.mp hj with rfl | jc
      · rfl
      · exact False.elim (found ⟨_,jc,p.symm sym⟩)
      · exact False.elim (found ⟨_,ic,p⟩)
      · exact uniq _ ic _ jc p

/-! ## Transport between arbitrary labels and the standard mask model -/

theorem solve_iff (nd : U.Nodup) : Solve h U d [] ↔ Solvable U.length d h := by
  rw [solvable_iff_solve]
  constructor
  · intro t
    let f := fun i : Nat => U[i]?.getD 0
    have eq : (List.range U.length).map f = U := by
      apply List.ext_getElem
      · simp
      intro i hi hi'
      simp [f, List.getElem?_eq_getElem hi']
    exact renameSolve f (by rw [eq]; exact nd) (by rw [eq]; exact List.Subset.refl _) (by simp) t
  · intro t
    let f := fun i : Nat => U.idxOf i
    have eq : U.map f = List.range U.length := by
      apply List.ext_getElem
      · simp
      intro i hi hi'
      simp [f, nd.idxOf_getElem]
    exact renameSolve f (by rw [eq]; exact List.nodup_range) (by rw [eq]; exact List.Subset.refl _) (by simp) t

theorem always (hu : U.Nodup) (g : Nat) (E : Graph) : Solves U g E (U.length - 1) := by
  have t := (solve_iff hu).mpr (individual U.length (U.length - g))
  apply Tree.mono t
  rintro X ⟨nd,sub,len,_⟩
  exact ⟨nd,sub,by omega,by simp⟩

/-! ## Upper bound by peeling a spanning forest -/

private theorem fixed {P Q : List Nat → Prop} (t : Tree h Q)
    (ok : ∀ X, P X → X.Nodup ∧ x ∈ X ∧ Q (X.erase x)) : Tree h P := by
  apply Clique.transfer (fun X => X.erase x) t (fun X hx => (ok X hx).2.2)
  · intro X Y hx hy per
    obtain ⟨nx,xx,_⟩ := ok X hx
    obtain ⟨ny,xy,_⟩ := ok Y hy
    apply (List.perm_ext_iff_of_nodup nx ny).mpr
    intro i
    by_cases e : i = x
    · subst i
      exact iff_of_true xx xy
    · simpa [nx.mem_erase_iff,ny.mem_erase_iff,e] using per.mem_iff (a := i)
  · intro q
    refine ⟨q.filter (fun i => i ≠ x),?_⟩
    intro X hx
    simp only [Touch,(ok X hx).1.mem_erase_iff,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨ne,m⟩,iq⟩
      exact ⟨i,m,iq,ne⟩
    · rintro ⟨i,m,iq,ne⟩
      exact ⟨i,⟨ne,m⟩,iq⟩

private theorem tiny (small : U.length ≤ g) : Solves U g E h := by
  apply Tree.leaf
  rintro X Y ⟨_,_,lx,_⟩ ⟨_,_,ly,_⟩
  have ex := List.eq_nil_of_length_eq_zero (by omega : X.length = 0)
  have ey := List.eq_nil_of_length_eq_zero (by omega : Y.length = 0)
  rw [ex,ey]

private theorem singleton (x : Nat) (X : List Nat) : Touch [x] X ↔ x ∈ X := by
  simp [Touch]

private theorem add_vertex (nd : V.Nodup) (out : x ∉ V) (hg : 2 ≤ g)
    (yv : y ∈ V) (edge : E y x) (t : Solves V g E (V.length - 2)) :
    Solves (x :: V) g E ((x :: V).length - 2) := by
  by_cases low : (x :: V).length ≤ g
  · exact tiny low
  have len : (x :: V).length = V.length + 1 := rfl
  unfold Solves
  rw [show (x :: V).length - 2 = V.length - 2 + 1 by omega]
  apply Tree.ask [x]
  · have ind := (solve_iff (nd.erase y)).mpr (individual (V.erase y).length (V.length - g))
    rw [List.length_erase_of_mem yv,show V.length - 1 - 1 = V.length - 2 by omega] at ind
    apply fixed (x := y) ind
    rintro X ⟨⟨nx,sx,lx,ok⟩,no⟩
    have xg : x ∉ X := mt (singleton x X).mpr no
    have yx : y ≠ x := by intro eq; exact out (eq ▸ yv)
    have yb := (ok y (List.Mem.tail _ yv) x List.mem_cons_self yx edge).resolve_right xg
    refine ⟨nx,yb,nx.erase y,?_,?_,by simp⟩
    · intro i hi
      obtain ⟨iy,ix⟩ := nx.mem_erase_iff.mp hi
      exact nd.mem_erase_iff.mpr ⟨iy,(List.mem_cons.mp (sx ix)).resolve_left
        (fun eq => xg (eq ▸ ix))⟩
    · rw [List.length_erase_of_mem yb]
      omega
  · apply fixed (x := x) t
    rintro X ⟨⟨nx,sx,lx,ok⟩,hit⟩
    have xb := (singleton x X).mp hit
    have sub : X.erase x ⊆ V := by
      intro i hi
      obtain ⟨ix,m⟩ := nx.mem_erase_iff.mp hi
      exact (List.mem_cons.mp (sx m)).resolve_left ix
    refine ⟨nx,xb,nx.erase x,sub,?_,?_⟩
    · rw [List.length_erase_of_mem xb]
      omega
    · intro i hi j hj ij e
      have keep (a) (av : a ∈ V) (ax : a ∈ X) : a ∈ X.erase x :=
        nx.mem_erase_iff.mpr ⟨fun eq => out (eq ▸ av),ax⟩
      exact (ok i (List.Mem.tail _ hi) j (List.Mem.tail _ hj) ij e).imp
        (keep _ hi) (keep _ hj)

private theorem next_vertex (span : Spans U E C) (inc : C ⊆ V) (proper : ¬ U ⊆ V) :
    ∃ x ∈ U, x ∉ V ∧ ∃ y ∈ V, E y x := by
  apply Classical.byContradiction
  intro stop
  apply proper
  intro x hx
  obtain ⟨y,hy,path⟩ := span x hx
  clear hx
  induction path with
  | refl => exact inc hy
  | step _ _ hk e ih =>
    exact Classical.byContradiction (fun out => stop ⟨_,hk,out,_,ih,e⟩)

private theorem lift_full (hu : U.Nodup) (nd : V.Nodup) (sub : V ⊆ U) (full : U ⊆ V)
    (t : Solves V g E (V.length - 2)) : Solves U g E (U.length - 2) := by
  have eq := Nat.le_antisymm (hu.length_le_of_subset full) (nd.length_le_of_subset sub)
  unfold Solves
  rw [eq]
  apply Tree.mono t
  rintro X ⟨nx,sx,len,ok⟩
  exact ⟨nx,sx.trans full,len.trans eq,fun i hi j hj => ok i (sub hi) j (sub hj)⟩

/-- Any set of roots suffices for the upper bound, even with multiple
    roots in one component and with directed positive edges. -/
theorem upper_from_roots (hu : U.Nodup) (nd : C.Nodup) (sub : C ⊆ U)
    (span : Spans U E C) (hg : 2 ≤ g) (t : Solves C g E (C.length - 2)) :
    Solves U g E (U.length - 2) := by
  suffices grow : ∀ k : Nat, ∀ V : List Nat, V.Nodup → V ⊆ U → C ⊆ V →
      Solves V g E (V.length - 2) → U.length ≤ V.length + k →
      Solves U g E (U.length - 2) from
    grow U.length C nd sub (List.Subset.refl _) t (by omega)
  intro k
  induction k with
  | zero =>
    intro V nv su _ tv len
    apply lift_full hu nv su _ tv
    intro x hx
    apply Classical.byContradiction
    intro out
    have plus : (x :: V).Nodup := List.nodup_cons.mpr ⟨out,nv⟩
    have bnd := plus.length_le_of_subset (List.cons_subset.mpr ⟨hx,su⟩)
    simp only [List.length_cons] at bnd
    omega
  | succ k ih =>
    intro V nv su inc tv len
    by_cases full : U ⊆ V
    · exact lift_full hu nv su full tv
    obtain ⟨x,xu,out,y,yv,e⟩ := next_vertex span inc full
    exact ih (x :: V) (List.nodup_cons.mpr ⟨out,nv⟩) (List.cons_subset.mpr ⟨xu,su⟩)
      (List.subset_cons_of_subset _ inc) (add_vertex nv out hg yv e tv)
      (by simp only [List.length_cons]; omega)

theorem upper (hu : U.Nodup) (reps : Representatives U E C) (hg : 2 ≤ g)
    (t : C.length ≤ g ∨ Solvable C.length (C.length - g) (C.length - 2)) :
    Solves U g E (U.length - 2) := by
  apply upper_from_roots hu reps.nodup reps.subset reps.spans hg
  rcases t with small | t
  · exact tiny small
  · apply Tree.mono ((solve_iff reps.nodup).mpr t)
    rintro X ⟨nx,sx,len,_⟩
    exact ⟨nx,sx,by omega,by simp⟩

/-! ## Exact cost when every component is a clique -/

private def Outside (D : List Nat) (F : Graph) (X : List Nat) :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → F i j → i ∈ X ∨ j ∈ X

private theorem outside_up (D : List Nat) (F : Graph) : Clique.UpOn D (Outside D F) :=
  fun _ _ incl old i hi j hj ne e => (old i hi j hj ne e).imp (incl i hi) (incl j hj)

private theorem congr_tree {P Q : List Nat → Prop} (eq : ∀ X, P X ↔ Q X) :
    Tree h P ↔ Tree h Q :=
  ⟨fun t => t.mono (fun X => (eq X).mpr),fun t => t.mono (fun X => (eq X).mp)⟩

/-- Collapse a whole component K to its representative x. Here the
    positive graph used for the lower bound is the transitive closure
    of the original graph, so K is a clique in this restricted problem. -/
private theorem factor {D : List Nat} (sym : Symmetric E)
    (nv : V.Nodup) (perm : V.Perm (K ++ D)) (xk : x ∈ K)
    (inside : ∀ i ∈ K, Path U E x i) (outside : ∀ j ∈ D, ¬ Path U E x j)
    (hg : 1 ≤ g) (room : g ≤ (x :: D).length)
    (feasible : ∃ X, Family (x :: D) g (Path U E) X) :
    (∃ Y, Family V g (Path U E) Y) ∧
    ∀ h, Solves V g (Path U E) h ↔ K.length - 1 ≤ h ∧
      Solves (x :: D) g (Path U E) (h - (K.length - 1)) := by
  let d := (x :: D).length - g
  let P := Outside D (Path U E)
  have up : Clique.UpOn D P := outside_up _ _
  have nd := nv.perm perm
  have nk := (List.nodup_append.mp nd).1
  have xd : x ∉ D := fun m => outside x m (.refl _)
  have small : d ≤ D.length := by simp only [d,List.length_cons]; omega
  have pos : 1 ≤ K.length := List.length_pos_of_mem xk
  have len : V.length = K.length + D.length := perm.length_eq.trans List.length_append
  have dl : d + g = D.length + 1 := by
    unfold d
    rw [Nat.sub_add_cancel room,List.length_cons]
  have compressed (X) :
      Family (x :: D) g (Path U E) X ↔ Clique.State (x :: D) d P X := by
    constructor
    · rintro ⟨nx,sx,lx,ok⟩
      exact ⟨nx,sx,by rw [List.length_cons] at lx; omega,
        fun i hi j hj => ok i (List.Mem.tail _ hi) j (List.Mem.tail _ hj)⟩
    · rintro ⟨nx,sx,lx,ok⟩
      refine ⟨nx,sx,by rw [lx,List.length_cons]; exact dl,?_⟩
      intro i hi j hj ne p
      rcases List.mem_cons.mp hi with rfl | id <;> rcases List.mem_cons.mp hj with rfl | jd
      · exact False.elim (ne rfl)
      · exact False.elim (outside _ jd p)
      · exact False.elim (outside _ id (p.symm sym))
      · exact ok _ id _ jd ne p
  have expanded (Y) :
      Family V g (Path U E) Y ↔ Clique.Block K D d P Y := by
    constructor
    · rintro ⟨ny,sy,ly,ok⟩
      refine ⟨⟨ny,sy.trans perm.subset,by omega,?_⟩,?_⟩
      · intro i hi j hj
        exact ok i (perm.symm.subset (List.mem_append_right _ hi))
          j (perm.symm.subset (List.mem_append_right _ hj))
      · intro i hi j hj ne
        exact ok i (perm.symm.subset (List.mem_append_left _ hi))
          j (perm.symm.subset (List.mem_append_left _ hj)) ne
          (((inside _ hi).symm sym).trans (inside _ hj))
    · rintro ⟨⟨ny,sy,ly,ok⟩,one⟩
      refine ⟨ny,sy.trans perm.symm.subset,by omega,?_⟩
      intro i hi j hj ne p
      rcases List.mem_append.mp (perm.subset hi) with ik | id <;>
        rcases List.mem_append.mp (perm.subset hj) with jk | jd
      · exact one i ik j jk ne
      · exact False.elim (outside _ jd ((inside _ ik).trans p))
      · exact False.elim (outside _ id ((inside _ jk).trans (p.symm sym)))
      · exact ok i id j jd ne p
  obtain ⟨X,hx⟩ := feasible
  have sx := (compressed X).mp hx
  constructor
  · have clean : Clique.Clean x K X := by
      refine ⟨sx.1,?_⟩
      intro i ik ix
      exact (List.mem_cons.mp (sx.2.1 ix)).resolve_right (fun id => outside _ id (inside _ ik))
    exact ⟨_,(expanded _).mpr (Clique.lifts nd xd up X sx x xk _
      (Clique.realizes_expand nk clean))⟩
  · intro h
    unfold Solves
    rw [congr_tree expanded,Clique.exact_height nd xd pos up small ⟨X,sx⟩,
      congr_tree compressed]

/-- If each component is made into a clique, the exact additive
    cost of the discarded labels is |U| - |C|, at every budget. -/
theorem cliques (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (hg : 1 ≤ g) (room : g ≤ C.length) :
    Solves U g (Path U E) h ↔ U.length - C.length ≤ h ∧
      Solvable C.length (C.length - g) (h - (U.length - C.length)) := by
  classical
  suffices go : ∀ n, ∀ V : List Nat, V.length = n → V.Nodup → V ⊆ U → C ⊆ V →
      (∃ X, Family V g (Path U E) X) ∧
      ∀ h, Solves V g (Path U E) h ↔ V.length - C.length ≤ h ∧
        Solvable C.length (C.length - g) (h - (V.length - C.length)) from
    (go _ U rfl hu (List.Subset.refl _) reps.subset).2 h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V size nd sub inc
    by_cases full : V ⊆ C
    · have eq := Nat.le_antisymm (nd.length_le_of_subset full)
        (reps.nodup.length_le_of_subset inc)
      have final (X) : Family V g (Path U E) X ↔ Valid C (C.length - g) [] X := by
        constructor
        · rintro ⟨nx,sx,len,_⟩
          exact ⟨nx,sx.trans full,by omega,by simp⟩
        · rintro ⟨nx,sx,len,_⟩
          exact ⟨nx,sx.trans inc,by omega,fun i hi j hj ne p =>
            False.elim (ne (reps.unique _ (full hi) _ (full hj) p))⟩
      constructor
      · exact ⟨C.take (C.length - g), (final _).mpr
          ⟨reps.nodup.sublist (List.take_sublist ..), List.take_subset ..,
            by rw [List.length_take]; omega,by simp⟩⟩
      · intro h
        unfold Solves
        rw [congr_tree final,eq,Nat.sub_self,Nat.sub_zero]
        exact ⟨fun t => ⟨Nat.zero_le _,(solve_iff reps.nodup).mp t⟩,
          fun t => (solve_iff reps.nodup).mpr t.2⟩
    obtain ⟨z,zv,zc⟩ : ∃ z ∈ V, z ∉ C := by
      apply Classical.byContradiction
      intro no
      exact full (fun z zv => Classical.byContradiction (fun zc => no ⟨z,zv,zc⟩))
    obtain ⟨x,xc,xz⟩ := reps.spans z (sub zv)
    let f := fun i => decide (Path U E x i)
    let K := V.filter f
    let D := V.filter (fun i => !(f i))
    have km (i) : i ∈ K ↔ i ∈ V ∧ Path U E x i := by simp [K,f]
    have dm (i) : i ∈ D ↔ i ∈ V ∧ ¬ Path U E x i := by simp [D,f]
    have perm : V.Perm (K ++ D) := (List.filter_append_perm f V).symm
    have len : V.length = K.length + D.length := perm.length_eq.trans List.length_append
    have xk := (km x).mpr ⟨inc xc,.refl _⟩
    have zk := (km z).mpr ⟨zv,xz⟩
    have ne : x ≠ z := fun e => zc (e ▸ xc)
    have sizeK : 2 ≤ K.length := by
      have pair : [x,z].Nodup := by simp [ne]
      exact pair.length_le_of_subset (by simp [List.cons_subset,xk,zk])
    have small : (x :: D).length < n := by rw [List.length_cons]; omega
    have nd' : (x :: D).Nodup := List.nodup_cons.mpr
      ⟨fun xd => ((dm x).mp xd).2 (.refl _), List.Pairwise.filter _ nd⟩
    have sub' : x :: D ⊆ U := List.cons_subset.mpr
      ⟨reps.subset xc,fun i id => sub ((dm i).mp id).1⟩
    have inc' : C ⊆ x :: D := by
      intro i ic
      by_cases e : i = x
      · exact List.mem_cons.mpr (.inl e)
      exact List.Mem.tail _ ((dm i).mpr
        ⟨inc ic,fun p => e (reps.unique x xc i ic p).symm⟩)
    obtain ⟨feasible,rec⟩ := ih _ small (x :: D) rfl nd' sub' inc'
    have le := reps.nodup.length_le_of_subset inc'
    obtain ⟨ex,step⟩ := factor sym nd perm xk (fun i ik => ((km i).mp ik).2)
      (fun j jd => ((dm j).mp jd).2) hg (Nat.le_trans room le) feasible
    refine ⟨ex,?_⟩
    intro h
    rw [step,rec,show h - (K.length - 1) - ((x :: D).length - C.length) =
      h - (V.length - C.length) by simp only [List.length_cons] at *; omega]
    simp only [List.length_cons] at le ⊢
    constructor
    · rintro ⟨a,b,t⟩
      exact ⟨by omega,t⟩
    · rintro ⟨a,t⟩
      exact ⟨by omega,by omega,t⟩

/-- Every pair graph admits the same lower bound as its disjoint
    union of completed components. -/
theorem lower (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (hg : 1 ≤ g) (room : g ≤ C.length) (t : Solves U g E h) :
    U.length - C.length ≤ h ∧
      Solvable C.length (C.length - g) (h - (U.length - C.length)) := by
  apply (cliques hu sym reps hg room).mp
  apply Tree.mono t
  rintro X ⟨nx,sx,len,ok⟩
  exact ⟨nx,sx,len,fun i hi j hj ne e => ok i hi j hj ne (.step (.refl i) hi hj e)⟩

/-! ## The boundary for an arbitrary pair graph -/

theorem boundary_iff (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (hg : 2 ≤ g) :
    Solves U g E (U.length - 2) ↔ Solvable C.length (C.length - g) (C.length - 2) := by
  constructor
  · intro t
    by_cases room : g ≤ C.length
    · have le := reps.nodup.length_le_of_subset reps.subset
      have old := (lower hu sym reps (by omega) room t).2
      rwa [show U.length - 2 - (U.length - C.length) = C.length - 2 by omega] at old
    · apply (solve_iff reps.nodup).mp
      apply Tree.leaf
      rintro X Y ⟨_,_,lx,_⟩ ⟨_,_,ly,_⟩
      rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0),
          List.eq_nil_of_length_eq_zero (by omega : Y.length = 0)]
  · exact fun old => upper hu reps hg (.inr old)

def Individual (U : List Nat) (g : Nat) (E : Graph) :=
  Solves U g E (U.length - 1) ∧ ∀ h < U.length - 1, ¬ Solves U g E h

/-- Individual tests are optimal exactly when there are more components
    than good vertices and the unconstrained compressed instance has
    individual testing optimal. -/
theorem individual_iff (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (hg : 2 ≤ g) (le : g ≤ U.length) :
    Individual U g E ↔ g < C.length ∧ IndividualOptimal C.length (C.length - g) := by
  constructor
  · intro opt
    have no := opt.2 (U.length - 2) (by omega)
    have room : g < C.length := Nat.lt_of_not_ge
      (fun small => no (upper hu reps hg (.inl small)))
    exact ⟨room,(HHW.individual_iff (by omega : 2 ≤ C.length)).mpr
      (fun t => no ((boundary_iff hu sym reps hg).mpr t))⟩
  · rintro ⟨room,opt⟩
    refine ⟨always hu _ _,?_⟩
    intro h small t
    have nc := reps.nodup.length_le_of_subset reps.subset
    have old := (lower hu sym reps (by omega) (Nat.le_of_lt room) t).2
    exact opt.2 _ (by omega) old

/-! ## Interface to lists of positive pools -/

/-- Each pool consists of exactly two distinct labels from U. -/
def PairsOn (U : List Nat) (R : List (List Nat)) :=
  ∀ p ∈ R, ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ p = [i,j]

def edges (R : List (List Nat)) : Graph := fun i j => [i,j] ∈ R ∨ [j,i] ∈ R

theorem edges_sym (R : List (List Nat)) : Symmetric (edges R) := fun _ _ e => e.symm

variable {R : List (List Nat)}

theorem pools_iff (pairs : PairsOn U R) (size : d + g = U.length) :
    Solve h U d R ↔ Solves U g (edges R) h := by
  apply congr_tree
  intro X
  constructor
  · rintro ⟨nx,sx,len,ok⟩
    refine ⟨nx,sx,by omega,?_⟩
    intro i _ j _ _ e
    rcases e with ij | ji
    · obtain ⟨x,m,iq⟩ := ok _ ij
      simp at iq
      rcases iq with rfl | rfl
      · exact .inl m
      · exact .inr m
    · obtain ⟨x,m,iq⟩ := ok _ ji
      simp at iq
      rcases iq with rfl | rfl
      · exact .inr m
      · exact .inl m
  · rintro ⟨nx,sx,len,ok⟩
    refine ⟨nx,sx,by omega,?_⟩
    intro p hp
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := pairs p hp
    rcases ok i hi j hj ne (.inl hp) with ix | jx
    · exact ⟨i,ix,by simp⟩
    · exact ⟨j,jx,by simp⟩

theorem pools_boundary (hu : U.Nodup) (pairs : PairsOn U R)
    (reps : Representatives U (edges R) C) (hg : 2 ≤ g) (size : d + g = U.length) :
    Solve (U.length - 2) U d R ↔ Solvable C.length (C.length - g) (C.length - 2) :=
  (pools_iff pairs size).trans (boundary_iff hu (edges_sym R) reps hg)

#print axioms cliques
#print axioms individual_iff
#print axioms pools_boundary

end HHW.PairGraph
