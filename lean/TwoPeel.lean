import Budget.JointTrim
import TwoGood

/-!
# The exact depth of a graph of possible good pairs

A graph on n items is solvable in h tests if and only if it admits
a sequence of singleton deletions. With k tests left, delete any
vertex of current degree at most k for which the remaining graph
is solvable in k−1 tests. Stop at a graph with at most one edge.

In reverse order this is a growth condition in the complement graph.
For h = n−r, start with r vertices inducing at most one original edge.
Adjoin vertices having at least r−1 complement neighbors already
present until all vertices are included.
-/

namespace HHW.TwoPeel
open TwoGood
open Lower (Touch)
open Budget (CappedTree)

variable {A U V X Y : List Nat} {P : List Nat → Prop} {E : Graph}
  {h r x y i j : Nat}

/-- Undirected edges are counted without loops. -/
def One (U : List Nat) (E : Graph) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j →
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → E a b →
    (i = a ∧ j = b) ∨ (i = b ∧ j = a)

open scoped Classical in
noncomputable def neighbors (U : List Nat) (E : Graph) (x : Nat) :=
  (U.erase x).filter (fun y => decide (E x y))

open scoped Classical in
noncomputable def nonneighbors (U : List Nat) (E : Graph) (x : Nat) :=
  (U.erase x).filter (fun y => !decide (E x y))

/-- The deletion criterion with a budget decreasing by one per step. -/
inductive Peel (E : Graph) : Nat → List Nat → Prop where
  | done {h : Nat} {U : List Nat} (one : One U E) : Peel E h U
  | step {h : Nat} {U : List Nat} {x : Nat} (hx : x ∈ U) (degree : (neighbors U E x).length ≤ h+1)
      (tail : Peel E h (U.erase x)) : Peel E (h+1) U

/-- A seed of size r missing at most one complement edge, followed
    by growth with fixed threshold r−1 in the complement. -/
inductive Grow (E : Graph) (r : Nat) : List Nat → Prop where
  | seed {U : List Nat} (size : U.length = r) (one : One U E) : Grow E r U
  | step {U : List Nat} {x : Nat} (hx : x ∈ U) (many : r ≤ (nonneighbors U E x).length + 1)
      (earlier : Grow E r (U.erase x)) : Grow E r U

private theorem mem_neighbors (nd : U.Nodup) :
    y ∈ neighbors U E x ↔ (y ≠ x ∧ y ∈ U) ∧ E x y := by
  simp [neighbors,nd.mem_erase_iff]

private theorem partition (U : List Nat) (E : Graph) (hx : x ∈ U) :
    (neighbors U E x).length + (nonneighbors U E x).length + 1 = U.length := by
  classical
  have eq := (List.filter_append_perm (fun y => decide (E x y)) (U.erase x)).length_eq
  rw [List.length_append,List.length_erase_of_mem hx] at eq
  have pos := List.length_pos_of_mem hx
  unfold neighbors nonneighbors
  omega

private theorem One.sub (o : One U E) (sub : V ⊆ U) : One V E :=
  fun i hi j hj ij e a ha b hb ab f => o i (sub hi) j (sub hj) ij e a (sub ha) b (sub hb) ab f

private theorem One.degree (o : One U E) (nd : U.Nodup) (hx : x ∈ U) :
    (neighbors U E x).length ≤ 1 := by
  by_cases empty : neighbors U E x = []
  · simp [empty]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨⟨ix,iu⟩,e⟩ := (mem_neighbors nd).mp hi
  have sub : neighbors U E x ⊆ [i] := by
    intro j hj
    obtain ⟨⟨jx,ju⟩,f⟩ := (mem_neighbors nd).mp hj
    have eq := o x hx j ju jx.symm f x hx i iu ix.symm e
    exact List.mem_singleton.mpr (eq.resolve_right (fun z => jx z.2)).2
  have nv : (neighbors U E x).Nodup := List.Pairwise.filter _ (nd.erase _)
  exact nv.length_le_of_subset sub

theorem Peel.bump (p : Peel E h U) : Peel E (h+1) U := by
  induction p with
  | done o => exact .done o
  | step hx le _ ih => exact .step hx (Nat.le_succ_of_le le) ih

/-- Reverse the order of deletion. The degree requirement turns into
    a fixed number of complement neighbors throughout the growth. -/
theorem peel_iff_grow (nd : U.Nodup) (len : U.length = r+h) :
    Peel E h U ↔ Grow E r U := by
  induction h generalizing U with
  | zero =>
    constructor
    · intro p
      cases p with
      | done o => exact .seed len o
    · intro p
      have large : ∀ V, Grow E r V → r ≤ V.length := by
        intro V p'
        induction p' with
        | seed sz _ => omega
        | step hx _ _ ih =>
          have l := List.length_erase_of_mem hx
          omega
      cases p with
      | seed _ o => exact .done o
      | step hx _ prev =>
        have := large _ prev
        have l := List.length_erase_of_mem hx
        have pos := List.length_pos_of_mem hx
        omega
  | succ h ih =>
    constructor
    · intro p
      have next (x) (hx : x ∈ U) (small : (neighbors U E x).length ≤ h+1)
          (tail : Peel E h (U.erase x)) : Grow E r U := by
        have l := List.length_erase_of_mem hx
        have e := partition U E hx
        exact .step hx (by omega) ((ih (nd.erase x) (by omega)).mp tail)
      cases p with
      | done o =>
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos (by omega))
        have deg := o.degree nd hx
        exact next x hx (by omega) (.done (o.sub List.erase_subset))
      | step hx le tail => exact next _ hx le tail
    · intro p
      cases p with
      | seed size _ => omega
      | @step _ x hx many prev =>
        have l := List.length_erase_of_mem hx
        have e := partition U E hx
        exact .step hx (by omega) ((ih (nd.erase x) (by omega)).mpr prev)

/-! ## Necessity for all singleton trees -/

private theorem star_lower (sub : V ⊆ A) (out : x ∉ V) (nd : V.Nodup)
    (t : Lower.Tree h P) (cov : ∀ y ∈ V, P (bad A x y)) : V.length ≤ h+1 := by
  induction t generalizing V with
  | leaf one =>
    by_cases empty : V = []
    · simp [empty]
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil V empty
    have inc : V ⊆ [i] := by
      intro j hj
      by_cases ji : j = i
      · simp [ji]
      have m : j ∈ bad A x i := mem_bad.mpr ⟨sub hj,fun e => out (e ▸ hj),ji⟩
      have eq := one _ _ (cov i hi) (cov j hj)
      exact False.elim ((mem_bad.mp (eq.mem_iff.mp m)).2.2 rfl)
    have le : V.length ≤ 1 := nd.length_le_of_subset inc
    omega
  | ask q _ _ no yes =>
    by_cases hit : ∃ z ∈ q, z ∈ A ∧ z ≠ x
    · obtain ⟨z,zq,za,zx⟩ := hit
      have le := yes (List.erase_subset.trans sub) (fun m => out (List.erase_subset m))
        (nd.erase z) (by
          intro y hy
          obtain ⟨yz,yv⟩ := nd.mem_erase_iff.mp hy
          exact ⟨cov y yv,z,mem_bad.mpr ⟨za,zx,yz.symm⟩,zq⟩)
      by_cases zv : z ∈ V
      · rw [List.length_erase_of_mem zv] at le
        omega
      · rw [List.erase_of_not_mem zv] at le
        omega
    · have le := no sub out nd (by
        intro y hy
        refine ⟨cov y hy,?_⟩
        rintro ⟨z,m,zq⟩
        obtain ⟨za,zx,_⟩ := mem_bad.mp m
        exact hit ⟨z,zq,za,zx⟩)
      omega

private theorem singleton (x) (X) : Touch [x] X ↔ x ∈ X := by simp [Touch]

private theorem singleton_lower {k : Nat} (nd : U.Nodup) (sub : U ⊆ A)
    (t : CappedTree 1 k h P)
    (cov : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j → P (bad A i j)) : Peel E h U := by
  induction t generalizing U with
  | leaf one =>
    apply Peel.done
    intro i hi j hj ij e a ha b hb ab f
    have eq := one _ _ (cov i hi j hj ij e) (cov a ha b hb ab f)
    have pick (z) (hz : z ∈ U) (out : z ∉ bad A i j) : z = a ∨ z = b := by
      by_cases za : z = a
      · exact .inl za
      by_cases zb : z = b
      · exact .inr zb
      exact False.elim (out (eq.mem_iff.mpr (mem_bad.mpr ⟨sub hz,za,zb⟩)))
    have p := pick i hi (by simp)
    have q := pick j hj (by simp)
    omega
  | @ask _ _ h _ q width _ _ no _ ih₀ ih₁ =>
    match q with
    | [] =>
      exact (ih₀ nd sub (fun i hi j hj ij e => ⟨cov i hi j hj ij e,by simp [Touch]⟩)).bump
    | [_ , _] => simp at width
    | _ :: _ :: _ :: _ => simp at width
    | [x] =>
      by_cases hx : x ∈ U
      · have nx : (neighbors U E x).Nodup := List.Pairwise.filter _ (nd.erase _)
        have inc : neighbors U E x ⊆ A := fun _ m => sub ((mem_neighbors nd).mp m).1.2
        have out : x ∉ neighbors U E x := fun m => ((mem_neighbors nd).mp m).1.1 rfl
        have deg := star_lower inc out nx no.forget.forget (by
          intro y hy
          obtain ⟨⟨yx,yu⟩,e⟩ := (mem_neighbors nd).mp hy
          exact ⟨cov x hx y yu yx.symm e,by simp [singleton]⟩)
        refine .step hx deg (ih₁ (nd.erase x) (List.erase_subset.trans sub) ?_)
        intro i hi j hj ij e
        obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp hi
        obtain ⟨jx,ju⟩ := nd.mem_erase_iff.mp hj
        exact ⟨cov i iu j ju ij e,(singleton _ _).mpr (mem_bad.mpr ⟨sub hx,ix.symm,jx.symm⟩)⟩
      · by_cases xa : x ∈ A
        · apply Peel.bump
          apply ih₁ nd sub
          intro i hi j hj ij e
          exact ⟨cov i hi j hj ij e,(singleton _ _).mpr (mem_bad.mpr
            ⟨xa,fun f => hx (f.symm ▸ hi),fun f => hx (f.symm ▸ hj)⟩)⟩
        · apply Peel.bump
          apply ih₀ nd sub
          intro i hi j hj ij e
          exact ⟨cov i hi j hj ij e,by simp [singleton,xa]⟩

/-! ## A tree from the deletion sequence -/

private def Star (A : List Nat) (x : Nat) (V X : List Nat) :=
  ∃ z ∈ V, X.Perm (bad A x z)

/-- Locate the one remaining good label among |V| possibilities. -/
private theorem star (nd : V.Nodup) (sub : V ⊆ A) (miss : x ∉ V)
    (len : V.length ≤ h + 1) : CappedTree 1 0 h (Star A x V) := by
  induction h generalizing V with
  | zero =>
    apply CappedTree.leaf
    rintro X Y ⟨i,hi,xi⟩ ⟨j,hj,yj⟩
    have eq : i = j := by
      apply Classical.byContradiction
      intro ne
      have sm : [i,j].Nodup := by simp [ne]
      have inc : [i,j] ⊆ V := by simp [List.cons_subset,hi,hj]
      have bnd : 2 ≤ V.length := sm.length_le_of_subset inc
      omega
    subst j
    exact xi.trans yj.symm
  | succ h ih =>
    match V with
    | [] => exact .leaf (fun _ _ hx => by simp [Star] at hx)
    | y :: V =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨ya,inc⟩ := List.cons_subset.mp sub
      have yx : y ≠ x := by intro eq; exact miss (by simp [eq])
      have nomem : x ∉ V := fun m => miss (List.Mem.tail _ m)
      apply CappedTree.ask [y] (by simp) (Nat.le_refl _) (.inl (by simp))
      · have yes {X} (hx : Star A x (y :: V) X ∧ ¬ Touch [y] X) :
            X.Perm (bad A x y) := by
          obtain ⟨⟨z,hz,per⟩,no⟩ := hx
          by_cases e : y = z
          · rwa [e]
          · exact False.elim (no ((singleton y X).mpr (per.mem_iff.mpr
              (mem_bad.mpr ⟨ya,yx,e⟩))))
        exact CappedTree.leaf (fun X Y hx hy => (yes hx).trans (yes hy).symm)
      · have len' : V.length ≤ h + 1 := by simp at len; omega
        apply (ih nd inc nomem len').mono
        rintro X ⟨⟨z,hz,per⟩,hit⟩
        have yz := (mem_bad.mp (per.mem_iff.mp ((singleton _ _).mp hit))).2.2
        exact ⟨z,(List.mem_cons.mp hz).resolve_left (Ne.symm yz),per⟩

private theorem build (sym : Symmetric E) (nd : U.Nodup) (sub : U ⊆ A)
    (seq : Peel E h U) : CappedTree 1 0 h (Family A U E) := by
  induction seq with
  | done o =>
    apply CappedTree.leaf
    rintro X Y ⟨i,hi,j,hj,ij,e,per⟩ ⟨a,ha,b,hb,ab,f,per'⟩
    rcases o i hi j hj ij e a ha b hb ab f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact per.trans per'.symm
    · rw [bad_swap] at per
      exact per.trans per'.symm
  | @step h U x hx le _ ih =>
    have nx : (neighbors U E x).Nodup := List.Pairwise.filter _ (nd.erase _)
    have inc : neighbors U E x ⊆ A := fun _ m => sub ((mem_neighbors nd).mp m).1.2
    have out : x ∉ neighbors U E x := fun m => ((mem_neighbors nd).mp m).1.1 rfl
    apply CappedTree.ask [x] (by simp) (Nat.le_refl _) (.inl (by simp))
    · apply (star nx inc out le).mono
      rintro X ⟨⟨i,hi,j,hj,ij,e,per⟩,miss⟩
      by_cases xi : x = i
      · subst i
        exact ⟨j,(mem_neighbors nd).mpr ⟨⟨ij.symm,hj⟩,e⟩,per⟩
      by_cases xj : x = j
      · subst j
        rw [bad_swap] at per
        exact ⟨i,(mem_neighbors nd).mpr ⟨⟨ij,hi⟩,sym e⟩,per⟩
      exact False.elim (miss ((singleton _ _).mpr
        (per.mem_iff.mpr (mem_bad.mpr ⟨sub hx,xi,xj⟩))))
    · apply (ih (nd.erase x) (List.erase_subset.trans sub)).mono
      rintro X ⟨⟨i,hi,j,hj,ij,e,per⟩,hit⟩
      obtain ⟨_,xi,xj⟩ := mem_bad.mp (per.mem_iff.mp ((singleton _ _).mp hit))
      exact ⟨i,nd.mem_erase_iff.mpr ⟨xi.symm,hi⟩,j,nd.mem_erase_iff.mpr
        ⟨xj.symm,hj⟩,ij,e,per⟩

private theorem size_two (nd : U.Nodup) (v : Family U U E X) :
    X.Nodup ∧ X ⊆ U ∧ X.length+2 = U.length := by
  obtain ⟨i,hi,j,hj,ij,_,per⟩ := v
  have nx : X.Nodup := per.symm.nodup (List.Pairwise.filter _ nd)
  have sub : X ⊆ U := fun x hx => (mem_bad.mp (per.mem_iff.mp hx)).1
  have nv : (i :: j :: X).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp [ij,per.mem_iff],List.nodup_cons.mpr ⟨by simp [per.mem_iff],nx⟩⟩
  have eq : (i :: j :: X).Perm U := by
    apply (List.perm_ext_iff_of_nodup nv nd).mpr
    intro z
    by_cases zi : z = i
    · simp [zi,hi]
    by_cases zj : z = j
    · simp [zj,hj]
    simp [zi,zj,per.mem_iff]
  exact ⟨nx,sub,eq.length_eq⟩

/-- An exact criterion at *every* height for an arbitrary graph of
    allowed good pairs. -/
theorem peel_iff (nd : U.Nodup) (sym : Symmetric E) :
    Solves U E h ↔ Peel E h U := by
  constructor
  · intro t
    have s := Budget.singletons_of_two nd (fun _ => size_two nd) t
    exact singleton_lower nd (List.Subset.refl U) s
      (fun i hi j hj ij e => ⟨i,hi,j,hj,ij,e,.refl _⟩)
  · intro seq
    exact (build sym nd (List.Subset.refl U) seq).forget.forget

/-- Equivalently the complement can grow from an almost complete
    r-vertex seed using the fixed threshold r−1. -/
theorem grow_iff (nd : U.Nodup) (sym : Symmetric E) (len : U.length = r+h) :
    Solves U E h ↔ Grow E r U :=
  (peel_iff nd sym).trans (peel_iff_grow nd len)

/-- At seed size two the growth condition reduces to having at most
    two components in the complement graph. -/
theorem two_iff (nd : U.Nodup) (sym : Symmetric E) (sz : 2 ≤ U.length) :
    Grow E 2 U ↔ ¬ Three U E := by
  rw [← grow_iff nd sym (by omega : U.length = 2+(U.length-2))]
  rw [← TwoGood.boundary_iff sym nd sz]
  exact ⟨fun t f => f t,Classical.byContradiction⟩

#print axioms peel_iff
#print axioms grow_iff
#print axioms two_iff

end HHW.TwoPeel
