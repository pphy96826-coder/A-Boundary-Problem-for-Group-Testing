import Lower.Base

/-!
# The two-good-items boundary for an arbitrary graph

The edges of a symmetric relation encode all possible pairs of good
items. The remaining items are defective. The complement graph uses
nonedges, and its components are defined by finite paths.

On a set of at least two vertices, individual testing takes optimal
worst-case time exactly when the complement has at least three components.
The lower bound applies to arbitrary adaptive OR tests. When there are
at most two components, the upper bound uses only singleton tests.
-/

namespace HHW.TwoGood
open Lower

abbrev Graph := Nat → Nat → Prop

def Symmetric (E : Graph) := ∀ ⦃i j⦄, E i j → E j i

/-- When i and j are good, the defective set is their complement in A. -/
def bad (A : List Nat) (i j : Nat) : List Nat :=
  A.filter (fun x => x ≠ i ∧ x ≠ j)

/-- A is the original universe. Both good items must lie in U.
    The predicate ignores the order of the defective list. -/
def Family (A U : List Nat) (E : Graph) (X : List Nat) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ E i j ∧ X.Perm (bad A i j)

def Solves (U : List Nat) (E : Graph) (h : Nat) := Tree h (Family U U E)

/-- Reachability in the complement, with edges confined to U.
    Loops do not affect the relation. -/
inductive Linked (U : List Nat) (E : Graph) : Nat → Nat → Prop where
  | refl (i : Nat) : Linked U E i i
  | step {i j k : Nat} (p : Linked U E i j) (hj : j ∈ U) (hk : k ∈ U)
      (e : ¬ E j k) : Linked U E i k

/-- Three vertices in pairwise distinct components of the complement. -/
def Three (U : List Nat) (E : Graph) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U,
    ¬ Linked U E i j ∧ ¬ Linked U E i k ∧ ¬ Linked U E j k

variable {A U V X : List Nat} {i j k a b x h : Nat} {E : Graph}

theorem Linked.trans (p : Linked U E i j) (q : Linked U E j k) : Linked U E i k := by
  induction q with
  | refl => exact p
  | step _ hj hk e ih => exact .step ih hj hk e

theorem Linked.symm (p : Linked U E i j) (sym : Symmetric E) : Linked U E j i := by
  induction p with
  | refl => exact .refl _
  | @step j k _ hj hk e ih =>
    exact (Linked.step (.refl k) hk hj (fun h => e (sym h))).trans ih

@[simp] theorem mem_bad : x ∈ bad A i j ↔ x ∈ A ∧ x ≠ i ∧ x ≠ j := by
  simp [bad]

theorem bad_swap (A : List Nat) (i j : Nat) : bad A i j = bad A j i := by
  apply List.filter_congr
  intro x _
  simp [and_comm]

private theorem erase_bound (U : List Nat) (x : Nat) :
    U.length ≤ (U.erase x).length + 1 := by
  by_cases hx : x ∈ U
  · rw [List.length_erase_of_mem hx]
    omega
  · rw [List.erase_of_not_mem hx]
    omega

/-! ## Lower bounds from complete multipartite subgraphs -/

def TwoColors (U : List Nat) (c : Nat → Nat) :=
  ∃ i ∈ U, ∃ j ∈ U, c i ≠ c j

def ThreeColors (U : List Nat) (c : Nat → Nat) :=
  ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, c i ≠ c j ∧ c i ≠ c k ∧ c j ≠ c k

/-- All cross-class pairs can be good. Extra candidates may also occur. -/
def Covers (A U : List Nat) (c : Nat → Nat) (P : List Nat → Prop) :=
  ∀ i ∈ U, ∀ j ∈ U, c i ≠ c j → P (bad A i j)

variable {c : Nat → Nat} {P : List Nat → Prop}

/-- One positive answer allows us to discard a single defective label. -/
private theorem erase_yes (hu : U.Nodup) (cov : Covers A U c P)
    {q : List Nat} (xa : x ∈ A) (xq : x ∈ q) :
    Covers A (U.erase x) c (fun X => P X ∧ Touch q X) := by
  intro i hi j hj ne
  obtain ⟨ix,iu⟩ := hu.mem_erase_iff.mp hi
  obtain ⟨jx,ju⟩ := hu.mem_erase_iff.mp hj
  exact ⟨cov i iu j ju ne, x, mem_bad.mpr ⟨xa,Ne.symm ix,Ne.symm jx⟩, xq⟩

/-- At least two nonempty parts force at least |U| - 2 tests. -/
theorem lower_two (t : Tree h P) (hu : U.Nodup) (sub : U ⊆ A)
    (two : TwoColors U c) (cov : Covers A U c P) : U.length ≤ h + 2 := by
  induction t generalizing U with
  | leaf one =>
    obtain ⟨i,hi,j,hj,ne⟩ := two
    have inc : U ⊆ [i,j] := by
      intro x hx
      by_cases xi : x = i
      · simp [xi]
      by_cases xj : x = j
      · simp [xj]
      have bx : x ∈ bad A i j := mem_bad.mpr ⟨sub hx,xi,xj⟩
      have other : ∃ y ∈ U, c x ≠ c y := by
        by_cases e : c x = c i
        · exact ⟨j,hj,fun f => ne (e.symm.trans f)⟩
        · exact ⟨i,hi,e⟩
      obtain ⟨y,hy,xy⟩ := other
      have per := one _ _ (cov i hi j hj ne) (cov x hx y hy xy)
      exact False.elim ((mem_bad.mp (per.mem_iff.mp bx)).2.1 rfl)
    have bnd : U.length ≤ 2 := hu.length_le_of_subset inc
    omega
  | @ask h P q _ _ no yes =>
    by_cases pos : ∃ i ∈ U, ∃ j ∈ U, c i ≠ c j ∧ Touch q (bad A i j)
    · obtain ⟨i,hi,j,hj,ne,x,bx,xq⟩ := pos
      obtain ⟨xa,xi,xj⟩ := mem_bad.mp bx
      have smaller : TwoColors (U.erase x) c :=
        ⟨i,hu.mem_erase_iff.mpr ⟨Ne.symm xi,hi⟩,j,
          hu.mem_erase_iff.mpr ⟨Ne.symm xj,hj⟩,ne⟩
      have bnd := yes (hu.erase x) (List.erase_subset.trans sub) smaller
        (erase_yes hu cov xa xq)
      have := erase_bound U x
      omega
    · have bnd := no hu sub two (fun i hi j hj ne =>
        ⟨cov i hi j hj ne,fun hit => pos ⟨i,hi,j,hj,ne,hit⟩⟩)
      omega

/-- With three distinct colors one can merge the colors of any two
    queried labels while retaining two colors. Every resulting
    cross-class pair then answers the query positively. -/
private theorem merged (hu : U.Nodup) (sub : U ⊆ A) (three : ThreeColors U c)
    (cov : Covers A U c P) {q : List Nat} {y : Nat}
    (xu : x ∈ U) (xq : x ∈ q) (ya : y ∈ A) (yq : y ∈ q) (xy : x ≠ y)
    (t : Tree h (fun X => P X ∧ Touch q X)) : U.length ≤ h + 2 := by
  let f (z : Nat) := if c z = c x ∨ c z = c y then 0 else 1
  have fx : f x = 0 := by simp [f]
  have fy : f y = 0 := by simp [f]
  have two : TwoColors U f := by
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
    have other : ∃ z ∈ U, ¬ (c z = c x ∨ c z = c y) := by
      by_cases a : c i = c x ∨ c i = c y
      · by_cases b : c j = c x ∨ c j = c y
        · exact ⟨k,hk,by omega⟩
        · exact ⟨j,hj,b⟩
      · exact ⟨i,hi,a⟩
    obtain ⟨z,hz,hf⟩ := other
    exact ⟨x,xu,z,hz,by simp [fx,f,hf]⟩
  apply lower_two t hu sub two
  intro i hi j hj ne
  have diff : c i ≠ c j := fun e => ne (by simp [f,e])
  refine ⟨cov i hi j hj diff,?_⟩
  by_cases xx : x = i ∨ x = j
  · by_cases yy : y = i ∨ y = j
    · rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;> first
        | exact False.elim (xy rfl)
        | exact False.elim (ne (fx.trans fy.symm))
        | exact False.elim (ne (fy.trans fx.symm))
    · exact ⟨y,mem_bad.mpr ⟨ya,by omega⟩,yq⟩
  · exact ⟨x,mem_bad.mpr ⟨sub xu,by omega⟩,xq⟩

private theorem sole_color (hu : U.Nodup) (three : ThreeColors U c)
    (lost : ¬ ThreeColors (U.erase x) c) {y : Nat} (hy : y ∈ U) (yx : y ≠ x) :
    c y ≠ c x := by
  intro e
  let f (z : Nat) := if z = x then y else z
  have mem (z) (hz : z ∈ U) : f z ∈ U.erase x := by
    apply hu.mem_erase_iff.mpr
    by_cases zx : z = x <;> simp [f,zx,yx,hy,hz]
  have keep (z) : c (f z) = c z := by
    by_cases zx : z = x <;> simp [f,zx,e]
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
  apply lost
  refine ⟨f i,mem i hi,f j,mem j hj,f k,mem k hk,?_⟩
  simp only [keep]
  exact ⟨ij,ik,jk⟩

/-- A singleton query losing one color can be answered negatively.
    The other good label is then arbitrary among the remaining labels. -/
private theorem singleton_no (hu : U.Nodup) (sub : U ⊆ A) (three : ThreeColors U c)
    (cov : Covers A U c P) {q : List Nat} (xu : x ∈ U)
    (single : ∀ y ∈ q, y ∈ A → x = y) (lost : ¬ ThreeColors (U.erase x) c)
    (t : Tree h (fun X => P X ∧ ¬ Touch q X)) : U.length ≤ h + 2 := by
  let f (z : Nat) := if z = x then 0 else 1
  have two : TwoColors U f := by
    obtain ⟨i,hi,j,hj,_,_,ij,_⟩ := three
    by_cases ix : i = x
    · have jx : j ≠ x := by intro e; exact ij (congrArg c (ix.trans e.symm))
      exact ⟨x,xu,j,hj,by simp [f,jx]⟩
    · exact ⟨x,xu,i,hi,by simp [f,ix]⟩
  apply lower_two t hu sub two
  intro i hi j hj ne
  have ij : i ≠ j := fun eq => ne (congrArg f eq)
  have has : x = i ∨ x = j := by
    by_cases xi : i = x
    · exact Or.inl xi.symm
    by_cases xj : j = x
    · exact Or.inr xj.symm
    exact False.elim (ne (by simp [f,xi,xj]))
  constructor
  · apply cov i hi j hj
    rcases has with rfl | rfl
    · exact Ne.symm (sole_color hu three lost hj (Ne.symm ij))
    · exact sole_color hu three lost hi ij
  · rintro ⟨y,by',yq⟩
    obtain ⟨ya,yi,yj⟩ := mem_bad.mp by'
    have := single y yq ya
    omega

/-- A complete multipartite subgraph on U with at least three parts
    forces at least |U| - 1 adaptive tests, even in a larger universe. -/
theorem lower_three (t : Tree h P) (hu : U.Nodup) (sub : U ⊆ A)
    (three : ThreeColors U c) (cov : Covers A U c P) : U.length ≤ h + 1 := by
  induction t generalizing U with
  | leaf one =>
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
    have per := one _ _ (cov i hi j hj ij) (cov j hj k hk jk)
    have bi : i ∈ bad A j k := mem_bad.mpr ⟨sub hi,fun e => ij (congrArg c e),
      fun e => ik (congrArg c e)⟩
    exact False.elim ((mem_bad.mp (per.mem_iff.mpr bi)).2.1 rfl)
  | @ask h P q noT yesT no yes =>
    by_cases hit : ∃ x ∈ q, x ∈ A
    · obtain ⟨x,xq,xa⟩ := hit
      by_cases keep : ThreeColors (U.erase x) c
      · have bnd := yes (hu.erase x) (List.erase_subset.trans sub) keep
          (erase_yes hu cov xa xq)
        have := erase_bound U x
        omega
      have xu : x ∈ U := by
        apply Classical.byContradiction
        intro miss
        rw [List.erase_of_not_mem miss] at keep
        exact keep three
      by_cases plural : ∃ y ∈ q, y ∈ A ∧ x ≠ y
      · obtain ⟨y,yq,ya,xy⟩ := plural
        exact merged hu sub three cov xu xq ya yq xy yesT
      · exact singleton_no hu sub three cov xu
          (fun y yq ya => Classical.byContradiction (fun xy => plural ⟨y,yq,ya,xy⟩))
          keep noT
    · have bnd := no hu sub three (fun i hi j hj ne =>
        ⟨cov i hi j hj ne,fun ⟨x,bx,xq⟩ => hit ⟨x,xq,(mem_bad.mp bx).1⟩⟩)
      omega

theorem lower (hu : U.Nodup) (sym : Symmetric E) (three : Three U E)
    (t : Solves U E h) : U.length ≤ h + 1 := by
  classical
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
  let f (z : Nat) := if Linked U E i z then 0 else if Linked U E j z then 1 else 2
  have parts : ThreeColors U f := by
    refine ⟨i,hi,j,hj,k,hk,?_⟩
    simp [f,ij,ik,jk,Linked.refl]
  apply lower_three t hu (List.Subset.refl _) parts
  intro a ha b hb ne
  have edge : E a b := by
    apply Classical.byContradiction
    intro miss
    have p := Linked.step (.refl a) ha hb miss
    have eq (x) : Linked U E x a ↔ Linked U E x b :=
      ⟨fun l => l.trans p, fun l => l.trans (p.symm sym)⟩
    exact ne (by simp [f,eq])
  exact ⟨a,ha,b,hb,fun e => ne (congrArg f e),edge,.refl _⟩

/-! ## Singleton upper bounds -/

private theorem single (x : Nat) (X : List Nat) : Touch [x] X ↔ x ∈ X := by
  simp [Touch]

private def Star (A : List Nat) (x : Nat) (V X : List Nat) :=
  ∃ z ∈ V, X.Perm (bad A x z)

/-- Locate the one remaining good label among |V| possibilities. -/
private theorem star (nd : V.Nodup) (sub : V ⊆ A) (miss : x ∉ V)
    (len : V.length ≤ h + 1) : Tree h (Star A x V) := by
  induction h generalizing V with
  | zero =>
    apply Tree.leaf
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
      apply Tree.ask [y]
      · have yes {X} (hx : Star A x (y :: V) X ∧ ¬ Touch [y] X) :
            X.Perm (bad A x y) := by
          obtain ⟨⟨z,hz,per⟩,no⟩ := hx
          by_cases e : y = z
          · rwa [e]
          · exact False.elim (no ((single y X).mpr (per.mem_iff.mpr
              (mem_bad.mpr ⟨ya,yx,e⟩))))
        exact Tree.leaf (fun X Y hx hy => (yes hx).trans (yes hy).symm)
      · have len' : V.length ≤ h + 1 := by simp at len; omega
        apply (ih nd inc nomem len').mono
        rintro X ⟨⟨z,hz,per⟩,hit⟩
        have yz := (mem_bad.mp (per.mem_iff.mp ((single _ _).mp hit))).2.2
        exact ⟨z,(List.mem_cons.mp hz).resolve_left (Ne.symm yz),per⟩

private theorem tiny (A : List Nat) (E : Graph) (small : U.length ≤ 2) :
    Tree h (Family A U E) := by
  apply Tree.leaf
  rintro X Y ⟨i,hi,j,hj,ij,_,px⟩ ⟨a,ha,b,hb,ab,_,py⟩
  have pair {z : Nat} (hz : z ∈ U) : z = i ∨ z = j := by
    by_cases yes : z = i ∨ z = j
    · exact yes
    have nd : [z,i,j].Nodup := by simp [ij]; omega
    have sub : [z,i,j] ⊆ U := by simp [List.cons_subset,hz,hi,hj]
    have bnd : 3 ≤ U.length := nd.length_le_of_subset sub
    omega
  have e : bad A a b = bad A i j := by
    rcases pair ha with rfl | rfl <;> rcases pair hb with rfl | rfl <;> first
      | exact False.elim (ab rfl)
      | rfl
      | exact bad_swap _ _ _
  rw [e] at py
  exact px.trans py.symm

/-- Test x, then either keep the old graph or locate the second good
    item among a set S containing all remaining neighbors of x. -/
private theorem add_vertex (sym : Symmetric E) (xa : x ∈ A)
    (old : Tree h (Family A V E)) {S : List Nat} (nd : S.Nodup) (sub : S ⊆ A)
    (out : x ∉ S) (small : S.length ≤ h + 1)
    (cover : ∀ y ∈ V, E x y → y ∈ S) : Tree (h + 1) (Family A (x :: V) E) := by
  apply Tree.ask [x]
  · apply (star nd sub out small).mono
    rintro X ⟨⟨i,hi,j,hj,ij,edge,per⟩,no⟩
    by_cases xi : x = i
    · subst i
      exact ⟨j,cover j ((List.mem_cons.mp hj).resolve_left (Ne.symm ij)) edge,per⟩
    by_cases xj : x = j
    · subst j
      rw [bad_swap] at per
      exact ⟨i,cover i ((List.mem_cons.mp hi).resolve_left ij) (sym edge),per⟩
    exact False.elim (no ((single _ _).mpr (per.mem_iff.mpr (mem_bad.mpr ⟨xa,xi,xj⟩))))
  · apply old.mono
    rintro X ⟨⟨i,hi,j,hj,ij,edge,per⟩,hit⟩
    obtain ⟨_,xi,xj⟩ := mem_bad.mp (per.mem_iff.mp ((single _ _).mp hit))
    exact ⟨i,(List.mem_cons.mp hi).resolve_left (Ne.symm xi),
      j,(List.mem_cons.mp hj).resolve_left (Ne.symm xj),ij,edge,per⟩

theorem always (sym : Symmetric E) (hu : U.Nodup) :
    Solves U E (U.length - 1) := by
  suffices claim : ∀ V : List Nat, V.Nodup → V ⊆ U → ∀ h,
      V.length ≤ h + 1 → Tree h (Family U V E) from
    claim U hu (List.Subset.refl _) _ (by omega)
  intro V
  induction V with
  | nil => exact fun _ _ _ _ => tiny _ _ (by simp)
  | cons x V ih =>
    intro nd sub h len
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨xu,inc⟩ := List.cons_subset.mp sub
    cases h with
    | zero => exact tiny _ _ (by omega)
    | succ h =>
      have small : V.length ≤ h + 1 := by simp at len; omega
      exact add_vertex sym xu (ih nd inc h small) nd inc out small (fun _ m _ => m)

/-- A set of roots from which every vertex can be reached by a
    complement path. -/
private def Spans (U V : List Nat) (E : Graph) :=
  ∀ x ∈ U, ∃ y ∈ V, Linked U E y x

private theorem roots (few : ¬ Three U E) :
    ∃ V : List Nat, V.Nodup ∧ V ⊆ U ∧ V.length ≤ 2 ∧ Spans U V E := by
  by_cases sep : ∃ a ∈ U, ∃ b ∈ U, ¬ Linked U E a b
  · obtain ⟨a,ha,b,hb,ab⟩ := sep
    have ne : a ≠ b := by rintro rfl; exact ab (.refl _)
    refine ⟨[a,b],by simp [ne],by simp [List.cons_subset,ha,hb],by simp,?_⟩
    intro x hx
    by_cases ax : Linked U E a x
    · exact ⟨a,by simp,ax⟩
    by_cases bx : Linked U E b x
    · exact ⟨b,by simp,bx⟩
    exact False.elim (few ⟨a,ha,b,hb,x,hx,ab,ax,bx⟩)
  · cases U with
    | nil => exact ⟨[],by simp,by simp,by simp,by simp [Spans]⟩
    | cons a U =>
      refine ⟨[a],by simp,by simp,by simp,?_⟩
      intro x hx
      exact ⟨a,by simp,Classical.byContradiction
        (fun no => sep ⟨a,List.mem_cons_self,x,hx,no⟩)⟩

/-- A proper set of spanning roots admits an extension by a nonedge. -/
private theorem next_vertex (span : Spans U V E) (proper : ¬ U ⊆ V) :
    ∃ x ∈ U, x ∉ V ∧ ∃ y ∈ V, ¬ E y x := by
  apply Classical.byContradiction
  intro stop
  apply proper
  intro x hx
  obtain ⟨y,hy,path⟩ := span x hx
  clear hx
  induction path with
  | refl => exact hy
  | step _ _ hk e ih =>
    exact Classical.byContradiction (fun out => stop ⟨_,hk,out,_,ih,e⟩)

/-- Build a spanning forest with at most two roots. In reverse order,
    each peeled label has a nonneighbor among the surviving labels. -/
theorem upper (sym : Symmetric E) (few : ¬ Three U E) :
    Solves U E (U.length - 2) := by
  let Ready (V : List Nat) := ∀ h, V.length ≤ h + 2 → Tree h (Family U V E)
  suffices extend : ∀ k : Nat, ∀ V : List Nat, V.Nodup → V ⊆ U → Spans U V E →
      Ready V → U.length ≤ V.length + k → Solves U E (U.length - 2) by
    obtain ⟨V,nd,sub,small,span⟩ := roots few
    exact extend U.length V nd sub span (fun _ _ => tiny _ _ small) (by omega)
  intro k
  induction k with
  | zero =>
    intro V nd sub _ ready len
    have done : U ⊆ V := by
      intro x hx
      apply Classical.byContradiction
      intro out
      have plus : (x :: V).Nodup := List.nodup_cons.mpr ⟨out,nd⟩
      have bnd := plus.length_le_of_subset (List.cons_subset.mpr ⟨hx,sub⟩)
      simp only [List.length_cons] at bnd
      omega
    have sz := nd.length_le_of_subset sub
    apply (ready (U.length - 2) (by omega)).mono
    rintro X ⟨i,hi,j,hj,r⟩
    exact ⟨i,done hi,j,done hj,r⟩
  | succ k ih =>
    intro V nd sub span ready len
    by_cases done : U ⊆ V
    · have sz := nd.length_le_of_subset sub
      apply (ready (U.length - 2) (by omega)).mono
      rintro X ⟨i,hi,j,hj,r⟩
      exact ⟨i,done hi,j,done hj,r⟩
    obtain ⟨x,xu,out,y,yv,miss⟩ := next_vertex span done
    apply ih (x :: V) (List.nodup_cons.mpr ⟨out,nd⟩)
      (List.cons_subset.mpr ⟨xu,sub⟩)
    · intro z hz
      obtain ⟨r,rv,path⟩ := span z hz
      exact ⟨r,List.Mem.tail _ rv,path⟩
    · intro h budget
      cases h with
      | zero => exact tiny _ _ budget
      | succ h =>
        have old : V.length ≤ h + 2 := by simp at budget; omega
        have small : (V.erase y).length ≤ h + 1 := by
          rw [List.length_erase_of_mem yv]; omega
        apply add_vertex sym xu (ready h old) (nd.erase y)
          (List.erase_subset.trans sub) (fun m => out (List.erase_subset m)) small
        intro z hz edge
        exact nd.mem_erase_iff.mpr ⟨by rintro rfl; exact miss (sym edge),hz⟩
    · simp only [List.length_cons]
      omega

/-- Boundary criterion: the budget n - 2 fails exactly when the
    complement graph has at least three connected components. -/
theorem boundary_iff (sym : Symmetric E) (hu : U.Nodup) (hn : 2 ≤ U.length) :
    (¬ Solves U E (U.length - 2)) ↔ Three U E := by
  constructor
  · exact fun no => Classical.byContradiction (fun few => no (upper sym few))
  · intro three t
    have := lower hu sym three t
    omega

/-- Exact characterization of optimality of individual testing. -/
theorem individual_iff (sym : Symmetric E) (hu : U.Nodup) (hn : 2 ≤ U.length) :
    (Solves U E (U.length - 1) ∧ (∀ h, Solves U E h → U.length - 1 ≤ h)) ↔
    Three U E := by
  constructor
  · rintro ⟨_,minimal⟩
    apply (boundary_iff sym hu hn).mp
    intro t
    have := minimal _ t
    omega
  · intro three
    refine ⟨always sym hu,fun h t => ?_⟩
    have := lower hu sym three t
    omega

#print axioms individual_iff

end HHW.TwoGood
