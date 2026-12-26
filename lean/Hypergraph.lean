import PairGraph

/-!
# Positive pools beyond pair graphs

The lower bound uses one good item at most per component of an auxiliary
graph. A positive pool is then automatic if it contains two labels from
one component, or if it contains more than g distinct labels in U.
When g is at most the number of components, these are the only ways a
pool can be automatic on this restricted family.

The upper bound uses only positive pairs certified by the input pools.
If a single auxiliary graph meets both requirements, the boundary
reduces exactly to the unrestricted problem on its components.
-/

namespace HHW.Hypergraph
open Lower PairGraph

variable {U C V W G X p : List Nat} {R : List (List Nat)}
  {E : Graph} {d g h : Nat}

/-- The pool contains an internal pair or too many labels to be all good.
    The filter counts distinct in-universe labels when U is duplicate-free. -/
def Covered (U : List Nat) (E : Graph) (g : Nat) (p : List Nat) :=
  (∃ i ∈ U, i ∈ p ∧ ∃ j ∈ U, j ∈ p ∧ i ≠ j ∧ Path U E i j) ∨
  g < (U.filter (fun x => x ∈ p)).length

/-- A good-set complement from the completed components must meet every
    covered pool. -/
theorem automatic (hu : U.Nodup) (ok : Covered U E g p)
    (hx : Family U g (Path U E) X) : Touch p X := by
  obtain ⟨nd,sub,len,one⟩ := hx
  rcases ok with ⟨i,iu,ip,j,ju,jp,ne,path⟩ | large
  · rcases one i iu j ju ne path with ix | jx
    · exact ⟨i,ix,ip⟩
    · exact ⟨j,jx,jp⟩
  · apply Classical.byContradiction
    intro miss
    let Y := U.filter (fun x => x ∈ p)
    have ny : Y.Nodup := List.Pairwise.filter _ hu
    have together : (X ++ Y).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,ny,?_⟩
      rintro i ix j jy rfl
      exact miss ⟨i,ix,of_decide_eq_true (List.mem_filter.mp jy).2⟩
    have inc : X ++ Y ⊆ U := by
      intro i hi
      rcases List.mem_append.mp hi with m | m
      · exact sub m
      · exact (List.mem_filter.mp m).1
    have bnd := together.length_le_of_subset inc
    rw [List.length_append] at bnd
    change g < Y.length at large
    omega

private def Separate (U : List Nat) (E : Graph) (W : List Nat) :=
  ∀ i ∈ W, ∀ j ∈ W, Path U E i j → i = j

/-- Fewer than |C| vertices always miss some component. -/
private theorem new_root (sym : Symmetric E) (reps : Representatives U E C)
    (few : W.length < C.length) :
    ∃ x ∈ C, ∀ y ∈ W, ¬ Path U E x y := by
  classical
  apply Classical.byContradiction
  intro no
  have hits (x) (xc : x ∈ C) : ∃ y ∈ W, Path U E x y := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨x,xc,fun y yw p => miss ⟨y,yw,p⟩⟩
  let f := fun x => if xc : x ∈ C then Classical.choose (hits x xc) else 0
  have maps (x) (xc : x ∈ C) : f x ∈ W ∧ Path U E x (f x) := by
    simp only [f,dif_pos xc]
    exact Classical.choose_spec (hits x xc)
  have nd : (C.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ reps.nodup
    intro i j hi hj ne eq
    have p := (maps i hi).2
    rw [eq] at p
    exact ne (reps.unique i hi j hj (p.trans ((maps j hj).2.symm sym)))
  have inc : C.map f ⊆ W := by
    intro y hy
    obtain ⟨x,xc,rfl⟩ := List.mem_map.mp hy
    exact (maps x xc).1
  have bnd := nd.length_le_of_subset inc
  rw [List.length_map] at bnd
  omega

private theorem extend (sym : Symmetric E) (reps : Representatives U E C)
    (room : g ≤ C.length) (nd : W.Nodup) (sub : W ⊆ U)
    (sep : Separate U E W) (few : W.length ≤ g) :
    ∃ G : List Nat, G.Nodup ∧ G ⊆ U ∧ Separate U E G ∧ G.length = g ∧ W ⊆ G := by
  suffices fill : ∀ k, ∀ V : List Nat, V.Nodup → V ⊆ U → Separate U E V →
      V.length ≤ g → g ≤ V.length + k →
      ∃ G : List Nat, G.Nodup ∧ G ⊆ U ∧ Separate U E G ∧ G.length = g ∧ V ⊆ G from
    fill g W nd sub sep few (by omega)
  intro k
  induction k with
  | zero =>
    intro V nv su sv lo hi
    exact ⟨V,nv,su,sv,by omega,List.Subset.refl _⟩
  | succ k ih =>
    intro V nv su sv lo hi
    by_cases done : V.length = g
    · exact ⟨V,nv,su,sv,done,List.Subset.refl _⟩
    obtain ⟨x,xc,new⟩ := new_root sym reps (by omega : V.length < C.length)
    have out : x ∉ V := fun xv => new x xv (.refl _)
    have sep' : Separate U E (x :: V) := by
      intro i hi j hj p
      rcases List.mem_cons.mp hi with rfl | iv <;> rcases List.mem_cons.mp hj with rfl | jv
      · rfl
      · exact False.elim (new _ jv p)
      · exact False.elim (new _ iv (p.symm sym))
      · exact sv _ iv _ jv p
    obtain ⟨G,ng,sg,ok,len,inc⟩ := ih (x :: V) (List.nodup_cons.mpr ⟨out,nv⟩)
      (List.cons_subset.mpr ⟨reps.subset xc,su⟩) sep'
      (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega)
    exact ⟨G,ng,sg,ok,len,fun _ m => inc (List.Mem.tail _ m)⟩

private theorem complement (hu : U.Nodup) (ng : G.Nodup) (sub : G ⊆ U)
    (sep : Separate U E G) (size : G.length = g) :
    ∃ X, Family U g (Path U E) X ∧ ∀ i ∈ G, i ∉ X := by
  let f := fun i => decide (i ∈ G)
  let X := U.filter (fun i => !(f i))
  have mem (i) : i ∈ X ↔ i ∈ U ∧ i ∉ G := by simp [X,f]
  have per : (U.filter f).Perm G := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter f hu) ng).mpr
    intro i
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨fun m => m.2,fun m => ⟨sub m,m⟩⟩
  have len := (List.filter_append_perm f U).length_eq
  rw [List.length_append,per.length_eq,size] at len
  change g + X.length = U.length at len
  refine ⟨X,⟨List.Pairwise.filter _ hu,fun i m => ((mem i).mp m).1,by omega,?_⟩,
    fun i ig ix => ((mem i).mp ix).2 ig⟩
  intro i hi j hj ne p
  by_cases ig : i ∈ G
  · exact .inr ((mem j).mpr ⟨hj,fun jg => ne (sep i ig j jg p)⟩)
  · exact .inl ((mem i).mpr ⟨hi,ig⟩)

/-- Exact criterion for automatic positivity after completing components.
    It includes repeated labels and labels outside U. -/
theorem covered_iff (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (room : g ≤ C.length) :
    Covered U E g p ↔ ∀ X, Family U g (Path U E) X → Touch p X := by
  constructor
  · exact fun ok _ hx => automatic hu ok hx
  · intro always
    apply Classical.byContradiction
    intro no
    let W := U.filter (fun x => x ∈ p)
    have mem (i) : i ∈ W ↔ i ∈ U ∧ i ∈ p := by simp [W]
    have sep : Separate U E W := by
      intro i hi j hj path
      obtain ⟨iu,ip⟩ := (mem i).mp hi
      obtain ⟨ju,jp⟩ := (mem j).mp hj
      exact Classical.byContradiction (fun ne =>
        no (.inl ⟨i,iu,ip,j,ju,jp,ne,path⟩))
    have few : W.length ≤ g := Nat.le_of_not_gt (fun large => no (.inr large))
    obtain ⟨G,ng,sub,sg,len,inc⟩ := extend sym reps room (List.Pairwise.filter _ hu)
      (fun i m => ((mem i).mp m).1) sep few
    obtain ⟨X,hx,miss⟩ := complement hu ng sub sg len
    obtain ⟨i,ix,ip⟩ := always X hx
    exact miss i (inc ((mem i).mpr ⟨hx.2.1 ix,ip⟩)) ix

/-- A pair is forced positive if it contains the in-universe part of
    a known positive pool. The graph also records singleton constraints. -/
def core (U : List Nat) (R : List (List Nat)) : Graph := fun i j =>
  ∃ p ∈ R, ∀ x ∈ p, x ∈ U → x = i ∨ x = j

theorem core_sym (U : List Nat) (R : List (List Nat)) : Symmetric (core U R) := by
  rintro i j ⟨p,hp,sub⟩
  exact ⟨p,hp,fun x hx xu => (sub x hx xu).symm⟩

/-- This graph records exactly the pair constraints implied before
    imposing a cardinality. -/
theorem core_iff {i j : Nat} :
    core U R i j ↔ ∀ X : List Nat, X ⊆ U → (∀ p ∈ R, Touch p X) → i ∈ X ∨ j ∈ X := by
  constructor
  · rintro ⟨p,hp,inc⟩ X sub ok
    obtain ⟨x,ix,ip⟩ := ok p hp
    rcases inc x ip (sub ix) with rfl | rfl
    · exact .inl ix
    · exact .inr ix
  · intro forced
    apply Classical.byContradiction
    intro no
    let X := U.filter (fun x => x ≠ i ∧ x ≠ j)
    have mem (x) : x ∈ X ↔ x ∈ U ∧ x ≠ i ∧ x ≠ j := by simp [X]
    have all (p) (hp : p ∈ R) : Touch p X := by
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨p,hp,?_⟩
      intro x xp xu
      by_cases xi : x = i
      · exact .inl xi
      by_cases xj : x = j
      · exact .inr xj
      exact False.elim (miss ⟨x,(mem x).mpr ⟨xu,xi,xj⟩,xp⟩)
    rcases forced X (fun x m => ((mem x).mp m).1) all with ix | jx
    · exact ((mem i).mp ix).2.1 rfl
    · exact ((mem j).mp jx).2.2 rfl

theorem upper (size : d + g = U.length) (t : Solves U g (core U R) h) :
    Solve h U d R := by
  apply Tree.mono t
  rintro X ⟨nx,sx,len,ok⟩
  exact ⟨nx,sx,by omega,fun _ _ _ _ _ e => core_iff.mp e X sx ok⟩

/-- Any partition with an internal pair in every small pool gives a
    rigorous lower bound. It need not arise from the forced pairs. -/
theorem lower (hu : U.Nodup) (sym : Symmetric E) (reps : Representatives U E C)
    (hg : 1 ≤ g) (room : g ≤ C.length) (size : d + g = U.length)
    (ok : ∀ p ∈ R, Covered U E g p) (t : Solve h U d R) :
    U.length - C.length ≤ h ∧
    Solvable C.length (C.length - g) (h - (U.length - C.length)) := by
  apply (PairGraph.cliques hu sym reps hg room).mp
  apply Tree.mono t
  intro X hx
  have len := hx.2.2.1
  exact ⟨hx.1,hx.2.1,by omega,fun p hp => automatic hu (ok p hp) hx⟩

/-- For covered pools, the two savings questions agree. The equivalence
    is automatic for at most g components, with no extra pool condition. -/
theorem boundary_iff (hu : U.Nodup) (reps : Representatives U (core U R) C)
    (hg : 2 ≤ g) (size : d + g = U.length)
    (ok : g < C.length → ∀ p ∈ R, Covered U (core U R) g p) :
    Solve (U.length - 2) U d R ↔ Solvable C.length (C.length - g) (C.length - 2) := by
  constructor
  · intro t
    by_cases room : g < C.length
    · have nc := reps.nodup.length_le_of_subset reps.subset
      have old := (lower hu (core_sym _ _) reps (by omega) (Nat.le_of_lt room)
        size (ok room) t).2
      rwa [show U.length - 2 - (U.length - C.length) = C.length - 2 by omega] at old
    · exact (PairGraph.boundary_iff hu (core_sym _ _) reps hg).mp
        (PairGraph.upper hu reps hg (.inl (by omega)))
  · exact fun t => upper size (PairGraph.upper hu reps hg (.inr t))

theorem individual_iff (hu : U.Nodup) (reps : Representatives U (core U R) C)
    (hg : 2 ≤ g) (size : d + g = U.length)
    (ok : g < C.length → ∀ p ∈ R, Covered U (core U R) g p) :
    (Solve (U.length - 1) U d R ∧ ∀ h < U.length - 1, ¬ Solve h U d R) ↔
      g < C.length ∧ IndividualOptimal C.length (C.length - g) := by
  constructor
  · rintro ⟨_,min⟩
    have no := min (U.length - 2) (by omega)
    have room : g < C.length := Nat.lt_of_not_ge (fun small =>
      no (upper size (PairGraph.upper hu reps hg (.inl small))))
    exact ⟨room,(HHW.individual_iff (by omega : 2 ≤ C.length)).mpr
      (fun t => no ((boundary_iff hu reps hg size ok).mpr t))⟩
  · rintro ⟨room,opt⟩
    refine ⟨upper size (PairGraph.always hu g _),?_⟩
    intro h small t
    have nc := reps.nodup.length_le_of_subset reps.subset
    have old := (lower hu (core_sym _ _) reps (by omega) (Nat.le_of_lt room)
      size (ok room) t).2
    exact opt.2 _ (by omega) old

#print axioms covered_iff
#print axioms core_iff
#print axioms lower
#print axioms individual_iff

end HHW.Hypergraph
