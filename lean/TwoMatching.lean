import TwoPeel

/-!
# Padding by isolated edges

Let F be a graph on V. Append b disjoint isolated edges, with b ≥ 1
and b at least the maximum degree in F. The exact height of the graph
of possible good pairs is τ(F)+b−1, where τ denotes the minimum vertex
cover size. No assumptions on the connectivity of F are required.
-/

namespace HHW.TwoMatching
open TwoGood TwoPeel

variable {F E : Graph} {V L X U A B C D : List Nat} {f : Nat → Nat}
  {i j x y h k : Nat}

/-- The endpoints of each edge are x in L and f x, all distinct and
    outside V. -/
def augmented (F : Graph) (V L : List Nat) (f : Nat → Nat) (i j : Nat) :=
  (i ∈ V ∧ j ∈ V ∧ F i j) ∨ (i ∈ L ∧ f i = j) ∨ (j ∈ L ∧ f j = i)

structure Padding (F : Graph) (V L : List Nat) (f : Nat → Nat) : Prop where
  nodup : (V ++ (L ++ L.map f)).Nodup
  many : 1 ≤ L.length
  degree : ∀ x ∈ V, (neighbors V F x).length ≤ L.length

structure Cover (F : Graph) (V C : List Nat) : Prop where
  nodup : C.Nodup
  subset : C ⊆ V
  covers : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → F i j → i ∈ C ∨ j ∈ C

private theorem symmetric (sym : Symmetric F) : Symmetric (augmented F V L f) := by
  intro i j e
  rcases e with ⟨iv,jv,edge⟩ | l | r
  · exact .inl ⟨jv,iv,sym edge⟩
  · exact .inr (.inr l)
  · exact .inr (.inl r)

theorem Padding.orig (p : Padding F V L f) : V.Nodup :=
  (List.nodup_append.mp p.nodup).1

private theorem Padding.extras (p : Padding F V L f) : (L ++ L.map f).Nodup :=
  (List.nodup_append.mp p.nodup).2.1

private theorem Padding.left (p : Padding F V L f) : L.Nodup :=
  (List.nodup_append.mp p.extras).1

private theorem Padding.fresh (p : Padding F V L f) (iv : i ∈ V) :
    i ∉ L ++ L.map f :=
  fun m => (List.nodup_append.mp p.nodup).2.2 i iv i m rfl

private theorem Padding.out (p : Padding F V L f) (il : i ∈ L) : i ∉ V :=
  fun iv => p.fresh iv (List.mem_append.mpr (.inl il))

private theorem Padding.disjoint (p : Padding F V L f) (il : i ∈ L) (jl : j ∈ L) :
    i ≠ f j :=
  (List.nodup_append.mp p.extras).2.2 _ il _ (List.mem_map_of_mem jl)

/-! ## Lower bound by extracting a vertex cover -/

/-- The last possible edge costs at most one additional cover vertex. -/
theorem cover_of_peel (nd : U.Nodup) (seq : Peel E h U) :
    ∃ C, Cover E U C ∧ C.length ≤ h+1 := by
  induction seq with
  | @done h U one =>
    by_cases has : ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ E i j
    · obtain ⟨i,hi,j,hj,ij,e⟩ := has
      refine ⟨[i],⟨by simp,List.cons_subset.mpr ⟨hi,List.nil_subset _⟩,?_⟩,by simp⟩
      intro a ha b hb ab edge
      have := one i hi j hj ij e a ha b hb ab edge
      simp
      omega
    · exact ⟨[],⟨by simp,List.nil_subset _,
        fun i hi j hj ij e => False.elim (has ⟨i,hi,j,hj,ij,e⟩)⟩,by simp⟩
  | @step h U x hx _ _ ih =>
    obtain ⟨C,c,len⟩ := ih (nd.erase x)
    have out : x ∉ C := fun m => nd.not_mem_erase (c.subset m)
    refine ⟨x :: C,⟨List.nodup_cons.mpr ⟨out,c.nodup⟩,
      List.cons_subset.mpr ⟨hx,c.subset.trans List.erase_subset⟩,?_⟩,by simp; omega⟩
    intro i hi j hj ij e
    by_cases ix : i = x
    · exact .inl (by simp [ix])
    by_cases jx : j = x
    · exact .inr (by simp [jx])
    exact (c.covers i (nd.mem_erase_iff.mpr ⟨ix,hi⟩) j (nd.mem_erase_iff.mpr ⟨jx,hj⟩)
      ij e).imp (List.Mem.tail _) (List.Mem.tail _)

private def chooseEnd (D : List Nat) (f : Nat → Nat) (i : Nat) :=
  if i ∈ D then i else f i

private theorem end_map (p : Padding F V L f) (D : List Nat) :
    (L.map (chooseEnd D f)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_of_forall_sublist
  intro i j sub
  have il : i ∈ L := sub.subset (by simp)
  have jl : j ∈ L := sub.subset (by simp)
  have ne := List.Pairwise.forall_sublist p.left sub
  have ne' := (List.pairwise_map.mp (List.nodup_append.mp p.extras).2.1).forall_sublist sub
  unfold chooseEnd
  split <;> split
  · exact ne
  · exact p.disjoint il jl
  · exact (p.disjoint jl il).symm
  · exact ne'

/-- Every augmented cover restricts to an original cover and contains
    at least b additional endpoints. -/
theorem trim_cover (p : Padding F V L f)
    (d : Cover (augmented F V L f) (V ++ (L ++ L.map f)) D) :
    ∃ C, Cover F V C ∧ C.length+L.length ≤ D.length := by
  let C := D.filter (fun i => decide (i ∈ V))
  have nc : C.Nodup := List.Pairwise.filter _ d.nodup
  have cv : C ⊆ V := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have cover : Cover F V C := by
    refine ⟨nc,cv,?_⟩
    intro i hi j hj ij e
    exact (d.covers i (List.mem_append.mpr (.inl hi)) j (List.mem_append.mpr (.inl hj))
      ij (.inl ⟨hi,hj,e⟩)).imp (fun m => List.mem_filter.mpr ⟨m,decide_eq_true hi⟩)
        (fun m => List.mem_filter.mpr ⟨m,decide_eq_true hj⟩)
  let B := L.map (chooseEnd D f)
  have ext : B ⊆ L ++ L.map f := by
    intro y hy
    obtain ⟨i,il,rfl⟩ := List.mem_map.mp hy
    unfold chooseEnd
    split
    · exact List.mem_append.mpr (.inl il)
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem il))
  have nb : (C ++ B).Nodup := List.nodup_append.mpr
    ⟨nc,end_map p D,fun x xc y yb eq => p.fresh (cv xc) (eq.symm ▸ ext yb)⟩
  have sub : C ++ B ⊆ D := by
    intro y hy
    rcases List.mem_append.mp hy with yc | yb
    · exact (List.mem_filter.mp yc).1
    · obtain ⟨i,il,rfl⟩ := List.mem_map.mp yb
      have im : i ∈ V ++ (L ++ L.map f) := List.mem_append.mpr
        (.inr (List.mem_append.mpr (.inl il)))
      have fm : f i ∈ V ++ (L ++ L.map f) := List.mem_append.mpr
        (.inr (List.mem_append.mpr (.inr (List.mem_map_of_mem il))))
      have hit := d.covers i im (f i) fm (p.disjoint il il) (.inr (.inl ⟨il,rfl⟩))
      unfold chooseEnd
      split
      · assumption
      · exact hit.resolve_left (by assumption)
  have le := nb.length_le_of_subset sub
  rw [List.length_append,List.length_map] at le
  exact ⟨C,cover,le⟩

/-! ## Deleting the original cover, then one endpoint per edge -/

private def paired (A : List Nat) (f : Nat → Nat) (i j : Nat) :=
  (i ∈ A ∧ f i = j) ∨ (j ∈ A ∧ f j = i)

private theorem erase_pair (pair : paired (x :: A) f i j) (ix : i ≠ x) (jx : j ≠ x) :
    paired A f i j := by
  rcases pair with ⟨m,eq⟩ | ⟨m,eq⟩
  · exact .inl ⟨(List.mem_cons.mp m).resolve_left ix,eq⟩
  · exact .inr ⟨(List.mem_cons.mp m).resolve_left jx,eq⟩

private theorem degree_bound (nd : U.Nodup) (x : Nat)
    (inc : ∀ y ∈ U, y ≠ x → E x y → y ∈ A) :
    (neighbors U E x).length ≤ A.length := by
  classical
  have nn : (neighbors U E x).Nodup := List.Pairwise.filter _ (nd.erase x)
  apply nn.length_le_of_subset
  intro y hy
  obtain ⟨m,adj⟩ := List.mem_filter.mp hy
  obtain ⟨yx,yu⟩ := nd.mem_erase_iff.mp m
  exact inc _ yu yx (of_decide_eq_true adj)

private theorem peel_pairs (p : Padding F V L f) (nd : U.Nodup)
    (al : A ⊆ L) (au : A ⊆ U) (na : A.Nodup)
    (edges : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → E i j → paired A f i j) :
    Peel E (A.length-1) U := by
  induction A generalizing U with
  | nil =>
    apply Peel.done
    intro i hi j hj ij e
    have no := edges _ hi _ hj ij e
    simp [paired] at no
  | cons x A ih =>
    by_cases empty : A = []
    · subst A
      apply Peel.done
      intro i hi j hj ij e a ha b hb ab e'
      have left := edges _ hi _ hj ij e
      have right := edges _ ha _ hb ab e'
      simp only [paired,List.mem_singleton] at left right
      rcases left with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases right with ⟨rfl,e₂⟩ | ⟨rfl,e₂⟩ <;> omega
    have pos : 0 < A.length := List.length_pos_iff.mpr empty
    obtain ⟨xl,al'⟩ := List.cons_subset.mp al
    obtain ⟨xu,au'⟩ := List.cons_subset.mp au
    obtain ⟨xa,na'⟩ := List.nodup_cons.mp na
    rw [show (x :: A).length-1 = A.length-1+1 by rw [List.length_cons]; omega]
    apply Peel.step xu
    · have deg : (neighbors U E x).length ≤ [f x].length := by
        apply degree_bound nd
        intro y yu yx e
        rcases edges x xu y yu yx.symm e with ⟨_,eq⟩ | ⟨m,eq⟩
        · exact List.mem_singleton.mpr eq.symm
        · exact False.elim (p.disjoint xl (al m) eq.symm)
      exact Nat.le_trans deg (by simp)
    · have sub : A ⊆ U.erase x := by
        intro i ia
        exact nd.mem_erase_iff.mpr ⟨fun eq => xa (eq ▸ ia),au' ia⟩
      apply ih (nd.erase x) al' sub na'
      intro i hi j hj ij e
      obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp hi
      obtain ⟨jx,ju⟩ := nd.mem_erase_iff.mp hj
      exact erase_pair (edges i iu j ju ij e) ix jx

private theorem peel_cover (p : Padding F V L f) (nd : U.Nodup) (lu : L ⊆ U)
    (nc : C.Nodup) (cv : C ⊆ V) (cu : C ⊆ U)
    (edges : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → augmented F V L f i j →
      i ∈ C ∨ j ∈ C ∨ paired L f i j) :
    Peel (augmented F V L f) (C.length + (L.length-1)) U := by
  classical
  induction C generalizing U with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    refine peel_pairs p nd (List.Subset.refl _) lu p.left ?_
    intro i hi j hj ij e
    simpa using edges i hi j hj ij e
  | cons x C ih =>
    obtain ⟨xv,cv'⟩ := List.cons_subset.mp cv
    obtain ⟨xu,cu'⟩ := List.cons_subset.mp cu
    obtain ⟨xc,nc'⟩ := List.nodup_cons.mp nc
    rw [List.length_cons,Nat.succ_add]
    apply Peel.step xu
    · have deg : (neighbors U (augmented F V L f) x).length ≤ (neighbors V F x).length := by
        apply degree_bound nd
        intro y _ yx e
        rcases e with ⟨_,yv,xy⟩ | ⟨xl,_⟩ | ⟨yl,eq⟩
        · exact List.mem_filter.mpr ⟨p.orig.mem_erase_iff.mpr ⟨yx,yv⟩,decide_eq_true xy⟩
        · exact False.elim (p.out xl xv)
        · exact False.elim (p.fresh xv (List.mem_append.mpr (.inr (List.mem_map.mpr
            ⟨y,yl,eq⟩))))
      have bound := Nat.le_trans deg (p.degree x xv)
      omega
    · have subC : C ⊆ U.erase x := fun i m =>
        nd.mem_erase_iff.mpr ⟨fun e => xc (e ▸ m),cu' m⟩
      have subL : L ⊆ U.erase x := fun i m =>
        nd.mem_erase_iff.mpr ⟨fun e => p.out m (e.symm ▸ xv),lu m⟩
      apply ih (nd.erase x) subL nc' cv' subC
      intro i hi j hj ij e
      obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp hi
      obtain ⟨jx,ju⟩ := nd.mem_erase_iff.mp hj
      simpa [ix,jx] using edges i iu j ju ij e

/-! ## The exact height formula -/

theorem height_iff (p : Padding F V L f) (sym : Symmetric F) :
    Solves (V ++ (L ++ L.map f)) (augmented F V L f) h ↔
      ∃ C, Cover F V C ∧ C.length+L.length ≤ h+1 := by
  rw [peel_iff p.nodup (symmetric sym)]
  constructor
  · intro seq
    obtain ⟨D,d,len⟩ := cover_of_peel p.nodup seq
    obtain ⟨C,c,le⟩ := trim_cover p d
    exact ⟨C,c,by omega⟩
  · rintro ⟨C,c,le⟩
    have seq : Peel (augmented F V L f) (C.length+(L.length-1)) (V ++ (L ++ L.map f)) := by
      apply peel_cover p p.nodup (fun _ m => List.mem_append.mpr
        (.inr (List.mem_append.mpr (.inl m)))) c.nodup c.subset
        (fun _ m => List.mem_append.mpr (.inl (c.subset m)))
      intro i _ j _ ij e
      rcases e with ⟨iv,jv,edge⟩ | matching
      · exact (c.covers i iv j jv ij edge).imp_right Or.inl
      · exact .inr (.inr matching)
    have many := p.many
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : C.length+(L.length-1) ≤ h)
    clear le
    induction k with
    | zero => exact seq
    | succ k ih => exact ih.bump

private theorem minimum (F : Graph) (V : List Nat) (nv : V.Nodup) :
    ∃ C, Cover F V C ∧ ∀ D, Cover F V D → C.length ≤ D.length := by
  suffices small : ∀ k, ∀ C, Cover F V C → C.length ≤ k →
      ∃ X, Cover F V X ∧ ∀ D, Cover F V D → X.length ≤ D.length by
    exact small V.length V ⟨nv,List.Subset.refl _,fun _ m _ _ _ _ => .inl m⟩ (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro C c le
    exact ⟨C,c,fun _ _ => by omega⟩
  | succ k ih =>
    intro C c le
    by_cases less : ∃ X, Cover F V X ∧ X.length < C.length
    · obtain ⟨X,x,lt⟩ := less
      exact ih X x (by omega)
    · exact ⟨C,c,fun D d => Nat.le_of_not_gt (fun lt => less ⟨D,d,lt⟩)⟩

noncomputable def coverNumber (F : Graph) (V : List Nat) (nv : V.Nodup) : Nat :=
  (Classical.choose (minimum F V nv)).length

/-- The optimum equals τ(F)+b−1. -/
theorem exact_height (p : Padding F V L f) (sym : Symmetric F) :
    Solves (V ++ (L ++ L.map f)) (augmented F V L f) h ↔
      coverNumber F V p.orig + L.length - 1 ≤ h := by
  rw [height_iff p sym]
  unfold coverNumber
  obtain ⟨c,best⟩ := Classical.choose_spec (minimum F V p.orig)
  constructor
  · rintro ⟨D,d,le⟩
    have := best D d
    omega
  · intro le
    exact ⟨_,c,by omega⟩

#print axioms cover_of_peel
#print axioms trim_cover
#print axioms height_iff
#print axioms exact_height

end HHW.TwoMatching
