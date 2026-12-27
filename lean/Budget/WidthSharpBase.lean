import Budget.JointStep

/-!
# A family specified by a history of positive pairs

The first s items form Q, followed by a private items and then two rows
of s items each. The permitted good sets are Q together with one private
item, or Q with item i removed and the two items in column i added.
A history of distinct positive pairs enforces exactly this family.
-/

namespace HHW.Budget.WidthSharp

open Lower (Touch Valid)

variable {s a i j n : Nat} {X Y G q : List Nat}

def A (s i : Nat) := List.range s ++ [s+i]

def B (s a i : Nat) := (List.range s).erase i ++ [s+a+i, 2*s+a+i]

def comp (n : Nat) (G : List Nat) := (List.range n).filter (fun i => !(decide (i ∈ G)))

def badA (s a i : Nat) := comp (3*s+a) (A s i)

def badB (s a i : Nat) := comp (3*s+a) (B s a i)

/-- Each external item belongs to exactly one permitted good set. -/
def row (s a x : Nat) : List Nat :=
  if x < s+a then A s (x-s)
  else if x < 2*s+a then B s a (x-(s+a))
  else B s a (x-(2*s+a))

abbrev incompatible (s a i j : Nat) : Prop :=
  (s ≤ i ∧ j ∉ row s a i) ∨ (s ≤ j ∧ i ∉ row s a j)

/-- Ask every incompatible pair once, in increasing order within the pair. -/
def history (s a : Nat) : List (List Nat) :=
  (List.range (3*s+a)).flatMap fun i =>
    ((List.range (3*s+a)).filter fun j =>
      decide (i < j ∧ incompatible s a i j)).map fun j => [i,j]

def family (s a : Nat) := Valid (List.range (3*s+a)) (2*s+a-1) (history s a)

def shape (s a : Nat) (G : List Nat) : Prop :=
  (∃ i, i < a ∧ G = A s i) ∨ (∃ i, i < s ∧ G = B s a i)

theorem mem_history : q ∈ history s a ↔
    ∃ i, i < 3*s+a ∧ ∃ j, j < 3*s+a ∧ (i < j ∧ incompatible s a i j) ∧ [i,j] = q := by
  simp only [history,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,and_assoc]

theorem history_pairs (s a : Nat) :
    (history s a).Nodup ∧ ∀ q ∈ history s a, ∃ i j, i < j ∧ j < 3*s+a ∧ q = [i,j] := by
  constructor
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply (List.nodup_range.sublist (List.filter_sublist ..)).imp
      intro x y ne eq
      exact ne (List.cons.inj (List.cons.inj eq).2).1
    · apply List.nodup_range.imp
      intro i j ne p hp r hr eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
      exact ne (List.cons.inj eq).1
  · intro q hq
    obtain ⟨i,_,j,lt,⟨le,_⟩,rfl⟩ := mem_history.mp hq
    exact ⟨i,j,le,lt,rfl⟩

theorem mem_A : j ∈ A s i ↔ j < s ∨ j = s+i := by simp [A]

theorem mem_B : j ∈ B s a i ↔ (j ≠ i ∧ j < s) ∨ j = s+a+i ∨ j = 2*s+a+i := by
  simp only [B,List.mem_append,List.nodup_range.mem_erase_iff,List.mem_range,
    List.mem_cons,List.not_mem_nil,or_false]

theorem mem_comp : i ∈ comp n G ↔ i < n ∧ i ∉ G := by simp [comp]

theorem mem_badA : j ∈ badA s a i ↔ s ≤ j ∧ j < 3*s+a ∧ j ≠ s+i := by
  rw [badA,mem_comp,mem_A]
  omega

theorem mem_badB (hi : i < s) :
    j ∈ badB s a i ↔ j = i ∨ (s ≤ j ∧ j < 3*s+a ∧ j ≠ s+a+i ∧ j ≠ 2*s+a+i) := by
  rw [badB,mem_comp,mem_B]
  omega

theorem comp_nd (n : Nat) (G : List Nat) : (comp n G).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

theorem comp_len (nd : G.Nodup) (sub : G ⊆ List.range n) :
    (comp n G).length + G.length = n := by
  let f := fun i => decide (i ∈ G)
  have nd' : ((List.range n).filter f).Nodup :=
    List.nodup_range.sublist (List.filter_sublist ..)
  have eq : G.length = ((List.range n).filter f).length := by
    apply Nat.le_antisymm
    · exact nd.length_le_of_subset (fun i hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
    · exact nd'.length_le_of_subset (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  have total := (List.filter_append_perm f (List.range n)).length_eq
  rw [List.length_append,List.length_range] at total
  rw [eq,Nat.add_comm]
  exact total

private theorem row_shape (lo : s ≤ i) (hi : i < 3*s+a) : shape s a (row s a i) := by
  unfold row
  split
  · exact .inl ⟨_,by omega,rfl⟩
  split <;> exact .inr ⟨_,by omega,rfl⟩

private theorem shape_row (ok : shape s a G) (mem : j ∈ G) (lo : s ≤ j) :
    row s a j = G := by
  rcases ok with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [mem_A] at mem
    unfold row
    rw [if_pos (by omega),show j-s = i by omega]
  · rw [mem_B] at mem
    unfold row
    rw [if_neg (by omega)]
    split <;> congr 1 <;> omega

private theorem shape_info (ok : shape s a G) :
    G.Nodup ∧ G ⊆ List.range (3*s+a) ∧ G.length = s+1 := by
  rcases ok with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · refine ⟨?_,?_,by simp [A]⟩
    · refine List.nodup_append.mpr ⟨List.nodup_range,by simp,?_⟩
      intro j hj k hk
      rw [List.mem_range] at hj
      rw [List.mem_singleton] at hk
      omega
    · intro j hj
      rw [mem_A] at hj
      exact List.mem_range.mpr (by omega)
  · refine ⟨?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨List.nodup_range.erase _,?_,?_⟩
      · simp
        omega
      · intro j hj k hk
        have lt := List.mem_range.mp (List.erase_subset hj)
        simp at hk
        omega
    · intro j hj
      rw [mem_B] at hj
      exact List.mem_range.mpr (by omega)
    · rw [B,List.length_append,List.length_erase_of_mem (List.mem_range.mpr hi),
        List.length_range,List.length_cons,List.length_cons,List.length_nil]
      omega

theorem shape_valid (ok : shape s a G) : family s a (comp (3*s+a) G) := by
  obtain ⟨nd,sub,len⟩ := shape_info ok
  refine ⟨comp_nd ..,(List.filter_sublist ..).subset,?_,?_⟩
  · have := comp_len nd sub
    omega
  intro q hq
  obtain ⟨i,hi,j,hj,⟨_,bad⟩,rfl⟩ := mem_history.mp hq
  by_cases ig : i ∈ G
  · by_cases jg : j ∈ G
    · rcases bad with ⟨lo,ne⟩ | ⟨lo,ne⟩
      · rw [shape_row ok ig lo] at ne
        contradiction
      · rw [shape_row ok jg lo] at ne
        contradiction
    · exact ⟨j,mem_comp.mpr ⟨hj,jg⟩,by simp⟩
  · exact ⟨i,mem_comp.mpr ⟨hi,ig⟩,by simp⟩

theorem validA (hi : i < a) : family s a (badA s a i) :=
  shape_valid (.inl ⟨i,hi,rfl⟩)

theorem validB (hi : i < s) : family s a (badB s a i) :=
  shape_valid (.inr ⟨i,hi,rfl⟩)

private theorem compatible (ok : family s a X) (lo : s ≤ i) (hi : i < 3*s+a)
    (ig : i ∉ X) (hj : j < 3*s+a) (jg : j ∉ X) : j ∈ row s a i := by
  by_cases eq : i = j
  · subst j
    unfold row
    split
    · rw [mem_A]
      omega
    · split <;> rw [mem_B] <;> omega
  apply Classical.byContradiction
  intro ne
  rcases (by omega : i < j ∨ j < i) with lt | lt
  · have hit := ok.2.2.2 [i,j]
      (mem_history.mpr ⟨i,hi,j,hj,⟨lt,.inl ⟨lo,ne⟩⟩,rfl⟩)
    rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
    simp [Touch,ig,jg] at hit
  · have hit := ok.2.2.2 [j,i]
      (mem_history.mpr ⟨j,hj,i,hi,⟨lt,.inr ⟨lo,ne⟩⟩,rfl⟩)
    rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
    simp [Touch,ig,jg] at hit

/-- No other input of the required weight survives the pair history. -/
theorem classify (ok : family s a X) (hs : 2 ≤ s) :
    (∃ i, i < a ∧ X.Perm (badA s a i)) ∨
    (∃ i, i < s ∧ X.Perm (badB s a i)) := by
  have len := comp_len ok.1 ok.2.1
  have lenX := ok.2.2.1
  have ex : ∃ i, s ≤ i ∧ i < 3*s+a ∧ i ∉ X := by
    apply Classical.byContradiction
    intro no
    have sub : comp (3*s+a) X ⊆ List.range s := by
      intro i hi
      obtain ⟨lt,ig⟩ := mem_comp.mp hi
      exact List.mem_range.mpr (Nat.lt_of_not_ge fun lo => no ⟨i,lo,lt,ig⟩)
    have le := (comp_nd ..).length_le_of_subset sub
    rw [List.length_range] at le
    omega
  obtain ⟨i,lo,hi,ig⟩ := ex
  have shape := row_shape lo hi
  have target := shape_valid shape
  have sub : comp (3*s+a) (row s a i) ⊆ X := by
    intro j hj
    obtain ⟨lt,out⟩ := mem_comp.mp hj
    exact Classical.byContradiction fun jg => out (compatible ok lo hi ig lt jg)
  have perm : X.Perm (comp (3*s+a) (row s a i)) := by
    apply (List.perm_ext_iff_of_nodup ok.1 target.1).mpr
    intro j
    refine ⟨fun mem => ?_,fun m => sub m⟩
    by_cases g : j ∈ comp (3*s+a) (row s a i)
    · exact g
    have many := (List.nodup_cons.mpr ⟨g,target.1⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨mem,sub⟩)
    rw [List.length_cons,target.2.2.1] at many
    omega
  rcases shape with ⟨j,lt,eq⟩ | ⟨j,lt,eq⟩ <;> rw [eq] at perm
  · exact .inl ⟨j,lt,perm⟩
  · exact .inr ⟨j,lt,perm⟩

end HHW.Budget.WidthSharp
