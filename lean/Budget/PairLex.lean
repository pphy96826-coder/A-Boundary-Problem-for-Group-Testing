import Budget.PairBlocks

/-!
# Testing internal pairs of one group in row order

If the first negative pair in a group of size s is reached on internal
test t, a set W of known defectives is available in this group, disjoint
from the two newly identified good items. The bound
  t ≤ 2 |W| + 1 + choose(s-2,2)
follows by induction on the rows of the pair list.
-/

namespace HHW.ExactPairs.Group

open HHW.Lower (Touch)

def tri : Nat → Nat
  | 0 => 0
  | k+1 => tri k + k

theorem tri_twice (k : Nat) : 2*tri k = k*(k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.succ_mul k k]
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.mul_succ (k+1)]
      omega

theorem tri_step (k : Nat) : tri k = tri (k-1) + (k-1) := by
  cases k <;> rfl

def mass (xs : List Nat) : Nat := (xs.map tri).sum

variable {A B W X : List Nat} {n h a b x y : Nat} {P : List Nat → Prop}

/-- The negative pair and the previously certified defectives all belong
to the current group. -/
structure Found (A W : List Nat) (x y : Nat) : Prop where
  left : x ∈ A
  right : y ∈ A
  ne : x ≠ y
  nd : W.Nodup
  sub : W ⊆ A
  freshX : x ∉ W
  freshY : y ∉ W

theorem Found.size (f : Found A W x y) : W.length+2 ≤ A.length := by
  have nd : (x :: y :: W).Nodup := by
    simp [f.ne,f.nd,f.freshX,f.freshY]
  exact nd.length_le_of_subset
    (List.cons_subset.mpr ⟨f.left,List.cons_subset.mpr ⟨f.right,f.sub⟩⟩)

private theorem Found.push (f : Found A W x y) (fresh : a ∉ A) :
    Found (a :: A) (a :: W) x y := by
  have xne : x ≠ a := fun eq => fresh (eq ▸ f.left)
  have yne : y ≠ a := fun eq => fresh (eq ▸ f.right)
  exact ⟨.tail _ f.left,.tail _ f.right,f.ne,
    List.nodup_cons.mpr ⟨fun m => fresh (f.sub m),f.nd⟩,
    List.cons_subset.mpr ⟨.head _,fun _ m => .tail _ (f.sub m)⟩,
    by simp [xne,f.freshX],by simp [yne,f.freshY]⟩

private def GoodPair (P : List Nat → Prop) (x y : Nat) (W X : List Nat) : Prop :=
  P X ∧ x ∉ X ∧ y ∉ X ∧ W ⊆ X

/-- Within one row, all earlier partners of a newly confirmed good
row leader must have been defective. -/
private theorem row (nd : (a :: A).Nodup) (sub : a :: A ⊆ List.range n)
    (room : A.length ≤ h)
    (yes : Tree n (h-A.length) (fun X => P X ∧ ∀ j ∈ A, a ∈ X ∨ j ∈ X))
    (no : ∀ y W, y ∈ A → W.Nodup → W ⊆ A → y ∉ W →
      Tree n (h-(W.length+1)) (GoodPair P a y W)) : Tree n h P := by
  induction A generalizing P h with
  | nil => exact yes.mono (fun _ hx => ⟨hx,by simp⟩)
  | cons b A ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨out,na⟩ := List.nodup_cons.mp nd'
    obtain ⟨aa,bb⟩ := List.cons_subset.mp sub
    obtain ⟨bn,rest⟩ := List.cons_subset.mp bb
    have ne : a ≠ b := fun e => absent (List.mem_cons.mpr (.inl e))
    rw [List.length_cons] at room yes
    rw [show h = h-1+1 by omega]
    refine Tree.ask a b (List.mem_range.mp aa) (List.mem_range.mp bn) ne ?_ ?_
    · apply Tree.mono (no b [] (.head _) (by simp) (by simp) (by simp))
      rintro X ⟨hx,miss⟩
      exact ⟨hx,fun m => miss ⟨a,m,by simp⟩,fun m => miss ⟨b,m,by simp⟩,by simp⟩
    · refine ih (List.nodup_cons.mpr ⟨fun m => absent (.tail _ m),na⟩)
        (List.cons_subset.mpr ⟨aa,rest⟩) (by omega) ?_ ?_
      · rw [show h-1-A.length = h-(A.length+1) by omega]
        apply yes.mono
        rintro X ⟨⟨hx,hit⟩,later⟩
        refine ⟨hx,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | old
        · rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
          simpa [Touch] using hit
        · exact later j old
      · intro y W my nw sw fresh
        have keep := no y (b::W) (.tail _ my)
          (List.nodup_cons.mpr ⟨fun m => out (sw m),nw⟩)
          (List.cons_subset.mpr ⟨.head _,fun _ m => .tail _ (sw m)⟩)
          (fun m => (List.mem_cons.mp m).elim (fun e => out (e ▸ my)) fresh)
        rw [List.length_cons,show h-(W.length+1+1) = h-1-(W.length+1) by omega] at keep
        apply keep.mono
        rintro X ⟨⟨hx,hit⟩,ax,yx,wx⟩
        rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
        have bx : b ∈ X := by simpa [Touch,ax] using hit
        exact ⟨hx,ax,yx,List.cons_subset.mpr ⟨bx,wx⟩⟩

/-- Test all internal pairs, row by row, stopping at the first negative.
The predicate supplied at that time certifies two good endpoints and W. -/
theorem internal (nd : A.Nodup) (sub : A ⊆ List.range n)
    (room : tri A.length ≤ h)
    (yes : Tree n (h-tri A.length) (fun X => P X ∧ Full A X))
    (no : ∀ x y W t, Found A W x y → t ≤ 2*W.length+1+tri (A.length-2) →
      Tree n (h-t) (fun X => P X ∧ x ∉ X ∧ y ∉ X ∧ W ⊆ X)) : Tree n h P := by
  induction A generalizing P h with
  | nil =>
    exact yes.mono (fun _ hx => ⟨hx,by simp [Full]⟩)
  | cons a A ih =>
    obtain ⟨out,na⟩ := List.nodup_cons.mp nd
    rw [List.length_cons, tri] at room yes
    refine row nd sub (by omega) ?_ ?_
    · refine ih na (List.cons_subset.mp sub).2 (by omega) ?_ ?_
      · rw [show h-A.length-tri A.length = h-(tri A.length+A.length) by omega]
        apply yes.mono
        rintro X ⟨⟨hx,first⟩,rest⟩
        refine ⟨hx,?_⟩
        intro i mi j mj ne
        rcases List.mem_cons.mp mi with i₀ | old
        · subst i
          exact first j ((List.mem_cons.mp mj).resolve_left (Ne.symm ne))
        rcases List.mem_cons.mp mj with j₀ | more
        · subst j
          exact (first i old).symm
        exact rest i old j more ne
      · intro x y W t f ct
        have size := f.size
        have charge := tri_step (A.length-1)
        rw [show A.length-1-1 = A.length-2 by omega] at charge
        have keep := no x y (a :: W) (A.length+t) (f.push out)
          (by rw [List.length_cons,List.length_cons,show A.length+1-2=A.length-1 by omega]; omega)
        rw [show h-(A.length+t)=h-A.length-t by omega] at keep
        apply keep.mono
        rintro X ⟨⟨hx,first⟩,mx,my,wx⟩
        exact ⟨hx,mx,my,List.cons_subset.mpr ⟨(first x f.left).resolve_right mx,wx⟩⟩
    · intro y W my nw sw fresh
      have f : Found (a :: A) W a y :=
        ⟨.head _,.tail _ my,fun e => out (e.symm ▸ my),nw,
          fun _ m => .tail _ (sw m),fun m => out (sw m),fresh⟩
      exact no _ _ _ _ f (by omega)

end HHW.ExactPairs.Group
