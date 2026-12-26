import Budget.PairBlocks

/-!
# Recovering one good item per group

In a partition into exactly as many completed groups as good items,
each group has exactly one good item. Test pairs across the first two
groups, omitting the last possible pair. The known good item so obtained
supplies the padding needed in the remaining groups.
-/

namespace HHW.ExactPairs.Group

open HHW.Lower (Valid Touch)
open Graph (Edges)

variable {U A B X Y : List Nat} {R : List (List Nat)} {P : List Nat → Prop}
  {a b d h k n : Nat}

namespace Locate

private def hits (A X : List Nat) := (A.filter (fun x => x ∈ X)).length
private def found (R : List (List Nat)) (X : List Nat) :=
  ∀ A ∈ R, ∃ z ∈ A, z ∉ X

private theorem count_all (inc : A ⊆ X) : hits A X = A.length := by
  unfold hits
  have e : A.filter (fun x => x ∈ X) = A := by
    apply List.filter_eq_self.mpr
    exact fun _ m => decide_eq_true (inc m)
  rw [e]

private theorem count_one (nd : A.Nodup) (full : Full A X) :
    A.length ≤ hits A X + 1 := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨out,na⟩ := List.nodup_cons.mp nd
    by_cases m : a ∈ X
    · have le := ih na (fun i hi j hj => full i (.tail _ hi) j (.tail _ hj))
      simp [hits,m] at le ⊢
      omega
    · have sub : A ⊆ X := by
        intro i hi
        have ne : a ≠ i := fun eq => out (eq ▸ hi)
        exact (full _ (.head _) _ (.tail _ hi) ne).resolve_left m
      have eq : hits (a :: A) X = hits A X := by simp [hits,m]
      rw [eq,count_all sub,List.length_cons]
      exact Nat.le_refl _

private theorem count_groups (f : Fits U R) (done : Done R X) :
    R.flatten.length ≤ hits R.flatten X + R.length ∧
    (hits R.flatten X + R.length = R.flatten.length → found R X) := by
  induction R with
  | nil => exact ⟨by simp,by simp [found]⟩
  | cons A R ih =>
    obtain ⟨le,all⟩ := ih f.tail done.tail
    have first := count_one f.head done.head
    have split : hits (A :: R).flatten X = hits A X + hits R.flatten X := by
      simp [hits]
    rw [split,List.flatten_cons,List.length_append,List.length_cons]
    refine ⟨by omega,?_⟩
    intro eq B mb
    rcases List.mem_cons.mp mb with rfl | prev
    · apply Classical.byContradiction
      intro no
      have sub : B ⊆ X := by
        intro i hi
        by_cases m : i ∈ X
        · exact m
        · exact False.elim (no ⟨i,hi,m⟩)
      have got := count_all sub
      omega
    · exact all (by omega) _ prev

private theorem one_each (f : Fits U R) (size : extras R = d)
    (hx : Valid U d [] X ∧ Done R X) : found R X := by
  obtain ⟨le,all⟩ := count_groups f hx.2
  have nd : (R.flatten.filter (fun i => i ∈ X)).Nodup := List.Pairwise.filter _ f.apart
  have upper : hits R.flatten X ≤ X.length :=
    nd.length_le_of_subset (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  rw [hx.1.2.2.1] at upper
  have eq := f.card
  exact all (by omega)

private def queries (R : List (List Nat)) := R.flatMap List.tail

private theorem query_size (f : Fits U R) : (queries R).length = extras R := by
  induction R with
  | nil => simp [queries,extras]
  | cons A R ih =>
    have len := ih f.tail
    have pos := f.size A (.head _)
    have one := f.card
    have two := f.tail.card
    rw [List.flatten_cons,List.length_append,List.length_cons] at one
    simp only [queries,List.flatMap_cons,List.length_append,List.length_tail] at len ⊢
    omega

private theorem same (fx : Full A X) (fy : Full A Y) (aA : a ∈ A)
    (ax : a ∉ X) (ay : a ∉ Y) (i) (im : i ∈ A) : i ∈ X ↔ i ∈ Y := by
  by_cases ia : i = a
  · simp [ia,ax,ay]
  have ix := (fx _ im _ aA ia).resolve_right ax
  have iy := (fy _ im _ aA ia).resolve_right ay
  simp [ix,iy]

private theorem agree (dx : Done R X) (dy : Done R Y) (g : found R X)
    (g' : found R Y) (ans : ∀ i ∈ queries R, i ∈ X ↔ i ∈ Y) :
    ∀ i ∈ R.flatten, i ∈ X ↔ i ∈ Y := by
  intro i im
  obtain ⟨A,ma,ia⟩ := List.mem_flatten.mp im
  have tail : ∀ j ∈ A.tail, j ∈ X ↔ j ∈ Y := by
    exact fun j mj => ans _ (List.mem_flatMap.mpr ⟨A,ma,mj⟩)
  obtain ⟨x,hx,nx⟩ := g _ ma
  obtain ⟨y,hy,ny⟩ := g' _ ma
  by_cases xt : x ∈ A.tail
  · exact same (dx _ ma) (dy _ ma) hx nx (mt (tail x xt).mpr nx) i ia
  by_cases yt : y ∈ A.tail
  · exact same (dx _ ma) (dy _ ma) hy (mt (tail y yt).mp ny) ny i ia
  have xy : x = y := by
    cases A with
    | nil => contradiction
    | cons a A =>
      rw [List.tail_cons] at xt yt
      exact ((List.mem_cons.mp hx).resolve_right xt).trans
        ((List.mem_cons.mp hy).resolve_right yt).symm
  subst y
  exact same (dx _ ma) (dy _ ma) hx nx ny i ia

private theorem finish (f : Fits (List.range n) (A :: B :: R))
    (all : (A :: B :: R).flatten = List.range n) (size : extras (A :: B :: R) = d)
    (spec : ∀ X, P X → Valid (List.range n) d [] X ∧ Done (A :: B :: R) X)
    (ha : a ∈ A) (hb : b ∈ B) (out : ∀ X, P X → a ∉ X ∧ b ∉ X) :
    Tree n (extras R) P := by
  apply padded (List.mem_range.mp (f.head_sub ha)) (fun X hx => (spec X hx).1.2.1)
    (fun X hx => (out X hx).1)
  rw [← query_size f.tail.tail, ← Nat.zero_add (queries R).length]
  apply Odd.probe
  intro S inc ans
  apply Budget.Tree.leaf
  intro X Y hx hy
  have px := inc X hx
  have py := inc Y hy
  obtain ⟨vx,dx⟩ := spec X px
  obtain ⟨vy,dy⟩ := spec Y py
  have gx := one_each f size (X := X) ⟨vx,dx⟩
  have gy := one_each f size (X := Y) ⟨vy,dy⟩
  apply Odd.perm_of_size vx.1 vy.1 _ (vx.2.2.1.trans vy.2.2.1.symm)
  intro i hi
  have mem := vx.2.1 hi
  rw [← all,List.flatten_cons,List.flatten_cons,List.mem_append,List.mem_append] at mem
  rcases mem with ai | bi | ri
  · exact (same dx.head dy.head ha (out X px).1 (out Y py).1 _ ai).mp hi
  · exact (same dx.tail.head dy.tail.head hb (out X px).2 (out Y py).2 _ bi).mp hi
  · exact (agree dx.tail.tail dy.tail.tail (fun _ m => gx _ (.tail _ (.tail _ m)))
      (fun _ m => gy _ (.tail _ (.tail _ m))) (ans _ _ hx hy) i ri).mp hi

private theorem scan (f : Fits (List.range n) (A :: B :: R))
    (all : (A :: B :: R).flatten = List.range n) (size : extras (A :: B :: R) = d)
    (spec : ∀ X, P X → Valid (List.range n) d [] X ∧ Done (A :: B :: R) X)
    (E : Edges) (legal : ∀ i j, (i,j) ∈ E → i ∈ A ∧ j ∈ B)
    (cover : ∀ X, P X → ∃ i j, (i,j) ∈ E ∧ i ∉ X ∧ j ∉ X) :
    Tree n (E.length-1+extras R) P := by
  induction E generalizing P with
  | nil =>
    apply Tree.leaf
    intro X Y hx _
    obtain ⟨_,_,mem,_⟩ := cover X hx
    contradiction
  | cons p E ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨ia,jb⟩ := legal i j (.head _)
    have ne : i ≠ j := by
      intro eq
      exact f.fresh ia (List.mem_flatten.mpr ⟨B,.head _,eq ▸ jb⟩)
    by_cases final : E = []
    · subst E
      rw [show [(i,j)].length - 1 + extras R = extras R by simp]
      apply finish f all size spec ia jb
      intro X hx
      obtain ⟨x,y,hit,miss⟩ := cover X hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
      exact miss
    have pos := List.length_pos_iff.mpr final
    rw [List.length_cons,show E.length+1-1+extras R = E.length-1+extras R+1 by omega]
    refine .ask i j (List.mem_range.mp (f.head_sub ia))
      (List.mem_range.mp (f.tail.head_sub jb)) ne ?_ ?_
    · apply Tree.lift (h := extras R) _ (by omega)
      apply finish f all size (fun X hx => spec X hx.1) ia jb
      exact fun _ hx => ⟨fun m => hx.2 ⟨i,m,by simp⟩, fun m => hx.2 ⟨j,m,by simp⟩⟩
    · apply ih (fun X hx => spec X hx.1) (fun x y m => legal x y (.tail _ m))
      intro X hx
      obtain ⟨x,y,hit,mx,my⟩ := cover X hx.1
      rcases List.mem_cons.mp hit with eq | rest
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have z := hx.2
        rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at z
        simp [Touch,mx,my] at z
      · exact ⟨x,y,rest,mx,my⟩

private def grid (A B : List Nat) : Edges :=
  A.flatMap (fun i => B.map (fun j => (i,j)))

private theorem grid_size (A B : List Nat) : (grid A B).length = A.length*B.length := by
  induction A with
  | nil => simp [grid]
  | cons a A ih =>
    simp only [grid,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

private theorem grid_mem {i j : Nat} : (i,j) ∈ grid A B ↔ i ∈ A ∧ j ∈ B := by
  simp [grid,List.mem_flatMap,List.mem_map]

end Locate

/-- Try all but one cross-pair of the first two completed groups. -/
theorem cross (f : Fits (List.range n) (A :: B :: R))
    (all : (A :: B :: R).flatten = List.range n) (size : extras (A :: B :: R) = d)
    (spec : ∀ X, P X → Valid (List.range n) d [] X ∧ Done (A :: B :: R) X) :
    Tree n (A.length*B.length-1+extras R) P := by
  rw [← Locate.grid_size]
  apply Locate.scan f all size spec (Locate.grid A B)
  · exact fun i j m => Locate.grid_mem.mp m
  · intro X hx
    have one := Locate.one_each f size (spec X hx)
    obtain ⟨i,im,ix⟩ := one A (.head _)
    obtain ⟨j,jm,jx⟩ := one B (.tail _ (.head _))
    exact ⟨i,j,Locate.grid_mem.mpr ⟨im,jm⟩,ix,jx⟩

#print axioms cross

end HHW.ExactPairs.Group
