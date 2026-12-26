import Budget.PairLex

/-!
# Handling the first negative pair

Remove the two now known good items, set aside the already identified
defectives in the current group and fold the completed groups. The
remaining population admits the untruncated zero-budget pair bound.
The negative pair itself supplies the padding throughout.
-/

namespace HHW.ExactPairs.Group

open HHW.Lower (Valid)

variable {U A Z W X : List Nat} {R S : List (List Nat)} {P : List Nat → Prop}
  {x y n d h t : Nat}

theorem Fits.left (f : Fits U (R ++ S)) : Fits U R := by
  have nd := f.apart
  rw [List.flatten_append,List.nodup_append] at nd
  refine ⟨f.unique,nd.1,?_,fun _ m => f.size _ (List.mem_append_left _ m)⟩
  intro i hi
  apply f.sub
  rw [List.flatten_append]
  exact List.mem_append_left _ hi

theorem Fits.right (f : Fits U (R ++ S)) : Fits U S := by
  have nd := f.apart
  rw [List.flatten_append,List.nodup_append] at nd
  refine ⟨f.unique,nd.2.1,?_,fun _ m => f.size _ (List.mem_append_right _ m)⟩
  intro i hi
  apply f.sub
  rw [List.flatten_append]
  exact List.mem_append_right _ hi

theorem Fits.separate (f : Fits U (R ++ S)) (m : x ∈ S.flatten) : x ∉ R.flatten := by
  have nd := f.apart
  rw [List.flatten_append,List.nodup_append] at nd
  exact fun h => nd.2.2 x h x m rfl

theorem Fits.avoid (f : Fits U R) (fresh : x ∉ R.flatten) : Fits (U.erase x) R := by
  refine ⟨f.unique.erase x,f.apart,?_,f.size⟩
  exact fun _ m => f.unique.mem_erase_iff.mpr ⟨fun eq => fresh (eq ▸ m),f.sub m⟩

theorem extras_append (f : Fits U (R ++ S)) : extras (R ++ S) = extras R + extras S := by
  have h := f.card
  rw [List.length_append,List.flatten_append,List.length_append] at h
  have := f.left.card
  have := f.right.card
  omega

theorem extras_cons (f : Fits U (A :: R)) : extras (A :: R) = A.length-1+extras R := by
  have h := f.card
  rw [List.length_cons,List.flatten_cons,List.length_append] at h
  have := f.tail.card
  have := f.size _ List.mem_cons_self
  omega

/-- Removing already known defectives outside the completed groups costs no tests. -/
private theorem fold_after (f : Fits U R) (nd : W.Nodup) (sub : W ⊆ U)
    (away : ∀ i ∈ W, i ∉ R.flatten)
    (spec : ∀ X, P X → Valid U d [] X ∧ Done R X ∧ W ⊆ X)
    (tail : Budget.Solvable 0 (U.length-W.length-extras R) (d-W.length-extras R) h) :
    Budget.Tree 0 (h+extras R) P := by
  induction W generalizing U d P with
  | nil => exact fold f (fun X hx => ⟨(spec X hx).1,(spec X hx).2.1⟩) tail
  | cons a W ih =>
    have fresh := away a List.mem_cons_self
    obtain ⟨out,nw⟩ := List.nodup_cons.mp nd
    obtain ⟨au,sw⟩ := List.cons_subset.mp sub
    have inRest : W ⊆ U.erase a := fun i m =>
      f.unique.mem_erase_iff.mpr ⟨fun e => out (e ▸ m),sw m⟩
    have last : Budget.Solvable 0 ((U.erase a).length-W.length-extras R)
        (d-1-W.length-extras R) h := by
      rw [List.length_erase_of_mem au]
      rw [show U.length-1-W.length = U.length-(a::W).length by rw [List.length_cons]; omega,
        show d-1-W.length = d-(a::W).length by rw [List.length_cons]; omega]
      exact tail
    let Q := fun Y => Valid (U.erase a) (d-1) [] Y ∧ Done R Y ∧ W ⊆ Y
    have next : Budget.Tree 0 (h+extras R) Q :=
      ih (f.avoid fresh) nw inRest (fun i m => away i (.tail _ m)) (fun _ hx => hx) last
    apply Budget.restore (a := a) next
    intro X hx
    obtain ⟨⟨nx,sx,lx,_⟩,ready,all⟩ := spec X hx
    obtain ⟨ax,wx⟩ := List.cons_subset.mp all
    refine ⟨nx,ax,⟨nx.erase a,?_,?_,by simp⟩,?_,?_⟩
    · intro i m
      obtain ⟨ne,ix⟩ := nx.mem_erase_iff.mp m
      exact f.unique.mem_erase_iff.mpr ⟨ne,sx ix⟩
    · rw [List.length_erase_of_mem ax,lx]
    · intro B bm i mi j mj ne
      have other (z : Nat) (mz : z ∈ B) : z ≠ a :=
        fun eq => fresh (List.mem_flatten.mpr ⟨B,bm,eq ▸ mz⟩)
      exact (ready B bm i mi j mj ne).imp
        (fun m => nx.mem_erase_iff.mpr ⟨other i mi,m⟩)
        (fun m => nx.mem_erase_iff.mpr ⟨other j mj,m⟩)
    · exact fun i m => nx.mem_erase_iff.mpr ⟨fun e => out (e ▸ m),wx m⟩

/-- The pair bound truncated only at zero also suffices if no good items
remain after removing the known data. -/
private theorem simple_bound (m e : Nat) (he : 1 ≤ e) :
    Budget.Solvable 0 m e ((m+3*e)/2-1) := by
  by_cases lt : e < m
  · exact ((Budget.last_one 0).upper (by decide) he lt).lift (by omega)
  · exact (Budget.individual _ _ _).lift (by omega)

def Ready (n d : Nat) (R : List (List Nat)) (X : List Nat) : Prop :=
  Valid (List.range n) d [] X ∧ Done R X

/-- A negative pair closes the search. W contains previously found
defectives in this group. Every label of W is outside the completed groups. -/
theorem close (f : Fits (List.range n) (R ++ A :: S))
    (count : extras (R ++ A :: S) = d) (found : Found A W x y)
    (room : (n+3*d)/2-1+tri (A.length-2) ≤ h+extras R)
    (charge : t ≤ 2*W.length+1+tri (A.length-2)) :
    Tree n (h-t) (fun X => Ready n d R X ∧ x ∉ X ∧ y ∉ X ∧ W ⊆ X) := by
  have away (i : Nat) (m : i ∈ A) : i ∉ R.flatten :=
    f.separate (List.mem_flatten.mpr ⟨A,List.mem_cons_self,m⟩)
  let U := ((List.range n).erase x).erase y
  have fi : Fits U R := (f.left.avoid (away x found.left)).avoid (away y found.right)
  have xm := f.right.head_sub found.left
  have ym := f.right.head_sub found.right
  have inU (i : Nat) (m : i ∈ List.range n) (a : i ≠ x) (b : i ≠ y) : i ∈ U :=
    (List.nodup_range.erase x).mem_erase_iff.mpr
      ⟨b,List.nodup_range.mem_erase_iff.mpr ⟨a,m⟩⟩
  have wu : W ⊆ U := fun i m =>
    inU i (f.right.head_sub (found.sub m)) (fun e => found.freshX (e ▸ m))
      (fun e => found.freshY (e ▸ m))
  have len : U.length = n-2 := by
    unfold U
    rw [List.length_erase_of_mem (List.nodup_range.mem_erase_iff.mpr ⟨Ne.symm found.ne,ym⟩),
      List.length_erase_of_mem xm,List.length_range]
    omega
  have s := found.size
  have card := fi.card
  have fit := fi.apart.length_le_of_subset fi.sub
  have extra := extras_append f
  have part := extras_cons f.right
  have dleft : 1 ≤ d-W.length-extras R := by omega
  have nleft : W.length+extras R+2 ≤ n := by
    have inside := f.apart.length_le_of_subset f.sub
    rw [List.flatten_append,List.flatten_cons,List.length_append,List.length_append,
      List.length_range] at inside
    omega
  have last := simple_bound (U.length-W.length-extras R) (d-W.length-extras R) dleft
  apply padded (List.mem_range.mp xm) (fun X hx => hx.1.1.2.1) (fun X hx => hx.2.1)
  refine Budget.Tree.lift (fold_after fi found.nd wu (fun i m => away i (found.sub m)) ?_ last) ?_
  · rintro X ⟨⟨⟨nx,sx,lx,_⟩,done⟩,mx,my,wx⟩
    exact ⟨⟨nx,fun i m => inU i (sx m) (fun e => mx (e ▸ m)) (fun e => my (e ▸ m)),
      lx,by simp⟩,done,wx⟩
  · omega

end HHW.ExactPairs.Group
