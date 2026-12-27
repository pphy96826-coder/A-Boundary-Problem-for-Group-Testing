import Budget.WidthShiftPath

/-!
A finite row on 26 labels controls all populations n ≤ 3d+2+3r for d ≥ 8.
Stop testing disjoint triples at the r-th negative or d-th positive.
-/

namespace HHW.Budget.WidthShift

open WidthSparse

variable {d n r b v h w c p : Nat} {R : Blocks} {U : List Nat}

private theorem split {a x y : Nat} (hw : 4 ≤ w)
    (no : JointTree w b (v+1) h (state d R [] U))
    (yes : JointTree w b v h (state d (⟨a,x,y⟩ :: R) [] U)) :
    JointTree w (b+1) (v+1) (h+1) (state d R [] (a :: x :: y :: U)) := by
  refine JointTree.ask [a,x,y] (by simp; omega) (Nat.le_succ b) (Nat.le_succ v)
    (.inr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩) ?_ ?_
  · apply no.mono
    rintro X ⟨⟨s,sub⟩,miss⟩
    refine ⟨s, ?_⟩
    intro i hi
    have mem := sub hi
    simp only [List.nil_append, List.mem_append, List.mem_cons, three] at miss mem ⊢
    grind
  · apply yes.mono
    rintro X ⟨⟨⟨nx,len,hx,_⟩,sub⟩,hit⟩
    refine ⟨⟨nx,len,⟨three.mp hit,hx⟩,trivial⟩, ?_⟩
    exact fun _ hi => (List.perm_append_comm_assoc (deck R) [a,x,y] U).subset (sub hi)

/-- The second stopping condition always leaves at least 2d tests.
    No extra saving on a product of disjoint triples is required. -/
theorem front (hw : 4 ≤ w) (hc : 1 ≤ c) (hp : 1 ≤ p)
    (cap : 5 ≤ w ∨ 2 ≤ c) (row : Row w c p)
    (hd : 8 ≤ d) (nd : (deck R ++ U).Nodup)
    (size : 3*R.length + U.length = 3*d+2+3*r)
    (small : R.length ≤ d) (legal : R.length < d ∨ 0 < r)
    (height : h+R.length+1 = 3*d+r) (total : d+c+r ≤ b+R.length)
    (positive : d+p ≤ v+R.length) : JointTree w b v h (state d R [] U) := by
  induction h using Nat.strongRecOn generalizing r R U b v with
  | ind h ih =>
    by_cases done : R.length = d
    · apply JointTree.pair_only (by omega)
      have t := (full R (List.nodup_append.mp nd).1).lift (by omega : 2*R.length ≤ h)
      rw [done] at t
      exact t.mono (fun _ s => s.1)
    cases r with
    | zero =>
      exact path hw hc hp cap row (P := []) nd (by simp; omega) (by omega)
        (by simp; omega) (.inl rfl) (by simp; omega) hd (by omega) positive
    | succ r =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
      match U with
      | [] | [_] | [_,_] => simp only [List.length_cons, List.length_nil] at size; omega
      | a :: x :: y :: U =>
        simp only [List.length_cons] at size
        have turn := (List.perm_append_comm_assoc (deck R) [a,x,y] U).nodup_iff.mp nd
        have tail : (deck R ++ U).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons] at turn
          exact turn.2.2.2
        apply split hw
        · exact ih j (by omega) (r := r) tail (by omega) small (.inl (by omega))
            (by omega) (by omega) positive
        · exact ih j (by omega) (r := r+1) (R := ⟨a,x,y⟩ :: R) (U := U) turn
            (by simp only [List.length_cons]; omega) (by simp; omega) (.inr (by omega))
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)

theorem of_row (hw : 4 ≤ w) (hc : 1 ≤ c) (hp : 1 ≤ p)
    (cap : 5 ≤ w ∨ 2 ≤ c) (row : Row w c p)
    (hd : 8 ≤ d) (sz : n ≤ 3*d+2+3*r) :
    Joint w (d+c+r) (d+p) n d (3*d-1+r) := by
  have t := front hw hc hp cap row hd (R := []) (U := List.range (3*d+2+3*r))
    (r := r) (h := 3*d-1+r) (b := d+c+r) (v := d+p)
    List.nodup_range (by simp) (by simp) (.inl (by simp; omega))
    (by simp; omega) (by simp) (by simp)
  apply t.mono
  rintro X ⟨nx,sub,len,_⟩
  exact ⟨⟨nx,len,trivial,trivial⟩,fun _ hi => (List.range_subset.mpr sz) (sub hi)⟩

#print axioms of_row

end HHW.Budget.WidthShift
