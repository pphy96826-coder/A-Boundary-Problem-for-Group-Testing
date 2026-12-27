import Budget.WidthSparseCore

/-!
Conditional pair strategies on 3d+1 labels. One known positive triple
saves a question. Each known positive edge in the attached path saves
one additional question until the alternate edges saturate the count.
-/

namespace HHW.Budget.WidthSparse

open HHW.Lower (Touch)

variable {d h : Nat} {R : Blocks} {P U : List Nat}

private theorem noBlocks (nd : U.Nodup) (len : U.length = 3*d+1)
    (hd : 1 ≤ d) (ht : h+1 = 3*d) : Tree 0 h (state d [] [] U) := by
  have pair := pair_upper 0 hd (by omega : d < U.length)
  have s := (Equal.full_iff nd).mpr (pair.lift (by omega : _ ≤ h))
  apply Tree.mono s
  rintro X ⟨⟨nx,sz,_,_⟩,sub⟩
  exact ⟨nx, sub, sz, by simp⟩

/-- After a negative answer at a nonempty path, delete the new vertex,
    its neighbor and their forced defective predecessor. -/
private theorem prune {x y z : Nat}
    (nd : (z :: P ++ deck R ++ U).Nodup) (legal : P = [] ∨ R ≠ [])
    (t : Tree 0 h (state d R P U)) {Q : List Nat → Prop}
    (sub : ∀ X, Q X → core (d+1) R P X ∧ z ∈ X ∧ x ∉ X ∧ y ∉ X ∧
      X ⊆ y :: x :: z :: (P ++ deck R ++ U)) : Tree 0 h Q := by
  apply restore (a := z) t
  intro X hx
  obtain ⟨s, hz, notx, noty, hs⟩ := sub X hx
  have away : z ∉ P ++ deck R := by
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at nd
    simp only [List.mem_append]
    grind
  refine ⟨s.1, hz, reduce s hz away legal, ?_⟩
  intro i hi
  obtain ⟨ne, mem⟩ := s.1.mem_erase_iff.mp hi
  have source := hs mem
  simp only [List.mem_cons] at source
  grind

/-- When the path is empty, the negative answer leaves a positive pair.
    Use one singleton to pick a defective, keeping the other label as a
    free item irrespective of its now known or unknown status. -/
private theorem startNegative {t : Triple} {y : Nat}
    (nd : (deck (t :: R) ++ U).Nodup)
    (neg : Tree 0 h (state d R [] (t.b :: U)))
    (pos : Tree 0 h (state d R [] (t.c :: U))) :
    Tree 0 (h+1) (fun X => state (d+1) (t :: R) [] (y :: U) X ∧ ¬ Touch [t.a,y] X) := by
  simp only [deck, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at nd
  refine Tree.ask [t.b] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply restore (a := t.c) neg
    rintro X ⟨⟨⟨⟨nx,sz,hx,_⟩,sub⟩,no⟩,miss⟩
    simp only [two, one, hits] at hx no miss
    have inside : t.c ∈ X := by grind
    have s : core (d+1) R [] X := ⟨nx, sz, hx.2, trivial⟩
    refine ⟨nx, inside, reduce s inside (by simp; grind) (.inl rfl), ?_⟩
    intro i hi
    obtain ⟨ne, mem⟩ := nx.mem_erase_iff.mp hi
    have source := sub mem
    simp only [deck, List.nil_append, List.mem_append, List.mem_cons] at source ⊢
    grind
  · apply restore (a := t.b) pos
    rintro X ⟨⟨⟨⟨nx,sz,hx,_⟩,sub⟩,no⟩,yes⟩
    simp only [two, one, hits] at hx no yes
    have s : core (d+1) R [] X := ⟨nx, sz, hx.2, trivial⟩
    refine ⟨nx, yes, reduce s yes (by simp; grind) (.inl rfl), ?_⟩
    intro i hi
    obtain ⟨ne, mem⟩ := nx.mem_erase_iff.mp hi
    have source := sub mem
    simp only [deck, List.nil_append, List.mem_append, List.mem_cons] at source ⊢
    grind

private theorem pathStep {t : Triple} {y : Nat}
    (no : Tree 0 h (fun X => state d (t :: R) P (y :: U) X ∧ ¬ Touch [P.headD t.a,y] X))
    (yes : Tree 0 h (state d (t :: R) (y :: P) U)) :
    Tree 0 (h+1) (state d (t :: R) P (y :: U)) := by
  refine Tree.ask [P.headD t.a,y] (Nat.le_refl _) (.inl (by simp)) no ?_
  apply Tree.mono yes
  rintro X ⟨⟨⟨nx,sz,hx,wx⟩,sub⟩,hit⟩
  refine ⟨⟨nx, sz, hx, (two.mp hit).symm, wx⟩, ?_⟩
  exact fun _ hi => List.perm_middle.subset (sub hi)

theorem path (nd : (P ++ deck R ++ U).Nodup)
    (sz : U.length + P.length + 3*R.length = 3*d+1)
    (lt : R.length < d) (bound : P.length + 2*R.length ≤ 2*d)
    (legal : P = [] ∨ R ≠ []) (height : h + R.length + P.length + 1 = 3*d) :
    Tree 0 h (state d R P U) := by
  induction h using Nat.strongRecOn generalizing d R P U with
  | ind h ih =>
    cases R with
    | nil =>
      have e : P = [] := legal.resolve_right (by simp)
      subst P
      simp only [List.length_nil, deck, List.nil_append] at nd sz lt height
      exact noBlocks nd (by omega) (by omega) (by omega)
    | cons t R =>
      simp only [List.length_cons] at sz lt bound height
      by_cases eq : P.length + 2*(R.length+1) = 2*d
      · let l := d - (R.length+2)
        have len : P.length = 2*l+2 := by unfold l; omega
        have next := saturated t R P l (List.nodup_append.mp nd).1 len
        rw [show d = R.length+2+l by unfold l; omega,
          show h = 2*R.length+2+l by unfold l; omega]
        exact next.mono (fun _ s => s.1)
      cases U with
      | nil => simp only [List.length_nil] at sz; omega
      | cons y U =>
        simp only [List.length_cons] at sz
        have turn := List.perm_middle.nodup_iff.mp nd
        have tail := (List.nodup_cons.mp turn).2
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
        have next := ih j (by omega) (d := d) (P := y :: P) (R := t :: R) (U := U)
          turn (by simp only [List.length_cons]; omega) (by simp; omega)
          (by simp only [List.length_cons]; omega) (.inr (by simp))
          (by simp only [List.length_cons]; omega)
        refine pathStep ?_ next
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        match P with
        | [] =>
          simp only [List.length_nil] at sz bound height
          simp only [List.nil_append] at tail
          have arr : (t.b :: t.c :: (deck R ++ U)).Nodup :=
            (List.nodup_cons.mp tail).2
          have cfree : (deck R ++ t.c :: U).Nodup :=
            List.perm_middle.nodup_iff.mpr (List.nodup_cons.mp arr).2
          have bfree : (deck R ++ t.b :: U).Nodup := by
            apply List.perm_middle.nodup_iff.mpr
            simp only [List.nodup_cons, List.mem_cons] at arr ⊢
            grind
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          refine startNegative tail ?_ ?_
          · exact ih i (by omega) (d := k) (P := []) bfree
              (by simp; omega) (by omega) (by simp; omega) (.inl rfl) (by simp; omega)
          · exact ih i (by omega) (d := k) (P := []) cfree
              (by simp; omega) (by omega) (by simp; omega) (.inl rfl) (by simp; omega)
        | [x] =>
          simp only [List.length_nil, List.length_cons] at sz bound height
          have nd' : (t.a :: t.b :: t.c :: (deck R ++ U)).Nodup :=
            (List.nodup_cons.mp tail).2
          have bcfree : (deck R ++ t.b :: t.c :: U).Nodup :=
            List.perm_middle.nodup_iff.mpr
              ((List.perm_middle.cons t.b).nodup_iff.mpr (List.nodup_cons.mp nd').2)
          have pruned := ih j (by omega) (d := k) (P := []) (R := R) bcfree
            (by simp only [List.length_cons, List.length_nil]; omega) (by omega)
            (by simp; omega) (.inl rfl) (by simp; omega)
          have nd'' : (t.a :: (deck R ++ t.b :: t.c :: U)).Nodup := by
            apply List.nodup_cons.mpr
            refine ⟨?_, bcfree⟩
            simp only [List.nodup_cons, List.mem_append, List.mem_cons] at nd' ⊢
            grind
          apply prune (x := x) (y := y) (z := t.a) (P := []) nd'' (.inl rfl) pruned
          rintro X ⟨⟨⟨nx,len,hx,wx⟩,sub⟩,miss⟩
          simp only [walk, tip, List.headD, hits, two] at hx wx miss
          refine ⟨⟨nx,len,hx.2,trivial⟩, by grind, by grind, by grind, ?_⟩
          intro i hi
          have source := sub hi
          simp only [deck, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil]
            at source ⊢
          grind
        | x :: z :: L =>
          simp only [List.length_cons] at sz bound height eq
          have nd' := (List.nodup_cons.mp tail).2
          have tail' := (List.nodup_cons.mp nd').2
          have pruned := ih j (by omega) (d := k) (P := L) (R := t :: R) tail'
            (by simp only [List.length_cons]; omega) (by simp; omega)
            (by simp only [List.length_cons]; omega) (.inr (by simp))
            (by simp only [List.length_cons]; omega)
          apply prune (x := x) (y := y) (z := z) nd' (.inr (by simp)) pruned
          rintro X ⟨⟨⟨nx,len,hx,wx⟩,sub⟩,miss⟩
          simp only [walk, List.headD, two] at wx miss
          refine ⟨⟨nx,len,hx,wx.2.2⟩, by grind, by grind, by grind, ?_⟩
          exact fun _ hi => List.perm_middle.subset (sub hi)

end HHW.Budget.WidthSparse
