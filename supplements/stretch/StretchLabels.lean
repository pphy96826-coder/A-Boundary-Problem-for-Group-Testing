import StretchCore

/-! Arbitrary lists of labels for the positive triples and the free items. -/

namespace HHW.Stretch
open Budget.WidthSparse

variable {n d k h : Nat} {R S : Blocks} {U V : List Nat}

private theorem align (A B : List Nat) (nd : A.Nodup)
    (len : A.length = B.length) : ∃ f : Nat → Nat, A.map f = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact ⟨id, rfl⟩
    | cons => simp at len
  | cons a A ih =>
    cases B with
    | nil => simp at len
    | cons b B =>
      obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨f, eq⟩ := ih B nd' (by simpa using len)
      let g := fun i => if i = a then b else f i
      have same : A.map g = A.map f := by
        apply List.map_congr_left
        intro i hi
        exact if_neg (by rintro rfl; contradiction)
      exact ⟨g, by rw [List.map_cons, same, eq]; simp [g]⟩

private theorem map_pools {f : Nat → Nat} (cnt : R.length = S.length)
    (eq : (deck S ++ V).map f = deck R ++ U) :
    ∀ p ∈ pools R, ∃ s ∈ pools S, s.map f ⊆ p := by
  induction R generalizing S with
  | nil => simp [pools]
  | cons t R ih =>
    cases S with
    | nil => simp at cnt
    | cons v S =>
      simp only [deck, List.cons_append, List.map_cons, List.cons.injEq] at eq
      obtain ⟨ea, eb, ec, tail⟩ := eq
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨[v.a,v.b,v.c], List.mem_cons_self, by simp [ea, eb, ec]⟩
      · obtain ⟨s, hs, he⟩ := ih (by simpa using cnt) tail p hp
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

private theorem move (src : (deck R ++ U).Nodup) (dst : (deck S ++ V).Nodup)
    (cnt : R.length = S.length) (len : U.length = V.length)
    (sol : Lower.Solve h (deck R ++ U) d (pools R)) :
    Lower.Solve h (deck S ++ V) d (pools S) := by
  obtain ⟨f, eq⟩ := align (deck S ++ V) (deck R ++ U) dst (by simp [cnt, len])
  exact Lower.renameSolve f (by rw [eq]; exact src)
    (by rw [eq]; exact List.Subset.refl _) (map_pools cnt eq) sol

/-- The choice of labels and order of the marked triples leave the cost unchanged. -/
theorem marked_iff (nd : (deck R ++ U).Nodup) (cnt : R.length = k)
    (size : 3*k + U.length = n) :
    Marked n d k h ↔ Lower.Solve h (deck R ++ U) d (pools R) := by
  let V := List.range' (3*k) U.length
  have eq : deck (groups 0 k) ++ V = List.range n := by
    have aux : ∀ a j, deck (groups a j) = List.range' a (3*j) := by
      intro a j
      induction j generalizing a with
      | zero => rfl
      | succ j ih =>
        rw [groups, deck, ih, Nat.mul_succ]
        rfl
    rw [aux, ← List.range_eq_range', show V = (List.range U.length).map (3*k + ·)
      from List.range'_eq_map_range, ← List.range_add, size]
  have canon : (deck (groups 0 k) ++ V).Nodup := by rw [eq]; exact List.nodup_range
  have len : V.length = U.length := List.length_range'
  have gc : (groups 0 k).length = R.length := by
    have h1 := congrArg List.length eq
    simp only [List.length_append, deckLength, List.length_range, len] at h1
    omega
  unfold Marked
  rw [← eq]
  exact ⟨move canon nd gc len, move nd canon gc.symm len.symm⟩

theorem MarkedExact.relabel (exactCost : MarkedExact n d k h)
    (nd : (deck R ++ U).Nodup) (cnt : R.length = k) (size : 3*k + U.length = n) :
    Lower.Solve h (deck R ++ U) d (pools R) ∧
      ∀ j < h, ¬ Lower.Solve j (deck R ++ U) d (pools R) :=
  ⟨(marked_iff nd cnt size).mp exactCost.1,
    fun j lt sol => exactCost.2 j lt ((marked_iff nd cnt size).mpr sol)⟩

#print axioms MarkedExact.relabel
end HHW.Stretch
