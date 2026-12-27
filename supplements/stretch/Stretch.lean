import Beyond.Flats

/-!
# Extending lower certificates with disjoint positive triples

The finite exclusions are explicit hypotheses. The upper construction,
its width bound and the consequences of the exclusions use Lean proofs.
-/

namespace HHW.Stretch

open Budget Budget.WidthSparse

variable {d n r : Nat} {R : Blocks} {A U C X : List Nat}

private theorem enlarge (sub : A ⊆ U) (hx : state d R [] A X) :
    state d R [] U X := by
  refine ⟨hx.1, ?_⟩
  intro i hi
  exact List.mem_append.mpr ((List.mem_append.mp (hx.2 hi)).imp_right (fun h => sub h))

/-- Width four suffices even if k = R.length triples are given at no cost.
    C includes the free labels needed for padding. -/
theorem marked_upper (hd : 8 ≤ d) (small : R.length < d)
    (nd : (deck R ++ C).Nodup) (size : 3*R.length + C.length = 3*d+2+3*r)
    (sub : U ⊆ C) :
    JointTree 4 (d+2+r-R.length) (d+1-R.length) (3*d+r-1-R.length) (state d R [] U) := by
  have upper := WidthShift.front (by decide : 4 ≤ 4) (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 1) (.inr (by decide)) WidthShift.row_four hd nd size
    (Nat.le_of_lt small) (.inl small) (h := 3*d+r-1-R.length)
    (b := d+2+r-R.length) (v := d+1-R.length) (by omega) (by omega) (by omega)
  exact upper.mono (fun _ hx => enlarge sub hx)

/-- With A, U and C nested free-label sets, a lower exclusion for A
    proves the exact cost on U when the padded upper bound matches it. -/
theorem marked_exact (hd : 8 ≤ d) (small : R.length < d)
    (nd : (deck R ++ C).Nodup) (size : 3*R.length + C.length = 3*d+2+3*r)
    (sub₁ : A ⊆ U) (sub₂ : U ⊆ C)
    (lower : ¬ Lower.Tree (3*d+r-2-R.length) (state d R [] A)) :
    Lower.Tree (3*d+r-1-R.length) (state d R [] U) ∧
    ¬ Lower.Tree (3*d+r-2-R.length) (state d R [] U) :=
  ⟨(marked_upper hd small nd size sub₂).toCapped.forget.forget,
    fun t => lower (t.mono fun _ hx => enlarge sub₁ hx)⟩

theorem ten (lower : 30 ≤ M 33 10) (lo : 33 ≤ n) (hi : n ≤ 35) : M n 10 = 30 := by
  have q : n/3 = 11 := by omega
  have h := sharp_block (n := n) (d := 10) (by decide) (by rw [q]; exact lower)
  omega

theorem eleven (lower : 33 ≤ M 36 11) (lo : 36 ≤ n) (hi : n ≤ 38) : M n 11 = 33 := by
  have q : n/3 = 12 := by omega
  have h := sharp_block (n := n) (d := 11) (by decide) (by rw [q]; exact lower)
  omega

/-- A complete column through 3d+5 from one additional numerical premise.
    The hypotheses at d = 10 and 11 are exactly the two new unrestricted
    exclusions. No claim that the other finite premises follow is made. -/
theorem column (hd : 9 ≤ d) (range : d < 14) (lo : d < n) (hi : n ≤ 3*d+5)
    (lower : 3*d ≤ M (3*d+3) d) :
    M n d = if n = 3*d then 3*d-2 else min (n-1) (2*d+n/3-1) := by
  by_cases below : n < 3*d
  · have eq := (through_fourteen_or_43 (by omega : 1 ≤ d) lo (.inl (by omega))).mpr
      (by omega)
    rw [if_neg (by omega)]
    omega
  by_cases early : n ≤ 3*d+2
  · have h := band_of_endpoint (t := 14) (s := n+1-3*d) B_fourteen hd range (by omega)
    rw [show 3*d-1+(n+1-3*d) = n by omega] at h
    split <;> omega
  rw [if_neg (by omega)]
  apply sharp_block (by omega)
  rw [show 3*(n/3) = 3*d+3 by omega]
  omega

#print axioms column
#print axioms marked_upper
#print axioms marked_exact
#print axioms ten
#print axioms eleven

end HHW.Stretch
