import Lower.Base

namespace HHW.Lower

/-- A duplicate-free list of valid item indices is represented by a mask of
the required weight. Removing the zero index implements the recursive step
in `masks`. -/
private theorem represent {n : Nat} {X : List Nat} (hx : X.Nodup)
    (hs : X ⊆ List.range n) :
    ∃ m ∈ masks n X.length, ∀ i, m.testBit i = true ↔ i ∈ X := by
  induction n generalizing X with
  | zero =>
    cases X with
    | nil => exact ⟨0, by simp [masks], by simp⟩
    | cons a X => exact False.elim (by simpa using hs List.mem_cons_self)
  | succ n ih =>
    let Y := (X.erase 0).map Nat.pred
    have hy : Y.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (hx.erase 0)
      intro a b ha hb h
      have ha' := (hx.mem_erase_iff.mp ha).1
      have hb' := (hx.mem_erase_iff.mp hb).1
      change a.pred ≠ b.pred
      simp only [Nat.pred_eq_sub_one]
      omega
    have sy : Y ⊆ List.range n := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hi0, hiX⟩ := hx.mem_erase_iff.mp hi
      have := List.mem_range.mp (hs hiX)
      apply List.mem_range.mpr
      rw [Nat.pred_eq_sub_one]
      omega
    have memY (i : Nat) : i ∈ Y ↔ i + 1 ∈ X := by
      simp only [Y, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hj0, hjX⟩ := hx.mem_erase_iff.mp hj
        rwa [show j.pred + 1 = j by rw [Nat.pred_eq_sub_one]; omega]
      · exact fun h => ⟨i+1, hx.mem_erase_iff.mpr ⟨Nat.succ_ne_zero i, h⟩, rfl⟩
    obtain ⟨m, hm, hbits⟩ := ih hy sy
    by_cases h : 0 ∈ X
    · refine ⟨2*m+1, ?_, ?_⟩
      · have hlen : Y.length + 1 = X.length := by
          simp only [Y, List.length_map, List.length_erase_of_mem h]
          have := List.length_pos_of_mem h
          omega
        rw [← hlen, masks]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
      · intro i
        cases i with
        | zero => simp [h]
        | succ i =>
          rw [Nat.testBit_succ, show (2*m+1)/2 = m by omega, hbits, memY]
    · cases len : X.length with
      | zero =>
        have hx0 := List.length_eq_zero_iff.mp len
        exact ⟨0, by simp [masks], by simp [hx0]⟩
      | succ d =>
        refine ⟨2*m, ?_, ?_⟩
        · have hlen : Y.length = d+1 := by
            simp [Y, List.erase_of_not_mem h, len]
          rw [hlen] at hm
          rw [masks]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
        · intro i
          cases i with
          | zero => simp [h]
          | succ i =>
            rw [Nat.testBit_succ, show 2*m/2 = m by omega, hbits, memY]

private theorem hit_iff (q m : Nat) :
    hit q m = true ↔ ∃ i, q.testBit i = true ∧ m.testBit i = true := by
  simp only [hit, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨i, by simpa using hi⟩
  · rintro ⟨i, hq, hm⟩ he
    have ht : (q &&& m).testBit i = true := by simp [hq, hm]
    simp [he] at ht

/-- A mask query has the same outcome after restricting it to item labels. -/
private theorem query_matches {n q m : Nat} {X : List Nat} (hs : X ⊆ List.range n)
    (hb : ∀ i, m.testBit i = true ↔ i ∈ X) :
    Touch ((List.range n).filter q.testBit) X ↔ hit q m = true := by
  rw [hit_iff]
  constructor
  · rintro ⟨i, hiX, hi⟩
    exact ⟨i, (List.mem_filter.mp hi).2, (hb i).mpr hiX⟩
  · rintro ⟨i, hi, him⟩
    have hiX := (hb i).mp him
    exact ⟨i, hiX, List.mem_filter.mpr ⟨hs hiX, hi⟩⟩

private theorem lift_tree {n h : Nat} {P : Nat → Prop} {Q : List Nat → Prop}
    (s : Can h P) (embed : ∀ X, Q X → X.Nodup ∧ X ⊆ List.range n ∧
      ∃ m, P m ∧ ∀ i, m.testBit i = true ↔ i ∈ X) : Tree h Q := by
  induction s generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨nx, _, mx, px, bx⟩ := embed X hx
    obtain ⟨ny, _, my, py, by'⟩ := embed Y hy
    apply (List.perm_ext_iff_of_nodup nx ny).mpr
    intro i
    rw [← bx, ← by', one _ _ px py]
  | ask q _ _ no yes =>
    apply Tree.ask ((List.range n).filter q.testBit)
    · apply no
      rintro X ⟨hx, hq⟩
      obtain ⟨nx, sx, m, pm, bm⟩ := embed X hx
      exact ⟨nx, sx, m, ⟨pm, Bool.eq_false_iff.mpr
        (fun he => hq ((query_matches sx bm).mpr he))⟩, bm⟩
    · apply yes
      rintro X ⟨hx, hq⟩
      obtain ⟨nx, sx, m, pm, bm⟩ := embed X hx
      exact ⟨nx, sx, m, ⟨pm, (query_matches sx bm).mp hq⟩, bm⟩

/-- Any solution in the original mask model induces a list-model solution
with the same height. -/
theorem ofSolvable {n d h : Nat} (s : Solvable n d h) :
    Solve h (List.range n) d [] := by
  apply lift_tree (n := n) s
  rintro X ⟨nx, sx, lx, _⟩
  obtain ⟨m, hm, hb⟩ := represent nx sx
  rw [lx] at hm
  exact ⟨nx, sx, m, hm, hb⟩

end HHW.Lower
