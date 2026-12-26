import Lower.Bridge

namespace HHW.Lower

/-- Decode a fixed-weight mask into distinct labels, shifting all existing
    labels by one when the construction of `masks` appends a new low bit. -/
private theorem labels_of_mask {n d m : Nat} (hm : m ∈ masks n d) :
    ∃ X, Valid (List.range n) d [] X ∧ ∀ i, m.testBit i = true ↔ i ∈ X := by
  induction n generalizing d m with
  | zero =>
    cases d <;> simp [masks] at hm
    exact ⟨[], by simp [Valid], by simp [hm]⟩
  | succ n ih =>
    have shift {k z : Nat} (hz : z ∈ masks n k) :
        ∃ Y, Valid (List.range (n+1)) k [] Y ∧ 0 ∉ Y ∧
          ∀ i, z.testBit i = true ↔ i+1 ∈ Y := by
      obtain ⟨X, ⟨nx, sx, lx, _⟩, bx⟩ := ih hz
      refine ⟨X.map Nat.succ, ⟨?_, ?_, by simp [lx], by simp⟩, by simp, ?_⟩
      · apply List.pairwise_map.mpr
        exact nx.imp (fun ne eq => ne (Nat.succ.inj eq))
      · intro i hi
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp (sx ha)))
      · intro i
        simp [bx]
    cases d with
    | zero =>
      simp [masks] at hm
      exact ⟨[], by simp [Valid], by simp [hm]⟩
    | succ d =>
      rw [masks, List.mem_append, List.mem_map, List.mem_map] at hm
      rcases hm with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨Y, vy, hy, bits⟩ := shift hz
        refine ⟨Y, vy, ?_⟩
        rintro (_ | i)
        · simp [hy]
        · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2), bits]
      · obtain ⟨Y, ⟨ny, sy, ly, _⟩, hy, bits⟩ := shift hz
        refine ⟨0 :: Y, ⟨List.nodup_cons.mpr ⟨hy, ny⟩, List.cons_subset.mpr ⟨by simp, sy⟩,
          by simp [ly], by simp⟩, ?_⟩
        rintro (_ | i)
        · simp
        · rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
          simpa using bits i

/-- A list query may repeat labels or include labels beyond the input width. -/
private def queryMask : List Nat → Nat
  | [] => 0
  | a :: q => 2^a ||| queryMask q

private theorem queryMask_bit (q : List Nat) (i : Nat) :
    (queryMask q).testBit i = true ↔ i ∈ q := by
  induction q with
  | nil => simp [queryMask]
  | cons a q ih =>
    rw [queryMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a)]

private theorem touch_iff_hit {X : List Nat} {m : Nat}
    (bits : ∀ i, m.testBit i = true ↔ i ∈ X) (q : List Nat) :
    Touch q X ↔ hit (queryMask q) m = true := by
  rw [hit, bne_iff_ne]
  constructor
  · rintro ⟨i, hx, hq⟩ he
    have hi : (queryMask q &&& m).testBit i = true := by
      rw [Nat.testBit_and, Bool.and_eq_true, queryMask_bit, bits]
      exact ⟨hq, hx⟩
    simp [he] at hi
  · intro ne
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and, Bool.and_eq_true, queryMask_bit, bits] at hi
    exact ⟨i, hi.2, hi.1⟩

private theorem tree_to_can {h : Nat} {P : List Nat → Prop} {Q : Nat → Prop}
    (s : Tree h P)
    (embed : ∀ m, Q m → ∃ X, P X ∧ ∀ i, m.testBit i = true ↔ i ∈ X) : Can h Q := by
  induction s generalizing Q with
  | leaf one =>
    apply Can.leaf
    intro m k hm hk
    obtain ⟨X, px, bx⟩ := embed m hm
    obtain ⟨Y, py, by'⟩ := embed k hk
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((bx i).trans ((one X Y px py).mem_iff.trans (by' i).symm))
  | ask q _ _ no yes =>
    apply Can.ask (queryMask q)
    · apply no
      rintro m ⟨hm, hq⟩
      obtain ⟨X, px, bx⟩ := embed m hm
      exact ⟨X, ⟨px, fun ht => Bool.eq_false_iff.mp hq ((touch_iff_hit bx q).mp ht)⟩, bx⟩
    · apply yes
      rintro m ⟨hm, hq⟩
      obtain ⟨X, px, bx⟩ := embed m hm
      exact ⟨X, ⟨px, (touch_iff_hit bx q).mpr hq⟩, bx⟩

/-- A list strategy induces a mask strategy with the same test budget. -/
theorem toSolvable {n d h : Nat} (s : Solve h (List.range n) d []) :
    Solvable n d h :=
  tree_to_can s (fun _ hm => labels_of_mask hm)

theorem solvable_iff_solve {n d h : Nat} :
    Solvable n d h ↔ Solve h (List.range n) d [] :=
  ⟨ofSolvable, toSolvable⟩

end HHW.Lower
