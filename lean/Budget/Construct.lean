import Budget.Step

/-!
Singleton and pair constructions preserve the pathwise budget of larger pools.
The label removed after a positive singleton may occur in later test pools.
Deleting it there makes the old questions operate on the remaining input.
-/

namespace HHW.Budget

open HHW.Lower

private theorem eraseTouch {X : List Nat} (nd : X.Nodup) (a : Nat) (q : List Nat) :
    Touch (q.filter (· != a)) X ↔ Touch q (X.erase a) := by
  constructor
  · rintro ⟨i, hi, hq⟩
    obtain ⟨iq, ne⟩ := List.mem_filter.mp hq
    exact ⟨i, nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne, hi⟩, iq⟩
  · rintro ⟨i, hi, iq⟩
    obtain ⟨ne, ix⟩ := nd.mem_erase_iff.mp hi
    exact ⟨i, ix, List.mem_filter.mpr ⟨iq, bne_iff_ne.mpr ne⟩⟩

/-- Remove a known defective from the candidate and all later query pools. -/
theorem restore {a b h : Nat} {P Q : List Nat → Prop}
    (t : Tree b h P) (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) :
    Tree b h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨_, ax, px⟩ := ok X hx
    obtain ⟨_, ay, py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q cost small _ _ no yes =>
    refine Tree.ask (q.filter (· != a)) cost
      (small.imp_left fun le => Nat.le_trans (List.length_filter_le _ _) le) ?_ ?_
    · apply no
      rintro X ⟨hx, miss⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, mt (eraseTouch nd a q).mpr miss⟩
    · apply yes
      rintro X ⟨hx, hit⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, (eraseTouch nd a q).mp hit⟩

private theorem removeLast {n d : Nat} {X : List Nat}
    (hx : Valid (List.range (n+1)) (d+1) [] X) (nx : n ∈ X) :
    X.Nodup ∧ n ∈ X ∧ Valid (List.range n) d [] (X.erase n) := by
  obtain ⟨nd, sub, len, _⟩ := hx
  refine ⟨nd, nx, nd.erase n, ?_, ?_, by simp⟩
  · intro j hj
    obtain ⟨ne, jx⟩ := nd.mem_erase_iff.mp hj
    have lt := List.mem_range.mp (sub jx)
    exact List.mem_range.mpr (by omega)
  · rw [List.length_erase_of_mem nx, len, Nat.add_sub_cancel]

private theorem avoidLast {n d : Nat} {X : List Nat}
    (hx : Valid (List.range (n+1)) d [] X) (nx : n ∉ X) :
    Valid (List.range n) d [] X := by
  refine ⟨hx.1, ?_, hx.2.2⟩
  intro i hi
  have lt := List.mem_range.mp (hx.2.1 hi)
  have ne : i ≠ n := fun e => nx (e ▸ hi)
  exact List.mem_range.mpr (by omega)

/-- The extra item is tested individually. -/
theorem askOne {b n d h : Nat} (neg : Solvable b n (d+1) h)
    (pos : Solvable b n d h) : Solvable b (n+1) (d+1) (h+1) := by
  refine Tree.ask [n] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply Tree.mono neg
    rintro X ⟨hx, miss⟩
    exact avoidLast hx (fun nx => miss ⟨n, nx, by simp⟩)
  · apply restore (a := n) pos
    rintro X ⟨hx, i, hi, iq⟩
    exact removeLast hx ((List.mem_singleton.mp iq) ▸ hi)

theorem emptyBad (b n h : Nat) : Solvable b n 0 h := by
  apply Tree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1, List.length_eq_zero_iff.mp hy.2.2.1]

private theorem tiny {b n d h : Nat} (hn : n ≤ 1) : Solvable b n (d+1) h := by
  have single : ∀ X, Valid (List.range n) (d+1) [] X → X = [0] := by
    intro X hx
    have le := hx.1.length_le_of_subset hx.2.1
    rw [List.length_range] at le
    have len := hx.2.2.1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show X.length = 1 by omega)
    have := List.mem_range.mp (hx.2.1 List.mem_cons_self)
    rw [show x = 0 by omega]
  apply Tree.leaf
  intro X Y hx hy
  rw [single X hx, single Y hy]

/-- The individual strategy needs no large test. -/
theorem individual (b n d : Nat) : Solvable b n d (n-1) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => exact emptyBad _ _ _
    | succ d => exact tiny (by decide)
  | succ n ih =>
    cases d with
    | zero => exact emptyBad _ _ _
    | succ d =>
      cases n with
      | zero => exact tiny (by decide)
      | succ n => exact askOne (ih _) (ih _)

/-- If the tested pair is positive, ask one endpoint. The second endpoint
is defective when the singleton is negative, so it can also be removed. -/
theorem pair_step {b n d t u : Nat} (neg : Solvable b n (d+1) t)
    (pos : Solvable b (n+1) d u) :
    Solvable b (n+2) (d+1) (max (t+1) (u+2)) := by
  rw [show max (t+1) (u+2) = max t (u+1) + 1 by omega]
  refine Tree.ask [n+1,n] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply Tree.mono (neg.lift (Nat.le_max_left _ _))
    rintro X ⟨hx, miss⟩
    exact avoidLast (avoidLast hx (fun m => miss ⟨n+1, m, by simp⟩))
      (fun m => miss ⟨n, m, by simp⟩)
  · refine Tree.lift (h := u+1) ?_ (Nat.le_max_right _ _)
    refine Tree.ask [n+1] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply restore (a := n) (down_n pos)
      rintro X ⟨⟨hx, i, hi, iq⟩, miss⟩
      have out : n+1 ∉ X := fun m => miss ⟨n+1, m, by simp⟩
      apply removeLast (avoidLast hx out)
      rcases List.mem_cons.mp iq with rfl | eq
      · contradiction
      · exact (List.mem_singleton.mp eq) ▸ hi
    · apply restore (a := n+1) pos
      rintro X ⟨⟨hx, _⟩, i, hi, iq⟩
      exact removeLast hx ((List.mem_singleton.mp iq) ▸ hi)

/-- A tree for a nonterminal layer also solves the preceding layer. -/
theorem down_bad {b n d h : Nat} (hd : d+1 < n) (s : Solvable b n (d+1) h) :
    Solvable b n d h := by
  induction n generalizing d h with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => exact emptyBad _ _ _
    | succ d =>
      obtain ⟨k, rfl, neg⟩ := compressFull hd s
      exact askOne neg (ih (by omega) neg)

/-- Adding one item costs at most one singleton test. -/
theorem add_one {b n d h : Nat} (hd : d < n) (s : Solvable b n d h) :
    Solvable b (n+1) d (h+1) := by
  cases d with
  | zero => exact emptyBad _ _ _
  | succ d => exact askOne s (down_bad hd s)

end HHW.Budget
