import Lower.Bridge
import Lower.Reverse
import Lower.Pair
import Lower.Root
import Lower.Symmetry

namespace HHW

open Lower

namespace Monotone

private abbrev Full (n d h : Nat) := Solve h (List.range n) d []

/- To use a strategy on the remaining items after a positive singleton
   test, remove that item from both the input and all later queries. -/
private theorem eraseTouch {X : List Nat} (nd : X.Nodup) (a : Nat) (q : List Nat) :
    Touch (q.filter (· != a)) X ↔ Touch q (X.erase a) := by
  constructor
  · rintro ⟨i, hi, hq⟩
    obtain ⟨iq, ne⟩ := List.mem_filter.mp hq
    exact ⟨i, nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne, hi⟩, iq⟩
  · rintro ⟨i, hi, iq⟩
    obtain ⟨ne, ix⟩ := nd.mem_erase_iff.mp hi
    exact ⟨i, ix, List.mem_filter.mpr ⟨iq, bne_iff_ne.mpr ne⟩⟩

private theorem restore {a h : Nat} {P Q : List Nat → Prop}
    (t : Tree h P) (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) :
    Tree h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨_, ax, px⟩ := ok X hx
    obtain ⟨_, ay, py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q _ _ no yes =>
    apply Tree.ask (q.filter (· != a))
    · apply no
      rintro X ⟨hx, miss⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, mt (eraseTouch nd a q).mpr miss⟩
    · apply yes
      rintro X ⟨hx, hit⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, (eraseTouch nd a q).mp hit⟩

private theorem askOne {n d h : Nat} (neg : Full n (d+1) h) (pos : Full n d h) :
    Full (n+1) (d+1) (h+1) := by
  apply Tree.ask [n]
  · apply Tree.mono neg
    rintro X ⟨⟨nd, sub, len, ps⟩, miss⟩
    refine ⟨nd, ?_, len, ps⟩
    intro i hi
    have lt := List.mem_range.mp (sub hi)
    have ne : i ≠ n := fun e => miss ⟨i, hi, by simp [e]⟩
    exact List.mem_range.mpr (by omega)
  · apply restore (a := n) pos
    rintro X ⟨⟨nd, sub, len, _⟩, i, hi, iq⟩
    have nx : n ∈ X := (List.mem_singleton.mp iq) ▸ hi
    refine ⟨nd, nx, nd.erase n, ?_, ?_, by simp⟩
    · intro j hj
      obtain ⟨ne, jx⟩ := nd.mem_erase_iff.mp hj
      have lt := List.mem_range.mp (sub jx)
      exact List.mem_range.mpr (by omega)
    · rw [List.length_erase_of_mem nx, len, Nat.add_sub_cancel]

private theorem emptyBad (n h : Nat) : Full n 0 h := by
  apply Tree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1, List.length_eq_zero_iff.mp hy.2.2.1]

/- Even after a positive answer on the pair, the two configurations
   {0,2,...,d+1} and {1,2,...,d+1} must still be distinguished. -/
private theorem pairNotLeaf {n d : Nat} (hd : d+1 < n+1)
    (s : Solve 0 (List.range (n+1)) (d+1) [[0,1]]) : False := by
  let T := List.range' 2 d
  have ok : Valid (List.range (n+1)) d [] T := by
    refine ⟨List.nodup_range' _, ?_, List.length_range', by simp⟩
    intro i hi
    obtain ⟨j, hj, he⟩ := List.mem_range'.mp hi
    exact List.mem_range.mpr (by omega)
  have fresh (a : Nat) (ha : a ≤ 1) : a ∉ T := by
    intro h
    obtain ⟨j, _, he⟩ := List.mem_range'.mp h
    omega
  have valid (a : Nat) (ha : a ≤ 1) (pair : a ∈ [0,1]) :
      Valid (List.range (n+1)) (d+1) [[0,1]] (a :: T) :=
    Pair.cons_valid ok (fresh a ha) (List.Subset.refl _) (List.mem_range.mpr (by omega)) pair
  have same := Pair.zero_unique s (valid 0 (by decide) (by decide))
    (valid 1 (by decide) (by decide))
  have hz : 0 ∈ 1 :: T := same.subset List.mem_cons_self
  exact fresh 0 (by decide) ((List.mem_cons.mp hz).resolve_left (by decide))

private theorem succNodup (n : Nat) : ((List.range n).map Nat.succ).Nodup := by
  have nd := List.nodup_range (n := n+1)
  rw [List.range_succ_eq_map] at nd
  exact (List.nodup_cons.mp nd).2

private theorem compressPair {n d h : Nat} (hd : d+1 < n+1)
    (s : Solve h (List.range (n+1)) (d+1) [[0,1]]) :
    ∃ k, h = k+1 ∧ Full n d k := by
  cases h with
  | zero => exact False.elim (pairNotLeaf hd s)
  | succ k =>
    refine ⟨k, rfl, ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons] at s
      have t := pair_compress (by decide : 0 ≠ 1) (by simp) (by simp) s
      apply renameSolve Nat.succ (succNodup _) _ (by simp) t
      rw [List.range_succ_eq_map, List.map_cons]
      exact List.Subset.refl _

private theorem compressFull {n d h : Nat} (hd : d+1 < n+1)
    (s : Full (n+1) (d+1) h) : ∃ k, h = k+1 ∧ Full n d k :=
  compressPair hd (weakenSolve (List.Subset.refl _) (by simp) s)

private theorem fewerBad {n d h : Nat} (hd : d+1 < n) (s : Full n (d+1) h) :
    Full n d h := by
  induction n generalizing d h with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => exact emptyBad _ _
    | succ d =>
      obtain ⟨k, rfl, neg⟩ := compressFull hd s
      exact askOne neg (ih (by omega) neg)

private theorem addOne {n d h : Nat} (hd : d < n) (s : Full n d h) :
    Full (n+1) d (h+1) := by
  cases d with
  | zero => exact emptyBad _ _
  | succ d => exact askOne s (fewerBad hd s)

private theorem oneGood {n h : Nat} (s : Full (n+1) n h) : n ≤ h := by
  induction n generalizing h with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨k, rfl, t⟩ := compressFull (Nat.lt_succ_self _) s
    exact Nat.succ_le_succ (ih t)

/- Canonicalization moves the first pool to an initial segment. If the
   pool contains 1, it also contains 0 and its positive branch solves the
   pair restriction. Otherwise its negative branch retains all items 1..n. -/
private theorem firstCase {n d h : Nat} (hd : d+1 < n+1)
    (s : Full (n+1) (d+1) (h+1)) :
    (∃ k, h = k+1 ∧ Full n d k) ∨ Full n (d+1) h := by
  obtain ⟨q, sub, t⟩ := first_split s
  obtain ⟨r, _, canon, split⟩ := canonical_split List.nodup_range sub t
  have one : 1 ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  by_cases h1 : 1 ∈ r
  · have h0 := canon 0 (by simp) 1 one (by decide) (by simp) h1
    left
    apply compressPair hd
    apply split.pos
    simp [List.cons_subset, h0, h1]
  · right
    apply renameSolve Nat.succ (succNodup _) _ (by simp) split.1
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have mem : j.succ ∈ List.range (n+1) :=
      List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp hj))
    refine List.mem_filter.mpr ⟨mem, decide_eq_true ?_⟩
    intro hr
    cases j with
    | zero => exact h1 hr
    | succ j => exact h1 (canon 1 one _ mem (by omega) (by simp) hr)

private theorem shortStep {n d k : Nat} (hd : d+1 < n+1) (short : k < n)
    (s : Full (n+1) (d+1) k) : ∃ h, k = h+2 ∧ Full n d h := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have smaller : d+1 < n+1 := by
      by_cases last : d+1 = n+1
      · rw [last] at s
        have := oneGood s
        omega
      omega
    cases k with
    | zero =>
      obtain ⟨_, hk, _⟩ := compressFull hd s
      omega
    | succ k =>
      rcases firstCase hd s with ⟨h, rfl, t⟩ | t
      · exact ⟨h, rfl, t⟩
      · obtain ⟨h, rfl, u⟩ := ih smaller (by omega) t
        exact ⟨h+1, rfl, addOne (by omega) u⟩

end Monotone

/-- Fixing an extra good item cannot make identification harder. -/
theorem down_n {n d h : Nat} (s : Solvable (n+1) d h) : Solvable n d h := by
  apply toSolvable
  refine weakenSolve ?_ (by simp) (ofSolvable s)
  intro i hi
  exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi))

/-- Monotonicity in the defect count up to the last nontrivial layer. -/
theorem down_bad {n d h : Nat} (hd : d+1 < n) (s : Solvable n (d+1) h) :
    Solvable n d h :=
  toSolvable (Monotone.fewerBad hd (ofSolvable s))

/-- A strategy beating individual testing descends by one item and one
    defect while saving two tests. -/
theorem hhw_step {n d h : Nat} (hd : d+1 < n+1) (short : h+2 < n)
    (s : Solvable (n+1) (d+1) (h+2)) : Solvable n d h := by
  obtain ⟨k, hk, t⟩ := Monotone.shortStep hd short (ofSolvable s)
  have : k = h := by omega
  exact this ▸ toSolvable t

/-- A singleton test extends a strategy by one item and one test. -/
theorem add_one {n d h : Nat} (hd : d < n) (s : Solvable n d h) :
    Solvable (n+1) d (h+1) :=
  toSolvable (Monotone.addOne hd (ofSolvable s))

/-- With only one good item, individual testing is optimal. -/
theorem one_good {n h : Nat} (s : Solvable (n+1) n h) : n ≤ h :=
  Monotone.oneGood (ofSolvable s)

end HHW
