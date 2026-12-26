import Budget.CapStep
import Budget.Formula
import Budget.NineFour

/-!
# Propagating one diagonal saving with both resource bounds

The descent by one item, one defective and two queries keeps the number
of good items fixed. In the other direction we first use pairs to follow
the diagonal and then increase the sample size by two per additional
query. Neither operation increases the width or the large-test budget.
-/

namespace HHW.Budget

open Lower (Valid Touch)

namespace Capped

variable {w b n m d h k j : Nat}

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
theorem askOne (hw : 2 ≤ w) (neg : Capped w b n (d+1) h)
    (pos : Capped w b n d h) : Capped w b (n+1) (d+1) (h+1) := by
  refine CappedTree.ask [n] (by simp; omega) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply CappedTree.mono neg
    rintro X ⟨hx, miss⟩
    exact avoidLast hx (fun nx => miss ⟨n, nx, by simp⟩)
  · apply CappedTree.restore (a := n) pos
    rintro X ⟨hx, i, hi, iq⟩
    exact removeLast hx ((List.mem_singleton.mp iq) ▸ hi)

theorem emptyBad : Capped w b n 0 h := by
  apply CappedTree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1, List.length_eq_zero_iff.mp hy.2.2.1]

theorem individual (hw : 2 ≤ w) : Capped w b n d (n-1) :=
  CappedTree.pair_only hw (Budget.individual 0 n d)

/-- A tree for a nonterminal layer also solves the preceding layer. -/
theorem down_bad (hw : 2 ≤ w) (hd : d+1 < n) (s : Capped w b n (d+1) h) :
    Capped w b n d h := by
  induction n generalizing d h with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => exact emptyBad
    | succ d =>
      obtain ⟨k, rfl, neg⟩ := compressFull hd s
      exact askOne hw neg (ih (by omega) neg)

/-- Adding one item costs at most one singleton test. -/
theorem add_one (hw : 2 ≤ w) (hd : d < n) (s : Capped w b n d h) :
    Capped w b (n+1) d (h+1) := by
  cases d with
  | zero => exact emptyBad
  | succ d => exact askOne hw s (down_bad hw hd s)

/-- Descending by one defective and one item saves two tests whenever
    individual testing was beaten, without increasing the budget. -/
theorem shortStep (hw : 2 ≤ w) (hd : d+1 < n+1) (short : k < n)
    (s : Capped w b (n+1) (d+1) k) : ∃ h, k = h+2 ∧ Capped w b n d h := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have smaller : d+1 < n+1 := by
      by_cases last : d+1 = n+1
      · rw [last] at s
        have := one_good s.forget
        omega
      omega
    cases k with
    | zero =>
      obtain ⟨_, hk, _⟩ := compressFull hd s
      omega
    | succ k =>
      obtain ⟨c, q, _, le, _, neg, pos⟩ := first hd s
      by_cases big : 2 ≤ q
      · obtain ⟨u, rfl, t⟩ := pos big
        exact ⟨u, rfl, t.weaken le⟩
      have t : Capped w b (n+1) (d+1) k := by
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
        · exact down_n (neg.weaken le)
        · exact neg.weaken le
      obtain ⟨u, rfl, w⟩ := ih smaller (by omega) t
      exact ⟨u+1, rfl, add_one hw (by omega) w⟩

/-- Two additional items cost at most one query once a strict saving exists. -/
theorem add_two (hw : 2 ≤ w) (hd : d < n) (short : h+1 < n)
    (s : Capped w b n d h) : Capped w b (n+2) d (h+1) := by
  induction d generalizing n h with
  | zero => exact emptyBad
  | succ d ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl, sub⟩ := shortStep hw hd (by omega) s
    have pos := ih (by omega) (by omega) sub
    exact pair hw s pos

/-- Continue a strict saving along a line of slope three. -/
theorem propagate (hw : 2 ≤ w) (hj : 1 ≤ j) (lt : j < k)
    (s : Capped w b (k+1) j (k-1)) (r : Nat) :
    Capped w b (k+3*r+1) (j+r) (k+3*r-1) := by
  induction r with
  | zero => simpa using s
  | succ r ih =>
    have pos := add_two hw (by omega) (by omega) ih
    rw [show k+3*(r+1)+1 = k+3*r+2+2 by omega,
        show k+3*(r+1)-1 = k+3*r+2 by omega]
    exact pair hw (individual hw) (pos.lift (by omega))

/-- Add pairs, then fix a single good item if the parity requires it. -/
theorem extend (hw : 2 ≤ w) (hd : d < m) (short : h+1 < m)
    (s : Capped w b m d h) (mn : m ≤ n) : Capped w b n d (h+(n+1-m)/2) := by
  have even : ∀ r, Capped w b (m+2*r) d (h+r) := by
    intro r
    induction r with
    | zero => simpa using s
    | succ r ih =>
      rw [show m+2*(r+1) = m+2*r+2 by omega]
      exact add_two (h := h+r) hw (by omega) (by omega) ih
  let r := (n+1-m)/2
  have t := even r
  rcases (by omega : m+2*r = n ∨ m+2*r = n+1) with e | e <;> rw [e] at t
  · exact t
  · exact t.down_n

/-- Move down from a diagonal witness at constant good-item count. -/
theorem descend (hw : 2 ≤ w) (hj : 1 ≤ j)
    (s : Capped w b (3*j) j (3*j-2)) (le : d ≤ j) :
    Capped w b (2*j+d) d (j+2*d-2) := by
  have all : ∀ r d, d+r = j → Capped w b (2*j+d) d (j+2*d-2) := by
    intro r
    induction r with
    | zero =>
      intro d eq
      rw [show 2*j+d = 3*j by omega, show j+2*d-2 = 3*j-2 by omega, show d = j by omega]
      exact s
    | succ r ih =>
      intro d eq
      have prev := ih (d+1) (by omega)
      obtain ⟨k, hk, tree⟩ := shortStep (n := 2*j+d) hw (by omega) (by omega) prev
      exact tree.lift (by omega)
  exact all (j-d) d (by omega)

/-- A saving on the diagonal extends to all larger defective counts.
For smaller counts the same bound holds from the original good count on. -/
theorem region (hw : 2 ≤ w) (hj : 1 ≤ j) (s : Capped w b (3*j) j (3*j-2))
    (range : j ≤ d ∨ d+2*j ≤ n) :
    Capped w b n d (min (n-1) ((n+3*d-1)/2-1)) := by
  by_cases zero : d = 0
  · subst d
    exact emptyBad
  by_cases small : n < 3*d
  · rw [Nat.min_eq_left (by omega)]
    exact individual hw
  by_cases up : j ≤ d
  · have start : Capped w b (3*j-1+1) j (3*j-1-1) := by
      rw [show 3*j-1+1 = 3*j by omega]
      exact s
    have diag := propagate hw hj (by omega) start (d-j)
    rw [show 3*j-1+3*(d-j)+1 = 3*d by omega, show j+(d-j) = d by omega] at diag
    exact (extend hw (by omega) (by omega) diag (n := n) (by omega)).lift (by omega)
  · have seed := descend hw hj s (by omega : d ≤ j)
    exact (extend hw (by omega) (by omega) seed (n := n) (by omega)).lift (by omega)

end Capped

variable {n d : Nat}

/-- The two certified strategies extend to either of the stated ranges. -/
theorem capped_region (range : 9 ≤ d ∨ d+18 ≤ n) :
    Capped 5 9 n d (min (n-1) ((n+3*d-1)/2-1)) ∧
    Capped 4 10 n d (min (n-1) ((n+3*d-1)/2-1)) :=
  ⟨Capped.region (j := 9) (by decide) (by decide) five27 range,
   Capped.region (j := 9) (by decide) (by decide) four27 range⟩

/-- The first diagonal witness yields strict savings at every later point. -/
theorem capped_diagonal (hd : 9 ≤ d) :
    Capped 5 9 (3*d) d (3*d-2) ∧ Capped 4 10 (3*d) d (3*d-2) := by
  have both := capped_region (n := 3*d) (.inl hd)
  rw [show min (3*d-1) ((3*d+3*d-1)/2-1) = 3*d-2 by omega] at both
  exact both

/-- The improved height in the even case, without a floor offset. -/
theorem capped_even (hd : 3*d ≤ n) (enough : d+18 ≤ n) (parity : (n-d)%2 = 0) :
    Capped 5 9 n d ((n+3*d)/2-2) ∧ Capped 4 10 n d ((n+3*d)/2-2) := by
  have both := capped_region (.inr enough)
  rw [show min (n-1) ((n+3*d-1)/2-1) = (n+3*d)/2-2 by omega] at both
  exact both

/-- In the nontrivial even range both strategies strictly beat all
strategies restricted to singletons and pairs. -/
theorem capped_strict (positive : 1 ≤ d) (hd : 3*d ≤ n) (enough : d+18 ≤ n)
    (parity : (n-d)%2 = 0) :
    Capped 5 9 n d ((n+3*d)/2-2) ∧ Capped 4 10 n d ((n+3*d)/2-2) ∧
    ¬ Solvable 0 n d ((n+3*d)/2-2) := by
  obtain ⟨five, four⟩ := capped_even hd enough parity
  refine ⟨five, four, fun no => ?_⟩
  have lower := ((last_one 0).exact_iff (by omega) (by omega)).mp no
  omega

#print axioms capped_region
#print axioms capped_diagonal
#print axioms capped_even
#print axioms capped_strict

end HHW.Budget
