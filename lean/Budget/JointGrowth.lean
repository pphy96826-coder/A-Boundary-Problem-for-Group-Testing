import Budget.JointStep
import Budget.JointFour
import Budget.JointConcrete
import Budget.CapGrowth

/-!
# Propagation with a separate allowance for positive large tests

The strategies on the two rows are different. In each row all three
resource constraints hold simultaneously, including after propagation.
-/

namespace HHW.Budget

open Lower (Valid Touch)

namespace Joint

variable {w b z n m d h k j : Nat}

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
theorem askOne (hw : 2 ≤ w) (neg : Joint w b z n (d+1) h)
    (pos : Joint w b z n d h) : Joint w b z (n+1) (d+1) (h+1) := by
  refine JointTree.ask [n] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply JointTree.mono neg
    rintro X ⟨hx, miss⟩
    exact avoidLast hx (fun nx => miss ⟨n, nx, by simp⟩)
  · apply JointTree.restore (a := n) pos
    rintro X ⟨hx, i, hi, iq⟩
    exact removeLast hx ((List.mem_singleton.mp iq) ▸ hi)

theorem emptyBad : Joint w b z n 0 h := by
  apply JointTree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1, List.length_eq_zero_iff.mp hy.2.2.1]

theorem individual (hw : 2 ≤ w) : Joint w b z n d (n-1) :=
  JointTree.pair_only hw (Budget.individual 0 n d)

/-- A tree for a nonterminal layer also solves the preceding layer. -/
theorem down_bad (hw : 2 ≤ w) (hd : d+1 < n) (s : Joint w b z n (d+1) h) :
    Joint w b z n d h := by
  induction n generalizing d h with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => exact emptyBad
    | succ d =>
      obtain ⟨k, rfl, neg⟩ := compressFull hd s
      exact askOne hw neg (ih (by omega) neg)

/-- Adding one item costs at most one singleton test. -/
theorem add_one (hw : 2 ≤ w) (hd : d < n) (s : Joint w b z n d h) :
    Joint w b z (n+1) d (h+1) := by
  cases d with
  | zero => exact emptyBad
  | succ d => exact askOne hw s (down_bad hw hd s)

/-- Descending by one defective and one item saves two tests whenever
    individual testing was beaten, without increasing the budget. -/
theorem shortStep (hw : 2 ≤ w) (hd : d+1 < n+1) (short : k < n)
    (s : Joint w b z (n+1) (d+1) k) : ∃ h, k = h+2 ∧ Joint w b z n d h := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have smaller : d+1 < n+1 := by
      by_cases last : d+1 = n+1
      · rw [last] at s
        have := one_good s.toCapped.forget
        omega
      omega
    cases k with
    | zero =>
      obtain ⟨_, hk, _⟩ := compressFull hd s
      omega
    | succ k =>
      rcases first hd s with t | found
      · obtain ⟨u, rfl, old⟩ := ih smaller (by omega) t
        exact ⟨u+1, rfl, add_one hw (by omega) old⟩
      · obtain ⟨u, rfl, t⟩ := found
        exact ⟨u, rfl, t⟩

/-- Two additional items cost at most one query once a strict saving exists. -/
theorem add_two (hw : 2 ≤ w) (hd : d < n) (short : h+1 < n)
    (s : Joint w b z n d h) : Joint w b z (n+2) d (h+1) := by
  induction d generalizing n h with
  | zero => exact emptyBad
  | succ d ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl, sub⟩ := shortStep hw hd (by omega) s
    have pos := ih (by omega) (by omega) sub
    exact pair hw s pos

/-- Continue a strict saving along a line of slope three. -/
theorem propagate (hw : 2 ≤ w) (hj : 1 ≤ j) (lt : j < k)
    (s : Joint w b z (k+1) j (k-1)) (r : Nat) :
    Joint w b z (k+3*r+1) (j+r) (k+3*r-1) := by
  induction r with
  | zero => simpa using s
  | succ r ih =>
    have pos := add_two hw (by omega) (by omega) ih
    rw [show k+3*(r+1)+1 = k+3*r+2+2 by omega,
        show k+3*(r+1)-1 = k+3*r+2 by omega]
    exact pair hw (individual hw) (pos.lift (by omega))

/-- Add pairs, then fix a single good item if the parity requires it. -/
theorem extend (hw : 2 ≤ w) (hd : d < m) (short : h+1 < m)
    (s : Joint w b z m d h) (mn : m ≤ n) : Joint w b z n d (h+(n+1-m)/2) := by
  have even : ∀ r, Joint w b z (m+2*r) d (h+r) := by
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
    (s : Joint w b z (3*j) j (3*j-2)) (le : d ≤ j) :
    Joint w b z (2*j+d) d (j+2*d-2) := by
  have all : ∀ r d, d+r = j → Joint w b z (2*j+d) d (j+2*d-2) := by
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
theorem region (hw : 2 ≤ w) (hj : 1 ≤ j) (s : Joint w b z (3*j) j (3*j-2))
    (range : j ≤ d ∨ d+2*j ≤ n) :
    Joint w b z n d (min (n-1) ((n+3*d-1)/2-1)) := by
  by_cases zero : d = 0
  · subst d
    exact emptyBad
  by_cases small : n < 3*d
  · rw [Nat.min_eq_left (by omega)]
    exact individual hw
  by_cases up : j ≤ d
  · have start : Joint w b z (3*j-1+1) j (3*j-1-1) := by
      rw [show 3*j-1+1 = 3*j by omega]
      exact s
    have diag := propagate hw hj (by omega) start (d-j)
    rw [show 3*j-1+3*(d-j)+1 = 3*d by omega, show j+(d-j) = d by omega] at diag
    exact (extend hw (by omega) (by omega) diag (n := n) (by omega)).lift (by omega)
  · have seed := descend hw hj s (by omega : d ≤ j)
    exact (extend hw (by omega) (by omega) seed (n := n) (by omega)).lift (by omega)

end Joint

variable {n d : Nat}

/-- Width five suffices with nine total charges. Width four suffices
with ten total charges. Both require at most nine positive charges. -/
theorem joint_region (range : 9 ≤ d ∨ d+18 ≤ n) :
    Joint 5 9 9 n d (min (n-1) ((n+3*d-1)/2-1)) ∧
    Joint 4 10 9 n d (min (n-1) ((n+3*d-1)/2-1)) :=
  ⟨Joint.ofCapped (capped_region range).1 (Nat.le_refl _),
   Joint.region (j := 9) (by decide) (by decide) joint27 range⟩

theorem joint_diagonal (hd : 9 ≤ d) :
    Joint 5 9 9 (3*d) d (3*d-2) ∧ Joint 4 10 9 (3*d) d (3*d-2) := by
  have both := joint_region (n := 3*d) (.inl hd)
  rw [show min (3*d-1) ((3*d+3*d-1)/2-1) = 3*d-2 by omega] at both
  exact both

/-- The same concrete pruned tree witnesses all bounds for each row. -/
theorem joint_concrete {w b : Nat} (range : 9 ≤ d ∨ d+18 ≤ n)
    (row : (w = 5 ∧ b = 9) ∨ (w = 4 ∧ b = 10)) :
    ∃ u : ORTree n, u.height ≤ min (n-1) ((n+3*d-1)/2-1) ∧ Joint.width u ≤ w ∧
      u.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ large u xs ≤ b ∧ positives 3 u xs ≤ 9 := by
  apply Joint.exists_tree
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (joint_region range).1
  · exact (joint_region range).2

#print axioms joint_region
#print axioms joint_diagonal
#print axioms joint_concrete

end HHW.Budget
