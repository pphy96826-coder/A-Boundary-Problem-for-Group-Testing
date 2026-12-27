import Budget.FirstNegative

/-!
# Ordered allowances along the diagonal

The finite exclusion at (29,9) is an explicit hypothesis of the
propagation argument.
-/

namespace HHW.Budget.FirstNegative

variable {fee : Nat → Bool}

open Lower (Valid Touch)

namespace Metered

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
theorem askOne (hw : 2 ≤ w) (neg : Metered fee w b n (d+1) h)
    (pos : Metered fee w b n d h) : Metered fee w b (n+1) (d+1) (h+1) := by
  refine CountTree.ask [n] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply CountTree.mono neg
    rintro X ⟨hx, miss⟩
    exact avoidLast hx (fun nx => miss ⟨n, nx, by simp⟩)
  · apply CountTree.restore (a := n) pos
    rintro X ⟨hx, i, hi, iq⟩
    exact removeLast hx ((List.mem_singleton.mp iq) ▸ hi)

theorem emptyBad : Metered fee w b n 0 h := by
  apply CountTree.leaf
  intro X Y hx hy
  rw [List.length_eq_zero_iff.mp hx.2.2.1, List.length_eq_zero_iff.mp hy.2.2.1]

theorem individual (hw : 2 ≤ w) : Metered fee w b n d (n-1) :=
  CountTree.pair_only hw (Budget.individual 0 n d)

/-- A tree for a nonterminal layer also solves the preceding layer. -/
theorem down_bad (hw : 2 ≤ w) (hd : d+1 < n) (s : Metered fee w b n (d+1) h) :
    Metered fee w b n d h := by
  induction n generalizing d h with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => exact emptyBad
    | succ d =>
      obtain ⟨k, rfl, neg⟩ := compressFull hd s
      exact askOne hw neg (ih (by omega) neg)

/-- Adding one item costs at most one singleton test. -/
theorem add_one (hw : 2 ≤ w) (hd : d < n) (s : Metered fee w b n d h) :
    Metered fee w b (n+1) d (h+1) := by
  cases d with
  | zero => exact emptyBad
  | succ d => exact askOne hw s (down_bad hw hd s)

/-- Descending by one defective and one item saves two tests whenever
    individual testing was beaten, without increasing the budget. -/
theorem shortStep (hw : 2 ≤ w) (hd : d+1 < n+1) (short : k < n)
    (s : Metered fee w b (n+1) (d+1) k) : ∃ h, k = h+2 ∧ Metered fee w b n d h := by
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
      have t : Metered fee w b (n+1) (d+1) k := by
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
        · exact down_n neg
        · exact neg
      obtain ⟨u, rfl, w⟩ := ih smaller (by omega) t
      exact ⟨u+1, rfl, add_one hw (by omega) w⟩

/-- Two additional items cost at most one query once a strict saving exists. -/
theorem add_two (hw : 2 ≤ w) (hd : d < n) (short : h+1 < n)
    (s : Metered fee w b n d h) : Metered fee w b (n+2) d (h+1) := by
  induction d generalizing n h with
  | zero => exact emptyBad
  | succ d ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    obtain ⟨k, rfl, sub⟩ := shortStep hw hd (by omega) s
    have pos := ih (by omega) (by omega) sub
    exact pair hw s pos

/-- Continue a strict saving along a line of slope three. -/
theorem propagate (hw : 2 ≤ w) (hj : 1 ≤ j) (lt : j < k)
    (s : Metered fee w b (k+1) j (k-1)) (r : Nat) :
    Metered fee w b (k+3*r+1) (j+r) (k+3*r-1) := by
  induction r with
  | zero => simpa using s
  | succ r ih =>
    have pos := add_two hw (by omega) (by omega) ih
    rw [show k+3*(r+1)+1 = k+3*r+2+2 by omega,
        show k+3*(r+1)-1 = k+3*r+2 by omega]
    exact pair hw (individual hw) (pos.lift (by omega))

/-- Add pairs, then fix a single good item if the parity requires it. -/
theorem extend (hw : 2 ≤ w) (hd : d < m) (short : h+1 < m)
    (s : Metered fee w b m d h) (mn : m ≤ n) : Metered fee w b n d (h+(n+1-m)/2) := by
  have even : ∀ r, Metered fee w b (m+2*r) d (h+r) := by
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
    (s : Metered fee w b (3*j) j (3*j-2)) (le : d ≤ j) :
    Metered fee w b (2*j+d) d (j+2*d-2) := by
  have all : ∀ r d, d+r = j → Metered fee w b (2*j+d) d (j+2*d-2) := by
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
theorem region (hw : 2 ≤ w) (hj : 1 ≤ j) (s : Metered fee w b (3*j) j (3*j-2))
    (range : j ≤ d ∨ d+2*j ≤ n) :
    Metered fee w b n d (min (n-1) ((n+3*d-1)/2-1)) := by
  by_cases zero : d = 0
  · subst d
    exact emptyBad
  by_cases small : n < 3*d
  · rw [Nat.min_eq_left (by omega)]
    exact individual hw
  by_cases up : j ≤ d
  · have start : Metered fee w b (3*j-1+1) j (3*j-1-1) := by
      rw [show 3*j-1+1 = 3*j by omega]
      exact s
    have diag := propagate hw hj (by omega) start (d-j)
    rw [show 3*j-1+3*(d-j)+1 = 3*d by omega, show j+(d-j) = d by omega] at diag
    exact (extend hw (by omega) (by omega) diag (n := n) (by omega)).lift (by omega)
  · have seed := descend hw hj s (by omega : d ≤ j)
    exact (extend hw (by omega) (by omega) seed (n := n) (by omega)).lift (by omega)

end Metered

namespace Metered
variable {w b a n d h r : Nat}

private theorem diagonal_lift (hw : 2 ≤ w) (hd : 1 ≤ d) (dn : d < n) (le : n ≤ 3*d)
    (s : Metered fee w b n d (n-2)) : Metered fee w b (3*d) d (3*d-2) :=
  (s.extend hw dn (by omega) le).lift (by omega)

private theorem no_short (hw : 2 ≤ w)
    (no : ¬ Metered fee w b (3*r) r (3*r-2))
    (ab : a ≤ b) (ar : a < 2*r) (ad : a < 2*d) (dn : d < n)
    (short : h+2 ≤ n) (line : 2*h+4 ≤ n+3*d)
    (s : Metered fee w a n d h) : False := by
  induction h using Nat.strongRecOn generalizing a d n with
  | ind h ih =>
    have twice := Budget.twice_bad dn short s.forget
    have edge : h+2 = n → r < d := by
      intro eq
      apply Nat.lt_of_not_ge
      intro le
      have diag := diagonal_lift hw (by omega) dn (by omega) (s.lift (by omega))
      have later := region (w := w) (n := 3*r) hw (by omega) diag (.inl le)
      exact no ((later.weaken ab).lift (by omega))
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨c,q,_,ca,small,neg,pos⟩ := first dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) neg
          obtain ⟨k, cost, yes⟩ := pos (by omega)
          have smaller : c < 2*d := by
            rcases small with cheap | charged
            · have := edge (by omega)
              omega
            · omega
          exact ih k (by omega) (by omega) (by omega) smaller (by omega)
            (by omega) (by omega) yes

/-- A single impossible diagonal at count r rules out all savings
    over singleton-and-pair testing above an allowance below 2r. -/
theorem exact_from_diagonal (hw : 2 ≤ w)
    (no : ¬ Metered fee w b (3*r) r (3*r-2))
    (ab : a ≤ b) (ar : a < 2*r) (ad : a < 2*d) (dn : d < n) :
    Metered fee w a n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro lt
    exact no_short hw no ab ar ad dn (by omega) (by omega) s
  · intro enough
    exact CountTree.pair_only hw ((Budget.pair_upper 0 (by omega) dn).lift enough)

end Metered

variable {n d h b : Nat}

/-- The supplementary check at (29,9) implies this single diagonal exclusion. -/
theorem no_four_30 (check : ¬ Metered fee 4 18 29 9 26) : ¬ Metered fee 4 18 30 10 28 := by
  intro s
  obtain ⟨k, cost, t⟩ := Metered.shortStep (by decide : 2 ≤ 4)
    (by decide : 10 < 30) (by decide : 28 < 29) s
  exact check (t.lift (by omega))


/-- The endpoint tested in the finite calculation suffices for the
    complete pair-only height formula at all larger defective counts. -/
theorem pair_of_check (check : ¬ Metered fee 4 18 29 9 26)
    (le : b ≤ 18) (bd : b < 2*d) (dn : d < n) :
    Metered fee 4 b n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h :=
  Metered.exact_from_diagonal (r := 10) (by decide) (no_four_30 check) le (by omega) bd dn

/-- Population ranges needed for the same-path obstruction. -/
def Range (n d : Nat) : Prop :=
  10 ≤ d ∨ (n=26 ∧ d=8) ∨ (n=27 ∧ d=9) ∨ (n=29 ∧ d=9)

theorem lower_of_check (check : ¬ Metered fee 4 18 29 9 26) (range : Range n d)
    (dn : d < n) (s : Metered fee 4 18 n d h) :
    min (n-1) ((n+3*d)/2-1) ≤ h := by
  have diag : ¬ Metered fee 4 18 27 9 25 := fun t =>
    check (Metered.add_two (by decide : 2 ≤ 4) (by decide : 9 < 27)
      (by decide : 25+1 < 27) t)
  rcases range with hd | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (pair_of_check check (by decide : 18 ≤ 18) (by omega) dn).mp s
  · apply Nat.le_of_not_gt
    intro short
    have no : Metered fee 4 18 25 9 24 := Metered.individual (by decide)
    exact diag (Metered.pair (by decide) no (s.lift (by omega)))
  · exact Nat.le_of_not_gt fun short => diag (s.lift (by omega))
  · exact Nat.le_of_not_gt fun short => check (s.lift (by omega))

end HHW.Budget.FirstNegative
