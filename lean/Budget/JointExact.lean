import Budget.JointGrowth
import Beyond.Fourteen

/-!
# Exact heights under simultaneous and positive-only limits

The lower bounds use the forced path with many positive answers, together
with a single unrestricted endpoint. The current numerical form uses
the independently verified endpoint at fourteen defects.
Thus the bound survives even if negative large tests are free.
-/

namespace HHW.Budget

variable {w b z r c n d h : Nat}

/-- A positive-answer limit below both defect counts gives a height lower bound.
There is no bound on the number or width of negative tests in this argument. -/
theorem positive_lower (top : 3*r ≤ B r + c) (zr : z < r) (zd : z < d)
    (dn : d < n) (u : ORTree n)
    (ok : ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z) :
    min (n-1) ((n+3*d-c)/2-1) ≤ h := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨xs,hn,hd,_,_,many⟩ := joint_path top dn (by omega : h+2 ≤ n)
    (by omega) u (fun xs hn hd => (ok xs hn hd).imp_right And.left)
  have few := (ok xs hn hd).2.2
  omega

namespace Joint

/-- A total limit also bounds the number of positive charges. -/
theorem limit (s : Joint w b z n d h) : Joint w b (min b z) n d h := by
  by_cases le : b ≤ z
  · rw [Nat.min_eq_left le]
    exact ofCapped s.toCapped (Nat.le_refl _)
  · rwa [Nat.min_eq_right (by omega)]

theorem lower (top : 3*r ≤ B r + c) (zr : min b z < r) (zd : min b z < d)
    (dn : d < n) (s : Joint w b z n d h) :
    min (n-1) ((n+3*d-c)/2-1) ≤ h := by
  obtain ⟨u,_,ok⟩ := iff_exists_tree.mp s.limit
  exact positive_lower top zr zd dn u (fun xs hn hd =>
    (ok xs hn hd).imp_right (fun a => a.imp_right And.right))

/-- Below the diagonal, a strict improvement needs r positive charges. -/
theorem left_of (top : 3*r ≤ B r + 1) (positive : 1 ≤ d) (dn : d < n) (lt : n < 3*d) (few : min b z < r)
    (s : Joint w b z n d h) : n-1 ≤ h := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨u,_,ok⟩ := iff_exists_tree.mp s.limit
  obtain ⟨_,xs,hn,hd,_,_,many⟩ := joint_path_of_offset top positive dn (by omega)
    (by omega : h+2 ≤ n)
    u (fun xs hn hd => (ok xs hn hd).imp_right And.left)
  have le := (ok xs hn hd).2.2.2
  omega

/-- The width and total bounds can be increased from either certified row. -/
theorem upper (range : 9 ≤ d ∨ d+18 ≤ n)
    (row : 5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b) (pos : 9 ≤ z) :
    Joint w b z n d (min (n-1) ((n+3*d-1)/2-1)) := by
  rcases row with ⟨hw,hb⟩ | ⟨hw,hb⟩
  · exact JointTree.expand (joint_region range).1 hb pos hw
  · exact JointTree.expand (joint_region range).2 hb pos hw

/-- The positive bound applies whenever either allowance is small enough. -/
theorem exact_of (top : 3*r ≤ B r + 1) (row : 5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b)
    (pos : 9 ≤ z) (few : min b z < r) (less : min b z < d) (dn : d < n) :
    Joint w b z n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  ⟨lower top few less dn,
   (upper (.inl (by omega)) row pos).lift⟩

/-- At the diagonal it suffices that d ≥ 9, even if both allowances are
at least d. Fixing one item good would otherwise beat the preceding case. -/
theorem diagonal_of (top : 3*r ≤ B r + 1) (row : 5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b)
    (pos : 9 ≤ z) (few : min b z < r) (hd : 9 ≤ d) :
    Joint w b z (3*d) d h ↔ 3*d-2 ≤ h := by
  constructor
  · intro s
    rw [show 3*d = 3*d-1+1 by omega] at s
    have le := left_of top (by omega) (by omega) (by omega) few s.down_n
    omega
  · intro le
    exact (upper (.inl hd) row pos).lift (by omega)

end Joint

/-- With only the positive charge limit, the height remains the same.
In particular, removing all width and total restrictions gives no advantage. -/
theorem positive_only_of (top : 3*r ≤ B r + 1) (pos : 9 ≤ z) (few : z < r) (zd : z < d) (dn : d < n) :
    (∃ u : ORTree n, ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z) ↔
    min (n-1) ((n+3*d-1)/2-1) ≤ h := by
  constructor
  · rintro ⟨u,ok⟩
    exact positive_lower top few zd dn u ok
  · intro le
    have s : Joint 4 10 z n d h :=
      (Joint.upper (.inl (by omega)) (.inr ⟨by decide,by decide⟩) pos).lift le
    obtain ⟨u,_,ok⟩ := Joint.iff_exists_tree.mp s
    exact ⟨u,fun xs hn hd => (ok xs hn hd).imp_right (fun a => a.imp_right And.right)⟩

/-- On the diagonal, nine allowed positive charges already attain the
best height possible with any positive allowance strictly below r. -/
theorem positive_diagonal_of (top : 3*r ≤ B r + 1) (pos : 9 ≤ z) (few : z < r) (hd : 9 ≤ d) :
    (∃ u : ORTree (3*d), ∀ xs, xs.length = 3*d → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z) ↔ 3*d-2 ≤ h := by
  constructor
  · rintro ⟨u,ok⟩
    have s : Joint (Joint.width u + 5) (h+9) z (3*d) d h := by
      apply Joint.iff_exists_tree.mpr
      refine ⟨u,by omega,?_⟩
      intro xs hn hx
      obtain ⟨eq,ht,charge⟩ := ok xs hn hx
      have bound := large_le_tests u xs
      exact ⟨eq,ht,by omega,charge⟩
    exact (Joint.diagonal_of top (.inl ⟨by omega,by omega⟩) pos (by omega) hd).mp s
  · intro le
    have s : Joint 4 10 z (3*d) d h :=
      (Joint.diagonal_of top (.inr ⟨by decide,by decide⟩) pos (by omega) hd).mpr le
    obtain ⟨u,_,ok⟩ := Joint.iff_exists_tree.mp s
    exact ⟨u,fun xs hn hx => (ok xs hn hx).imp_right (fun a => a.imp_right And.right)⟩

private theorem fourteen : 3*14 ≤ B 14+1 := by rw [B_fourteen]; decide

/-- Exact values when the smaller of the two charges is below d. -/
theorem Joint.exact_iff (row : 5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b)
    (pos : 9 ≤ z) (few : min b z ≤ 13) (less : min b z < d) (dn : d < n) :
    Joint w b z n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  Joint.exact_of fourteen row pos (by omega) less dn

theorem Joint.diagonal_iff (row : 5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b)
    (pos : 9 ≤ z) (few : min b z ≤ 13) (hd : 9 ≤ d) :
    Joint w b z (3*d) d h ↔ 3*d-2 ≤ h :=
  Joint.diagonal_of fourteen row pos (by omega) hd

/-- Positive-only budgets from 9 through 13 under the strict defect-count condition. -/
theorem positive_only_iff (pos : 9 ≤ z) (few : z ≤ 13) (zd : z < d) (dn : d < n) :
    (∃ u : ORTree n, ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z) ↔
    min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  positive_only_of fourteen pos (by omega) zd dn

theorem positive_diagonal_iff (pos : 9 ≤ z) (few : z ≤ 13) (hd : 9 ≤ d) :
    (∃ u : ORTree (3*d), ∀ xs, xs.length = 3*d → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z) ↔ 3*d-2 ≤ h :=
  positive_diagonal_of fourteen pos (by omega) hd

#print axioms Joint.exact_iff
#print axioms Joint.diagonal_iff
#print axioms positive_only_iff
#print axioms positive_diagonal_iff

end HHW.Budget
