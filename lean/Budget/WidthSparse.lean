import Budget.WidthSparseUpper
import Budget.PositiveEight
import Leu

/-!
# Exact costs with pools of size at most three

For one through seven defectives no additional input is needed.
For eight defectives the only numerical input is the 26-item exclusion.
Both the total allowance and the positive allowance may be arbitrary.
-/

namespace HHW.Budget.WidthSparse

variable {d n b z h : Nat}

private theorem diagonal (hd : 1 ≤ d) (hi : d ≤ 8) :
    ¬ Capped 3 b (3*d) d (3*d-2) := by
  intro s
  have bound := M_le_iff.mpr s.forget.forget
  have val := (one_third_iff d hd).mpr hi
  omega

private theorem trim {m : Nat} (s : Capped 3 b n d h) (le : m ≤ n) :
    Capped 3 b m d h := by
  induction n with
  | zero =>
    rw [show m = 0 by omega]
    exact s
  | succ n ih =>
    by_cases e : m = n+1
    · rwa [e]
    exact ih s.down_n (by omega)

private theorem smallBudget (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) (bd : b < d)
    (s : Capped 3 b n d h) : pair n d ≤ h :=
  (Capped.exact_from_diagonal (by decide) (diagonal hd hi) (Nat.le_refl _) bd bd dn).mp s

private theorem fewPositive (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) (zd : z < d)
    (s : Joint 3 b z n d h) : pair n d ≤ h :=
  (Joint.exact_positive_from_diagonal (by decide)
    (fun t => diagonal hd hi t.toCapped) (Nat.le_refl _) zd zd dn).mp s

private theorem below (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) (small : n ≤ 3*d+1)
    (s : Capped 3 b n d h) : pair n d ≤ h := by
  by_cases lo : n ≤ 3*d
  · have exactM := (before_27 hd dn (by omega)).mpr lo
    have bound := M_le_iff.mpr s.forget.forget
    unfold pair
    omega
  · have bound := M_le_iff.mpr (trim (m := 3*d) s (by omega)).forget.forget
    have val := (one_third_iff d hd).mpr hi
    unfold pair
    omega

private theorem shifted (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (space : 3*d+2 ≤ n) (s : Capped 3 b n d h) :
    3*d ≤ h := by
  have t := trim (m := 3*d+2) s space
  by_cases small : d ≤ 7
  · have bound := M_le_iff.mpr t.forget.forget
    have eq := (Leu.shifted_iff d hd).mpr small
    omega
  · have e : d = 8 := by omega
    subst d
    exact Nat.le_of_not_lt fun lt => check rfl b (t.lift (by omega))

private theorem firstNegative (hd : 1 ≤ d) (dn : d < n) (s : Capped 3 b n d h) :
    ∃ c q k, q ≤ 3 ∧ c ≤ b ∧ (q ≤ 2 ∨ c < b) ∧ h = k+1 ∧ Capped 3 c (n-q) d k := by
  cases d with
  | zero => omega
  | succ d =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k,rfl,_⟩ := Capped.compressFull dn s
      obtain ⟨c,q,size,le,small,no,_⟩ := Capped.first dn s
      exact ⟨c,q,k,size,le,small,rfl,no⟩

/-- On a negative answer a triple removes at most three labels and consumes
    at least one unit of the total allowance. Smaller tests remove at most two. -/
theorem sparse_lower (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (space : 3*d+2 ≤ n) (s : Capped 3 b n d h) :
    6*d+n ≤ 3*h+4 ∧ (d ≤ b → 4*d+n ≤ 2*h+b+4) := by
  induction h using Nat.strongRecOn generalizing n b with
  | ind h ih =>
    by_cases near : n ≤ 3*d+4
    · have base := shifted check hd hi space s
      omega
    obtain ⟨c,q,k,size,le,small,eq,no⟩ := firstNegative hd (by omega) s
    have tail := ih k (by omega) (by omega : 3*d+2 ≤ n-q) no
    refine ⟨by omega, ?_⟩
    intro db
    by_cases enough : d ≤ c
    · have bound := tail.2 enough
      omega
    · have bound := smallBudget hd hi (by omega : d < n-q) (by omega) no
      unfold pair at bound
      omega

theorem joint_iff (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    Joint 3 b z n d h ↔ bill n d b z ≤ h := by
  constructor
  · intro s
    unfold bill
    split
    · by_cases bd : b < d
      · exact smallBudget hd hi dn bd s.toCapped
      exact fewPositive hd hi dn (by omega) s
    · by_cases sm : n ≤ 3*d+1
      · exact Nat.le_trans (Nat.min_le_left _ _) (below hd hi dn sm s.toCapped)
      obtain ⟨width,cost⟩ := sparse_lower check hd hi (by omega) s.toCapped
      have bound := cost (by omega)
      omega
  · exact fun le => (joint_bound hd dn).lift le

theorem joint_seven (hd : 1 ≤ d) (hi : d ≤ 7) (dn : d < n) :
    Joint 3 b z n d h ↔ bill n d b z ≤ h :=
  joint_iff (by omega) hd (by omega) dn

theorem exact_iff (check : d = 8 → ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    WidthOnly 3 n d h ↔ min (min (n-1) ((n+3*d)/2-1)) (2*d+(n-2)/3) ≤ h := by
  constructor
  · intro s
    have t := WidthOnly.iff_capped.mp s
    by_cases sm : n ≤ 3*d+1
    · exact Nat.le_trans (Nat.min_le_left _ _) (below hd hi dn sm t)
    have bound := (sparse_lower check hd hi (by omega) t).1
    omega
  · intro le
    by_cases pairs : min (n-1) ((n+3*d)/2-1) ≤ h
    · exact ((width_two_iff hd dn).mpr pairs).expand (by decide)
    exact (upper hd (by omega : 3*d+2 ≤ n)).width_only.lift (by omega)

theorem exact_of_check (check : ∀ b, ¬ Capped 3 b 26 8 23)
    (hd : 1 ≤ d) (hi : d ≤ 8) (dn : d < n) :
    WidthOnly 3 n d h ↔ min (min (n-1) ((n+3*d)/2-1)) (2*d+(n-2)/3) ≤ h :=
  exact_iff (fun _ => check) hd hi dn

theorem exact_seven (hd : 1 ≤ d) (hi : d ≤ 7) (dn : d < n) :
    WidthOnly 3 n d h ↔ min (min (n-1) ((n+3*d)/2-1)) (2*d+(n-2)/3) ≤ h :=
  exact_iff (by omega) hd (by omega) dn

#print axioms joint_iff
#print axioms joint_seven
#print axioms exact_of_check
#print axioms exact_seven

end HHW.Budget.WidthSparse
