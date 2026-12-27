import Budget.FirstNegativeConcrete
import Budget.JointExact

/-!
# The sharp common-path criterion at width four

The finite premise refers only to honest inputs on a concrete 29-item
decision tree. Every implication from it is proved in the standard kernel.
The upper bounds and the middle interval are unconditional.
-/

namespace HHW.Budget.FirstNegative

open SamePath (negatives)
variable {n d h b r : Nat}

/-- The only extra lower-bound premise in this file. -/
def Endpoint : Prop :=
  ¬ ∃ t : ORTree 29, ∀ x, x.length = 29 → x.count true = 9 →
    t.eval x = x ∧ tests t x ≤ 26 ∧ SamePath.width t x ≤ 4 ∧ SamePath.cost 3 t x ≤ 9

theorem endpoint_iff : Endpoint ↔ ¬ Quota 4 18 29 9 26 := by
  unfold Endpoint
  rw [Quota.iff_exists_tree]
  simp only [show 18 = 2*9 by rfl, score_even]

theorem common_path (check : Endpoint) (range : Range n d) (dn : d < n)
    (short : h < min (n-1) ((n+3*d)/2-1)) (u : ORTree n)
    (ok : ∀ x, x.length = n → x.count true = d →
      u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4) :
    ∃ x, x.length = n ∧ x.count true = d ∧
      9 ≤ positives 3 u x ∧ 1 ≤ negatives 3 u x := by
  let P (x : List Bool) := x.length = n ∧ x.count true = d
  have blocked : ¬ ∃ v : ORTree n, v.Pruned P ∧
      ∀ x, P x → v.eval x = x ∧ tests v x ≤ h ∧ SamePath.width v x ≤ 4 ∧
        SamePath.cost 3 v x ≤ 9 := by
    rintro ⟨v,_,good⟩
    apply Nat.not_le_of_gt short
    apply lower_of_check (endpoint_iff.mp check) range dn
    refine Quota.iff_exists_tree.mpr ⟨v, ?_⟩
    intro x hn hd
    obtain ⟨eq, ht, hw, hs⟩ := good x ⟨hn, hd⟩
    exact ⟨eq, ht, hw, (score_even v x).mpr hs⟩
  obtain ⟨x,⟨hn,hd⟩,p,q⟩ := SamePath.force blocked u (fun x hx => ok x hx.1 hx.2)
  exact ⟨x,hn,hd,p,q⟩

/-- The unrestricted endpoint controls a whole band of ordered allowances.
At 19 units the positive-only cap is nine. -/
theorem Metered.middle {fee : Nat → Bool} (top : 3*r ≤ B r + 1) (enough : 19 ≤ b)
    (br : b < 2*r) (bd : b < 2*d) (dn : d < n) :
    Metered fee 4 b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h := by
  constructor
  · intro s
    obtain ⟨u,ok⟩ := Metered.iff_exists_tree.mp s
    apply Budget.positive_lower (z := b/2) top (by omega) (by omega) dn u
    intro x hx dx
    obtain ⟨eq, ht, _, sc⟩ := ok x hx dx
    unfold rating at sc
    exact ⟨eq, ht, by omega⟩
  · intro ht
    obtain ⟨u, hi, width, _, ok⟩ := Budget.joint_concrete (n := n) (d := d) (w := 4) (b := 10)
      (.inl (by omega)) (.inr ⟨rfl, rfl⟩)
    refine Metered.iff_exists_tree.mpr ⟨u, ?_⟩
    intro x hn hd
    obtain ⟨eq, _, bound⟩ := ok x hn hd
    exact ⟨eq, Nat.le_trans (tests_le_height u x) (Nat.le_trans hi ht),
      Nat.le_trans (path_width_le u x) width, by unfold rating; omega⟩

theorem middle (top : 3*r ≤ B r + 1) (enough : 19 ≤ b)
    (br : b < 2*r) (bd : b < 2*d) (dn : d < n) :
    Quota 4 b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  Metered.middle top enough br bd dn

theorem nineteen_through_twenty_seven (enough : 19 ≤ b)
    (br : b ≤ 27) (bd : b < 2*d) (dn : d < n) :
    Quota 4 b n d h ↔ min (n-1) ((n+3*d-1)/2-1) ≤ h :=
  middle (r := 14) (by rw [B_fourteen]; decide) enough (by omega) bd dn

/-- At even good counts on or above the diagonal, 19 is the precise
    ordered allowance for improving the singleton-and-pair height. -/
theorem Metered.exact_even {fee : Nat → Bool}
    (check : ¬ Metered fee 4 18 29 9 26) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Metered fee 4 b n d (min (n-1) ((n+3*d)/2-1) - 1) ↔ 19 ≤ b := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro few
    have low := lower_of_check check range dn
      (s.weaken (by omega : b ≤ 18))
    unfold Range at range
    omega
  · intro enough
    unfold Range at range
    obtain ⟨u, hi, width, _, ok⟩ := Budget.joint_concrete (n := n) (d := d) (w := 4) (b := 10)
      (by omega) (.inr ⟨rfl, rfl⟩)
    refine Metered.iff_exists_tree.mpr ⟨u, ?_⟩
    intro x hn hd
    obtain ⟨eq, _, bound⟩ := ok x hn hd
    refine ⟨eq, Nat.le_trans (tests_le_height u x) ?_,
      Nat.le_trans (path_width_le u x) width, ?_⟩
    · omega
    · unfold rating
      omega

theorem exact_even (check : Endpoint) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Quota 4 b n d (min (n-1) ((n+3*d)/2-1) - 1) ↔ 19 ≤ b :=
  Metered.exact_even (endpoint_iff.mp check) range dn size even

end HHW.Budget.FirstNegative
