import Scale43.KInitial
import Scale43.KRoute
import Scale43.KIneq

namespace HHW.Scale.Weighted
open HHW.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem state_nd {h k d : Nat} {U : List Nat} {R : Pools} (t : State h k d U R) :
    U.Nodup := by
  obtain ⟨_,_,nd,_⟩ := t
  exact (List.nodup_append.mp nd).2.1

private theorem b_one (j h : Nat) :
    43 * (40^j * 2^(h+1)) + 74 * (40^j * 2^h) = 40^(j+1) * 2^(h+2) := by
  have a : 40^j * 2^(h+1) = 2 * (40^j * 2^h) := by
    rw [Nat.pow_succ]; ac_rfl
  have b : 40^(j+1) * 2^(h+2) = (40*2*2) * (40^j * 2^h) := by
    rw [Nat.pow_succ 40, Nat.pow_succ 2 (h+1), Nat.pow_succ 2 h]
    ac_rfl
  rw [a,b]
  omega

private theorem b_two (j h : Nat) :
    80 * (40^j * 2^(h+1)) = 40^(j+1) * 2^(h+2) := by
  rw [Nat.pow_succ 40, Nat.pow_succ 2 (h+1)]
  change (40*2) * _ = _
  ac_rfl

private theorem b_cross (j h : Nat) :
    3200 * (40^j * 2^(h+1)) = 40^(j+2) * 2^(h+2) := by
  rw [Nat.pow_succ 40 (j+1), Nat.pow_succ 40 j, Nat.pow_succ 2 (h+1)]
  change (40*40*2) * _ = _
  ac_rfl

/-- A synchronized tree with k independent positive triples has
    scaled weight at most 40^k times the leaf capacity. -/
theorem weighted_bound {h k d : Nat} {U : List Nat} {R : Pools} (t : State h k d U R) :
    score k (F U R) d ≤ 40^k * 2^h := by
  induction h using Nat.strongRecOn generalizing k d U R with
  | ind h ih =>
    by_cases low : h ≤ 1
    · have b := initial_bound t
      have u : 2^h ≤ 2 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) low
        simpa using this
      exact Nat.le_trans (score_small _ _ _ (Nat.le_trans b u)) (Nat.mul_le_mul_left _ b)
    obtain ⟨h,rfl⟩ : ∃ j, h = j+2 := ⟨h-2,by omega⟩
    cases d with
    | zero =>
      cases k with
      | zero => simpa only [score_zero,Nat.repeat.eq_1,Nat.pow_zero,Nat.one_mul] using initial_bound t
      | succ k => rw [score_no_items]; exact Nat.zero_le _
    | succ d =>
      cases next_step t with
      | external q no yes =>
        have l := ih _ (by omega) no
        have r := ih _ (by omega) yes
        rw [F_split U R q,score_add,Nat.pow_succ 2 (h+1),← Nat.mul_assoc]
        rw [Nat.mul_two]
        exact Nat.add_le_add l r
      | single j a b c q size nd sep no yes =>
        subst k
        have l := ih _ (by omega) no
        have r := ih _ (by omega) yes
        have away : Apart [c] R := by
          intro p hp x hx
          exact sep p (.tail _ hp) x (.tail _ (.tail _ hx))
        rw [F_free (state_nd no) away] at l
        rw [F_single nd sep] at r
        rw [F_split U R q,← b_one j h]
        exact Nat.le_trans (score_single _ _ _ _)
          (Nat.add_le_add (Nat.mul_le_mul_left _ r) (Nat.mul_le_mul_left _ l))
      | pair j a b c size nd sep yes =>
        subst k
        have r := ih _ (by omega) yes
        rw [F_pair nd sep] at r
        rw [← b_two j h]
        exact Nat.le_trans (score_pair _ _ _) (Nat.mul_le_mul_left _ r)
      | cross j a b c x y z size nd sep yes =>
        subst k
        have r := ih _ (by omega) yes
        rw [F_cross nd sep] at r
        rw [← b_cross j h]
        exact Nat.le_trans (score_cross _ _ _) (Nat.mul_le_mul_left _ r)

#print axioms weighted_bound
end HHW.Scale.Weighted
