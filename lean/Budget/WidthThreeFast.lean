import Budget.WidthThreeData
import Budget.EightFast

namespace HHW.Budget.WidthThree.Engine
open Lower Lower.Kernel
open Eight (Row Rule decode rules)
open Eight.Table (good good_sound quick quick_eq)
variable {W : Nat}

def test (W left right : Nat) (past : List Row) (ws : List Rule)
    (n d h b : Nat) (R P : List (List Nat)) : Bool :=
  let u := pack (List.range n)
  let f := quick d (R.map pack) (P.map pack)
  decide (n ≤ 27 ∧ (1 ≤ d ∧ d ≤ 8) ∧ P.length ≤ 8) && good P &&
    check W left right past ws ⟨b,n,d,h,R++P⟩ (fun q => f (diff u q)) (f u)

theorem test_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {n d h b : Nat} {R P : List (List Nat)} (hp : Proven W past)
    (ok : test W left right past ws n d h b R P = true) :
    Hard W b ⟨n,d,h,R++P⟩ := by
  unfold test at ok
  obtain ⟨params, yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨le, gd⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd, len⟩ := of_decide_eq_true le
  have hu := List.nodup_range (n := n)
  have size : (List.range n).length ≤ 27 := by simpa
  apply check_sound hp hn _ _ yes
  · intro q
    change quick d (R.map pack) (P.map pack) (diff (pack (List.range n)) (pack q)) = _
    rw [← pack_avoid]
    exact quick_eq _ _ (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ _) size)
      hd len (good_sound gd)
  · exact quick_eq _ _ hu size hd len (good_sound gd)

def fast (W m left right : Nat) (past : List Row) (ws : List Rule) (s : Row) : Bool :=
  let v := s.state
  test W left right past ws v.n v.d v.h s.budget (v.pools.take m) (v.pools.drop m)

theorem fast_sound {m left right : Nat} {past : List Row} {ws : List Rule} {s : Row}
    (hp : Proven W past) (ok : fast W m left right past ws s = true) : proved W s := by
  unfold fast at ok
  have good := test_sound hp ok
  rw [List.take_append_drop] at good
  exact good

theorem useFast {head : Nat} (m record l r : Nat) {codes : List Nat} (hp : Bundle W codes)
    (ok : fast W m l r (codes.map decode) (rules record) (decode head) = true) :
    Stamp W head := ⟨fast_sound hp.fact ok⟩

end HHW.Budget.WidthThree.Engine
