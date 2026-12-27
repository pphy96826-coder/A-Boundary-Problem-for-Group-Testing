import StretchCore
import Odd9
import Odd8

namespace HHW.Stretch

set_option Elab.async false
set_option maxHeartbeats 2400000

theorem marked_27_8_4 : ¬ Marked 27 8 4 19 := Scale.Odd9.u288.fact

theorem marked_27_8_3 : ¬ Marked 27 8 3 20 := Scale.Odd8.u662.fact

theorem marked_27_8_2 : ¬ Marked 27 8 2 21 := Scale.Odd30.u387.fact

theorem marked_27_8_1 : ¬ Marked 27 8 1 22 := by
  intro t
  apply Scale.Odd30.u386.fact
  exact Lower.renameOK_sound (f := fun i => (0x204069961759551349140f38d30b289207185103 >>> (6*i)) % 64)
    (by decide +kernel) t

theorem marked_27_8_0 : ¬ Marked 27 8 0 23 := Scale.Odd30.u385.fact

theorem marked_27_9_6 : ¬ Marked 27 9 6 19 := Scale.Odd9.u746.fact

theorem marked_27_9_5 : ¬ Marked 27 9 5 20 := by
  intro t
  apply Scale.Odd9.u747.fact
  exact Lower.renameOK_sound (f := fun i => (0xe34c2ca25a6585d65544d24503c81c61440c2040 >>> (6*i)) % 64)
    (by decide +kernel) t

theorem marked_30_9_5 : ¬ Marked 30 9 5 21 := Scale.Odd9.u947.fact

theorem marked_30_9_4 : ¬ Marked 30 9 4 22 := Scale.Odd9.u948.fact

theorem marked_30_9_3 : ¬ Marked 30 9 3 23 := Scale.Odd9.u949.fact

theorem marked_30_9_2 : ¬ Marked 30 9 2 24 := by
  intro t
  apply Scale.Odd9.u950.fact
  exact Lower.renameOK_sound (f := fun i => (0x1440c204075c6da6585d65544d24503ce34c2ca2481c6 >>> (6*i)) % 64)
    (by decide +kernel) t

theorem marked_30_9_1 : ¬ Marked 30 9 1 25 := by
  intro t
  apply Scale.Odd9.u951.fact
  exact Lower.renameOK_sound (f := fun i => (0x8101d71b69961759551349140f38d30b289207185103 >>> (6*i)) % 64)
    (by decide +kernel) t

theorem marked_30_9_0 : ¬ Marked 30 9 0 26 := Scale.Odd9.u952.fact

theorem block_27_8_0_4 {n k : Nat} (lo : 27 ≤ n) (hi : n ≤ 29)
    (left : 0 ≤ k) (right : k ≤ 4) : MarkedExact n 8 k (24-k) := by
  apply marked_block (r := 1) (by decide) (by omega) _ lo hi
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact marked_27_8_0
  · exact marked_27_8_1
  · exact marked_27_8_2
  · exact marked_27_8_3
  · exact marked_27_8_4

#print axioms block_27_8_0_4

theorem block_30_9_0_5 {n k : Nat} (lo : 30 ≤ n) (hi : n ≤ 32)
    (left : 0 ≤ k) (right : k ≤ 5) : MarkedExact n 9 k (27-k) := by
  apply marked_block (r := 1) (by decide) (by omega) _ lo hi
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact marked_30_9_0
  · exact marked_30_9_1
  · exact marked_30_9_2
  · exact marked_30_9_3
  · exact marked_30_9_4
  · exact marked_30_9_5

#print axioms block_30_9_0_5

theorem block_27_9_5_6 {n k : Nat} (lo : 27 ≤ n) (hi : n ≤ 29)
    (left : 5 ≤ k) (right : k ≤ 6) : MarkedExact n 9 k (26-k) := by
  apply marked_block (r := 0) (by decide) (by omega) _ lo hi
  rcases (show k = 5 ∨ k = 6 by omega) with rfl | rfl
  · exact marked_27_9_5
  · exact marked_27_9_6

#print axioms block_27_9_5_6

end HHW.Stretch
