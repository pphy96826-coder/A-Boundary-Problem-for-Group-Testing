import Lower.KernelChecker

namespace HHW.Boundary.Speed
open Lower Lower.Kernel

/- The eight fixed arities avoid recursive reductions in the inner loop.
   The general tally still handles any larger number of positive pools. -/
private def td (u q : Nat) : Nat := Nat.xor u (Nat.land u q)
private def t0 (t u : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul (Nat.mod u 63) 32)) 4294967296
private def t1 (t u p0 : Nat) : Nat := Nat.sub (t0 t u ) (t0 t (td u p0) )
private def t2 (t u p0 p1 : Nat) : Nat := Nat.sub (t1 t u p1) (t1 t (td u p0) p1)
private def t3 (t u p0 p1 p2 : Nat) : Nat := Nat.sub (t2 t u p1 p2) (t2 t (td u p0) p1 p2)
private def t4 (t u p0 p1 p2 p3 : Nat) : Nat := Nat.sub (t3 t u p1 p2 p3) (t3 t (td u p0) p1 p2 p3)
private def t5 (t u p0 p1 p2 p3 p4 : Nat) : Nat := Nat.sub (t4 t u p1 p2 p3 p4) (t4 t (td u p0) p1 p2 p3 p4)
private def t6 (t u p0 p1 p2 p3 p4 p5 : Nat) : Nat := Nat.sub (t5 t u p1 p2 p3 p4 p5) (t5 t (td u p0) p1 p2 p3 p4 p5)
private def t7 (t u p0 p1 p2 p3 p4 p5 p6 : Nat) : Nat := Nat.sub (t6 t u p1 p2 p3 p4 p5 p6) (t6 t (td u p0) p1 p2 p3 p4 p5 p6)
private def t8 (t u p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : Nat := Nat.sub (t7 t u p1 p2 p3 p4 p5 p6 p7) (t7 t (td u p0) p1 p2 p3 p4 p5 p6 p7)

def fastTally (t u : Nat) : List Nat → Nat
  | [] => t0 t u
  | [p0] => t1 t u p0
  | [p0, p1] => t2 t u p0 p1
  | [p0, p1, p2] => t3 t u p0 p1 p2
  | [p0, p1, p2, p3] => t4 t u p0 p1 p2 p3
  | [p0, p1, p2, p3, p4] => t5 t u p0 p1 p2 p3 p4
  | [p0, p1, p2, p3, p4, p5] => t6 t u p0 p1 p2 p3 p4 p5
  | [p0, p1, p2, p3, p4, p5, p6] => t7 t u p0 p1 p2 p3 p4 p5 p6
  | [p0, p1, p2, p3, p4, p5, p6, p7] => t8 t u p0 p1 p2 p3 p4 p5 p6 p7
  | ps => tally t u ps

theorem fastTally_eq (t u : Nat) (ps : List Nat) : fastTally t u ps = tally t u ps := by
  unfold fastTally
  split <;> rfl

end HHW.Boundary.Speed
