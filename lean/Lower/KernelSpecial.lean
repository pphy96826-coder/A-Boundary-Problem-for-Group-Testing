import Lower.KernelCount

namespace HHW.Lower.Kernel

/-- Specialize inclusion-exclusion for the short lists used in the 27-item
    certificate. Calling the primitive natural-number operations directly
    and avoiding repeated list recursion speeds up kernel reduction. -/
private def off (u p : Nat) : Nat := Nat.xor u (Nat.land u p)
private def t0 (t u : Nat) : Nat :=
  Nat.mod (Nat.shiftRight t (Nat.mul (Nat.mod u 63) 32)) 4294967296
private def t1 (t u a : Nat) : Nat := Nat.sub (t0 t u) (t0 t (off u a))
private def t2 (t u a b : Nat) : Nat := Nat.sub (t1 t u b) (t1 t (off u a) b)
private def t3 (t u a b c : Nat) : Nat := Nat.sub (t2 t u b c) (t2 t (off u a) b c)
private def t4 (t u a b c d : Nat) : Nat := Nat.sub (t3 t u b c d) (t3 t (off u a) b c d)
private def t5 (t u a b c d e : Nat) : Nat := Nat.sub (t4 t u b c d e) (t4 t (off u a) b c d e)

def specialized (t u : Nat) : List Nat → Nat
  | [] => t0 t u
  | [a] => t1 t u a
  | [a,b] => t2 t u a b
  | [a,b,c] => t3 t u a b c
  | [a,b,c,d] => t4 t u a b c d
  | [a,b,c,d,e] => t5 t u a b c d e
  | ps => tally t u ps

theorem specialized_eq (t u : Nat) (ps : List Nat) : specialized t u ps = tally t u ps := by
  match ps with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_ => rfl

end HHW.Lower.Kernel
