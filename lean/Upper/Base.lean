import Concrete
import Propagation

namespace HHW.Upper

/-- The low b bits have this Hamming weight. -/
def wt : Nat → Nat → Nat
  | 0, _ => 0
  | b+1, x => x % 2 + wt b (x / 2)

def sub (x u : Nat) : Prop := (x &&& u) = x

def diff (u q : Nat) := u ^^^ (u &&& q)

def legal (b u d : Nat) (ps : List Nat) (x : Nat) : Prop :=
  x < 2^b ∧ sub x u ∧ wt b x = d ∧ ∀ p ∈ ps, hit p x = true

def goal (b u d h : Nat) (ps : List Nat) : Prop := Can h (legal b u d ps)

end HHW.Upper
