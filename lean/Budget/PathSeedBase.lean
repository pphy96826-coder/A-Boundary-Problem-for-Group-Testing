import Budget.JointRules

/-!
# Initial positive triples and a positive path

The triples occupy labels 0,...,3k−1. The path starts at 0, then
runs through labels 3k,...,3k+m−1. New pools come first, matching
the order of the positive-branch proof rule.
-/

namespace HHW.Budget.PathSeed

def maskList (k m : Nat) :=
  ((List.range m).reverse.map (fun i => 2^(if i = 0 then 0 else 3*k+i-1) ||| 2^(3*k+i))) ++
  ((List.range k).reverse.map (fun i => 7*2^(3*i)))

end HHW.Budget.PathSeed
