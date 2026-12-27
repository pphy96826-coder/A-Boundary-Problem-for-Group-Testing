import Budget.RainbowNearFormula
import Budget.RainbowStability

/-!
# Ordinary terminal classes

The vertices of a terminal class H lying in Y form its earlier class.
If all of them meet Z, add one to its size. Count the remaining contacts
with Z as excess, one unit per edge.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph Stability

def mark (G : Graph.Edges) (Y Z H : Labels) : Nat :=
  if (meet H Y).all (fun v => decide (1 ≤ degree G Z v)) then 1 else 0

def u (G : Graph.Edges) (Y Z H : Labels) : Nat :=
  (meet H Y).length + mark G Y Z H

def eps (G : Graph.Edges) (Y Z H : Labels) : Nat :=
  incidences G (meet H Y) Z - (meet H Y).length * mark G Y Z H

def good (G : Graph.Edges) (Y Z H : Labels) : Labels :=
  (meet H Y).filter (fun i => decide (degree G Z i = mark G Y Z H))

def bad (G : Graph.Edges) (Y Z H : Labels) : Labels :=
  (meet H Y).filter (fun i => decide (degree G Z i ≠ mark G Y Z H))

end HHW.ExactPairs.Rainbow.Terminal
