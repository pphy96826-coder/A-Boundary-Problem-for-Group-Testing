import Budget.RainbowBudget

/-!
# Two graphs on one path in an exact-pair tree

G is the last positive prefix still admitting a cover of size d-1.
The next edge xy is carried all the way to the terminal graph K.
The subtree stored at G still solves all covers of size d.
-/

namespace HHW.ExactPairs.Rainbow

structure Critical (n d h : Nat) where
  G : Graph.Edges
  K : Graph.Edges
  x : Nat
  y : Nat
  rem : Nat
  early : G.length + rem ≤ h
  late : K.length ≤ h
  domG : Graph.Within (List.range n) G
  domK : Graph.Within (List.range n) K
  loopG : Graph.Loopless G
  loopK : Graph.Loopless K
  simpleG : ∀ v, (Graph.neighbours v G).Nodup
  simpleK : ∀ v, (Graph.neighbours v K).Nodup
  old : ∀ u v, v ∈ Graph.neighbours u G → v ∈ Graph.neighbours u K
  edge : y ∈ Graph.neighbours x K
  forced : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Graph.Independent G W →
    n-d+1 ≤ W.length → W.length=n-d+1 ∧ x ∈ W ∧ y ∈ W
  tree : Tree n rem (Shadow.Family n d G)
  coverG : ∃ X, Shadow.Family n (d-1) G X
  coverK : ∃ X, Shadow.Family n d K X ∧ ∀ Y, Shadow.Family n d K Y → X.Perm Y
  unique : ∀ X, Shadow.Family n d K X → ∀ W : Labels,
    W.Nodup → W ⊆ List.range n → Graph.Independent K W → n-d ≤ W.length →
    W ⊆ minus (List.range n) X

end HHW.ExactPairs.Rainbow
