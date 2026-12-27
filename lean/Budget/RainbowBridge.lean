import Budget.RainbowBudget

/-! # Structural hypotheses for simultaneous equality in the two graph bounds -/

namespace HHW.ExactPairs.Rainbow

/-- In a terminal group that contains nonadjacent representatives of
    two earlier cliques, at most one earlier label remains. Each
    representative has an earlier clique mate in the terminal good set. -/
def Merge (G : Graph.Edges) (L A : Labels) (C : Groups) (H : Labels) :=
  ∀ u ∈ H, u ∈ C.flatten → ∀ v ∈ H, v ∈ C.flatten → u ≠ v →
    v ∉ Graph.neighbours u G →
    (H.filter (fun z => decide (z ∈ L))).length ≤ 1 ∧
      ∃ e ∈ A, e ∈ C.flatten ∧ e ∈ Graph.neighbours u G

/-- The elementary properties needed of the first family of cliques.
    No upper bound on the number of contacts is assumed here. -/
structure Initial (G : Graph.Edges) (L : Labels) (C : Groups) : Prop where
  clean : (L++C.flatten).Nodup
  many : ∀ I ∈ C, 2 ≤ I.length
  loopless : Graph.Loopless G
  labels : Graph.Independent G L
  apart : ∀ H ∈ C, ∀ D ∈ C, H ≠ D →
    ∀ u ∈ H, ∀ v ∈ D, v ∉ Graph.neighbours u G

theorem Scene.initial {G : Graph.Edges} {N : Neighbors} {L : Labels} {C : Groups}
    (s : Scene G N L C) : Initial G L C :=
  ⟨s.data.clean,s.data.many,s.loopless,s.labels,s.apart⟩

theorem Initial.nodup {G : Graph.Edges} {L : Labels} {C : Groups}
    (s : Initial G L C) : C.Nodup := by
  have cert : Data (fun _ => [0]) L C := ⟨s.clean,s.many,fun _ _ => .inl ⟨0,rfl⟩⟩
  exact cert.nodup

/-- Both graphs live on the same original labels. The first graph
    determines a private budget. Its critical edge is in the second. -/
structure Transition (n g : Nat) where
  G : Graph.Edges
  K : Graph.Edges
  M : Neighbors
  L : Labels
  A : Labels
  C : Groups
  B : Groups
  x : Nat
  y : Nat
  early : Initial G L C
  late : Scene K M A B
  first : L++C.flatten ⊆ List.range n
  last : A++B.flatten ⊆ List.range n
  retain : A ⊆ L++C.flatten
  cover : L++C.flatten ⊆ A++B.flatten
  firstLabels : L.length=g+1
  firstColors : C.length=g
  lastLabels : A.length=g
  lastColors : B.length+1=g
  cap : ∀ H ∈ B, Merge G L A C H
  pair : ∀ v ∈ B.flatten, (M v).length=2
  complete : ∀ H ∈ C, ∀ u ∈ H, ∀ v ∈ H, u ≠ v → v ∈ Graph.neighbours u G
  old : ∀ u v, v ∈ Graph.neighbours u G → v ∈ Graph.neighbours u K
  edge : y ∈ Graph.neighbours x K
  forced : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Graph.Independent G W →
    g+1 ≤ W.length → W.length=g+1 ∧ x ∈ W ∧ y ∈ W
  unique : ∀ W : Labels, W.Nodup → W ⊆ List.range n → Graph.Independent K W →
    g ≤ W.length → W ⊆ A

end HHW.ExactPairs.Rainbow
