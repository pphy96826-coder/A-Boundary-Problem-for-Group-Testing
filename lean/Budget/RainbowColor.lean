import Budget.RainbowPlan

/-! # A family of reduced colors at a single covered class -/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (neighbours)

variable {n g d q ρ : Nat} {t : Frame n g}

/-- The branch J₀ contains surviving intact representatives. A is the
    list of reduced ordinary colors. V consists of split representatives
    compatible even with the original intact color J. -/
structure Palette (s : Input t d q ρ) where
  H : Labels
  I : Labels
  J : Labels
  J₀ : Labels
  A : Groups
  V : Labels
  z : Nat
  f : Nat
  B : Nat
  few : B < q/2
  zmem : z ∈ t.Z
  zfresh : z ∉ I
  head : H=I ∨ H=z::I
  choose : V ⊆ I
  vclean : V.Nodup
  live : V ≠ []
  enough : I.length ≤ V.length+f
  intact : J₀ ⊆ J
  large : B+2 ≤ J.length
  ordinary : ∀ D ∈ A, q/2+1 ≤ D.length
  extra : z ∉ H → ∀ D ∈ A, q/2+2 ≤ D.length
  reduced : Scene t.G (contacts t.G t.L) t.L (H::J₀::A)
  restored : Scene t.G (contacts t.G t.L) t.L (J::A)
  colors : (H::J₀::A).length+1=t.L.length
  early : (H::J₀::A).flatten ⊆ t.Y
  original : (J::A).flatten ⊆ t.Y
  marked : ∀ y ∈ (H::J₀::A).flatten, y ∈ s.T → (contacts t.G t.L y).length=1
  margin : s.r+f ≤ count (contacts t.G t.L) (H::J₀::A)+B
  disjoint : Avoid I J
  safe : ∀ i ∈ V, ∀ j ∈ J, j ∉ neighbours i t.G
  single : ∀ i ∈ I, ∃ u ∈ t.P, contacts t.G t.L i=[u]
  both : ∀ j ∈ J, contacts t.G t.L j ⊆ t.P ∧ (contacts t.G t.L j).length=2
  side : ∀ j ∈ J, ∀ u ∈ contacts t.G t.L j, ∀ v ∈ contacts t.G t.L j,
    u ≠ v → (∀ i ∈ I, u ∉ contacts t.G t.L i) ∨ (∀ i ∈ I, v ∉ contacts t.G t.L i)
  matchP : ∀ u ∈ t.P, (∀ i ∈ I, u ∈ contacts t.G t.L i) →
    (∀ j ∈ J, u ∈ contacts t.G t.L j) ∨
    (∃ D ∈ A, (∀ y ∈ D, u ∈ contacts t.G t.L y) ∧
      ∀ y ∈ D, ∀ v ∈ contacts t.G t.L y, v ∉ contacts t.G t.L z)

end HHW.ExactPairs.Rainbow.Terminal
