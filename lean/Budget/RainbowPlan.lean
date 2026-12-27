import Budget.RainbowHinge
import Budget.RainbowCostSplit
import Budget.RainbowOrdinary

/-! # The numerical consequences of a merged terminal clique -/

namespace HHW.ExactPairs.Rainbow.Terminal

variable {n g d q ρ w : Nat} {t : Frame n g} {M : Labels} {R : Groups}

def Frame.centerGap (t : Frame n g) (M : Labels) (q w : Nat) :=
  t.centerCost M+2*(q*(q+1))-2*((t.inside M).length+w)*q

structure Certified (s : Input t d q ρ) (M : Labels) (R : Groups) (w : Nat) : Prop where
  hinge : Hinge t M R
  central : Central t M w
  marks : t.ordinaryMarks R+w=t.Z.length
  charge : 2*((t.inside M).length+w)*q+t.centerGap M q w =
    t.centerCost M+2*(q*(q+1))
  cost : Cost q ρ 0 (t.inside M).length w (t.ordinaryDeficit R q) (t.ε R)
    (t.centerGap M q w) t.γ (s.r-t.b) (t.sizes R)

structure Split (s : Input t d q ρ) (M : Labels) (R : Groups)
    (I J : Labels) (B : Nat) : Prop where
  certified : Certified s M R 1
  full : M ⊆ t.Y
  part : (I++J).Perm M
  left : Near.Complete t.G I
  right : Near.Complete t.G J
  marked : ∀ i ∈ I, 1 ≤ Graph.degree t.G t.Z i
  bound : Stability.incidences t.G I J + (minus J (t.uncovered M)).length +
    t.ε R + t.γ + (s.r-t.b) ≤ B
  small : B < q/2
  ilen : B+2 ≤ I.length+1
  jlen : B+2 ≤ J.length
  ordinary : ∀ H ∈ R, B+q/2+1 ≤ u t.G t.Y t.Z H

end HHW.ExactPairs.Rainbow.Terminal
