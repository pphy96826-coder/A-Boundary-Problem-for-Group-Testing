import Budget.RainbowNearFormula
import Budget.RainbowStability

/-!
# Numerical data for the terminal criterion

The ordinary costs D₀ and the merged cost Eₘ count incidences.
The error terms ε, γ and σ count edges or deletions, with σ = r_* − b.
The entries of us are the augmented ordinary sizes, in any order.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

/-- U is the undoubled threshold, equal to floor(q²/4). -/
def U (q : Nat) := S (q+1) 2

/-- Doubled supporting-line gap at a two-part partition. -/
def J (q t : Nat) := 2*S t 2 + 2*(q*(q+1)) - 2*t*q

/-- Equations (2) and (3), the merged lower bound, and the size identity
    for the exceptional remainder r = 1. -/
structure Cost (q ρ a m w D₀ ε Eₘ γ σ : Nat) (us : List Nat) : Prop where
  hq : 2 ≤ q
  hr : ρ ≤ 1
  hm : m ≤ q+1
  hw : w ≤ 2
  penalty : D₀ = (us.map (fun u => Stability.offset u q)).sum
  rare : ρ = 1 → us.sum+(m+w) = us.length*q+q+a
  merged : J q (m+w) ≤ Eₘ
  cap : 2*a*q+D₀+2*ε+Eₘ+2*γ+2*σ+2 ≤ 2*(U q+ρ)

end HHW.ExactPairs.Rainbow.Terminal
