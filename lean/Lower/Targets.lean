import Lower.Bridge
import Lower.Expand

namespace HHW.Lower

/-- The first two targets are the 27-item lower bounds. The certificate
    also yields the matching lower bound for the embedded 26-item case. -/
def targets : List Claim :=
  [⟨27, 9, 24, []⟩, ⟨27, 10, 25, []⟩, ⟨26, 8, 22, []⟩]

end HHW.Lower
