import Longer.ElevenRows.W910

namespace HHW.Longer
open Lower ElevenRows

theorem eleven : ¬ Solvable 31 10 28 :=
  fun t => w909.fact (ofSolvable t)

#print axioms eleven
end HHW.Longer
