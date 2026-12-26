import HHW
import Lower.Audit

/- Smoke tests for the strategy checker. The lower-bound tests, imported
   above, include invalid embeddings, references and pair expansions. -/
open HHW HHW.Upper
set_option Elab.async false
set_option maxRecDepth 8192

#print axioms HHW.Upper.sound
#print axioms HHW.Upper.seed
#print axioms HHW.exact27_concrete
#print axioms HHW.dStar_27
#print axioms HHW.recurrence

-- A correct split or forced answer succeeds.
example : run 2 (.ask 1 .done (.answer 1)) 3 1 1 [] = true := by decide +kernel
example : run 2 (.answer 1) 3 1 0 [1] = true := by decide +kernel
example : run 2 (.pair 0 1 .done) 3 1 1 [3] = true := by decide +kernel
-- Ambiguity, unsupported reductions and insufficient budgets fail.
example : run 2 (.answer 1) 3 1 0 [] = false := by decide +kernel
example : run 2 (.pin 0 .done) 3 1 1 [] = false := by decide +kernel
example : run 2 (.pin 0 .done) 3 0 0 [1] = false := by decide +kernel
example : run 3 (.pair 0 1 .done) 7 1 2 [6] = false := by decide +kernel
example : run 2 (.pair 0 1 .done) 3 1 0 [3] = false := by decide +kernel
example : run 2 (.ask 1 .done (.answer 1)) 3 1 0 [] = false := by decide +kernel
