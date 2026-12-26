import Lower

/- Standalone audit of the three exported statements and their dependencies.
   The additional cases check duplicate image labels, an out-of-range
   reference, and an attempt to expand a non-isolated pair. -/
open HHW HHW.Lower
set_option maxRecDepth 8192
set_option Elab.async false
#check notSolvable_27_9_24
#check notSolvable_27_10_25
#check notSolvable_26_8_22
#print axioms Kernel.verified
#print axioms checked
#print axioms notSolvable_27_9_24
#print axioms notSolvable_27_10_25
#print axioms notSolvable_26_8_22

example : ¬ HHW.Solvable 27 9 24 := notSolvable_27_9_24
example : ¬ HHW.Solvable 27 10 25 := notSolvable_27_10_25
example : ¬ HHW.Solvable 26 8 22 := notSolvable_26_8_22
example : Kernel.check [] ⟨⟨2,1,1,[]⟩,[]⟩ = false := by decide +kernel
example : Kernel.check [] ⟨⟨3,1,1,[]⟩,[]⟩ = true := by decide +kernel
example : Kernel.check [] ⟨⟨1,1,0,[]⟩,[]⟩ = false := by decide +kernel
example : Kernel.checkWitness ⟨false, [2], 0, [], 0⟩ [⟨2,1,0,[]⟩] 0 [0,1,2] 1 [] =
    false := by decide +kernel
example : Kernel.checkWitness ⟨false, [2], 0, [], 32⟩ [⟨2,1,0,[]⟩] 0 [0,1,2] 1 [] =
    true := by decide +kernel
example : Kernel.checkWitness ⟨false, [2], 1, [], 32⟩ [⟨2,1,0,[]⟩] 0 [0,1,2] 1 [] =
    false := by decide +kernel
example : expandOne ⟨3,1,0,[[0,1]]⟩ 1 = none := by decide +kernel
example : expandOne ⟨3,1,0,[[0,1]]⟩ 3 = some ⟨4,2,1,[[3,2],[0,1]]⟩ := by decide +kernel
example : certificate.length = 696 := by decide +kernel
example : (certificate.map fun e => e.rules.length).sum = 1731 := by decide +kernel
