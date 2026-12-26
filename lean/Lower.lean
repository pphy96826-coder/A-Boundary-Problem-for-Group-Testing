import Lower.Targets
import Lower.KernelProof

namespace HHW.Lower

/-- All three targets occur in the history verified by kernel computation. -/
theorem checked : Proven targets := by
  apply Kernel.requested Kernel.verified
  decide +kernel

theorem lower_bound {n d h : Nat}
    (hm : (⟨n, d, h, []⟩ : Claim) ∈ targets) : ¬ Solvable n d h :=
  fun t => checked _ hm (ofSolvable t)

theorem notSolvable_27_9_24 : ¬ Solvable 27 9 24 :=
  lower_bound (by decide)

theorem notSolvable_27_10_25 : ¬ Solvable 27 10 25 :=
  lower_bound (by decide)

theorem notSolvable_26_8_22 : ¬ Solvable 26 8 22 :=
  lower_bound (by decide)

end HHW.Lower
