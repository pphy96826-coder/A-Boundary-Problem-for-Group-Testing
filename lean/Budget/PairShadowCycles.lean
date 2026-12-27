import Budget.PairShadowCycleScan
import Budget.Formula

/-!
# The individual-testing boundary for disjoint five-cycles

For ℓ cycles write m = n - 2ℓ and k = d - 2ℓ. A tree with a strict
saving exists precisely when it exists at (m,k). This holds for
every budget b. For k > b the general budget formula gives the exact
cost on all instances.
-/

namespace HHW.Budget.Shadow.Cycles

variable {C : Cycle} {cs : List Cycle} {U : List Nat}
  {a b d e h j m k t : Nat}

/-- The upper bound ranges over the number of three-test outcomes. -/
def Sufficient (b h l m k : Nat) :=
  ∀ j, j ≤ l → k+2*j ≤ m → ∃ t, 2*l+j+t ≤ h ∧ Solvable b (m-2*j) k t

private theorem two_down (pos : 1 ≤ m) (fit : k ≤ m)
    (sol : Solvable b (m+2) (k+1) h) :
    ∃ t, h = t+2 ∧ Solvable b m k t := by
  by_cases short : h < m+1
  · obtain ⟨u,rfl,s⟩ := shortStep (n:=m+1) (d:=k) (by omega) short sol
    exact ⟨u,rfl,down_n s⟩
  · exact ⟨h-2,by omega,(individual b m k).lift (by omega)⟩

theorem upper (f : Fits U cs) (lo : 2*cs.length ≤ d) (hi : d ≤ U.length)
    (enough : Sufficient b h cs.length (U.length-2*cs.length) (d-2*cs.length)) :
    Can b h U d cs := by
  induction cs generalizing U d h with
  | nil =>
    obtain ⟨t,len,sol⟩ := enough 0 (by simp) (by simpa using hi)
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.sub_zero] at len sol
    exact Tree.mono ((Equal.full_iff f.nd).mpr (sol.lift len)) (fun _ m => m.1)
  | cons C cs ih =>
    rw [List.length_cons] at enough lo
    have room := f.length
    rw [List.length_cons] at room
    apply scan f
    intro V e u v p g shape size bad lo' hi'
    have tail (j : Nat) (bound : j ≤ cs.length)
        (fit : e-2*cs.length+2*j ≤ V.length-2*cs.length) :
        ∃ t, 2*cs.length+j+t+p ≤ h ∧ Solvable b (V.length-2*cs.length-2*j) (e-2*cs.length) t := by
      rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · obtain ⟨t,len,sol⟩ := enough j (by omega) (by omega)
        rw [show U.length-2*(cs.length+1)-2*j = V.length-2*cs.length-2*j by omega,
          show d-2*(cs.length+1) = e-2*cs.length by omega] at sol
        exact ⟨t,by omega,sol⟩
      · obtain ⟨t,len,sol⟩ := enough (j+1) (by omega) (by omega)
        rw [show U.length-2*(cs.length+1)-2*(j+1) = V.length-2*cs.length-2*j by omega,
          show d-2*(cs.length+1) = e-2*cs.length by omega] at sol
        exact ⟨t,by omega,sol⟩
      · obtain ⟨t,len,sol⟩ := enough j (by omega) (by omega)
        rw [show U.length-2*(cs.length+1)-2*j = V.length-2*cs.length-2*j+2 by omega,
          show d-2*(cs.length+1) = e-2*cs.length+1 by omega] at sol
        obtain ⟨w,eq,sub⟩ := two_down (by omega) (by omega) sol
        exact ⟨w,by omega,sub⟩
    have low := tail 0 (by omega) (by omega)
    obtain ⟨_,len,_⟩ := low
    refine ⟨by omega,ih g lo' hi' ?_⟩
    intro j bound fit
    obtain ⟨t,l,sol⟩ := tail j bound fit
    exact ⟨t,by omega,sol⟩

/-- The shadow bound is attained whenever the ordinary instance
    costs at least m-2 tests. -/
theorem near_top (f : Fits U cs) (lo : 2*cs.length ≤ d) (hi : d ≤ U.length)
    (near : U.length-2*cs.length-2 ≤ t)
    (sol : Solvable b (U.length-2*cs.length) (d-2*cs.length) t) :
    Can b (2*cs.length+t) U d cs := by
  apply upper f lo hi
  intro j bound fit
  cases j with
  | zero => exact ⟨t,by omega,by simpa using sol⟩
  | succ j =>
    have := f.length
    exact ⟨_,by omega,individual _ _ _⟩

/-- Saving a test on the cycle problem is equivalent to saving one
    on the ordinary problem obtained by dropping two labels and two
    defectives per cycle. -/
theorem boundary_iff (f : Fits U cs) (lo : 2*cs.length ≤ d) (lt : d < U.length) :
    Can b (U.length-2) U d cs ↔
      Solvable b (U.length-2*cs.length) (d-2*cs.length) (U.length-2*cs.length-2) := by
  constructor
  · intro sol
    exact (lower f lo lt sol).2.lift (by omega)
  · intro sol
    have t := near_top f lo (by omega) (Nat.le_refl _) sol
    have := f.length
    exact Tree.lift t (by omega)

/-- Exact cost at defect counts exceeding b+2ℓ, where ℓ is the
    number of cycles and b the per-path allowance for large queries. -/
theorem exact_iff (f : Fits U cs) (step : Last b a (b+1))
    (large : b+2*cs.length < d) (lt : d < U.length) :
    Can b h U d cs ↔
      min (U.length-1) ((U.length+3*d-(3*(b+1)-a))/2-1-2*cs.length) ≤ h := by
  have := f.length
  have bounds := step.bounds (by omega)
  constructor
  · intro sol
    obtain ⟨len,t⟩ := lower f (by omega) lt sol
    have := (step.exact_iff (by omega) (by omega)).mp t
    omega
  · intro top
    apply upper f (by omega) (by omega)
    intro j bound fit
    by_cases full : d-2*cs.length = U.length-2*cs.length-2*j
    · exact ⟨_,by omega,individual _ _ _⟩
    refine ⟨h-(2*cs.length+j),by omega,?_⟩
    apply (step.exact_iff (by omega) (by omega)).mpr
    omega

#print axioms upper
#print axioms near_top
#print axioms boundary_iff
#print axioms exact_iff

end HHW.Budget.Shadow.Cycles
