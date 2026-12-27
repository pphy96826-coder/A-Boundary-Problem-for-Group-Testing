import Budget.TripleModel
import Budget.Triples
import Budget.JointGrowth

/-!
# A width-three saving on every even-good instance from twenty good items

The upper bound propagates from the certified diagonal instance with ten
defects. For the lower bound, width two is exactly the zero-charge model.
-/

namespace HHW.Budget

variable {w n d : Nat}

/-- Both charge bounds hold on the same width-three strategy. -/
theorem triple_region (range : 10 ≤ d ∨ d+20 ≤ n) :
    Joint 3 20 16 n d (min (n-1) ((n+3*d-1)/2-1)) :=
  Joint.region (j := 10) (by decide) (by decide) triple30 range

theorem triple_strict (hd : 1 ≤ d) (region : 3*d ≤ n)
    (enough : d+20 ≤ n) (even : (n-d)%2 = 0) :
    Joint 3 20 16 n d ((n+3*d)/2-2) ∧ ¬ Solvable 0 n d ((n+3*d)/2-2) := by
  refine ⟨(triple_region (.inr enough)).lift (by omega),?_⟩
  intro no
  have bound := (width_two_iff hd (by omega : d < n)).mp (WidthOnly.iff_zero.mpr no)
  omega

/-- For an even number of good items at least twenty and at least twice the
defect count, width three is necessary and sufficient to save a test. -/
theorem least_width_even (hd : 1 ≤ d) (region : 3*d ≤ n)
    (enough : d+20 ≤ n) (even : (n-d)%2 = 0) :
    WidthOnly w n d ((n+3*d)/2-2) ↔ 3 ≤ w := by
  obtain ⟨strategy,no⟩ := triple_strict hd region enough even
  constructor
  · intro t
    exact Nat.le_of_not_gt fun small => no (WidthOnly.iff_zero.mp (t.expand (by omega)))
  · exact fun large => strategy.width_only.expand large

theorem triple_diagonal (hd : 10 ≤ d) : Joint 3 20 16 (3*d) d (3*d-2) :=
  (triple_region (.inl hd)).lift (by omega)

theorem least_width_diagonal (hd : 10 ≤ d) :
    WidthOnly w (3*d) d (3*d-2) ↔ 3 ≤ w := by
  have iff := least_width_even (w := w) (d := d) (by omega) (Nat.le_refl _)
    (by omega) (by omega)
  rwa [show (3*d+3*d)/2-2 = 3*d-2 by omega] at iff

theorem least_width_shifted (hd : 9 ≤ d) :
    WidthOnly w (3*d+2) d (3*d-1) ↔ 3 ≤ w := by
  have iff := least_width_even (w := w) (d := d) (n := 3*d+2) (by omega) (by omega)
    (by omega) (by omega)
  rwa [show (3*d+2+3*d)/2-2 = 3*d-1 by omega] at iff

#print axioms triple_region
#print axioms triple_strict
#print axioms least_width_even
#print axioms triple_diagonal
#print axioms least_width_diagonal
#print axioms least_width_shifted

end HHW.Budget
