import Budget.SmallEven
import Budget.TripleModel
import Budget.CapGrowth
import Leu

/-!
# When can a strategy beat singletons and pairs?

For an even number of good items and n ≥ 3d the answer is exact.
Width four always suffices for the first saving whenever one is
possible. Only two of these instances can require more than triples.
-/
namespace HHW.Budget.WidthEven

variable {w n d h : Nat}

def pairCost (n d : Nat) : Nat := min (n-1) ((n+3*d)/2-1)

private theorem unrestricted {w : Nat} (s : WidthOnly w n d h) : M n d ≤ h :=
  M_le_iff.mpr (WidthOnly.iff_capped.mp s).forget.forget

private theorem necessary (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0)
    (improves : M n d < pairCost n d) : 3*d+4 ≤ n ∨ d+18 ≤ n := by
  unfold pairCost at improves
  apply Classical.byContradiction; intro bad
  rcases (show n = 3*d ∨ n = 3*d+2 by omega) with rfl|rfl
  · have val := (one_third_iff d hd).mpr (by omega)
    omega
  · have val := (Leu.shifted_iff d hd).mpr (by omega)
    omega

theorem early (hd : 1 ≤ d) (small : d ≤ 7) (space : 3*d+4 ≤ n)
    (even : (n-d)%2 = 0) : WidthOnly 3 n d (pairCost n d-1) := by
  have s := Capped.extend (by decide : 2 ≤ 3) (by omega : d < 3*d+4) (by omega)
    (SmallEven.seed hd small) space
  exact s.width_only.lift (by unfold pairCost; omega)

/-- Every unrestricted improvement in the indicated range can already
    be witnessed at width four, if only one saved test is required. -/
theorem four_iff (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    WidthOnly 4 n d (pairCost n d-1) ↔ 3*d+4 ≤ n ∨ d+18 ≤ n := by
  constructor
  · intro s
    apply necessary hd region even
    have bound := unrestricted s
    unfold pairCost at *
    omega
  · intro enough
    by_cases g : d+18 ≤ n
    · exact (capped_even region g even).2.width_only.lift (by unfold pairCost; omega)
    · exact (early hd (by omega) (by omega) even).expand (by decide)

theorem improve_iff (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    M n d < pairCost n d ↔ 3*d+4 ≤ n ∨ d+18 ≤ n := by
  refine ⟨necessary hd region even,?_⟩
  intro enough
  have bound := unrestricted ((four_iff hd region even).mpr enough)
  unfold pairCost at *
  omega

/-- Equality with the pair cost survives at exactly fifteen points. -/
theorem pair_optimal_iff (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    M n d = pairCost n d ↔ (n=3*d ∧ d≤8) ∨ (n=3*d+2 ∧ d≤7) := by
  have cap : WidthOnly 2 n d (pairCost n d) :=
    (width_two_iff hd (by omega)).mpr (Nat.le_refl _)
  have bound := unrestricted cap
  have change := improve_iff hd region even
  omega

theorem plus_four (hd : 1 ≤ d) : M (3*d+4) d ≤ 3*d := by
  have result := (improve_iff hd (by omega : 3*d ≤ 3*d+4) (by omega)).mpr (.inl (by omega))
  unfold pairCost at result
  omega

/-- At every other point than the two exceptional ones, a bound on
    the first saving with triples follows from a single 29-item strategy. -/
theorem three_of_seed (seed : WidthOnly 3 29 9 26)
    (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0)
    (enough : 3*d+4 ≤ n ∨ d+20 ≤ n) :
    WidthOnly 3 n d (pairCost n d-1) := by
  by_cases g : d+20 ≤ n
  · have neg : Capped 3 26 28 10 27 := Capped.individual (by decide)
    have seed' : Capped 3 26 30 10 28 :=
      Capped.pair (by decide) neg (WidthOnly.iff_capped.mp seed)
    have t := Capped.region (j := 10) (d := d) (n := n) (by decide) (by decide) seed' (.inr g)
    exact t.width_only.lift (by unfold pairCost; omega)
  · exact early hd (by omega) (by omega) even

theorem width_iff_of_checks (seed : WidthOnly 3 29 9 26) (no : ¬WidthOnly 3 26 8 23)
    (hd : 1 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    WidthOnly w n d (pairCost n d-1) ↔
      3 ≤ w ∧ (3*d+4 ≤ n ∨ d+20 ≤ n ∨ (4 ≤ w ∧ d+18 ≤ n)) := by
  constructor
  · intro s
    have wide : 3 ≤ w := by
      apply Nat.le_of_not_gt
      intro sm
      have bound := (width_two_iff hd (by omega)).mp (s.expand (by omega))
      unfold pairCost at *
      omega
    refine ⟨wide,?_⟩
    have improve : M n d < pairCost n d := by
      have bound := unrestricted s
      unfold pairCost at *
      omega
    have enough := necessary hd region even improve
    apply Classical.byContradiction; intro bad
    have t := s.expand (by omega : w ≤ 3)
    rcases (show (n=26 ∧ d=8) ∨ (n=27 ∧ d=9) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no t
    · have c : Capped 3 25 27 9 25 := WidthOnly.iff_capped.mp t
      obtain ⟨k,e,tree⟩ := Capped.shortStep (by decide : 2 ≤ 3)
        (by decide : 9 < 27) (by decide : 25 < 26) c
      exact no (tree.width_only.lift (by omega))
  · rintro ⟨wide,enough⟩
    by_cases four : 4 ≤ w
    · exact ((four_iff hd region even).mpr (by omega)).expand four
    · exact (three_of_seed seed hd region even (by omega)).expand wide

#print axioms improve_iff
#print axioms pair_optimal_iff
#print axioms four_iff
#print axioms plus_four
#print axioms width_iff_of_checks
end HHW.Budget.WidthEven
