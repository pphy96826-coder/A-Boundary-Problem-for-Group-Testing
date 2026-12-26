import Budget.PairRegions

/-!
# Coverage of the two balanced strategies

The thresholds are uniform in the number of groups. In particular, their
combination gives the joint bound for every d through twice the number of
good items, and at every density with g ≤ 11 or 14 ≤ g ≤ 17.
-/

namespace HHW.ExactPairs
open Balance (first second smallA smallB smallC)

variable {g d m p : Nat}

theorem graph_envelope (hg : 3 ≤ g) (hd : 1 ≤ d) (ok : g/2-1 ≤ graphCredit g d) :
    Exact (g+d) d (envelope g d) := by
  refine ⟨(graph_exact hg ok).1.lift ?_,fun h lt s =>
    Nat.not_le_of_gt lt (joint_bound (by omega) hd s)⟩
  unfold envelope
  omega

theorem shadow_envelope (hg : 3 ≤ g) (hd : 1 ≤ d) (ok : shadowCost g d ≤ g/2-1) :
    Exact (g+d) d (envelope g d) := by
  refine ⟨(shadow_exact hg hd ok).1.lift ?_,fun h lt s =>
    Nat.not_le_of_gt lt (joint_bound (by omega) hd s)⟩
  unfold envelope
  omega

private theorem large_slots (hm : 2 ≤ m) (many : m*p < d) :
    p+1 ≤ first d m ∧ p ≤ second d m ∧ (m*p+2 ≤ d → p+1 ≤ second d m) := by
  have e := Nat.div_add_mod d m
  have r := Nat.mod_lt d (by omega : 0 < m)
  have low : p < d/m+1 := Nat.lt_of_mul_lt_mul_left (by
    change m*p < m*(d/m+1)
    rw [Nat.mul_succ]
    omega)
  by_cases eq : p = d/m
  · subst p
    unfold first second
    split <;> split <;> omega
  unfold first second
  omega

/-- A threshold with two groups of size at least p+1. -/
theorem graph_threshold (hg : 3 ≤ g) (many : (g-1)*p+2 ≤ d)
    (ok : g/2-1 ≤ ((p+1)/2)*((p+2)/2) + p) :
    Exact (g+d) d (envelope g d) := by
  apply graph_envelope hg (by omega)
  obtain ⟨x,_,z⟩ := large_slots (by omega : 2 ≤ g-1) (by omega : (g-1)*p < d)
  have last := z many
  have e := Nat.mul_le_mul (by omega : (p+1)/2 ≤ first d (g-1)/2)
    (by omega : (p+2)/2 ≤ (first d (g-1)+1)/2)
  dsimp only [graphCredit]
  omega

/-- A threshold with one group of size at least p+1. -/
theorem graph_threshold_one (hg : 3 ≤ g) (many : (g-1)*p < d)
    (ok : g/2-1 ≤ ((p+1)/2)*((p+2)/2) + (p-1)) :
    Exact (g+d) d (envelope g d) := by
  apply graph_envelope hg (by omega)
  obtain ⟨x,z,_⟩ := large_slots (by omega : 2 ≤ g-1) many
  have e := Nat.mul_le_mul (by omega : (p+1)/2 ≤ first d (g-1)/2)
    (by omega : (p+2)/2 ≤ (first d (g-1)+1)/2)
  dsimp only [graphCredit]
  omega

private theorem small_slots (hd : 1 ≤ d) (few : d ≤ g*(p+1)) :
    smallA (d-1) g ≤ p ∧ smallB (d-1) g ≤ p+1 ∧ smallC (d-1) g ≤ p+1 ∧
      (d+1 ≤ g*(p+1) → smallB (d-1) g ≤ p) ∧
      (d+2 ≤ g*(p+1) → smallC (d-1) g ≤ p) := by
  have e := Nat.div_add_mod (d-1) g
  have hi : (d-1)/g < p+1 := Nat.lt_of_mul_lt_mul_left (by
    change g*((d-1)/g) < g*(p+1)
    omega)
  by_cases eq : (d-1)/g = p
  · rw [eq] at e
    unfold smallA smallB smallC
    rw [Nat.mul_succ]
    split <;> split <;> omega
  unfold smallA smallB smallC
  split <;> split <;> omega

/-- Sufficient when one of the g groups has size at most p. -/
theorem shadow_threshold_one (hg : 3 ≤ g) (hd : 1 ≤ d)
    (few : d ≤ g*(p+1)) (ok : (p+1)*(p+1) ≤ g/2-1) :
    Exact (g+d) d (envelope g d) := by
  apply shadow_envelope hg hd
  obtain ⟨a,b,c,_,_⟩ := small_slots hd few
  have e := Nat.mul_le_mul a b
  rw [Nat.add_mul,Nat.one_mul] at ok
  unfold shadowCost
  omega

/-- Sufficient when two of the g groups have size at most p. -/
theorem shadow_threshold_two (hg : 3 ≤ g) (hd : 1 ≤ d)
    (few : d+1 ≤ g*(p+1)) (ok : p*p+p+1 ≤ g/2-1) :
    Exact (g+d) d (envelope g d) := by
  apply shadow_envelope hg hd
  obtain ⟨a,_,c,b,_⟩ := small_slots hd (by omega : d ≤ g*(p+1))
  have e := Nat.mul_le_mul a (b few)
  unfold shadowCost
  omega

/-- Sufficient when three of the g groups have size at most p. -/
theorem shadow_threshold (hg : 3 ≤ g) (hd : 1 ≤ d)
    (few : d+2 ≤ g*(p+1)) (ok : p*p+p ≤ g/2-1) :
    Exact (g+d) d (envelope g d) := by
  apply shadow_envelope hg hd
  obtain ⟨a,_,_,b,c⟩ := small_slots hd (by omega : d ≤ g*(p+1))
  have e := Nat.mul_le_mul a (b (by omega))
  have f := c few
  unfold shadowCost
  omega

/-- The envelope holds at every density when 2 ≤ g ≤ 11. -/
theorem few_good (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g ≤ 11) :
    Exact (g+d) d (envelope g d) := by
  by_cases two : g = 2
  · refine ⟨?_,fun h lt s => Nat.not_le_of_gt lt (joint_bound hg hd s)⟩
    subst g
    unfold envelope
    exact (two_good_graph d).1.lift (by omega)
  by_cases low : d ≤ 2*g-1
  · exact through_two hg hd low
  exact graph_threshold (p:=2) (by omega) (by omega) (by omega)

/-- Includes d = 2g. -/
theorem twice (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : d ≤ 2*g) :
    Exact (g+d) d (envelope g d) := by
  by_cases small : g ≤ 11
  · exact few_good hg hd small
  exact shadow_threshold_one (p:=1) (by omega) hd (by omega) (by omega)

/-- A second range of g with no restriction on d. -/
theorem middle_good (hg : 14 ≤ g) (hd : 1 ≤ d) (hi : g ≤ 17) :
    Exact (g+d) d (envelope g d) := by
  by_cases small : d ≤ 3*g-2
  · exact shadow_threshold (p:=2) (by omega) hd (by omega) (by omega)
  exact graph_threshold (p:=3) (by omega) (by omega) (by omega)

/-- Thus no exception with at least two good items is possible up to n = 36. -/
theorem through_36 (hg : 2 ≤ g) (hd : 1 ≤ d) (hi : g+d ≤ 36) :
    Exact (g+d) d (envelope g d) := by
  by_cases small : g ≤ 11
  · exact few_good hg hd small
  exact twice hg hd (by omega)

#print axioms few_good
#print axioms twice
#print axioms middle_good
#print axioms through_36

end HHW.ExactPairs
