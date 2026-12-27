import Budget.ExtraFew
import Budget.ExtraPeriod

/-!
# Exact costs with one more large test than defectives

The main results in this namespace are `extra_tree_iff` for concrete
Boolean trees, `translation` for exact affine shifts of the optimum,
and `one_iff`, `two_iff`, `three_iff` for three explicit evaluations.
At three defectives a fixed intercept with one ceiling does not suffice.
-/

namespace HHW.Budget.Extra

variable {n h : Nat}

private theorem three_best (size : 1993 ≤ n)
    (hi : 9*n+145+(if n%62=1 then 2 else 0) ≤ 31*h)
    (lo : 31*h < 9*n+145+(if n%62=1 then 2 else 0)+31) : Best 3 n h := by
  refine ⟨(three_iff size).mpr hi,?_⟩
  intro k s
  have := (three_iff size).mp s
  omega

/-- A 62-item translation adds eighteen tests. Its two halves need
    not have the same increment. -/
theorem alternation (size : 1993 ≤ n) (residue : n%62=1) :
    ∃ h, Best 3 n h ∧ Best 3 (n+31) (h+8) ∧ Best 3 (n+62) (h+18) := by
  let h := (9*n+177)/31
  have a : (n+31)%62 ≠ 1 := by omega
  have b : (n+62)%62 = 1 := by omega
  refine ⟨h,three_best size ?_ ?_,three_best (by omega) ?_ ?_,three_best (by omega) ?_ ?_⟩ <;>
    unfold h <;> split <;> omega

/-- No eventual formula ceil((9n+c)/31) works for a fixed integer c. -/
theorem no_constant (c : Int) (n₀ : Nat) :
    ¬ ∀ n h : Nat, n₀ ≤ n → (Solvable 4 n 3 h ↔ 9*(n : Int)+c ≤ 31*(h : Int)) := by
  intro model
  obtain ⟨n,early,size,residue⟩ : ∃ n, n₀ ≤ n ∧ 1993 ≤ n ∧ n%62=1 :=
    ⟨62*(n₀+1993)+1,by omega,by omega,by omega⟩
  obtain ⟨h,f,g,_⟩ := alternation size residue
  have positive : 1 ≤ h := by
    have := (three_iff size).mp f.1
    omega
  have first := (model (n+31) (h+8) (by omega)).mp g.1
  have bad := f.2 (h-1) ((model n (h-1) early).mpr (by omega))
  omega

#print axioms alternation
#print axioms no_constant

end HHW.Budget.Extra
