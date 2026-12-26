import Monotone

/-!
# Adaptive group testing with a pathwise budget of large tests

The first index in `Tree b h` is a bound on the number of queries of length
at least three along a path. The second bounds the total number of queries.
Queries are lists of labels. Deleting repetitions and extraneous labels
never increases either bound. We may charge a small query or leave budget
unused. Empty branches can always be replaced by leaves.
-/

namespace HHW.Budget

open Lower (Touch Valid)

inductive Tree : Nat → Nat → (List Nat → Prop) → Prop where
  | leaf {b h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : Tree b h P
  | ask {b c h : Nat} {P : List Nat → Prop} (q : List Nat)
      (cost : c ≤ b) (small : q.length ≤ 2 ∨ c < b)
      (no : Tree c h (fun X => P X ∧ ¬ Touch q X))
      (yes : Tree c h (fun X => P X ∧ Touch q X)) : Tree b (h+1) P

def Solve (b h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Prop :=
  Tree b h (Valid U d R)

def Solvable (b n d h : Nat) : Prop :=
  Solve b h (List.range n) d []

/-- The individual-testing boundary for the given budget, specified by its
    last point of individual optimality and the first strict saving. -/
def Last (b n d : Nat) : Prop :=
  d < n ∧ ¬Solvable b n d (n-2) ∧ Solvable b (n+1) d (n-1)

variable {b c n d h k : Nat} {P Q : List Nat → Prop}

theorem Tree.mono (t : Tree b h P) (sub : ∀ X, Q X → P X) : Tree b h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q cost small _ _ ih₀ ih₁ =>
    exact .ask q cost small (ih₀ (fun X hx => ⟨sub X hx.1, hx.2⟩))
      (ih₁ (fun X hx => ⟨sub X hx.1, hx.2⟩))

theorem Tree.weaken (t : Tree b h P) (bc : b ≤ c) : Tree c h P := by
  cases t with
  | leaf one => exact .leaf one
  | ask q cost small no yes =>
    exact .ask q (Nat.le_trans cost bc) (small.imp_right (Nat.lt_of_lt_of_le · bc)) no yes

theorem Tree.lift (t : Tree b h P) (hk : h ≤ k) : Tree b k P := by
  induction t generalizing k with
  | leaf one => exact .leaf one
  | ask q cost small _ _ ih₀ ih₁ =>
    cases k with
    | zero => omega
    | succ k => exact .ask q cost small (ih₀ (by omega)) (ih₁ (by omega))

theorem Tree.forget (t : Tree b h P) : Lower.Tree h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q _ _ _ _ ih₀ ih₁ => exact .ask q ih₀ ih₁

theorem Solvable.weaken (s : Solvable b n d h) (bc : b ≤ c) : Solvable c n d h :=
  Tree.weaken s bc

theorem Solvable.lift (s : Solvable b n d h) (hk : h ≤ k) : Solvable b n d k :=
  Tree.lift s hk

theorem Solvable.forget (s : Solvable b n d h) : HHW.Solvable n d h :=
  Lower.toSolvable (Tree.forget s)

theorem down_n (s : Solvable b (n+1) d h) : Solvable b n d h := by
  apply Tree.mono s
  rintro X ⟨nd, sub, rest⟩
  refine ⟨nd, ?_, rest⟩
  intro i hi
  exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (sub hi)))

theorem one_good (s : Solvable b (n+1) n h) : n ≤ h :=
  HHW.one_good s.forget

end HHW.Budget
