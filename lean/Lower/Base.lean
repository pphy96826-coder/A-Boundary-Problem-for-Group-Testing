import Model

namespace HHW.Lower

/-- Candidates and queries are finite lists of item labels. -/
def Touch (q X : List Nat) : Prop := ∃ a, a ∈ X ∧ a ∈ q

def Valid (U : List Nat) (d : Nat) (R : List (List Nat)) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length = d ∧ ∀ p ∈ R, Touch p X

/-- Independent of the representation of a set as a list. -/
inductive Tree : Nat → (List Nat → Prop) → Prop where
  | leaf {h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : Tree h P
  | ask {h : Nat} {P : List Nat → Prop} (q : List Nat)
      (no : Tree h (fun X => P X ∧ ¬ Touch q X))
      (yes : Tree h (fun X => P X ∧ Touch q X)) : Tree (h+1) P

def Solve (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Prop :=
  Tree h (Valid U d R)

def avoid (U q : List Nat) : List Nat := U.filter (fun x => x ∉ q)

def Split (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (q : List Nat) : Prop :=
  Solve h (avoid U q) d R ∧ Solve h U d (q :: R)

def Canon (U : List Nat) (R : List (List Nat)) (q : List Nat) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a < b → (∀ p ∈ R, a ∈ p ↔ b ∈ p) → b ∈ q → a ∈ q

theorem Tree.mono {h : Nat} {P Q : List Nat → Prop} (t : Tree h P)
    (sub : ∀ X, Q X → P X) : Tree h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q _ _ ih₀ ih₁ =>
    exact .ask q (ih₀ (fun X hx => ⟨sub X hx.1, hx.2⟩))
      (ih₁ (fun X hx => ⟨sub X hx.1, hx.2⟩))

end HHW.Lower
