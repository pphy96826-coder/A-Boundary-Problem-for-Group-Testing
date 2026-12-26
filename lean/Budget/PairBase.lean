import Budget.Upper

/-!
# Tests of exactly two distinct population members

The population size `n` is fixed for the entire tree. Both endpoints of
every test must be valid and different. A known good item may therefore
serve as an endpoint only if it lies in the original population.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch Valid)

inductive Tree (n : Nat) : Nat → (List Nat → Prop) → Prop where
  | leaf {h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : Tree n h P
  | ask {h : Nat} {P : List Nat → Prop}
      (a b : Nat) (ha : a < n) (hb : b < n) (ne : a ≠ b)
      (no : Tree n h (fun X => P X ∧ ¬ Touch [a,b] X))
      (yes : Tree n h (fun X => P X ∧ Touch [a,b] X)) : Tree n (h+1) P

def Solvable (n d h : Nat) : Prop :=
  Tree n h (Valid (List.range n) d [])

def Exact (n d h : Nat) : Prop :=
  Solvable n d h ∧ ∀ t < h, ¬ Solvable n d t

variable {n d h k : Nat} {P Q : List Nat → Prop}

theorem Tree.mono (t : Tree n h P) (sub : ∀ X, Q X → P X) : Tree n h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask a b ha hb ne _ _ no yes =>
    exact .ask a b ha hb ne (no (fun X hx => ⟨sub X hx.1, hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1, hx.2⟩))

theorem Tree.lift (t : Tree n h P) (hk : h ≤ k) : Tree n k P := by
  induction t generalizing k with
  | leaf one => exact .leaf one
  | ask a b ha hb ne _ _ no yes =>
    cases k with
    | zero => omega
    | succ k => exact .ask a b ha hb ne (no (by omega)) (yes (by omega))

theorem Tree.forget (t : Tree n h P) : Budget.Tree 0 h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask a b _ _ _ _ _ no yes =>
    exact .ask [a,b] (Nat.le_refl _) (.inl (by simp)) no yes

theorem Solvable.lift (t : Solvable n d h) (hk : h ≤ k) : Solvable n d k :=
  Tree.lift t hk

theorem Solvable.forget (s : Solvable n d h) : Budget.Solvable 0 n d h :=
  Tree.forget s

end HHW.ExactPairs
