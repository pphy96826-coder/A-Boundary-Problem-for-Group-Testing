import Budget.Concrete
import Budget.MarkedBase

/-!
# Counting several kinds of positive tests on one path

`Avoid h P x y z` is a tree of height at most h distinguishing P in
which no feasible path attains all three given counts. A positive answer
increments the first count, a positive pool of size at least two also
increments the second, and a positive pool of size at least three also
increments the third. Removing a known defective only suppresses queries
with forced answers and preserves impossibility of attaining the counts.
-/

namespace HHW.Budget

def tick (k m : Nat) : Nat := if k ≤ m then 1 else 0

/-- Number of positive answers on the path whose pools contain at least k items. -/
def positives {n : Nat} (k : Nat) : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, xs =>
      if poolOr p.items xs then positives k yes xs + tick k (p.items.count true)
      else positives k no xs

namespace Marked

open Lower (Touch Valid)
open Bridge (idx vec idx_len vec_len idx_vec pool_vec)

inductive Avoid : Nat → (List Nat → Prop) → Nat → Nat → Nat → Prop where
  | leaf {h x y z : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y)
      (few : ∀ X, P X → 0 < x ∨ 0 < y ∨ 0 < z) : Avoid h P x y z
  | ask {h x y z : Nat} {P : List Nat → Prop} (q : List Nat)
      (no : Avoid h (fun X => P X ∧ ¬ Touch q X) x y z)
      (yes : Avoid h (fun X => P X ∧ Touch q X)
        (x-1) (y-tick 2 q.length) (z-tick 3 q.length)) :
      Avoid (h+1) P x y z

variable {a n h k x y z x' y' z' : Nat} {P Q : List Nat → Prop}

theorem Avoid.mono (t : Avoid h P x y z) (sub : ∀ X, Q X → P X) : Avoid h Q x y z := by
  induction t generalizing Q with
  | leaf one few =>
    exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
      (fun X hx => few X (sub X hx))
  | ask q _ _ no yes =>
    exact .ask q (no (fun X hx => ⟨sub X hx.1, hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1, hx.2⟩))

theorem Avoid.forget (t : Avoid h P x y z) : Lower.Tree h P := by
  induction t with
  | leaf one _ => exact .leaf one
  | ask q _ _ no yes => exact .ask q no yes

theorem Avoid.relax (t : Avoid h P x y z) (hk : h ≤ k)
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : Avoid k P x' y' z' := by
  induction t generalizing k x' y' z' with
  | leaf one few =>
    exact .leaf one (fun X hp => by have := few X hp; omega)
  | ask q _ _ no yes =>
    cases k with
    | zero => omega
    | succ k =>
      exact .ask q (no (by omega) hx hy hz)
        (yes (by omega) (by omega) (by omega) (by omega))

theorem Avoid.fix (t : Avoid h P x y z) (sub : ∀ X, Q X → P (a :: X)) :
    Avoid h Q x y z := by
  induction t generalizing Q with
  | leaf one few =>
    exact .leaf (fun X Y hx hy => (one _ _ (sub X hx) (sub Y hy)).cons_inv)
      (fun X hx => few _ (sub X hx))
  | ask q _ _ no yes =>
    by_cases hit : a ∈ q
    · have u := yes (Q := Q)
        (fun X hx => ⟨sub X hx, Lower.Pair.touch_cons.mpr (.inl hit)⟩)
      exact u.relax (by omega) (by omega) (by omega) (by omega)
    exact .ask q (no (fun X hx => ⟨sub X hx.1, fun h =>
      (Lower.Pair.touch_cons.mp h).elim hit hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1, Lower.Pair.touch_cons.mpr (.inr hx.2)⟩))

theorem Avoid.zero {X : List Nat} (t : Avoid h P 0 0 0) (hx : P X) : False := by
  induction h generalizing P with
  | zero =>
    cases t with
    | leaf _ few => have := few _ hx; omega
  | succ h ih =>
    cases t with
    | leaf _ few => have := few _ hx; omega
    | ask q no yes =>
      by_cases hit : Touch q X
      · apply ih (P := fun Y => P Y ∧ Touch q Y) _ ⟨hx, hit⟩
        simpa only [Nat.zero_sub] using yes
      · exact ih no ⟨hx, hit⟩

theorem replay (u : ORTree n) (valid : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (ok : ∀ X, P X → u.eval (vec n X) = vec n X ∧ tests u (vec n X) ≤ h ∧
      (positives 0 u (vec n X) < x ∨ positives 2 u (vec n X) < y ∨
        positives 3 u (vec n X) < z)) : Avoid h P x y z := by
  classical
  induction u generalizing P h x y z with
  | leaf ans _ =>
    refine .leaf ?_ (fun X hx => (ok X hx).2.2)
    intro X Y hx hy
    have eq : vec n X = vec n Y := (ok X hx).1.symm.trans (ok Y hy).1
    have px := idx_vec (valid X hx).1 (valid X hx).2
    rw [eq] at px
    exact px.symm.trans (idx_vec (valid Y hy).1 (valid Y hy).2)
  | ask p no yes ihNo ihYes =>
    cases h with
    | zero =>
      have empty : ∀ X, ¬ P X := by
        intro X hx
        have length := (ok X hx).2.1
        rw [tests] at length
        omega
      exact .leaf (fun X _ hx _ => False.elim (empty X hx))
        (fun X hx => False.elim (empty X hx))
    | succ h =>
      refine .ask (idx p.items) ?_ ?_
      · apply ihNo (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, miss⟩
        have e : poolOr p.items (vec n Y) = false :=
          Bool.eq_false_iff.mpr (mt (pool_vec (valid Y hy).2 p).mp miss)
        have o := ok Y hy
        simp only [ORTree.eval, tests, positives, e, Bool.false_eq_true, if_false] at o
        exact ⟨o.1, by omega, o.2.2⟩
      · apply ihYes (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, hit⟩
        have e := (pool_vec (valid Y hy).2 p).mpr hit
        have o := ok Y hy
        have unit : tick 0 (p.items.count true) = 1 := if_pos (Nat.zero_le _)
        simp only [ORTree.eval, tests, positives, e, if_true, unit] at o
        rw [idx_len]
        exact ⟨o.1, by omega, by omega⟩

end Marked

end HHW.Budget
