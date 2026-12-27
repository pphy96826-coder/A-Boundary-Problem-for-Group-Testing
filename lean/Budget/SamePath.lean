import Budget.MarkedTrace

/-!
# Positive and negative large tests on a common feasible path

This file proves the general conversion from a scalar path obstruction
to two counts on one input.  It does not assert the finite obstruction.
-/

namespace HHW.Budget.SamePath

variable {n r k h w : Nat} {P : List Bool → Prop} {xs : List Bool}

/-- Number of negative tests of size at least k. -/
def negatives (k : Nat) : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, x =>
      if poolOr p.items x then negatives k yes x
      else negatives k no x + tick k (p.items.count true)

/-- Maximum pool size along this input, with no constraint elsewhere. -/
def width : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, x =>
      max (p.items.count true) (if poolOr p.items x then width yes x else width no x)

/-- Pay once per qualifying positive answer and once for the first
    qualifying negative answer, if there is one. -/
def cost (k : Nat) (t : ORTree n) (x : List Bool) : Nat :=
  positives k t x + min 1 (negatives k t x)

theorem count_large (t : ORTree n) (x : List Bool) :
    large t x = positives 3 t x + negatives 3 t x := by
  induction t with
  | leaf => rfl
  | ask p no yes hn hy =>
    have ht : charge p = tick 3 (p.items.count true) := by
      unfold charge tick
      split <;> split <;> omega
    cases eq : poolOr p.items x <;>
      simp [large, positives, negatives, eq, ht, hn, hy] <;> omega

theorem cost_iff (t : ORTree n) (x : List Bool) :
    r + 1 ≤ cost 3 t x ↔ r ≤ positives 3 t x ∧ r + 1 ≤ large t x := by
  rw [cost, count_large]
  omega

/-- At the last required positive test, change to a feasible negative
    answer. This may produce a different input. -/
theorem switch (t : ORTree n) (pr : t.Pruned P) (hx : P xs)
    (hp : r + 1 ≤ positives k t xs) :
    ∃ ys, P ys ∧ r ≤ positives k t ys ∧ 1 ≤ negatives k t ys := by
  induction t generalizing P r with
  | leaf => simp [positives] at hp
  | ask p no yes hn hy =>
    obtain ⟨neg, _, pn, py⟩ := pr
    cases eq : poolOr p.items xs with
    | false =>
      simp [positives, eq] at hp
      obtain ⟨ys, ⟨mem, ans⟩, a, b⟩ := hn (r := r) pn ⟨hx, eq⟩ (by omega)
      refine ⟨ys, mem, ?_, ?_⟩ <;> simp [positives, negatives, ans] <;> omega
    | true =>
      simp [positives, eq] at hp
      by_cases le : tick k (p.items.count true) ≤ r
      · obtain ⟨ys, ⟨mem, ans⟩, a, b⟩ :=
          hy (r := r - tick k (p.items.count true)) py ⟨hx, eq⟩ (by omega)
        refine ⟨ys, mem, ?_, ?_⟩ <;> simp [positives, negatives, ans] <;> omega
      · have ht : tick k (p.items.count true) ≤ 1 := by
          unfold tick
          split <;> omega
        obtain ⟨ys, mem, ans⟩ := neg
        refine ⟨ys, mem, ?_, ?_⟩ <;> simp [positives, negatives, ans] <;> omega

theorem joint_iff (t : ORTree n) (pr : t.Pruned P) :
    (∃ x, P x ∧ r+1 ≤ cost k t x) ↔
    ∃ x, P x ∧ r ≤ positives k t x ∧ 1 ≤ negatives k t x := by
  unfold cost
  constructor
  · rintro ⟨x, hx, hcost⟩
    by_cases enough : 1 ≤ negatives k t x
    · exact ⟨x, hx, by omega, enough⟩
    exact switch t pr hx (by omega : r+1 ≤ positives k t x)
  · rintro ⟨x, hx, hp, hn⟩
    exact ⟨x, hx, by omega⟩


private def below (k : Nat) (v t : ORTree n) (x : List Bool) : Prop :=
  v.eval x = t.eval x ∧ tests v x ≤ tests t x ∧ width v x ≤ width t x ∧
  positives k v x ≤ positives k t x ∧ negatives k v x ≤ negatives k t x

private theorem pruning (k : Nat) (t : ORTree n) (Q : List Bool → Prop) :
    ∃ v : ORTree n, v.Pruned Q ∧ ∀ x, Q x → below k v t x := by
  classical
  induction t generalizing Q with
  | leaf a l =>
    exact ⟨.leaf a l, trivial, fun _ _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, Nat.le_refl _⟩⟩
  | ask p no yes hn hy =>
    obtain ⟨u,pu,subu⟩ := hn (fun x => Q x ∧ poolOr p.items x = false)
    obtain ⟨v,pv,subv⟩ := hy (fun x => Q x ∧ poolOr p.items x = true)
    by_cases n0 : ∃ x, Q x ∧ poolOr p.items x = false
    · by_cases y0 : ∃ x, Q x ∧ poolOr p.items x = true
      · refine ⟨.ask p u v, ⟨n0, y0, pu, pv⟩, ?_⟩
        intro x hx
        cases eq : poolOr p.items x with
        | false =>
          obtain ⟨e, a, b, c, d⟩ := subu x ⟨hx, eq⟩
          simp [below, ORTree.eval, tests, width, positives, negatives, eq, e] <;> omega
        | true =>
          obtain ⟨e, a, b, c, d⟩ := subv x ⟨hx, eq⟩
          simp [below, ORTree.eval, tests, width, positives, negatives, eq, e] <;> omega
      · have eq : ∀ x, Q x → poolOr p.items x = false := by
          intro x hx
          cases e : poolOr p.items x
          · rfl
          · exact False.elim (y0 ⟨x, hx, e⟩)
        have exactQ : (fun x => Q x ∧ poolOr p.items x = false) = Q :=
          funext (fun x => propext ⟨And.left, fun hx => ⟨hx, eq x hx⟩⟩)
        refine ⟨u, exactQ ▸ pu, ?_⟩
        intro x hx
        obtain ⟨e, a, b, c, d⟩ := subu x ⟨hx, eq x hx⟩
        simp [below, ORTree.eval, tests, width, positives, negatives, eq x hx, e] <;> omega
    · have eq : ∀ x, Q x → poolOr p.items x = true := by
        intro x hx
        cases e : poolOr p.items x
        · exact False.elim (n0 ⟨x, hx, e⟩)
        · rfl
      have exactQ : (fun x => Q x ∧ poolOr p.items x = true) = Q :=
        funext (fun x => propext ⟨And.left, fun hx => ⟨hx, eq x hx⟩⟩)
      refine ⟨v, exactQ ▸ pv, ?_⟩
      intro x hx
      obtain ⟨e, a, b, c, d⟩ := subv x ⟨hx, eq x hx⟩
      simp [below, ORTree.eval, tests, width, positives, negatives, eq x hx, e] <;> omega

/-- Excluding a scalar budget on pruned trees forces a positive and a
    negative count on the same input, including in trees with padding. -/
theorem force
    (obstruction : ¬ ∃ v : ORTree n, v.Pruned P ∧
      ∀ x, P x → v.eval x = x ∧ tests v x ≤ h ∧ width v x ≤ w ∧ cost k v x ≤ r)
    (t : ORTree n)
    (ok : ∀ x, P x → t.eval x = x ∧ tests t x ≤ h ∧ width t x ≤ w) :
    ∃ x, P x ∧ r ≤ positives k t x ∧ 1 ≤ negatives k t x := by
  obtain ⟨v, pr, sub⟩ := pruning k t P
  have high : ∃ x, P x ∧ r+1 ≤ cost k v x := by
    apply Classical.byContradiction
    intro low
    apply obstruction
    refine ⟨v, pr, ?_⟩
    intro x hx
    obtain ⟨e, a, b, _, _⟩ := sub x hx
    obtain ⟨correct, steps, size⟩ := ok x hx
    have bad : ¬ r+1 ≤ cost k v x := fun hcost => low ⟨x, hx, hcost⟩
    exact ⟨e.trans correct, Nat.le_trans a steps, Nat.le_trans b size, by omega⟩
  obtain ⟨x, hx, pos, neg⟩ := (joint_iff v pr).mp high
  obtain ⟨_, _, _, a, b⟩ := sub x hx
  exact ⟨x, hx, Nat.le_trans pos a, Nat.le_trans neg b⟩

end HHW.Budget.SamePath
