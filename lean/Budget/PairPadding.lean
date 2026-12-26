import Budget.PairBase

/-!
After a good population member has been identified, a tree using only
singletons and pairs can be run by testing exactly two distinct members.
We first remove invalid, repeated and known good labels from each question.
An empty question is skipped, and a singleton uses the good member.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch)

variable {n g h : Nat} {P : List Nat → Prop}

private theorem normalize (hg : g < n)
    (valid : ∀ X, P X → X ⊆ List.range n) (good : ∀ X, P X → g ∉ X)
    (q : List Nat) (le : q.length ≤ 2) :
    (∀ X, P X → ¬ Touch q X) ∨
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ ∀ X, P X → (Touch q X ↔ Touch [a,b] X) := by
  let r := (List.range n).filter (fun i => decide (i ∈ q ∧ i ≠ g))
  have sub : r ⊆ q := fun _ hi => (of_decide_eq_true (List.mem_filter.mp hi).2).1
  have mem : ∀ i ∈ r, i < n ∧ i ≠ g := fun _ hi =>
    ⟨List.mem_range.mp (List.mem_filter.mp hi).1,
      (of_decide_eq_true (List.mem_filter.mp hi).2).2⟩
  have nd : r.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
  have size := Nat.le_trans (nd.length_le_of_subset sub) le
  have eq : ∀ X, P X → (Touch q X ↔ Touch r X) := by
    intro X hx
    constructor
    · rintro ⟨i, ix, iq⟩
      have ne : i ≠ g := fun e => good X hx (e ▸ ix)
      exact ⟨i, ix, List.mem_filter.mpr ⟨valid X hx ix, decide_eq_true ⟨iq, ne⟩⟩⟩
    · exact fun ⟨i,ix,ir⟩ => ⟨i,ix,sub ir⟩
  clear sub
  match r with
  | [] =>
    left
    intro X hx
    rw [eq X hx]
    simp [Touch]
  | [a] =>
    obtain ⟨ha, ne⟩ := mem a List.mem_cons_self
    refine .inr ⟨a,g,ha,hg,ne,?_⟩
    intro X hx
    rw [eq X hx, Lower.Pair.cons_touch, Lower.Pair.cons_touch]
    simp [Touch, good X hx]
  | [a,b] =>
    have ne : a ≠ b := by simpa using nd
    exact .inr ⟨a,b,(mem a (by simp)).1,(mem b (by simp)).1,ne,eq⟩
  | _ :: _ :: _ :: _ => simp at size

/-- Simulate every query physically using two distinct in-range items. -/
theorem padded (hg : g < n)
    (valid : ∀ X, P X → X ⊆ List.range n) (good : ∀ X, P X → g ∉ X)
    (t : Budget.Tree 0 h P) : Tree n h P := by
  generalize zero : 0 = c at t
  induction t with
  | leaf one => exact .leaf one
  | @ask b c h P q cost small _ _ no yes =>
    have cz : 0 = c := by omega
    have le := small.resolve_right (by omega)
    have tn := no (fun X hx => valid X hx.1) (fun X hx => good X hx.1) cz
    have ty := yes (fun X hx => valid X hx.1) (fun X hx => good X hx.1) cz
    rcases normalize hg valid good q le with miss | ⟨a,b',ha,hb,ne,eq⟩
    · exact (tn.mono (fun X hx => ⟨hx,miss X hx⟩)).lift (Nat.le_succ _)
    · refine .ask a b' ha hb ne ?_ ?_
      · exact tn.mono (fun X hx => ⟨hx.1,mt (eq X hx.1).mp hx.2⟩)
      · exact ty.mono (fun X hx => ⟨hx.1,(eq X hx.1).mpr hx.2⟩)

end HHW.ExactPairs
