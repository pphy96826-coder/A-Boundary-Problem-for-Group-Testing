import Lower.Expand
import Lower.Root

namespace HHW.Lower

/-- The referenced row is `back` positions from the head of the history
    (zero is the immediately preceding row). The relabeling uses five bits
    per index. This representation places no restriction on the soundness
    theorem, since every proposed map is checked for injectivity. -/
structure Witness where
  positive : Bool
  query : List Nat
  back : Nat
  cuts : List Nat
  labels : Nat

def Witness.mapItem (w : Witness) (i : Nat) : Nat :=
  (w.labels >>> (5 * i)) % 32

def Witness.excludes (w : Witness) (lo hi : List Nat) : Bool :=
  if w.positive then decide (w.query ⊆ lo) else decide (hi ⊆ w.query)

def Witness.subproblem (w : Witness) (U : List Nat) (R : List (List Nat)) :
    List Nat × List (List Nat) :=
  if w.positive then (U, w.query :: R) else (avoid U w.query, R)

def Witness.check (w : Witness) (past : List Claim)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Bool :=
  match past[w.back]?.bind (fun s => expand s w.cuts) with
  | none => false
  | some t =>
    let problem := w.subproblem U R
    decide (t.h = h ∧ t.d = d) &&
      renameOK w.mapItem problem.1 problem.2 (List.range t.n) t.pools

def Proven (past : List Claim) : Prop := ∀ s ∈ past, s.Hard

variable {past : List Claim} {h d : Nat} {U q lo hi : List Nat}
    {R : List (List Nat)} {w : Witness}

/-- A successfully checked witness rules out the entire query interval. -/
theorem Witness.sound (hp : Proven past) (ok : w.check past h U d R = true)
    (blocked : w.excludes lo hi = true) (l : lo ⊆ q) (u : q ⊆ hi)
    (t : Split h U d R q) : False := by
  have branch : Solve h (w.subproblem U R).1 d (w.subproblem U R).2 := by
    unfold Witness.subproblem
    unfold Witness.excludes at blocked
    split at blocked
    · rename_i pos
      rw [if_pos pos]
      exact t.pos ((of_decide_eq_true blocked).trans l)
    · rename_i neg
      rw [if_neg neg]
      exact t.neg (u.trans (of_decide_eq_true blocked))
  unfold Witness.check at ok
  split at ok
  · contradiction
  · rename_i s eq
    obtain ⟨a, ref, hx⟩ := Option.bind_eq_some_iff.mp eq
    have hard := expand_sound (hp a (List.mem_of_getElem? ref)) hx
    obtain ⟨hd, check⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hd
    exact hard (renameOK_sound check branch)

end HHW.Lower
