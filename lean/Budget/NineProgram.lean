import Budget.NineRules

/-!
# A pathwise budget test for the existing strategy language

In addition to validity of the mask program, check each explicit test's
charge recursively. Terminal rules use no tests of size at least three.
-/

namespace HHW.Budget.Nine

open HHW.Upper (Code)

def safe (b w : Nat) : Code → Nat → Bool
  | .done, _ => true
  | .answer _, _ => true
  | .pin _ t, k => safe b w t k
  | .pair _ _ t, k => safe b w t k
  | .ask q no yes, k =>
    allowed b q k w && safe b w no (k-cost b q) && safe b w yes (k-cost b q)

def accept (b u d h k w : Nat) (ps : List Nat) (t : Code) : Bool :=
  Upper.run b t u d h ps && safe b w t k

theorem sound {b u d h k w : Nat} {ps : List Nat} (t : Code)
    (hw : 2 ≤ w) (ok : accept b u d h k w ps t = true) : goal b u d h k w ps := by
  induction t generalizing u d h k ps with
  | done => exact quick_sound hw (Bool.and_eq_true_iff.mp ok).1
  | answer a => exact answer_sound (ans := a) (Bool.and_eq_true_iff.mp ok).1
  | pin i t ih =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨⟨_,cond⟩,rest⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
      exact pinRule i cond (ih (Bool.and_eq_true_iff.mpr ⟨rest,charge⟩))
  | pair i j t ih =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases d with
    | zero => contradiction
    | succ d =>
      cases h with
      | zero => contradiction
      | succ h =>
        obtain ⟨⟨_,cond⟩,rest⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
        exact pairRule i j hw cond (ih (Bool.and_eq_true_iff.mpr ⟨rest,charge⟩))
  | ask q no yes left right =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases h with
    | zero => contradiction
    | succ h =>
      obtain ⟨⟨_,l⟩,r⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
      obtain ⟨⟨guard,cl⟩,cr⟩ := Bool.and_eq_true_iff.mp charge |>.imp_left Bool.and_eq_true_iff.mp
      exact splitRule q guard
        (left (Bool.and_eq_true_iff.mpr ⟨l,cl⟩))
        (right (Bool.and_eq_true_iff.mpr ⟨r,cr⟩))

end HHW.Budget.Nine
