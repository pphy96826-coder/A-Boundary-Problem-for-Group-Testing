import Upper.Rules
import Upper.Leaf
import Upper.Cheap

namespace HHW.Upper

/-- Local strategy certificates. Only acceptance is used. -/
inductive Code where
  | done
  | answer (w : Nat)
  | pin (i : Nat) (t : Code)
  | pair (i j : Nat) (t : Code)
  | ask (q : Nat) (no yes : Code)

def quick (b u d h : Nat) : Bool :=
  decide (u < 2^b) && (d == 0 || decide (wt b u ≤ h+1) ||
    decide (wt b u + 3*d ≤ 2*h+3))

theorem quick_sound {b u d h : Nat} {ps : List Nat} (ok : quick b u d h = true) :
    goal b u d h ps := by
  simp only [quick, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact cheap ok.1 (by omega)

def run (b : Nat) : Code → Nat → Nat → Nat → List Nat → Bool
  | .done, u, d, h, _ => quick b u d h
  | .answer w, u, d, _, ps => unique b u d ps w
  | .pin i t, u, d, h, ps =>
    d != 0 && known u ps (2^i) &&
    run b t (diff u (2^i)) (d-1) h (keep ps (2^i))
  | .pair i j t, u, d, h, ps =>
    d != 0 && h != 0 && known u ps (2^i ||| 2^j) &&
    run b t (diff u (2^i)) (d-1) (h-1) (keep ps (2^i ||| 2^j))
  | .ask q no yes, u, d, h, ps =>
    h != 0 && run b no (diff u q) d (h-1) ps && run b yes u d (h-1) (q :: ps)

theorem sound {b u d h : Nat} {ps : List Nat} (t : Code)
    (ok : run b t u d h ps = true) : goal b u d h ps := by
  induction t generalizing u d h ps with
  | done => exact quick_sound ok
  | answer w => exact unique_sound (w := w) ok
  | pin i t ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨⟨_, cond⟩, rest⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
      exact pinRule i cond (ih rest)
  | pair i j t ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      cases h with
      | zero => contradiction
      | succ h =>
        obtain ⟨⟨_, cond⟩, rest⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
        exact pairRule i j cond (ih rest)
  | ask q no yes ih₀ ih₁ =>
    cases h with
    | zero => contradiction
    | succ h =>
      obtain ⟨⟨_, left⟩, right⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
      exact splitRule q (ih₀ left) (ih₁ right)

end HHW.Upper
