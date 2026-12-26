import Std

namespace HHW

/-- Masks with exactly d set bits among n positions, least significant first. -/
def masks : Nat → Nat → List Nat
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [0]
  | n + 1, d + 1 =>
    (masks n (d+1)).map (fun x => 2*x) ++
    (masks n d).map (fun x => 2*x+1)

def hit (q x : Nat) : Bool := (q &&& x) != 0

/-- A tree of height at most h distinguishes all inputs satisfying P.
    Redundant masks are harmless and may be pruned. -/
inductive Can : Nat → (Nat → Prop) → Prop where
  | leaf {h : Nat} {P : Nat → Prop}
      (one : ∀ x y, P x → P y → x = y) : Can h P
  | ask {h : Nat} {P : Nat → Prop} (q : Nat)
      (no : Can h (fun x => P x ∧ hit q x = false))
      (yes : Can h (fun x => P x ∧ hit q x = true)) : Can (h+1) P

def Solvable (n d h : Nat) := Can h (fun x => x ∈ masks n d)

end HHW
