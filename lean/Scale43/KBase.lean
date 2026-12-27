import Scale40.Packed

namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

abbrev SeqN := Nat → Nat
abbrev Pools := List (List Nat)

def F (U : List Nat) (R : Pools) : SeqN := fun d => Components.joint U d R

def X (f : SeqN) : SeqN
  | 0 => 0
  | n+1 => f n

def A (f : SeqN) : SeqN := fun n =>
  3 * X f n + 3 * X (X f) n + X (X (X f)) n

def Hit (f : SeqN) : SeqN := fun n =>
  X f n + 2 * X (X f) n + X (X (X f)) n

def Two (f : SeqN) : SeqN := fun n =>
  2 * X f n + 3 * X (X f) n + X (X (X f)) n

def Cross (f : SeqN) : SeqN := fun n =>
  5 * X (X f) n + 14 * X (X (X f)) n +
  14 * X (X (X (X f))) n + 6 * X (X (X (X (X f)))) n +
  X (X (X (X (X (X f))))) n

def Apart (C : List Nat) (R : Pools) : Prop :=
  ∀ p ∈ R, ∀ x ∈ C, x ∉ p

/-- A list of disjoint positive triples and an external instance. -/
def State (h k d : Nat) (U : List Nat) (R : Pools) : Prop :=
  ∃ K : Pools, K.length = k ∧ (K.flatten ++ U).Nodup ∧
    (∀ p ∈ K, p.length = 3) ∧ Apart K.flatten R ∧
    Tree h (Synchronized (K.flatten ++ U) d (K ++ R))

/-- The parent has budget h+2 and upper cardinality d+1. -/
inductive Step (h k d : Nat) (U : List Nat) (R : Pools) : Prop where
  | external (q : List Nat)
      (no : State (h+1) k (d+1) (avoid U q) R)
      (yes : State (h+1) k (d+1) U (q :: R))
  | single (j a b c : Nat) (q : List Nat) (size : k = j+1)
      (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] (q :: R))
      (no : State h j d (c :: avoid U q) R)
      (yes : State (h+1) j (d+1) (a :: b :: c :: U) ((a :: q) :: [a,b,c] :: R))
  | pair (j a b c : Nat) (size : k = j+1)
      (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] R)
      (yes : State (h+1) j (d+1) (a :: b :: c :: U) ([a,b] :: [a,b,c] :: R))
  | cross (j a b c x y z : Nat) (size : k = j+2)
      (nd : (a :: b :: c :: x :: y :: z :: U).Nodup)
      (sep : Apart [a,b,c,x,y,z] R)
      (yes : State (h+1) j (d+1) (a :: b :: c :: x :: y :: z :: U)
        ([a,x] :: [a,b,c] :: [x,y,z] :: R))

end HHW.Scale.Weighted
