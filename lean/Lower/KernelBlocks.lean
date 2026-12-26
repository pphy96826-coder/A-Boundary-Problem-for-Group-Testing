import Lower.KernelChecker

namespace HHW.Lower.Kernel

/-- A fixed prefix determines the history for the next independent check.
    Breaking evaluation into blocks bounds the memory used by the kernel. -/
def history (cert : List Entry) (start : Nat) :=
  ((cert.take start).map Entry.claim).reverse

def block (cert : List Entry) (start size : Nat) : Bool :=
  run (history cert start) ((cert.drop start).take size)

theorem next_eq (past : List Claim) (es : List Entry) :
    next past es = (es.map Entry.claim).reverse ++ past := by
  induction es generalizing past with
  | nil => rfl
  | cons e es ih =>
    rw [next, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

theorem start_sound (cert : List Entry) : Proven (history cert 0) := by
  simp [history, Proven]

theorem block_sound {cert : List Entry} {start size : Nat}
    (hp : Proven (history cert start)) (ok : block cert start size = true) :
    Proven (history cert (start+size)) := by
  have h := run_sound hp (show run (history cert start) ((cert.drop start).take size) = true from ok)
  rw [next_eq] at h
  unfold history
  rw [List.take_add, List.map_append, List.reverse_append]
  exact h

theorem requested {cert : List Entry} {n : Nat} {goals : List Claim}
    (hp : Proven (history cert n)) (sub : goals ⊆ history cert n) : Proven goals :=
  fun s hs => hp s (sub hs)

end HHW.Lower.Kernel
