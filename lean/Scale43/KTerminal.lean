import Scale43.KProof
import Scale43.KLift
import Scale43.KFast

namespace HHW.Scale.Weighted
open HHW.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem conv_eq_right {f g : SeqN} (a : SeqN) (n : Nat)
    (eq : ∀ i, i ≤ n → f i = g i) : conv a f n = conv a g n := by
  induction n generalizing a with
  | zero => rw [conv,conv,eq _ (by omega)]
  | succ n ih =>
    rw [conv,conv,eq (n+1) (by omega)]
    exact congrArg (fun z => a 0 * g (n+1) + z)
      (ih (fun i => a (i+1)) (fun i h => eq i (by omega)))

def charge (k : Nat) (c : Claim) : Bool :=
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  decide (c.n ≤ 46) && decide (c.d ≤ 15) && checkK c.n k c.d c.pools &&
    decide (40^k * 2^c.h < score k (shortF u r) c.d)

theorem charge_sound {k : Nat} {c : Claim} (v : charge k c = true) : c.Hard := by
  simp only [charge,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨hn,hd⟩,valid⟩,over⟩ := v
  intro s
  have t := lift_checked valid s
  have bound := weighted_bound t
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  have size : u.length ≤ 46 := by
    have h : u.Sublist (List.range c.n) := List.filter_sublist ..
    exact Nat.le_trans h.length_le (by simpa using hn)
  have eq : score k (shortF u r) c.d = score k (F u r) c.d :=
    conv_eq_right _ _ (fun i hi => shortF_eq (state_nd t) size (Nat.le_trans hi hd))
  exact Nat.not_le_of_lt over (Nat.le_trans (Nat.le_of_eq eq) bound)

/-- A terminal certificate using the designated k isolated triples. -/
theorem byK {h : Nat} (k : Nat) (v : charge k (decode h).claim = true) : Stamp h :=
  ⟨charge_sound v⟩

#print axioms byK
end HHW.Scale.Weighted
