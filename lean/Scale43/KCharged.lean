import Scale43.KBoost
import Scale43.KTerminal

/-!
A terminal kernel check using exterior injection. The parameter e and
the number of distinguished triples k are untrusted hints.
-/
namespace HHW.Scale.Weighted
open HHW.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def boosted_charge (e k : Nat) (c : Claim) : Bool :=
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  decide (e ≤ 40) && decide (c.n ≤ 46) && decide (c.d ≤ 15) &&
    checkK c.n k c.d c.pools &&
    decide (40^k * 2^c.h < conv (boosted e k) (shortF u r) c.d)

theorem boosted_charge_sound {e k : Nat} {c : Claim}
    (v : boosted_charge e k c = true) : c.Hard := by
  simp only [boosted_charge,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨he,hn⟩,hd⟩,valid⟩,over⟩ := v
  intro s
  have t := lift_checked valid s
  have bound := boosted_bound he t
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  have size : u.length ≤ 46 := by
    have h : u.Sublist (List.range c.n) := List.filter_sublist ..
    exact Nat.le_trans h.length_le (by simpa using hn)
  have eq : conv (boosted e k) (shortF u r) c.d = conv (boosted e k) (F u r) c.d :=
    conv_eq_right _ _ (fun i hi => shortF_eq (state_nd t) size (Nat.le_trans hi hd))
  exact Nat.not_le_of_lt over (Nat.le_trans (Nat.le_of_eq eq) bound)

/-- Certify the encoded claim directly in the Lean kernel. -/
theorem byJ {h : Nat} (e k : Nat)
    (v : boosted_charge e k (decode h).claim = true) : Stamp h :=
  ⟨boosted_charge_sound v⟩

#print axioms byJ
end HHW.Scale.Weighted
