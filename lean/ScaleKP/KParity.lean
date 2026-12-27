import ScaleKP.KPSchedule

/-!
Terminal check for an integer schedule of prices. Put e₁ in bits 0 to 5,
e₂ in bits 6 to 11, and so on. Each price is between zero and forty and
bits beyond the last price must vanish. The ordinary claim and the tree
being excluded still concern exactly d defectives.
-/

namespace HHW.Scale.Weighted
open HHW.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Two-step differencing of the independently verified packed counts. -/
def shortC (U : List Nat) (R : Pools) : SeqN
  | 0 => shortF U R 0
  | 1 => shortF U R 1
  | i+2 => shortF U R (i+2) - shortF U R i

theorem shortC_eq {U : List Nat} {R : Pools} {d : Nat}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) :
    shortC U R d = Level.C U R d := by
  match d with
  | 0 =>
    rw [shortC,shortF_eq hu hn hd,← Level.even_C]
    simp [conv,Level.even]
  | 1 =>
    rw [shortC,shortF_eq hu hn hd,← Level.even_C]
    simp [conv,Level.even]
  | i+2 =>
    rw [shortC,shortF_eq hu hn hd,shortF_eq hu hn (by omega),← Level.even_C,Level.even_more]
    omega

def parity_charge (code k : Nat) (c : Claim) : Bool :=
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  decide (c.n ≤ 46) && decide (c.d ≤ 15) && checkK c.n k c.d c.pools &&
    Level.checkPrices code k &&
    decide (40^k * 2^c.h < conv (Level.weights code k) (shortC u r) c.d)

theorem parity_charge_sound {code k : Nat} {c : Claim}
    (v : parity_charge code k c = true) : c.Hard := by
  simp only [parity_charge,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨hn,hd⟩,valid⟩,prices⟩,over⟩ := v
  intro s
  have t := lift_checked valid s
  have cap := Level.bound (Level.prices_valid prices) t
  let u := exterior c.n (c.pools.take k)
  let r := c.pools.drop k
  have size : u.length ≤ 46 := by
    have h : u.Sublist (List.range c.n) := List.filter_sublist ..
    exact Nat.le_trans h.length_le (by simpa using hn)
  have eq : conv (Level.weights code k) (shortC u r) c.d =
      conv (Level.weights code k) (Level.C u r) c.d :=
    conv_eq_right _ _ (fun i hi => shortC_eq (state_nd t) size (Nat.le_trans hi hd))
  exact Nat.not_le_of_lt over (Nat.le_trans (Nat.le_of_eq eq) cap)

/-- Certify the encoded claim with a separate price for each stage. -/
theorem byJP {h : Nat} (code k : Nat)
    (v : parity_charge code k (decode h).claim = true) : Stamp h :=
  ⟨parity_charge_sound v⟩

#print axioms byJP
end HHW.Scale.Weighted
