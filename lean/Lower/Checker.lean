import Lower.Witness
import Lower.Cover
import Lower.Symmetry

namespace HHW.Lower

/-- Test a whole interval [lo,hi] using a prior lower bound or leaf capacity.
    Positive capacity is evaluated by subtraction via `count_split`. -/
def rejectInterval (ws : List Witness) (U : List Nat) (d : Nat)
    (R : List (List Nat)) (total half : Nat) (lo hi : List Nat) : Bool :=
  ws.any (fun w => w.excludes lo hi) ||
  decide (count (avoid U lo) d R + half < total) ||
  decide (half < count (avoid U hi) d R)

def branches (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Bool :=
  ws.all (fun w => w.check past h U d R) &&
    cover U R (rejectInterval ws U d R (count U d R) (2 ^ h))

theorem branches_sound {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup)
    (ok : branches past ws h U d R = true) : ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, blocked⟩ := cover_sound covered hr canon
  simp only [rejectInterval, Bool.or_eq_true, decide_eq_true_eq] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (List.all_eq_true.mp checked w hw) hit hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

structure Entry where
  claim : Claim
  rules : List Witness

def Entry.check (e : Entry) (past : List Claim) : Bool :=
  let s := e.claim
  decide (2 ^ s.h < count (List.range s.n) s.d s.pools) ||
    match s.h with
    | 0 => false
    | h+1 => branches past e.rules h (List.range s.n) s.d s.pools

theorem Entry.sound {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : e.check past = true) : e.claim.Hard := by
  unfold Entry.check at ok
  rcases Bool.or_eq_true_iff.mp ok with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact branches_sound hp List.nodup_range checks

/-- Forward checking. Each entry can refer only to earlier entries.
    The final test checks all requested targets against the proven list. -/
def verify (targets : List Claim) : List Claim → List Entry → Bool
  | past, [] => decide (targets ⊆ past)
  | past, e :: tail => e.check past && verify targets (e.claim :: past) tail

theorem verify_sound {targets past : List Claim} {cert : List Entry}
    (hp : Proven past) (ok : verify targets past cert = true) : Proven targets := by
  induction cert generalizing past with
  | nil =>
    have sub : targets ⊆ past := of_decide_eq_true ok
    exact fun s hs => hp s (sub hs)
  | cons e es ih =>
    obtain ⟨check, rest⟩ := Bool.and_eq_true_iff.mp ok
    apply ih _ rest
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact Entry.sound hp check
    · exact hp s h

theorem certified {targets : List Claim} {cert : List Entry}
    (ok : verify targets [] cert = true) : Proven targets :=
  verify_sound (by simp [Proven]) ok

end HHW.Lower
