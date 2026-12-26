import Boundary.Speed
import Boundary.Decode

namespace HHW.Boundary.Speed
open Lower Lower.Kernel

/-- The hint is an untrusted table that suggests which branch to check.
    Collisions can waste time or fail the certificate, never prove a claim. -/
def fetch (hint key : Nat) : Nat :=
  Nat.mod (Nat.shiftRight hint (Nat.add 16 (Nat.mul 6 (Nat.mod key (Nat.mod hint 65536))))) 64

def byIndex (ws : List Witness) (i lo hi : Nat) : Bool :=
  match ws[i]? with
  | none => false
  | some w => blocks w lo hi

theorem byIndex_sound {ws : List Witness} {i lo hi : Nat}
    (ok : byIndex ws i lo hi = true) : ws.any (fun w => blocks w lo hi) = true := by
  unfold byIndex at ok
  split at ok
  · contradiction
  · rename_i w hw
    exact List.any_eq_true.mpr ⟨w, List.mem_of_getElem? hw, ok⟩

private def acceptance (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (tally t (diff u lo) ps + half < total) ||
  decide (half < tally t (diff u hi) ps)

def inspect (left right : Nat) (ws : List Witness) (u t : Nat)
    (ps : List Nat) (total half lo hi : Nat) : Bool :=
  match fetch left lo with
  | 0 =>
    match fetch right hi with
    | 0 => false
    | 1 => decide (half < fastTally t (diff u hi) ps)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (fastTally t (diff u lo) ps + half < total)
  | i+2 => byIndex ws i lo hi

theorem inspect_sound {left right : Nat} {ws : List Witness} {u t : Nat}
    {ps : List Nat} {total half lo hi : Nat}
    (ok : inspect left right ws u t ps total half lo hi = true) :
    acceptance ws u t ps total half lo hi = true := by
  simp only [inspect, fastTally_eq] at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def checkedBranches (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => checkWitness w past h U d R) &&
    Lower.Kernel.cover U R (inspect left right ws (pack U) (table d) (R.map pack) total (2 ^ h))

theorem checkedBranches_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 27) (hd : d ≤ 10)
    (ok : checkedBranches left right past ws h U d R (count U d R) = true) :
    ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := inspect_sound b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, tally_avoid R hu hn hd] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (checkWitness_sound (List.all_eq_true.mp checked w hw))
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def checkOne (left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  let U := List.range s.n
  let total := fastTally (table s.d) (pack U) (s.pools.map pack)
  decide (s.n ≤ 27 ∧ s.d ≤ 10) &&
    (decide (2 ^ s.h < total) ||
      match s.h with
      | 0 => false
      | h+1 => checkedBranches left right past e.rules h U s.d s.pools total)

theorem checkOne_sound {left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : checkOne left right past e = true) : e.claim.Hard := by
  unfold checkOne at ok
  obtain ⟨small, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range e.claim.n).length ≤ 27 := by simpa
  rw [fastTally_eq, tally_eq _ List.nodup_range len hd] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact checkedBranches_sound hp List.nodup_range len hd checks

theorem empty : Proven [] := by simp [Proven]
theorem add {s : Claim} {past : List Claim} (hx : s.Hard) (hp : Proven past) :
    Proven (s :: past) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact hx
  · exact hp t h

theorem record (r left right : Nat) {past : List Claim}
    (hp : Proven past) (ok : checkOne left right past (decode r) = true) :
    (decode r).claim.Hard := checkOne_sound hp ok

end HHW.Boundary.Speed
