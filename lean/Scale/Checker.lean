import Scale.Count
import Longer.Many

namespace HHW.Scale
open Lower Lower.Kernel
open Boundary.Speed (fastTally fastTally_eq fetch byIndex byIndex_sound)
open Longer.Many (manyTally manyTally_eq)

/-- A length in three low bits followed by at most seven six-bit labels. -/
private def short (u : Nat) : List Nat :=
  (List.range (u % 8)).map fun i => (u >>> (3 + 6*i)) % 64

/-- Decode a 30-bit header, 45-bit pool records and variable-length
    witness records. All resulting values are checked before use. -/
def decode (r : Nat) : Entry :=
  let n := r % 64
  let d := (r >>> 6) % 32
  let h := (r >>> 11) % 64
  let k := (r >>> 17) % 32
  let w := (r >>> 22) % 256
  let pools := (List.range k).map fun i => short (r >>> (30+45*i))
  let rules := (List.range w).map fun i =>
    let t := r >>> (30+45*k+(99+6*n)*i)
    (⟨t % 2 == 1, short (t >>> 1), (t >>> 46) % 256,
      short (t >>> 54), (t >>> 99) % (2^(6*n))⟩ : Witness)
  ⟨⟨n, d, h, pools⟩, rules⟩

/-- The hint tables only suggest which inequality or witness to verify. -/
def inspect (counter : Nat → Nat → List Nat → Nat) (left right : Nat)
    (ws : List Witness) (u t : Nat) (ps : List Nat) (total half lo hi : Nat) : Bool :=
  match fetch left lo with
  | 0 =>
    match fetch right hi with
    | 0 => false
    | 1 => decide (half < counter t (diff u hi) ps)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (counter t (diff u lo) ps + half < total)
  | i+2 => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (tally t (diff u lo) ps + half < total) ||
  decide (half < tally t (diff u hi) ps)

variable {counter : Nat → Nat → List Nat → Nat}

private theorem inspect_sound {left right : Nat} {ws : List Witness} {u t : Nat}
    {ps : List Nat} {total half lo hi : Nat}
    (hc : ∀ t u ps, counter t u ps = tally t u ps)
    (ok : inspect counter left right ws u t ps total half lo hi = true) :
    acceptance ws u t ps total half lo hi = true := by
  simp only [inspect, hc] at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def checkedBranches (counter : Nat → Nat → List Nat → Nat)
    (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => Scale.checkWitness w past h U d R) &&
    Lower.Kernel.cover U R
      (inspect counter left right ws (pack U) (table34 d) (R.map pack) total (2 ^ h))

theorem checkedBranches_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hc : ∀ t u ps, counter t u ps = tally t u ps)
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 34) (hd : d ≤ 11)
    (ok : checkedBranches counter left right past ws h U d R (count U d R) = true) :
    ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := inspect_sound hc b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, tally_avoid34 R hu hn hd] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact witness_sound hp (List.all_eq_true.mp checked w hw) (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def checkWith (counter : Nat → Nat → List Nat → Nat)
    (left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  let U := List.range s.n
  let total := counter (table34 s.d) (pack U) (s.pools.map pack)
  decide (s.n ≤ 34 ∧ s.d ≤ 11) &&
    (decide (2 ^ s.h < total) ||
      match s.h with
      | 0 => false
      | h+1 => checkedBranches counter left right past e.rules h U s.d s.pools total)

theorem checkWith_sound {left right : Nat} {e : Entry} {past : List Claim}
    (hc : ∀ t u ps, counter t u ps = tally t u ps)
    (hp : Proven past) (ok : checkWith counter left right past e = true) : e.claim.Hard := by
  unfold checkWith at ok
  obtain ⟨small, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range e.claim.n).length ≤ 34 := by simpa
  rw [hc, tally_eq34 _ List.nodup_range len hd] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact checkedBranches_sound hc hp List.nodup_range len hd checks

def checkOne := checkWith fastTally
def manyOne := checkWith manyTally

/-- Reuse earlier rows by compact claim headers. -/
structure Stamp (h : Nat) : Prop where
  fact : (decode h).claim.Hard

def pastRows (codes : List Nat) := codes.map (fun r => (decode r).claim)
structure Bundle (codes : List Nat) : Prop where
  fact : Proven (pastRows codes)

theorem noClaims : Bundle [] := ⟨Boundary.Speed.empty⟩

theorem link {h : Nat} {codes : List Nat} (hs : Stamp h) (hp : Bundle codes) :
    Bundle (h :: codes) := ⟨Boundary.Speed.add hs.fact hp.fact⟩

theorem useRow (h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : checkOne left right (pastRows codes) ⟨(decode h).claim, (decode r).rules⟩ = true) :
    Stamp h := ⟨checkWith_sound (e := ⟨(decode h).claim, (decode r).rules⟩) fastTally_eq hp.fact ok⟩

theorem useMany (h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : manyOne left right (pastRows codes) ⟨(decode h).claim, (decode r).rules⟩ = true) :
    Stamp h := ⟨checkWith_sound (e := ⟨(decode h).claim, (decode r).rules⟩) manyTally_eq hp.fact ok⟩

end HHW.Scale
