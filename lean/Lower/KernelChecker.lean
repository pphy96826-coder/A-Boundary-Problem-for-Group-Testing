import Lower.Checker
import Lower.KernelSpecial
import Lower.KernelCover
import Lower.KernelWitness

namespace HHW.Lower.Kernel

def blocks (w : Witness) (lo hi : Nat) : Bool :=
  if w.positive then
    (pack w.query &&& lo) == pack w.query
  else
    (hi &&& pack w.query) == hi

theorem blocks_sound {w : Witness} {lo hi : List Nat}
    (h : blocks w (pack lo) (pack hi) = true) : w.excludes lo hi = true := by
  unfold blocks at h
  unfold Witness.excludes
  split at h
  · rename_i pos
    rw [if_pos pos]
    exact decide_eq_true (pack_subset.mp (eq_of_beq h))
  · rename_i neg
    rw [if_neg neg]
    exact decide_eq_true (pack_subset.mp (eq_of_beq h))

def reject (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (tally t (diff u lo) ps + half < total) ||
  decide (half < tally t (diff u hi) ps)

def rejectFast (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (specialized t (diff u lo) ps + half < total) ||
  decide (half < specialized t (diff u hi) ps)

theorem rejectFast_eq (ws : List Witness) (u t : Nat) (ps : List Nat)
    (total half lo hi : Nat) :
    rejectFast ws u t ps total half lo hi = reject ws u t ps total half lo hi := by
  simp only [rejectFast, specialized_eq, reject]

def branches (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => checkWitness w past h U d R) &&
    cover U R (rejectFast ws (pack U) (table d) (R.map pack) total (2 ^ h))

theorem branches_sound {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 27) (hd : d ≤ 10)
    (ok : branches past ws h U d R (count U d R) = true) : ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, blocked⟩ := cover_sound covered hr canon
  simp only [rejectFast_eq, reject, Bool.or_eq_true, decide_eq_true_eq, tally_avoid R hu hn hd] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (checkWitness_sound (List.all_eq_true.mp checked w hw))
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def check (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  let U := List.range s.n
  let total := tally (table s.d) (pack U) (s.pools.map pack)
  decide (s.n ≤ 27 ∧ s.d ≤ 10) &&
    (decide (2 ^ s.h < total) ||
      match s.h with
      | 0 => false
      | h+1 => branches past e.rules h U s.d s.pools total)

theorem check_sound {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : check past e = true) : e.claim.Hard := by
  unfold check at ok
  obtain ⟨small, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range e.claim.n).length ≤ 27 := by simpa
  rw [tally_eq _ List.nodup_range len hd] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact branches_sound hp List.nodup_range len hd checks

def run : List Claim → List Entry → Bool
  | _, [] => true
  | past, e :: tail => check past e && run (e.claim :: past) tail

def next : List Claim → List Entry → List Claim
  | past, [] => past
  | past, e :: tail => next (e.claim :: past) tail

theorem run_sound {past : List Claim} {es : List Entry}
    (hp : Proven past) (ok : run past es = true) : Proven (next past es) := by
  induction es generalizing past with
  | nil => exact hp
  | cons e es ih =>
    obtain ⟨checked, rest⟩ := Bool.and_eq_true_iff.mp ok
    apply ih _ rest
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · exact check_sound hp checked
    · exact hp s h

end HHW.Lower.Kernel
