import Longer.Independent

namespace HHW.Longer.Profile
open Lower Lower.Kernel Wide Boundary.Speed
set_option Elab.async false

def look (left right : Nat) (ws : List Witness) (u d : Nat)
    (r p : List Nat) (total half lo hi : Nat) : Bool :=
  match fetch left lo with
  | 0 =>
    match fetch right hi with
    | 0 => false
    | 1 => decide (half < quick d (diff u hi) r p)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (quick d (diff u lo) r p + half < total)
  | i+2 => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u d : Nat) (r p : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (quick d (diff u lo) r p + half < total) ||
  decide (half < quick d (diff u hi) r p)

theorem look_sound {left right : Nat} {ws : List Witness} {u d : Nat}
    {r p : List Nat} {total half lo hi : Nat}
    (ok : look left right ws u d r p total half lo hi = true) :
    acceptance ws u d r p total half lo hi = true := by
  unfold look at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def profileBranches (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R P : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => checkWitness31 w past h U d (R ++ P)) &&
    Lower.Kernel.cover U (R ++ P) (look left right ws (pack U) d (R.map pack) (P.map pack) total (2 ^ h))

theorem profileBranches_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R P : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 31) (hd : 8 ≤ d ∧ d ≤ 10)
    (hs : SplitPools R P)
    (ok : profileBranches left right past ws h U d R P (count U d (R ++ P)) = true) :
    ¬ Solve (h+1) U d (R ++ P) := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := look_sound b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, quick_avoid hu hn hd hs] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (checkWitness_sound31 (List.all_eq_true.mp checked w hw))
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d (R ++ P) lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def test (left right : Nat) (past : List Claim) (ws : List Witness)
    (n d h : Nat) (R P : List (List Nat)) : Bool :=
  let U := List.range n
  let total := quick d (pack U) (R.map pack) (P.map pack)
  decide (n ≤ 31 ∧ 8 ≤ d ∧ d ≤ 10) &&
    (good P && decide (P.length ≤ 8 ∧ ∀ p ∈ R, ∀ q ∈ P, ∀ a ∈ q, a ∉ p)) &&
    (decide (2 ^ h < total) ||
      match h with
      | 0 => false
      | h+1 => profileBranches left right past ws h U d R P total)

theorem test_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {n d h : Nat} {R P : List (List Nat)} (hp : Proven past)
    (ok : test left right past ws n d h R P = true) :
    ¬ Solve h (List.range n) d (R ++ P) := by
  unfold test at ok
  obtain ⟨params, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small, packOk⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  obtain ⟨g, split⟩ := Bool.and_eq_true_iff.mp packOk
  obtain ⟨lenP, disj⟩ := of_decide_eq_true split
  have hs : SplitPools R P := ⟨lenP, good_sound g, disj⟩
  have len : (List.range n).length ≤ 31 := by simpa
  rw [quick_eq List.nodup_range len hd hs] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (s := ⟨n,d,h,R ++ P⟩) (of_decide_eq_true cap)
  · cases h with
    | zero => contradiction
    | succ h => exact profileBranches_sound hp List.nodup_range len hd hs checks

def profileOne (m left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  test left right past e.rules s.n s.d s.h (s.pools.take m) (s.pools.drop m)

theorem profileOne_sound {m left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : profileOne m left right past e = true) : e.claim.Hard := by
  unfold profileOne at ok
  have s := test_sound hp ok
  rw [List.take_append_drop] at s
  exact s

theorem useProfile (m h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : profileOne m left right (pastRows codes) ⟨(decode31 h).claim, (decode31 r).rules⟩ = true) :
    Stamp h := ⟨profileOne_sound (e := ⟨(decode31 h).claim, (decode31 r).rules⟩) hp.fact ok⟩

end HHW.Longer.Profile
