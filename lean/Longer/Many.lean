import Longer.Stamp

namespace HHW.Longer.Many
open Lower Lower.Kernel Wide Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

/- Expand the inner counting recurrence at fixed arities up to eleven. The
   equality below checks every specialization against the general recurrence. -/
private def td (u q : Nat) : Nat := Nat.xor u (Nat.land u q)
private def t0 (t u : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul (Nat.mod u 63) 32)) 4294967296
private def t1 (t u p0 : Nat) : Nat := Nat.sub (t0 t u ) (t0 t (td u p0) )
private def t2 (t u p0 p1 : Nat) : Nat := Nat.sub (t1 t u p1) (t1 t (td u p0) p1)
private def t3 (t u p0 p1 p2 : Nat) : Nat := Nat.sub (t2 t u p1 p2) (t2 t (td u p0) p1 p2)
private def t4 (t u p0 p1 p2 p3 : Nat) : Nat := Nat.sub (t3 t u p1 p2 p3) (t3 t (td u p0) p1 p2 p3)
private def t5 (t u p0 p1 p2 p3 p4 : Nat) : Nat := Nat.sub (t4 t u p1 p2 p3 p4) (t4 t (td u p0) p1 p2 p3 p4)
private def t6 (t u p0 p1 p2 p3 p4 p5 : Nat) : Nat := Nat.sub (t5 t u p1 p2 p3 p4 p5) (t5 t (td u p0) p1 p2 p3 p4 p5)
private def t7 (t u p0 p1 p2 p3 p4 p5 p6 : Nat) : Nat := Nat.sub (t6 t u p1 p2 p3 p4 p5 p6) (t6 t (td u p0) p1 p2 p3 p4 p5 p6)
private def t8 (t u p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : Nat := Nat.sub (t7 t u p1 p2 p3 p4 p5 p6 p7) (t7 t (td u p0) p1 p2 p3 p4 p5 p6 p7)
private def t9 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) : Nat := Nat.sub (t8 t u p1 p2 p3 p4 p5 p6 p7 p8) (t8 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8)
private def t10 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat) : Nat := Nat.sub (t9 t u p1 p2 p3 p4 p5 p6 p7 p8 p9) (t9 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8 p9)
private def t11 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Nat) : Nat := Nat.sub (t10 t u p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) (t10 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8 p9 p10)

def manyTally (t u : Nat) : List Nat → Nat
  | [] => t0 t u 
  | [p0] => t1 t u p0
  | [p0, p1] => t2 t u p0 p1
  | [p0, p1, p2] => t3 t u p0 p1 p2
  | [p0, p1, p2, p3] => t4 t u p0 p1 p2 p3
  | [p0, p1, p2, p3, p4] => t5 t u p0 p1 p2 p3 p4
  | [p0, p1, p2, p3, p4, p5] => t6 t u p0 p1 p2 p3 p4 p5
  | [p0, p1, p2, p3, p4, p5, p6] => t7 t u p0 p1 p2 p3 p4 p5 p6
  | [p0, p1, p2, p3, p4, p5, p6, p7] => t8 t u p0 p1 p2 p3 p4 p5 p6 p7
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8] => t9 t u p0 p1 p2 p3 p4 p5 p6 p7 p8
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] => t10 t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] => t11 t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  | ps => tally t u ps

theorem manyTally_eq (t u : Nat) (ps : List Nat) : manyTally t u ps = tally t u ps := by
  unfold manyTally
  split <;> rfl

def look (left right : Nat) (ws : List Witness) (u t : Nat)
    (ps : List Nat) (total half lo hi : Nat) : Bool :=
  match fetch left lo with
  | 0 =>
    match fetch right hi with
    | 0 => false
    | 1 => decide (half < manyTally t (diff u hi) ps)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (manyTally t (diff u lo) ps + half < total)
  | i+2 => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (tally t (diff u lo) ps + half < total) ||
  decide (half < tally t (diff u hi) ps)

theorem look_sound31 {left right : Nat} {ws : List Witness} {u t : Nat}
    {ps : List Nat} {total half lo hi : Nat}
    (ok : look left right ws u t ps total half lo hi = true) :
    acceptance ws u t ps total half lo hi = true := by
  simp only [look, manyTally_eq] at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def manyBranches31 (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => checkWitness31 w past h U d R) &&
    Lower.Kernel.cover U R (look left right ws (pack U) (table31 d) (R.map pack) total (2 ^ h))

theorem manyBranches_sound31 {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 31) (hd : d ≤ 10)
    (ok : manyBranches31 left right past ws h U d R (count U d R) = true) :
    ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := look_sound31 b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, tally_avoid31 R hu hn hd] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (checkWitness_sound31 (List.all_eq_true.mp checked w hw))
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def manyOne31 (left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  let U := List.range s.n
  let total := manyTally (table31 s.d) (pack U) (s.pools.map pack)
  decide (s.n ≤ 31 ∧ s.d ≤ 10) &&
    (decide (2 ^ s.h < total) ||
      match s.h with
      | 0 => false
      | h+1 => manyBranches31 left right past e.rules h U s.d s.pools total)

theorem manyOne_sound31 {left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : manyOne31 left right past e = true) : e.claim.Hard := by
  unfold manyOne31 at ok
  obtain ⟨small, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range e.claim.n).length ≤ 31 := by simpa
  rw [manyTally_eq, tally_eq31 _ List.nodup_range len hd] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact manyBranches_sound31 hp List.nodup_range len hd checks

theorem useMany (h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : manyOne31 left right (pastRows codes) ⟨(decode31 h).claim, (decode31 r).rules⟩ = true) :
    Stamp h := ⟨manyOne_sound31 (e := ⟨(decode31 h).claim, (decode31 r).rules⟩) hp.fact ok⟩

end HHW.Longer.Many
